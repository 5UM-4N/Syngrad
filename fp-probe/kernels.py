"""Emulated matmul kernels, an exact reference, and the envelope check.

All inputs are BF16 values (stored in float32/float64 arrays, exactly representable).
Each kernel returns a float32 output matrix.  The envelope check is the relation the
zero-knowledge proof certifies; it is computed here in plain integer/float arithmetic so the
honest/tampered verdicts can be compared with what the proof would accept.

Run:  python3 -I kernels.py   (prints a table; no GPU needed)
"""
import math
import numpy as np

F32 = np.float32


# ---------------------------------------------------------------- BF16 inputs
def to_bf16(x):
    """Round float32 values to BF16 (round to nearest even), returned as float32."""
    x = np.asarray(x, dtype=np.float32)
    b = x.view(np.uint32).astype(np.uint64)
    lsb = (b >> 16) & 1
    b = (b + 0x7FFF + lsb) & 0xFFFF0000
    return b.astype(np.uint32).view(np.float32)


def rand_bf16(shape, rng, scale=1.0, heavy=False):
    x = rng.standard_normal(shape).astype(np.float32) * scale
    if heavy:  # activations with outliers, as in real LLM layers
        x *= np.exp(rng.standard_normal(shape) * 1.5).astype(np.float32)
    return to_bf16(x)


# ---------------------------------------------------------------- exact reference
W = 22  # bits kept below each row's (column's) largest exponent


def to_ints(M, axis):
    """Per-row (axis=1) or per-column (axis=0) power-of-two scaling into integers.
    Returns (ints int64, exps e, flush bound delta per row/col in real units)."""
    mx = np.max(np.abs(M), axis=axis, keepdims=True).astype(np.float64)
    mx[mx == 0] = 1.0
    e = np.floor(np.log2(mx))
    scaled = M.astype(np.float64) * np.exp2(W - e)
    ints = np.rint(scaled)
    flushed = np.abs(ints - scaled).max() if ints.size else 0.0
    delta = np.exp2(e - W - 1)  # worst rounding error per entry, real units
    return ints.astype(np.int64), e, delta, flushed


def exact_int_matmul(Ai, Bi):
    """Exact integer matmul for |entries| < 2^23 and K <= 2^9, via 12-bit limbs in float64."""
    def split(X):
        s = np.sign(X)
        m = np.abs(X)
        return s, m >> 12, m & 0xFFF
    sa, ah, al = split(Ai)
    sb, bh, bl = split(Bi)
    out = np.zeros((Ai.shape[0], Bi.shape[1]), dtype=np.int64)
    for (xa, sha) in ((ah, 12), (al, 0)):
        for (xb, shb) in ((bh, 12), (bl, 0)):
            P = (sa * xa).astype(np.float64) @ (sb * xb).astype(np.float64)
            out += np.rint(P).astype(np.int64) << (sha + shb)
    return out


def exact_abs_matmul(Ai, Bi):
    return exact_int_matmul(np.abs(Ai), np.abs(Bi))


def exact_reference(A, B):
    """Exact A·B and |A|·|B| with Python integers (no flush): every BF16 value is m·2^e with
    an 8-bit m, so scaling by 2^-min(e) makes all entries integers."""
    def ints(X):
        X = X.astype(np.float64)
        nz = X[X != 0]
        emin = int(np.floor(np.log2(np.abs(nz)).min())) - 8
        I = np.array([[int(v) for v in row] for row in np.rint(X * 2.0 ** -emin).astype(object)], dtype=object)
        assert np.all(I.astype(np.float64) * 2.0 ** emin == X)
        return I, emin
    Ai, ea = ints(A)
    Bi, eb = ints(B)
    C = Ai.dot(Bi)
    T = np.abs(Ai).dot(np.abs(Bi))
    sc = 2.0 ** (ea + eb)
    # exact values as float64 (one final rounding, relative 2^-53, negligible against 2^-24·K)
    Cf = np.array([[float(c) for c in row] for row in C]) * sc
    Tf = np.array([[float(t) for t in row] for row in T]) * sc
    return Cf, Tf, np.ones_like(Cf)


# ---------------------------------------------------------------- kernels
def k_seq(A, B, order=None):
    """FP32 round-to-nearest, one product at a time (CPU loop, CUDA cores, FMA)."""
    M, K = A.shape
    acc = np.zeros((M, B.shape[1]), dtype=F32)
    idx = range(K) if order is None else order
    for k in idx:
        acc = (acc + (A[:, k:k + 1] * B[k:k + 1, :]).astype(F32)).astype(F32)
    return acc


def k_pairwise(A, B):
    P = (A[:, :, None] * B[None, :, :]).astype(F32)  # (M,K,N), products exact
    while P.shape[1] > 1:
        if P.shape[1] % 2:
            P = np.concatenate([P, np.zeros_like(P[:, :1])], axis=1)
        P = (P[:, 0::2] + P[:, 1::2]).astype(F32)
    return P[:, 0]


def k_splitk(A, B, S=4, partial="fp32"):
    """Split-K: S sequential partial sums, stored in FP32 or BF16, then added in FP32."""
    K = A.shape[1]
    parts = []
    for s in range(S):
        sl = slice(s * K // S, (s + 1) * K // S)
        p = k_seq(A[:, sl], B[sl, :])
        parts.append(to_bf16(p) if partial == "bf16" else p)
    acc = parts[0]
    for p in parts[1:]:
        acc = (acc + p).astype(F32)
    return acc


def rz(x, p):
    """Truncate float64 x toward zero to a p-bit significand."""
    out = np.zeros_like(x)
    nz = x != 0
    e = np.floor(np.log2(np.abs(x[nz])))
    ulp = np.exp2(e - p + 1)
    out[nz] = np.trunc(x[nz] / ulp) * ulp
    return out


def k_tensorcore(A, B, b=8, extra=1, acc_bits=24):
    """Block FMA as measured on Ampere/Ada tensor cores (Khattak & Mikaitis 2025):
    the accumulator and b exact products are aligned to the largest exponent keeping
    23+extra bits below its leading bit (truncation), summed exactly, and the sum is
    truncated to an acc_bits significand (24 = FP32; 14 = the ~13-bit FP8 accumulator)."""
    M, K = A.shape
    acc = np.zeros((M, B.shape[1]), dtype=np.float64)
    for k0 in range(0, K, b):
        terms = [acc] + [A[:, k:k + 1].astype(np.float64) * B[k:k + 1, :] for k in range(k0, min(K, k0 + b))]
        X = np.stack(terms)
        mx = np.max(np.abs(X), axis=0)
        e = np.floor(np.log2(np.where(mx > 0, mx, 1.0)))
        q = np.exp2(e - 23 - extra)
        Xt = np.trunc(X / q) * q
        s = Xt.sum(axis=0)
        acc = rz(s, acc_bits)
    return acc.astype(F32)


def k_numpy(A, B):
    """A real CPU kernel: numpy float32 matmul (OpenBLAS SGEMM, vectorised FMA, own blocking)."""
    return (A.astype(F32) @ B.astype(F32)).astype(F32)


# ---------------------------------------------------------------- tolerance classes
def nu_block(b, extra, acc_bits):
    """block_local in FpEnvelope.lean: alpha = (b+1)·2^-(23+extra), beta = 2^-(acc_bits-1)."""
    a = (b + 1) * 2.0 ** -(23 + extra)
    beta = 2.0 ** -(acc_bits - 1)
    return a + beta * (1 + a)


def g_classes(K):
    """Relative tolerance g = Pf - 1 per hardware class (store into FP32 output: uo = 0)."""
    u = 2.0 ** -24
    cls = {}
    cls["FP32 逐项舍入（任意顺序/成对/FMA/拆分K）"] = (1 + u) ** K - 1
    cls["张量核 8 块截断（Ampere/Ada BF16/FP16）"] = (1 + nu_block(8, 1, 24)) ** math.ceil(K / 8) - 1
    cls["张量核 4 块截断（TF32）"] = (1 + nu_block(4, 1, 24)) ** math.ceil(K / 4) - 1
    # split-K with BF16 partials: S fp32 chains of K/S, one bf16 store, S-1 fp32 adds
    S = 4
    cls["拆分K + BF16 部分和（PyTorch 默认）"] = (1 + u) ** (K // S + S) * (1 + 2.0 ** -8) - 1
    cls["FP8 张量核 ~13 位累加器（Ada/Hopper）"] = (1 + nu_block(8, 1, 14)) ** math.ceil(K / 8) - 1
    return cls


def check(O, C, T, scale, g, eta=0.0):
    """Envelope relation |O − A·B| ≤ g·(|A|·|B|) + eta, entry by entry; returns
    (all pass, max ratio error/tolerance, number failing)."""
    exact = C * scale
    err = np.abs(O.astype(np.float64) - exact)
    tol = g * T * scale + eta
    ratio = err / np.where(tol > 0, tol, 1e-300)
    return bool((err <= tol).all()), float(ratio.max()), int((err > tol).sum())


def main(M=96, K=512, N=96, seed=1, positive=False):
    rng = np.random.default_rng(seed)
    A = rand_bf16((M, K), rng, heavy=True)
    B = rand_bf16((K, N), rng, scale=0.02)
    if positive:  # no cancellation: rounding errors add up in one direction
        A, B = np.abs(A), np.abs(B)
    C, T, scale = exact_reference(A, B)
    cls = g_classes(K)
    g_pub = max(cls.values())  # one published tolerance for all supported hardware
    g_fp32 = cls["FP32 逐项舍入（任意顺序/成对/FMA/拆分K）"]
    g_tc = max(cls["张量核 8 块截断（Ampere/Ada BF16/FP16）"], cls["张量核 4 块截断（TF32）"], g_fp32)
    eta = 0.0  # no subnormals in this data; FpEnvelope.E_le prices them otherwise
    perm = rng.permutation(K)
    honest = {
        "FP32 顺序累加": k_seq(A, B),
        "FP32 倒序": k_seq(A, B, order=range(K - 1, -1, -1)),
        "FP32 随机顺序": k_seq(A, B, order=perm),
        "FP32 成对求和": k_pairwise(A, B),
        "拆分K=4，FP32 部分和": k_splitk(A, B, 4, "fp32"),
        "拆分K=4，BF16 部分和": k_splitk(A, B, 4, "bf16"),
        "张量核 8 块截断 (BF16)": k_tensorcore(A, B, 8, 1, 24),
        "张量核 4 块截断 (TF32 式)": k_tensorcore(A, B, 4, 1, 24),
        "FP8 式 13 位累加器": k_tensorcore(A, B, 8, 1, 14),
        "numpy SGEMM（真实 CPU 算子）": k_numpy(A, B),
    }
    print(f"M={M} K={K} N={N}{'（全为正数，最坏的舍入累积）' if positive else ''}")
    print("各硬件类的相对容差 g：")
    for k, v in cls.items():
        print(f"  {k}: {v:.3e}  (= {v / 2**-24:.0f} × 2^-24)")
    rows = []
    for name, O in honest.items():
        r_fp32 = check(O, C, T, scale, g_fp32, eta)
        r_tc = check(O, C, T, scale, g_tc, eta)
        r_pub = check(O, C, T, scale, g_pub, eta)
        rows.append((name, r_fp32, r_tc, r_pub))
    print("\n诚实输出：误差/容差的最大比值（≤1 即通过）")
    print(f"{'算子':28s} {'仅FP32类':>14s} {'FP32+张量核类':>16s} {'全部类(含BF16/FP8)':>20s}")
    for name, a, b, c in rows:
        f = lambda r: f"{r[1]:.3f}{'' if r[0] else ' 不过'}"
        print(f"{name:28s} {f(a):>14s} {f(b):>16s} {f(c):>20s}")

    # tampering, checked against the tolerance of the FP32+tensor-core class
    O0 = honest["张量核 8 块截断 (BF16)"]
    tam = {}
    O = O0.copy(); O[3, 5] *= 1 + 1e-3; tam["改一个输出 0.1%"] = O
    O = O0.copy(); O[3, 5] += np.float32(4 * g_tc * T[3, 5] * scale[3, 5]); tam["改一个输出 4 倍容差"] = O
    tam["输出存成 BF16（省带宽）"] = to_bf16(O0)
    tam["丢掉最后 8 个乘积（偷算）"] = k_tensorcore(A[:, :K - 8], B[:K - 8, :])
    Aq = (np.round(A / np.abs(A).max(axis=1, keepdims=True) * 127) / 127 * np.abs(A).max(axis=1, keepdims=True)).astype(F32)
    tam["权重换成 INT8 量化"] = k_tensorcore(to_bf16(Aq), B)
    tam["FP8 累加冒充 BF16 类"] = honest["FP8 式 13 位累加器"]
    print("\n篡改输出（用 FP32+张量核类的容差检查）：")
    for name, O in tam.items():
        ok, r, nbad = check(O, C, T, scale, g_tc, eta)
        print(f"  {name:24s} {'通过（未被发现）' if ok else '拒绝'}  最大比值 {r:.2f}  不合格元素 {nbad}")


if __name__ == "__main__":
    import sys
    a = sys.argv[1:]
    if a and a[0] == "all":
        main()
        print("\n" + "=" * 70)
        main(M=24, K=4096, N=24, seed=2)
        print("\n" + "=" * 70)
        main(M=48, K=1024, N=48, seed=3, positive=True)
    else:
        main()
