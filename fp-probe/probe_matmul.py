"""Probe a real matmul kernel against the proven error envelope.

Runs BF16 / FP16 / TF32 (and FP8 where the card has it) matmuls on your own GPU or Mac, computes
the exact product with integers, and reports, for each tolerance class of FpEnvelope.lean, the
largest ratio error / tolerance (≤ 1 means every output would be accepted).

Needs: numpy, and torch (CUDA or MPS) or mlx.  Installs nothing.  Uses random data only.

  GeForce / any NVIDIA card:   python3 probe_matmul.py --device cuda
  Apple Silicon (PyTorch MPS): python3 probe_matmul.py --device mps
  Apple Silicon (MLX):         python3 probe_matmul.py --device mlx
Results are printed and saved to probe-<device>.json next to this file.
"""
import argparse
import json
import math
import os
import platform
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import kernels as K_  # noqa: E402


def classes(K):
    u = 2.0 ** -24
    nb = K_.nu_block
    return {
        "fp32_rn_any_order": (1 + u) ** K - 1,
        "tensorcore_block8_trunc": (1 + nb(8, 1, 24)) ** math.ceil(K / 8) - 1,
        "tensorcore_block4_trunc": (1 + nb(4, 1, 24)) ** math.ceil(K / 4) - 1,
        "bf16_partials_splitk4": (1 + u) ** (K // 4 + 4) * (1 + 2.0 ** -8) - 1,
        "fp16_accumulator": (1 + 2.0 ** -11) ** K - 1,
        "fp8_13bit_accumulator": (1 + nb(8, 1, 14)) ** math.ceil(K / 8) - 1,
    }


def run_torch(dev, A, B, mode):
    import torch
    tA = torch.from_numpy(A).to(dev)
    tB = torch.from_numpy(B).to(dev)
    if mode == "bf16":
        out = (tA.bfloat16() @ tB.bfloat16())          # default: output BF16
        try:  # FP32 output from BF16 inputs (torch >= 2.9); avoids the BF16 store rounding
            out32 = torch.mm(tA.bfloat16(), tB.bfloat16(), out_dtype=torch.float32)
        except Exception:
            out32 = None
        return out.float().cpu().numpy(), (None if out32 is None else out32.cpu().numpy())
    if mode == "fp16":
        return (tA.half() @ tB.half()).float().cpu().numpy(), None
    if mode == "tf32":
        if dev == "cuda":
            torch.backends.cuda.matmul.allow_tf32 = True
        r = (tA.float() @ tB.float()).cpu().numpy()
        if dev == "cuda":
            torch.backends.cuda.matmul.allow_tf32 = False
        return r, None
    if mode == "fp32":
        return (tA.float() @ tB.float()).cpu().numpy(), None
    if mode == "fp8":
        # torch._scaled_mm with unit scales; FP32 output (Ada/Hopper/Blackwell only)
        a8 = tA.to(torch.float8_e4m3fn)
        b8 = tB.t().contiguous().to(torch.float8_e4m3fn).t()
        one = torch.ones((), device=dev)
        r = torch._scaled_mm(a8, b8, scale_a=one, scale_b=one, out_dtype=torch.float32)
        r = r[0] if isinstance(r, tuple) else r
        return r.cpu().numpy(), None
    raise ValueError(mode)


def run_mlx(A, B, mode):
    import mlx.core as mx
    dt = {"bf16": mx.bfloat16, "fp16": mx.float16, "fp32": mx.float32}[mode]
    r = mx.matmul(mx.array(A).astype(dt), mx.array(B).astype(dt)).astype(mx.float32)
    return np.array(r), None


def to_fp16_grid(x):
    return x.astype(np.float16).astype(np.float32)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--device", default="cuda", choices=["cuda", "mps", "mlx", "cpu", "numpy"])
    ap.add_argument("--quick", action="store_true")
    args = ap.parse_args()
    dev = args.device
    info = {"device": dev, "platform": platform.platform(), "machine": platform.machine()}
    modes = ["bf16", "fp16", "fp32", "tf32"] if dev == "cuda" else ["bf16", "fp16", "fp32"]
    if dev == "numpy":  # self-test of this script without torch: emulated kernels
        modes = ["bf16", "fp32"]
    if dev in ("cuda", "mps", "cpu"):
        import torch
        info["torch"] = torch.__version__
        if dev == "cuda":
            info["gpu"] = torch.cuda.get_device_name()
            cap = torch.cuda.get_device_capability()
            info["capability"] = cap
            if cap >= (8, 9):
                modes.append("fp8")
            info["allow_bf16_reduced_precision_reduction"] = \
                torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction
    shapes = [(64, 256, 64), (64, 4096, 64), (16, 16384, 16)] if not args.quick else [(32, 1024, 32)]
    results = []
    rng = np.random.default_rng(0)
    for (M, Kd, N) in shapes:
        for data in ["normal", "positive"]:
            A = K_.rand_bf16((M, Kd), rng, heavy=True)
            B = K_.rand_bf16((Kd, N), rng, scale=0.02)
            if data == "positive":
                A, B = np.abs(A), np.abs(B)
            for mode in modes:
                Ain, Bin = A, B
                if mode == "fp16":
                    Ain, Bin = to_fp16_grid(A * 0.5), to_fp16_grid(B * 8)
                if mode == "fp8":
                    import torch
                    Ain = torch.from_numpy(A).to(torch.float8_e4m3fn).float().numpy()
                    Bin = torch.from_numpy(B * 32).to(torch.float8_e4m3fn).float().numpy()
                variants = {}
                try:
                    if dev == "numpy":
                        variants["default"] = (K_.to_bf16(K_.k_tensorcore(Ain, Bin)) if mode == "bf16"
                                               else K_.k_numpy(Ain, Bin))
                    elif dev == "mlx":
                        o, _ = run_mlx(Ain, Bin, mode)
                        variants["default"] = o
                    else:
                        import torch
                        if dev == "cuda" and mode == "bf16":
                            for flag in (True, False):
                                torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction = flag
                                o, o32 = run_torch(dev, Ain, Bin, mode)
                                variants[f"bf16_out reduced_precision={flag}"] = o
                                if o32 is not None:
                                    variants[f"fp32_out reduced_precision={flag}"] = o32
                            torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction = True
                        else:
                            o, o32 = run_torch(dev, Ain, Bin, mode)
                            variants["default"] = o
                            if o32 is not None:
                                variants["fp32_out"] = o32
                except Exception as e:  # unsupported mode on this device
                    results.append({"shape": [M, Kd, N], "data": data, "mode": mode, "error": repr(e)[:200]})
                    continue
                C, T, sc = K_.exact_reference(Ain, Bin)
                for vname, O in variants.items():
                    # BF16/FP16 outputs carry one extra store rounding (uo)
                    uo = 2.0 ** -8 if "bf16_out" in vname or (mode == "bf16" and vname == "default") else \
                        (2.0 ** -11 if mode == "fp16" else 0.0)
                    err = np.abs(O.astype(np.float64) - C)
                    row = {"shape": [M, Kd, N], "data": data, "mode": mode, "variant": vname,
                           "max_rel_err_over_sum_abs": float((err / np.maximum(T, 1e-300)).max())}
                    for cname, g in classes(Kd).items():
                        gg = (1 + g) * (1 + uo) - 1
                        row["ratio_" + cname] = float((err / np.maximum(gg * T, 1e-300)).max())
                    results.append(row)
                    print(f"{M}x{Kd}x{N} {data:8s} {mode:4s} {vname:32s} "
                          f"fp32类 {row['ratio_fp32_rn_any_order']:.3f}  "
                          f"张量核类 {row['ratio_tensorcore_block8_trunc']:.3f}  "
                          f"BF16部分和类 {row['ratio_bf16_partials_splitk4']:.3f}")
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), f"probe-{dev}.json")
    with open(out, "w") as f:
        json.dump({"info": info, "results": results}, f, indent=1)
    print("\n保存到", out)
    print("比值 ≤ 1 表示该类容差接受所有输出；某个类全部 ≤ 1 就说明这块硬件属于该类。")


if __name__ == "__main__":
    main()
