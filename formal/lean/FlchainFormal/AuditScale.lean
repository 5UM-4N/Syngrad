import FlchainFormal.Collateral

/-!
# A sampled audit that scales to trillion-parameter training

Companion to the audit design document ("逐元素抽查训练轨迹").  Today's PoTT audit re-executes
whole training steps, so the bytes a committee downloads grow with the group's parameter count
(over 300 TB per epoch at 1T).  The replacement: the worker commits a Merkle root over every
tensor of every step (activations, backward tensors, weight-gradient partials, optimizer
outputs); the audit draws one step and many single-element sites in it, plus a few
coordinate trajectories across all steps; the verifier recomputes each opened element on a CPU
with a proven floating-point tolerance, and any failing site is a self-contained fraud proof.

Everything below is proved in core Lean 4 (no Mathlib, no `sorry`, no new axiom).

1. Sampling (`step_miss`, `avg_detect`, `beta_two_rounds`, `total_detect`): with `2M` sites in
   one uniformly drawn step and `2·M_w` trajectory sites, a deviation of capped wrong-mass
   `X` (trace) and `Φ` (trajectories) is caught with probability at least
   `3/4 · β · min(1, X+Φ)`, `β ≥ 3/4`, i.e. at least `9/16 · min(1, X+Φ)`.
2. Economics (`deviation_never_pays`, `margin_bridge`, `sampled_audit_deters`): under the
   savings assumption `saving ≤ c · min(1, X+Φ)`, the unchanged on-chain collateral makes any
   deviation unprofitable whenever the true cost is at most `9/16 · λ` times the declared cost.
3. Honest workers pass (`rounded_error`, `order_independent`, `honest_passes`,
   `nonlinear_honest_passes`): in the standard model of IEEE-754 rounding, any summation order
   stays within the verifier's tolerance.
4. Binding (`climb_binding`, `proof_verifies`, `opening_is_committed`): with an injective node
   hash (the symbolic stand-in for collision resistance) an opening that verifies is the
   committed value.
5. Communication (`old_epoch_over_300TB`, `new_epoch_expected_under_5_6TB`,
   `new_epoch_worst_sites_under_38TB`, `new_epoch_all_audited_under_152TB`): arithmetic on the
   reference configuration. The first three use the expected audit count (25% of
   commitments); only the last bounds traffic over the audit draw as well.

What is *assumed* rather than proved is listed in the design document: the savings model,
unpredictable audit randomness, collision resistance, at least 4 honest members of 7, the
accuracy `ν` of non-linear library functions, and that a worker can re-run its own step
deterministically to answer an audit.
-/

namespace FlchainFormal.AuditScale

/-! ## 1. Rational helpers (core Lean has no Mathlib; these are proved here) -/

theorem mul_le_mul_r {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right h hc

theorem pow_nonneg' {x : Rat} (hx : 0 ≤ x) : ∀ n : Nat, 0 ≤ x ^ n
  | 0 => by rw [Rat.pow_zero]; grind
  | n + 1 => by rw [Rat.pow_succ]; exact Rat.mul_nonneg (pow_nonneg' hx n) hx

theorem pow_le_one' {x : Rat} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ∀ n : Nat, x ^ n ≤ 1
  | 0 => by rw [Rat.pow_zero]; grind
  | n + 1 => by
      rw [Rat.pow_succ]
      have := mul_le_mul_r (pow_le_one' h0 h1 n) h0
      grind

theorem pow_le_pow_base {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => by grind
  | n + 1 => by
      rw [Rat.pow_succ, Rat.pow_succ]
      have h1 := mul_le_mul_r (pow_le_pow_base ha hab n) ha
      have h2 := Rat.mul_le_mul_of_nonneg_left hab (pow_nonneg' (by grind) n : 0 ≤ b ^ n)
      grind

theorem pow_add' (x : Rat) (a : Nat) : ∀ b : Nat, x ^ (a + b) = x ^ a * x ^ b
  | 0 => by rw [Rat.pow_zero]; grind
  | b + 1 => by
      rw [show a + (b + 1) = (a + b) + 1 from rfl, Rat.pow_succ, Rat.pow_succ, pow_add' x a b]
      grind

theorem pow_mul' (x : Rat) (m : Nat) : ∀ n : Nat, x ^ (m * n) = (x ^ m) ^ n
  | 0 => by rw [Nat.mul_zero, Rat.pow_zero, Rat.pow_zero]
  | n + 1 => by
      rw [Nat.mul_succ, pow_add', pow_mul' x m n, Rat.pow_succ]

theorem mul_pow' (a b : Rat) : ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n
  | 0 => by rw [Rat.pow_zero, Rat.pow_zero, Rat.pow_zero]; grind
  | n + 1 => by rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, mul_pow' a b n]; grind

/-- More draws can only lower a miss probability. -/
theorem pow_anti {x : Rat} (h0 : 0 ≤ x) (h1 : x ≤ 1) (m : Nat) : ∀ d : Nat, x ^ (m + d) ≤ x ^ m
  | 0 => by grind
  | d + 1 => by
      rw [show m + (d + 1) = (m + d) + 1 from rfl, Rat.pow_succ]
      have := Rat.mul_le_mul_of_nonneg_left h1 (pow_nonneg' h0 (m + d))
      have := pow_anti h0 h1 m d
      grind

theorem sq_nonneg' (t : Rat) : 0 ≤ t * t := by
  by_cases h : 0 ≤ t
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -t := by grind
    have := Rat.mul_nonneg h' h'
    grind

/-! ## 2. Sampling: how likely a sampled audit is to land on a wrong value -/

/-- `(1-x)^n (1+n x) ≤ 1` for `x ∈ [0,1]` (a Bernoulli-type inequality). -/
theorem bernoulli_inv {x : Rat} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ∀ n : Nat,
    (1 - x) ^ n * (1 + (n : Rat) * x) ≤ 1
  | 0 => by rw [Rat.pow_zero]; grind
  | n + 1 => by
      rw [Rat.pow_succ]
      have hp : 0 ≤ (1 - x) ^ n := pow_nonneg' (by grind) n
      have hxx : 0 ≤ x * x := Rat.mul_nonneg h0 h0
      have hn : 0 ≤ (n : Rat) * (x * x) := Rat.mul_nonneg (by
        have := (Rat.natCast_le_natCast (a := 0) (b := n)).mpr (Nat.zero_le n); grind) hxx
      have hq : (1 - x) * (1 + ((n + 1 : Nat) : Rat) * x) ≤ 1 + (n : Rat) * x := by grind
      have := Rat.mul_le_mul_of_nonneg_left hq hp
      have := bernoulli_inv h0 h1 n
      grind

/-- With `M` tensors sampled uniformly (`γ = 1/M`), `M` sites miss one whole wrong
tensor with probability at most `1/2`. -/
theorem half_after_M {γ : Rat} {M : Nat} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hM : (M : Rat) * γ = 1) :
    2 * (1 - γ) ^ M ≤ 1 := by
  have := bernoulli_inv h0 h1 M
  rw [hM] at this
  grind

/-- `c·M` sites: miss probability at most `2^-c`. -/
theorem miss_after_cM {γ : Rat} {M : Nat} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hM : (M : Rat) * γ = 1)
    (c : Nat) : 2 ^ c * (1 - γ) ^ (M * c) ≤ 1 := by
  rw [pow_mul', ← mul_pow']
  have hb : 0 ≤ 2 * (1 - γ) ^ M := Rat.mul_nonneg (by grind) (pow_nonneg' (by grind) M)
  exact pow_le_one' hb (half_after_M h0 h1 hM) c

/-- Chord bound: `(1 - yγ)^s ≤ 1 - y (1 - (1-γ)^s)` for `y, γ ∈ [0,1]`. -/
theorem chord {y γ : Rat} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hg0 : 0 ≤ γ) (hg1 : γ ≤ 1) :
    ∀ s : Nat, (1 - y * γ) ^ s ≤ 1 - y + y * (1 - γ) ^ s
  | 0 => by rw [Rat.pow_zero, Rat.pow_zero]; grind
  | s + 1 => by
      rw [Rat.pow_succ, Rat.pow_succ]
      have hyg : y * γ ≤ 1 * γ := mul_le_mul_r hy1 hg0
      have hq1 : (1 - γ) ^ s ≤ 1 := pow_le_one' (by grind) (by grind) s
      have ih := chord hy0 hy1 hg0 hg1 s
      have h1 := mul_le_mul_r ih (by grind : 0 ≤ 1 - y * γ)
      have h2 : 0 ≤ y * γ * (1 - (1 - γ) ^ s) * (1 - y) :=
        Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg hy0 hg0) (by grind)) (by grind)
      grind

/-- Cap at one. -/
def capOne (m : Rat) : Rat := if m ≤ 1 then m else 1

theorem capOne_le_one (m : Rat) : capOne m ≤ 1 := by unfold capOne; split <;> grind
theorem capOne_le (m : Rat) : capOne m ≤ m ∨ capOne m = 1 := by unfold capOne; split <;> grind
theorem capOne_nonneg {m : Rat} (h : 0 ≤ m) : 0 ≤ capOne m := by unfold capOne; split <;> grind

/-- **Per-step miss bound.**  In one sampled step, `s` independent sites each land on a
wrong value with probability `γ·m` (`γ = 1/M`, `m` = sum over tensors of the fraction of
wrong values).  The chance that all `s` sites miss is at most
`1 - min(1,m) · (1 - (1-γ)^s)`. -/
theorem step_miss {m γ : Rat} (s : Nat) (hm0 : 0 ≤ m) (hg0 : 0 ≤ γ) (hg1 : γ ≤ 1)
    (hmg : m * γ ≤ 1) :
    (1 - m * γ) ^ s ≤ 1 - capOne m * (1 - (1 - γ) ^ s) := by
  unfold capOne
  split
  · have := chord hm0 (by assumption) hg0 hg1 s
    grind
  · have hgm : 1 * γ ≤ m * γ := mul_le_mul_r (by grind) hg0
    have := pow_le_pow_base (by grind : 0 ≤ 1 - m * γ) (by grind : 1 - m * γ ≤ 1 - γ) s
    grind

/-- Sum of a list of rationals. -/
def lsum : List Rat → Rat
  | [] => 0
  | x :: xs => x + lsum xs

/-- **Averaging over the sampled step.**  If in every step the detection probability is at
least `β` times that step's capped wrong-mass, the step-averaged detection probability is at
least `β` times the step-averaged capped mass. -/
theorem avg_detect (β : Rat) : ∀ L : List (Rat × Rat), (∀ p ∈ L, β * p.2 ≤ p.1) →
    β * lsum (L.map Prod.snd) ≤ lsum (L.map Prod.fst)
  | [], _ => by simp [lsum]
  | p :: L, h => by
      have h1 := h p (by simp)
      have h2 := avg_detect β L (fun q hq => h q (by simp [hq]))
      simp only [List.map, lsum]
      grind

/-- One wrong coordinate trajectory out of a fraction `φ`: `s ≥ 1` uniform draws catch it with
probability at least `φ`. -/
theorem one_sub_pow_ge {φ : Rat} (h0 : 0 ≤ φ) (h1 : φ ≤ 1) (s : Nat) :
    φ ≤ 1 - (1 - φ) ^ (s + 1) := by
  rw [Rat.pow_succ]
  have := mul_le_mul_r (pow_le_one' (by grind : 0 ≤ 1 - φ) (by grind) s) (by grind : 0 ≤ 1 - φ)
  grind

/-- Two independent checks with catch probabilities at least `p` and `q` together catch with
probability at least `3/4 · min(1, p+q)`. -/
theorem combine_two {a b p q : Rat} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hpa : p ≤ a) (hqb : q ≤ b)
    (ha1 : a ≤ 1) (hb1 : b ≤ 1) :
    3 / 4 * capOne (p + q) ≤ 1 - (1 - a) * (1 - b) := by
  have hmono : (1 - a) * (1 - b) ≤ (1 - p) * (1 - q) := by
    have e1 := mul_le_mul_r (by grind : 1 - a ≤ 1 - p) (by grind : 0 ≤ 1 - b)
    have e2 := Rat.mul_le_mul_of_nonneg_left (by grind : 1 - b ≤ 1 - q) (by grind : 0 ≤ 1 - p)
    grind
  have hsq := sq_nonneg' (p - q)
  unfold capOne
  split
  · have h3 := mul_le_mul_r (by assumption : p + q ≤ 1) (by grind : 0 ≤ p + q)
    grind
  · have hp1 : p ≤ 1 := by grind
    have hq1 : q ≤ 1 := by grind
    have h3 := mul_le_mul_r (by grind : 2 - p - q ≤ 1) (by grind : 0 ≤ 2 - p - q)
    grind

theorem capOne_scale {β x : Rat} (hb0 : 0 ≤ β) (hb1 : β ≤ 1) (hx : 0 ≤ x) :
    β * capOne x ≤ capOne (β * x) := by
  unfold capOne
  split <;> split
  · grind
  · have := mul_le_mul_r hb1 hx; grind
  · have := Rat.mul_le_mul_of_nonneg_left (by grind : (1:Rat) ≤ x) hb0; grind
  · grind

/-- **Total detection.**  Trace sites in one uniformly drawn step give at least `β·X`,
trajectory sites give at least `β·Φ` (both capped quantities in `[0,1]`); together the
audit catches the deviation with probability at least `3/4 · β · min(1, X+Φ)`. -/
theorem total_detect {a b β X Φ : Rat} (hb0 : 0 ≤ β) (hb1 : β ≤ 1) (hX : 0 ≤ X) (hΦ : 0 ≤ Φ)
    (ha : β * X ≤ a) (hb : β * Φ ≤ b) (ha1 : a ≤ 1) (hbb : b ≤ 1) :
    3 / 4 * β * capOne (X + Φ) ≤ 1 - (1 - a) * (1 - b) := by
  have h1 := combine_two (Rat.mul_nonneg hb0 hX) (Rat.mul_nonneg hb0 hΦ) ha hb ha1 hbb
  have h2 := capOne_scale hb0 hb1 (by grind : 0 ≤ X + Φ)
  have h3 : β * (X + Φ) = β * X + β * Φ := by grind
  rw [h3] at h2
  grind


/-- Two rounds of `M` sites (`s = 2M`) give `β = 1 - (1-γ)^(2M) ≥ 3/4`. -/
theorem beta_two_rounds {γ : Rat} {M : Nat} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hM : (M : Rat) * γ = 1) :
    3 / 4 ≤ 1 - (1 - γ) ^ (M * 2) := by
  have := miss_after_cM h0 h1 hM 2
  rw [show (2 : Rat) ^ 2 = 4 by grind] at this
  grind

/-! ## 3. Economics: deviating has negative expected gain -/

/-- Expected payoff of a worker that deviates: it saves `saving` of its true cost `c`, is
caught with probability `PD`, and then loses the reward `R` and the collateral `K`. -/
def devPayoff (R K c saving PD : Rat) : Rat := (1 - PD) * R - PD * K - (c - saving)

/-- Expected payoff of honest work. -/
def honPayoff (R c : Rat) : Rat := R - c

/-- **Deviation never pays.**  If the saving is at most `c·z`, the catch probability is at
least `P·b·z`, and `c < P·b·(R+K)`, then deviating is never better than honest work, and is
strictly worse whenever it changes anything (`z > 0`). -/
theorem deviation_never_pays {R K c saving PD P b z : Rat}
    (hz : 0 ≤ z) (hsave : saving ≤ c * z) (hPD : P * b * z ≤ PD) (hRK : 0 ≤ R + K)
    (hmargin : c < P * b * (R + K)) :
    devPayoff R K c saving PD ≤ honPayoff R c ∧
      (0 < z → devPayoff R K c saving PD < honPayoff R c) := by
  unfold devPayoff honPayoff
  have h1 := mul_le_mul_r hPD hRK
  have h2 := Rat.mul_nonneg hz (by grind : 0 ≤ P * b * (R + K) - c)
  refine ⟨by grind, fun hz' => ?_⟩
  have h3 := Rat.mul_pos hz' (by grind : 0 < P * b * (R + K) - c)
  grind

/-- **Bridge to the on-chain collateral rule.**  The existing per-commitment collateral
(`Collateral.Sufficient`, unchanged) already pays for the sampled audit whenever the true cost
is at most `9/16 · λ` times the declared cost (`λ = m/100`; with `λ = 3` that is `1.6875 C`). -/
theorem margin_bridge {P m R C K c : Nat} (hS : Collateral.Sufficient P m R C K) (hP : 0 < P)
    (hR : 0 < R) (hc : 1600 * c ≤ 9 * m * C) : 160000 * c < 9 * P * (K + R) := by
  have h1 := Collateral.suff_cost hS
  have e1 : m * (C * 10000) = (m * C) * 10000 := (Nat.mul_assoc m C 10000).symm
  have e2 : 9 * m * C = 9 * (m * C) := Nat.mul_assoc 9 m C
  have e3 : 9 * P * (K + R) = 9 * (P * K) + 9 * (P * R) := by
    rw [Nat.mul_assoc, Nat.mul_add, Nat.mul_add]
  have hPR : 0 < P * R := Nat.mul_pos hP hR
  rw [e1] at h1; rw [e2] at hc; rw [e3]
  generalize m * C = X at *
  generalize P * K = Y at *
  generalize P * R = Z at *
  omega

/-- **End to end.**  Collateral sized by the existing rule, audit probability `P` (in basis
points), conditional detection at least `9/16 · z` (what `total_detect` and `beta_two_rounds`
give with `s = 2M`), saving at most `c·z`: deviating never pays and strictly loses when it
changes anything. -/
theorem sampled_audit_deters {P m R C K c : Nat} {saving D z : Rat}
    (hS : Collateral.Sufficient P m R C K) (hP : 0 < P) (hR : 0 < R)
    (hc : 1600 * c ≤ 9 * m * C) (hz : 0 ≤ z)
    (hsave : saving ≤ (c : Rat) * z) (hD : 9 / 16 * z ≤ D) :
    devPayoff R K c saving ((P : Rat) / 10000 * D) ≤ honPayoff R c ∧
      (0 < z → devPayoff R K c saving ((P : Rat) / 10000 * D) < honPayoff R c) := by
  have hb := margin_bridge hS hP hR hc
  have hq : ((160000 * c : Nat) : Rat) < ((9 * P * (K + R) : Nat) : Rat) :=
    Rat.natCast_lt_natCast.mpr hb
  have hP0 : (0 : Rat) ≤ (P : Rat) / 10000 := by
    have := (Rat.natCast_le_natCast (a := 0) (b := P)).mpr (Nat.zero_le P); grind
  have hPD := Rat.mul_le_mul_of_nonneg_left hD hP0
  have hK : (0 : Rat) ≤ (K : Rat) := by
    have := (Rat.natCast_le_natCast (a := 0) (b := K)).mpr (Nat.zero_le K); grind
  have hR' : (0 : Rat) ≤ (R : Rat) := by
    have := (Rat.natCast_le_natCast (a := 0) (b := R)).mpr (Nat.zero_le R); grind
  exact deviation_never_pays (P := (P : Rat) / 10000) (b := 9 / 16) hz hsave
    (by grind) (by grind) (by grind)


/-! ## 4. Honest workers are never wrongly failed: floating-point tolerance

Model: every value a worker stores is a floating-point number, hence a rational.  A linear
output (matmul entry, sum, gradient partial) is a sum of exact products of stored inputs.  The
hardware may add the terms in any order (any binary tree), may round each product
(`t(1+δ)`, `|δ| ≤ u`; a fused multiply-add is `δ = 0`) and each partial sum
(`(a+b)(1+δ)`), and finally rounds to the storage format (`|δ_o| ≤ u_o`).  This is the
standard model of IEEE-754 arithmetic.  The verifier recomputes the exact sum in rational
arithmetic and accepts if the claimed value is within the tolerance below. -/

/-- Absolute value on rationals. -/
def rabs (x : Rat) : Rat := if 0 ≤ x then x else -x

theorem rabs_nonneg (x : Rat) : 0 ≤ rabs x := by unfold rabs; split <;> grind
theorem le_rabs (x : Rat) : x ≤ rabs x := by unfold rabs; split <;> grind
theorem neg_le_rabs (x : Rat) : -x ≤ rabs x := by unfold rabs; split <;> grind
theorem rabs_le {x t : Rat} (h1 : x ≤ t) (h2 : -x ≤ t) : rabs x ≤ t := by
  unfold rabs; split <;> grind
theorem rabs_add_le (a b : Rat) : rabs (a + b) ≤ rabs a + rabs b := by
  have := le_rabs a; have := le_rabs b; have := neg_le_rabs a; have := neg_le_rabs b
  exact rabs_le (by grind) (by grind)

theorem rabs_mul_le {t δ u : Rat} (h : rabs δ ≤ u) : rabs (t * δ) ≤ rabs t * u := by
  have hδ1 := le_rabs δ; have hδ2 := neg_le_rabs δ
  by_cases ht : 0 ≤ t
  · have e : rabs t = t := by unfold rabs; simp [ht]
    have a1 := Rat.mul_le_mul_of_nonneg_left (by grind : δ ≤ u) ht
    have a2 := Rat.mul_le_mul_of_nonneg_left (by grind : -δ ≤ u) ht
    rw [e]; exact rabs_le (by grind) (by grind)
  · have e : rabs t = -t := by unfold rabs; simp [ht]
    have ht' : 0 ≤ -t := by grind
    have a1 := Rat.mul_le_mul_of_nonneg_left (by grind : δ ≤ u) ht'
    have a2 := Rat.mul_le_mul_of_nonneg_left (by grind : -δ ≤ u) ht'
    rw [e]; exact rabs_le (by grind) (by grind)

/-- `x^m ≤ x^(m+d)` for `x ≥ 1`. -/
theorem pow_mono_ge1 {x : Rat} (h : 1 ≤ x) (m : Nat) : ∀ d : Nat, x ^ m ≤ x ^ (m + d)
  | 0 => by grind
  | d + 1 => by
      rw [show m + (d + 1) = (m + d) + 1 from rfl, Rat.pow_succ]
      have := Rat.mul_le_mul_of_nonneg_left h (pow_nonneg' (by grind : (0:Rat) ≤ x) (m + d))
      have := pow_mono_ge1 h m d
      grind

theorem pow_mono_ge1' {x : Rat} (h : 1 ≤ x) {m n : Nat} (hmn : m ≤ n) : x ^ m ≤ x ^ n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  exact pow_mono_ge1 h m d

theorem one_le_pow {x : Rat} (h : 1 ≤ x) (n : Nat) : 1 ≤ x ^ n := by
  have := pow_mono_ge1' h (Nat.zero_le n); rw [Rat.pow_zero] at this; exact this

/-- A sum of exact product terms, with the order of additions as a binary tree. -/
inductive SumTree where
  | leaf (t : Rat)
  | node (l r : SumTree)

namespace SumTree

def exact : SumTree → Rat
  | leaf t => t
  | node l r => exact l + exact r

def absSum : SumTree → Rat
  | leaf t => rabs t
  | node l r => absSum l + absSum r

def height : SumTree → Nat
  | leaf _ => 1
  | node l r => max (height l) (height r) + 1

def terms : SumTree → List Rat
  | leaf t => [t]
  | node l r => terms l ++ terms r

theorem absSum_nonneg : ∀ e : SumTree, 0 ≤ absSum e
  | leaf t => rabs_nonneg t
  | node l r => by
      have := absSum_nonneg l; have := absSum_nonneg r
      simp only [absSum]; grind

theorem rabs_exact_le : ∀ e : SumTree, rabs (exact e) ≤ absSum e
  | leaf t => by simp [exact, absSum]
  | node l r => by
      have := rabs_exact_le l; have := rabs_exact_le r
      have := rabs_add_le (exact l) (exact r)
      simp only [exact, absSum]; grind

theorem height_le_length : ∀ e : SumTree, height e ≤ (terms e).length
  | leaf _ => by simp [height, terms]
  | node l r => by
      have := height_le_length l; have := height_le_length r
      have : 1 ≤ height l := by cases l <;> simp [height]
      have : 1 ≤ height r := by cases r <;> simp [height]
      simp only [height, terms, List.length_append]; omega

end SumTree

theorem lsum_append : ∀ a b : List Rat, lsum (a ++ b) = lsum a + lsum b
  | [], b => by simp [lsum]; grind
  | x :: a, b => by simp only [List.cons_append, lsum]; rw [lsum_append a b]; grind

theorem lsum_perm {a b : List Rat} (h : a.Perm b) : lsum a = lsum b := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [lsum]; rw [ih]
  | swap x y l => simp only [lsum]; grind
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

theorem SumTree.exact_eq_lsum : ∀ e : SumTree, e.exact = lsum e.terms
  | .leaf t => by simp [SumTree.exact, SumTree.terms, lsum]; grind
  | .node l r => by
      simp only [SumTree.exact, SumTree.terms]
      rw [lsum_append, SumTree.exact_eq_lsum l, SumTree.exact_eq_lsum r]

theorem SumTree.absSum_eq_lsum : ∀ e : SumTree, e.absSum = lsum (e.terms.map rabs)
  | .leaf t => by simp [SumTree.absSum, SumTree.terms, lsum]; grind
  | .node l r => by
      simp only [SumTree.absSum, SumTree.terms, List.map_append]
      rw [lsum_append, SumTree.absSum_eq_lsum l, SumTree.absSum_eq_lsum r]

/-- **The verifier's reference does not depend on the worker's summation order.**  Any two
orders of the same terms have the same exact value, the same absolute sum and the same
number of terms. -/
theorem order_independent {e₁ e₂ : SumTree} (h : e₁.terms.Perm e₂.terms) :
    e₁.exact = e₂.exact ∧ e₁.absSum = e₂.absSum ∧ e₁.terms.length = e₂.terms.length := by
  refine ⟨?_, ?_, h.length_eq⟩
  · rw [SumTree.exact_eq_lsum, SumTree.exact_eq_lsum]; exact lsum_perm h
  · rw [SumTree.absSum_eq_lsum, SumTree.absSum_eq_lsum]; exact lsum_perm (h.map rabs)

/-- Values that floating-point hardware with unit roundoff `u` may return for `e`. -/
inductive Rounded (u : Rat) : SumTree → Rat → Prop
  | leaf (t δ : Rat) : rabs δ ≤ u → Rounded u (.leaf t) (t * (1 + δ))
  | node {l r : SumTree} {a b : Rat} (δ : Rat) :
      Rounded u l a → Rounded u r b → rabs δ ≤ u → Rounded u (.node l r) ((a + b) * (1 + δ))

/-- **Rounding error of any summation tree** (the classical bound, here proved). -/
theorem rounded_error {u : Rat} (hu : 0 ≤ u) {e : SumTree} {v : Rat} (h : Rounded u e v) :
    rabs (v - e.exact) ≤ ((1 + u) ^ e.height - 1) * e.absSum := by
  induction h with
  | leaf t δ hδ =>
      have := rabs_mul_le (t := t) hδ
      have e1 : (1 + u) ^ SumTree.height (.leaf t) = 1 + u := by
        simp only [SumTree.height]; rw [Rat.pow_succ, Rat.pow_zero]; grind
      rw [e1]; simp only [SumTree.exact, SumTree.absSum]
      have : t * (1 + δ) - t = t * δ := by grind
      rw [this]; grind
  | @node l r a b δ _ _ hδ ihl ihr =>
      simp only [SumTree.exact, SumTree.absSum, SumTree.height]
      have hx : (1 : Rat) ≤ 1 + u := by grind
      have gl := pow_mono_ge1' hx (Nat.le_max_left l.height r.height)
      have gr := pow_mono_ge1' hx (Nat.le_max_right l.height r.height)
      generalize hG : (1 + u) ^ max l.height r.height = G at gl gr
      have hSl := SumTree.absSum_nonneg l
      have hSr := SumTree.absSum_nonneg r
      have el := mul_le_mul_r (by grind : (1 + u) ^ l.height - 1 ≤ G - 1) hSl
      have er := mul_le_mul_r (by grind : (1 + u) ^ r.height - 1 ≤ G - 1) hSr
      have hxl := SumTree.rabs_exact_le l
      have hxr := SumTree.rabs_exact_le r
      -- |a + b| ≤ G (Sl + Sr)
      have t1 := rabs_add_le (a - l.exact) (b - r.exact)
      have t2 := rabs_add_le (l.exact + r.exact) ((a - l.exact) + (b - r.exact))
      have hab : rabs (a + b) ≤ G * (l.absSum + r.absSum) := by
        have := rabs_add_le l.exact r.exact
        have e : a + b = (l.exact + r.exact) + ((a - l.exact) + (b - r.exact)) := by grind
        rw [e]; grind
      have hm := rabs_mul_le (t := a + b) hδ
      have hm2 := mul_le_mul_r hab hu
      have t3 := rabs_add_le ((a - l.exact) + (b - r.exact)) ((a + b) * δ)
      have e2 : (a + b) * (1 + δ) - (l.exact + r.exact)
          = ((a - l.exact) + (b - r.exact)) + (a + b) * δ := by grind
      rw [e2, Rat.pow_succ, hG]
      grind

/-- The tolerance the verifier uses for a linear output with `n` terms and absolute sum `S`:
internal unit roundoff `u`, storage rounding `u_o`. -/
def tol (u uo : Rat) (n : Nat) (S : Rat) : Rat := ((1 + u) ^ n - 1) * S + (1 + u) ^ n * S * uo

/-- **Honest values always pass.**  Whatever summation order the worker's hardware used, an
honestly computed and stored value is within `tol` of the exact rational result the verifier
computes from the same committed inputs. -/
theorem honest_passes {u uo δo : Rat} (hu : 0 ≤ u) (huo : rabs δo ≤ uo) {e : SumTree} {v : Rat}
    (h : Rounded u e v) :
    rabs (v * (1 + δo) - e.exact) ≤ tol u uo e.terms.length e.absSum := by
  have h1 := rounded_error hu h
  have hx : (1 : Rat) ≤ 1 + u := by grind
  have hpow := pow_mono_ge1' hx (SumTree.height_le_length e)
  generalize hG : (1 + u) ^ e.terms.length = G at hpow
  have hS := SumTree.absSum_nonneg e
  have h2 := mul_le_mul_r (by grind : (1 + u) ^ e.height - 1 ≤ G - 1) hS
  -- |v| ≤ G S
  have hv : rabs v ≤ G * e.absSum := by
    have := rabs_add_le e.exact (v - e.exact)
    have := SumTree.rabs_exact_le e
    have ev : v = e.exact + (v - e.exact) := by grind
    rw [ev]; grind
  have hm := rabs_mul_le (t := v) huo
  have hm2 := mul_le_mul_r hv (by have := rabs_nonneg δo; grind : 0 ≤ uo)
  have t := rabs_add_le (v - e.exact) (v * δo)
  have e3 : v * (1 + δo) - e.exact = (v - e.exact) + v * δo := by grind
  unfold tol; rw [hG, e3]
  grind

/-- A value outside the tolerance fails the check (definition of the check, stated for
completeness): the fraud proof is the opened inputs plus this inequality. -/
theorem outside_tol_fails {o ex τ : Rat} (h : τ < rabs (o - ex)) : ¬ rabs (o - ex) ≤ τ := by
  grind

/-- **Non-linear elements** (exp, division, square root, …).  If the worker's library is
accurate to relative error `ν` and the verifier's reference to `ν'` (`ν' < 1`), then the
verifier's check `(1-ν')·|a-b| ≤ (ν+ν')·|b|`, which uses only the two computed values, never
fails an honest worker. -/
theorem nonlinear_honest_passes {a b f ν ν' : Rat} (hν : 0 ≤ ν) (hν' : 0 ≤ ν') (hν1 : ν' ≤ 1)
    (ha : rabs (a - f) ≤ ν * rabs f) (hb : rabs (b - f) ≤ ν' * rabs f) :
    (1 - ν') * rabs (a - b) ≤ (ν + ν') * rabs b := by
  have t1 := rabs_add_le (a - f) (f - b)
  have hfb : rabs (f - b) = rabs (b - f) := by
    unfold rabs; split <;> split <;> grind
  have t2 := rabs_add_le b (f - b)
  have ef : f = b + (f - b) := by grind
  have hf : (1 - ν') * rabs f ≤ rabs b := by
    have : rabs f ≤ rabs b + rabs (f - b) := by rw [ef]; grind
    grind
  have e1 : a - b = (a - f) + (f - b) := by grind
  have h1 : rabs (a - b) ≤ (ν + ν') * rabs f := by rw [e1]; grind
  have m1 := Rat.mul_le_mul_of_nonneg_left h1 (by grind : 0 ≤ 1 - ν')
  have m2 := Rat.mul_le_mul_of_nonneg_left hf (by grind : 0 ≤ ν + ν')
  grind


/-! ## 5. Openings are bound to the commitment (Merkle)

Collision resistance of SHA-256 is a computational assumption that cannot be proved; it is
modelled, as usual in symbolic proofs, by injectivity of the node hash `node` (hypothesis
`hinj`).  Under it, an opening that verifies against the committed root is the committed
value, so the worker cannot answer an audit with a value other than the one it committed to
before the sites were drawn. -/

section Merkle
variable {α : Type}

/-- Recompute a root from a leaf digest and an authentication path listed from the root
down; `true` means "went right", so the sibling is on the left. -/
def climb (node : α → α → α) (x : α) : List (Bool × α) → α
  | [] => x
  | (d, s) :: p => if d then node s (climb node x p) else node (climb node x p) s

/-- **Binding.**  Two openings at the same position that reach the same root open the same
leaf digest. -/
theorem climb_binding (node : α → α → α)
    (hinj : ∀ a b c d, node a b = node c d → a = c ∧ b = d) {x y : α} :
    ∀ p q : List (Bool × α), p.map Prod.fst = q.map Prod.fst →
      climb node x p = climb node y q → x = y
  | [], [], _, h => h
  | [], _ :: _, hd, _ => by simp at hd
  | _ :: _, [], hd, _ => by simp at hd
  | (d, s) :: p, (d', s') :: q, hd, h => by
      simp only [List.map, List.cons.injEq] at hd
      obtain ⟨rfl, hd⟩ := hd
      simp only [climb] at h
      cases d
      · exact climb_binding node hinj p q hd (hinj _ _ _ _ h).1
      · exact climb_binding node hinj p q hd (hinj _ _ _ _ h).2

/-- A Merkle tree over leaf digests. -/
inductive MTree (α : Type) where
  | leaf (a : α)
  | node (l r : MTree α)

def MTree.root (node : α → α → α) : MTree α → α
  | .leaf a => a
  | .node l r => node (MTree.root node l) (MTree.root node r)

def MTree.get : MTree α → List Bool → Option α
  | .leaf a, [] => some a
  | .node l _, false :: ds => MTree.get l ds
  | .node _ r, true :: ds => MTree.get r ds
  | _, _ => none

def MTree.proof (node : α → α → α) : MTree α → List Bool → List (Bool × α)
  | .node l r, false :: ds => (false, MTree.root node r) :: MTree.proof node l ds
  | .node l r, true :: ds => (true, MTree.root node l) :: MTree.proof node r ds
  | _, _ => []

/-- **Completeness.**  The honest opening of any committed leaf verifies. -/
theorem proof_verifies (node : α → α → α) :
    ∀ (t : MTree α) (ds : List Bool) (a : α), t.get ds = some a →
      climb node a (t.proof node ds) = t.root node ∧ (t.proof node ds).map Prod.fst = ds
  | .leaf _, [], a, h => by simp [MTree.get] at h; subst h; simp [MTree.proof, climb, MTree.root]
  | .leaf _, _ :: _, _, h => by simp [MTree.get] at h
  | .node _ _, [], _, h => by simp [MTree.get] at h
  | .node l r, false :: ds, a, h => by
      have := proof_verifies node l ds a h
      simp [MTree.proof, climb, MTree.root, this.1, this.2]
  | .node l r, true :: ds, a, h => by
      have := proof_verifies node r ds a h
      simp [MTree.proof, climb, MTree.root, this.1, this.2]

/-- **An opening that verifies is the committed value.** -/
theorem opening_is_committed (node : α → α → α)
    (hinj : ∀ a b c d, node a b = node c d → a = c ∧ b = d)
    {t : MTree α} {ds : List Bool} {a b : α} (ha : t.get ds = some a)
    {q : List (Bool × α)} (hq : q.map Prod.fst = ds) (hb : climb node b q = t.root node) :
    b = a := by
  have hv := proof_verifies node t ds a ha
  exact climb_binding node hinj q (t.proof node ds) (by rw [hq, hv.2]) (by rw [hb, hv.1])

end Merkle

/-! ## 6. Communication at trillion scale (arithmetic only)

Reference configuration (from the proof report and the design doc; inputs, not theorems):
`1T` parameters as `4995` expert groups of about `200M` (`N_g = 201 277 440`), each group
trained by `5` replicas per epoch, audit probability `25 %`, committee of `7` with at least
`4` honest members.  The per-site sizes come from the trace layout in the audit document
(`M = 1014` trace tensors per step, `72` trained weight tensors, `k ≤ 500` local steps). -/

def groups : Nat := 4995
def replicas : Nat := 5
def auditBps : Nat := 2500
def groupParams : Nat := 201277440
def traceTensors : Nat := 1014
def weightTensors : Nat := 72
/-- Sum over the `M` trace tensors of the bytes of one opened site (values plus Merkle paths). -/
def siteBytesSum : Nat := 134940900
def siteBytesMax : Nat := 1586592
/-- One coordinate-trajectory site: 16 coordinates × (θ, m, v, g) × 4 bytes plus four Merkle
paths of depth 24, for each of `k = 500` steps. -/
def coordSiteBytes : Nat := 500 * (16 * 4 * 4 + 4 * 32 * 24)

/-- Trace sites `s_w = 2M`, coordinate sites `s_c = 2·M_w`, each split over the committee
so that the (at least four) honest members together draw at least `s_w` and `s_c`. -/
def traceSitesPerMember : Nat := (2 * traceTensors + 3) / 4
def coordSitesPerMember : Nat := (2 * weightTensors + 3) / 4

/-- Expected bytes one committee member downloads per audit (uniform tensor, so the expected
site size is the average `siteBytesSum / M`). -/
def memberBytesExpected : Nat :=
  traceSitesPerMember * siteBytesSum / traceTensors + coordSitesPerMember * coordSiteBytes

/-- Worst case: every trace site is the largest kind. -/
def memberBytesWorst : Nat :=
  traceSitesPerMember * siteBytesMax + coordSitesPerMember * coordSiteBytes

/-- Per epoch, whole committee, at the *expected* audit count (`auditBps / 10000` of all
commitments). This is not a bound over the audit count: see `epochBytesAllAudited`. -/
def epochBytes (perMember : Nat) : Nat := groups * replicas * auditBps * (7 * perMember) / 10000

/-- Per epoch, whole committee, if every commitment were audited (the largest possible
audit count). -/
def epochBytesAllAudited (perMember : Nat) : Nat := groups * replicas * (7 * perMember)

/-- Today's re-execution audit: `36` bytes per group parameter per member. -/
def epochBytesOld : Nat := epochBytes (36 * groupParams)

theorem trace_sites_per_member : traceSitesPerMember = 507 := by decide
theorem coord_sites_per_member : coordSitesPerMember = 36 := by decide
/-- The honest members (at least 4) together draw at least `s_w = 2M` and `s_c = 2·M_w`. -/
theorem honest_cover : 2 * traceTensors ≤ 4 * traceSitesPerMember ∧
    2 * weightTensors ≤ 4 * coordSitesPerMember := by decide

theorem member_expected_value : memberBytesExpected = 127374450 := by decide
theorem member_worst_value : memberBytesWorst = 864306144 := by decide

/-- **Old scheme: above 300 TB per epoch.** -/
theorem old_epoch_over_300TB : 300 * 10 ^ 12 < epochBytesOld := by decide

/-- **New scheme, expected: under 5.6 TB per epoch** (under 1/56 of the old). -/
theorem new_epoch_expected_under_5_6TB : epochBytes memberBytesExpected < 56 * 10 ^ 11 := by
  decide

/-- **New scheme, expected audit count with worst-case site sizes: under 38 TB per epoch.**
This fixes the audit count at its expectation; it is not a worst case over the audit draw. -/
theorem new_epoch_worst_sites_under_38TB : epochBytes memberBytesWorst < 38 * 10 ^ 12 := by
  decide

/-- **New scheme, every commitment audited, worst-case site sizes: under 152 TB per epoch.**
This is the bound over both the audit draw and the site draw. -/
theorem new_epoch_all_audited_under_152TB :
    epochBytesAllAudited memberBytesWorst < 152 * 10 ^ 12 := by decide

theorem expected_ratio : 56 * epochBytes memberBytesExpected < epochBytesOld := by decide

/-- Per member per audit: about 127 MB expected, under 0.9 GB worst case, versus about
7.2 GB today. -/
theorem member_bytes_compare : memberBytesExpected < 128 * 10 ^ 6 ∧
    memberBytesWorst < 9 * 10 ^ 8 ∧ 72 * 10 ^ 8 < 36 * groupParams := by decide

#print axioms step_miss
#print axioms beta_two_rounds
#print axioms total_detect
#print axioms deviation_never_pays
#print axioms sampled_audit_deters
#print axioms rounded_error
#print axioms honest_passes
#print axioms nonlinear_honest_passes
#print axioms opening_is_committed
#print axioms old_epoch_over_300TB
#print axioms new_epoch_expected_under_5_6TB
#print axioms new_epoch_worst_sites_under_38TB
#print axioms new_epoch_all_audited_under_152TB

end FlchainFormal.AuditScale
