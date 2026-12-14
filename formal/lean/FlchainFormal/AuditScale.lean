import FlchainFormal.Collateral

/-!
# A sampled audit that scales to trillion-parameter training

Companion to the audit design document ("逐元素抽查训练轨迹").  Today's PoTT audit re-executes
whole training steps, so the bytes a committee downloads grow with the group's parameter count
(over 300 TB per epoch at 1T).  The replacement: the worker commits a Merkle root over every
tensor of every step (activations, backward tensors, weight-gradient partials, link tensors)
and one tree over the optimizer-state trajectories of the whole run; the audit draws one step
and many single-element sites in it, plus a few coordinate trajectories across all steps; the
verifier recomputes each opened element on a CPU with a proven floating-point tolerance, and
any failing site is a self-contained fraud proof.

Everything below is proved in core Lean 4 (no Mathlib, no `sorry`, no new axiom).

1. Sampling (`step_miss`, `avg_detect`, `beta_two_rounds`, `total_detect`): with `2M` sites in
   one uniformly drawn step and `2·M_w` trajectory sites, a deviation of capped wrong-mass
   `X` (trace) and `Φ` (trajectories) is caught with probability at least
   `3/4 · β · min(1, X+Φ)`, `β ≥ 3/4`, i.e. at least `9/16 · min(1, X+Φ)`.
2. Economics (`deviation_never_pays`, `margin_bridge`, `sampled_audit_deters`): under the
   savings assumption `saving ≤ c · min(1, X+Φ)`, the unchanged on-chain collateral makes any
   deviation unprofitable whenever the true cost is at most `9/16 · λ` times the declared cost.
3. Honest workers pass (`rounded_error`, `order_independent`, `honest_passes`,
   `nonlinear_honest_passes`): in the standard model of IEEE-754 rounding without underflow,
   any summation order stays within the verifier's tolerance.  With underflow (gradual or
   flush-to-zero) each operation may add an absolute error; `rounded_error_underflow`,
   `honest_passes_underflow` and `nonlinear_honest_passes_underflow` give the tolerance with
   that allowance, and the verifier must use it.
4. Binding (`climb_binding`, `proof_verifies`, `opening_is_committed`): with an injective node
   hash (the symbolic stand-in for collision resistance) an opening that verifies is the
   committed value.
5. State trajectory tree (`nested_binding`, `root_inj`, `trajectory_is_committed`): the
   optimizer state lives in one two-level tree per local run, and an opened block trajectory
   of the committed shape whose root verifies is the committed trajectory.
6. Committed softmax statistics (`two_sided`, `perturbed_sum`, `weighted_honest_passes`,
   `row_sum_pass`): when both the worker and the verifier compute weights with library error,
   an honest value still passes a tolerance the verifier can compute from its own numbers.
7. Communication (`honest_cover`, `old_epoch_over_300TB`, `epoch_expected_bounds`,
   `epoch_worst_sites_bounds`, `epoch_all_audited_bounds`, `withStats_compare`,
   `hashing_compare`): arithmetic on the reference configuration for four layouts.  At the
   expected audit count the recommended layout (state tree plus softmax statistics) moves
   under 2.4 TB per epoch versus over 300 TB today; every commitment audited with worst-case
   sites, under 114 TB.  Committing attention probabilities cuts traffic to under 0.4 TB but
   more than doubles the bytes a worker hashes per step.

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
standard model of IEEE-754 arithmetic, which holds only while no result underflows (or
overflows).  The verifier recomputes the exact sum in rational arithmetic and accepts if the
claimed value is within the tolerance below.  `RoundedU` at the end of this section adds an
absolute error per operation, which covers gradual underflow and flush-to-zero; the
tolerance the protocol registers must be `tolU`, not `tol`, whenever underflow can occur.
Overflow is not modelled: an overflowed result is infinite or NaN, which makes the run
invalid whether or not it is audited. -/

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

theorem rabs_sub_comm (a b : Rat) : rabs (a - b) = rabs (b - a) := by
  unfold rabs; split <;> split <;> grind

/-- Number of rounded operations in a summation tree (one per product, one per addition). -/
def SumTree.ops : SumTree → Nat
  | .leaf _ => 1
  | .node l r => l.ops + r.ops + 1

theorem SumTree.ops_succ : ∀ e : SumTree, e.ops + 1 = 2 * e.terms.length
  | .leaf _ => by simp [SumTree.ops, SumTree.terms]
  | .node l r => by
      have := SumTree.ops_succ l; have := SumTree.ops_succ r
      simp only [SumTree.ops, SumTree.terms, List.length_append]; omega

/-- Rounding with underflow: every operation may also add an absolute error `|ε| ≤ η` (gradual
underflow gives `η` = half the smallest subnormal; flush-to-zero gives the smallest normal).
`Rounded` is the special case `η = 0`, valid only when no intermediate result underflows. -/
inductive RoundedU (u η : Rat) : SumTree → Rat → Prop
  | leaf (t δ ε : Rat) : rabs δ ≤ u → rabs ε ≤ η → RoundedU u η (.leaf t) (t * (1 + δ) + ε)
  | node {l r : SumTree} {a b : Rat} (δ ε : Rat) :
      RoundedU u η l a → RoundedU u η r b → rabs δ ≤ u → rabs ε ≤ η →
      RoundedU u η (.node l r) ((a + b) * (1 + δ) + ε)

/-- **Rounding error with underflow.** -/
theorem rounded_error_underflow {u η : Rat} (hu : 0 ≤ u) (hη : 0 ≤ η) {e : SumTree} {v : Rat}
    (h : RoundedU u η e v) :
    rabs (v - e.exact) ≤ ((1 + u) ^ e.height - 1) * e.absSum + (1 + u) ^ e.height * e.ops * η := by
  induction h with
  | leaf t δ ε hδ hε =>
      have := rabs_mul_le (t := t) hδ
      have e1 : (1 + u) ^ SumTree.height (.leaf t) = 1 + u := by
        simp only [SumTree.height]; rw [Rat.pow_succ, Rat.pow_zero]; grind
      rw [e1]; simp only [SumTree.exact, SumTree.absSum, SumTree.ops]
      have t1 := rabs_add_le (t * δ) ε
      have : t * (1 + δ) + ε - t = t * δ + ε := by grind
      rw [this]
      have : (0:Rat) ≤ u * η := Rat.mul_nonneg hu hη
      have : (1 + u) * ((1 : Nat) : Rat) * η = η + u * η := by simp; grind
      grind
  | @node l r a b δ ε _ _ hδ hε ihl ihr =>
      simp only [SumTree.exact, SumTree.absSum, SumTree.height, SumTree.ops]
      have hx : (1 : Rat) ≤ 1 + u := by grind
      have gl := pow_mono_ge1' hx (Nat.le_max_left l.height r.height)
      have gr := pow_mono_ge1' hx (Nat.le_max_right l.height r.height)
      have g1l := one_le_pow hx l.height
      have g1r := one_le_pow hx r.height
      generalize hG : (1 + u) ^ max l.height r.height = G at gl gr
      generalize hGl : (1 + u) ^ l.height = Gl at gl g1l ihl
      generalize hGr : (1 + u) ^ r.height = Gr at gr g1r ihr
      have hSl := SumTree.absSum_nonneg l
      have hSr := SumTree.absSum_nonneg r
      have hkl : (0 : Rat) ≤ (l.ops : Rat) := by
        have := (Rat.natCast_le_natCast (a := 0) (b := l.ops)).mpr (Nat.zero_le _); grind
      have hkr : (0 : Rat) ≤ (r.ops : Rat) := by
        have := (Rat.natCast_le_natCast (a := 0) (b := r.ops)).mpr (Nat.zero_le _); grind
      have hklη := Rat.mul_nonneg hkl hη
      have hkrη := Rat.mul_nonneg hkr hη
      have el := mul_le_mul_r (by grind : Gl - 1 ≤ G - 1) hSl
      have er := mul_le_mul_r (by grind : Gr - 1 ≤ G - 1) hSr
      have fl := mul_le_mul_r gl hklη
      have fr := mul_le_mul_r gr hkrη
      have ihl' : rabs (a - l.exact) ≤ (G - 1) * l.absSum + G * (l.ops * η) := by
        have : Gl * l.ops * η = Gl * (l.ops * η) := by grind
        grind
      have ihr' : rabs (b - r.exact) ≤ (G - 1) * r.absSum + G * (r.ops * η) := by
        have : Gr * r.ops * η = Gr * (r.ops * η) := by grind
        grind
      have hxl := SumTree.rabs_exact_le l
      have hxr := SumTree.rabs_exact_le r
      have t1 := rabs_add_le (a - l.exact) (b - r.exact)
      have hab : rabs (a + b) ≤ G * (l.absSum + r.absSum) + G * (l.ops * η + r.ops * η) := by
        have := rabs_add_le l.exact r.exact
        have t2 := rabs_add_le (l.exact + r.exact) ((a - l.exact) + (b - r.exact))
        have e : a + b = (l.exact + r.exact) + ((a - l.exact) + (b - r.exact)) := by grind
        rw [e]; grind
      have hm := rabs_mul_le (t := a + b) hδ
      have hm2 := mul_le_mul_r hab hu
      have t3 := rabs_add_le ((a - l.exact) + (b - r.exact)) ((a + b) * δ)
      have t4 := rabs_add_le (((a - l.exact) + (b - r.exact)) + (a + b) * δ) ε
      have e2 : (a + b) * (1 + δ) + ε - (l.exact + r.exact)
          = (((a - l.exact) + (b - r.exact)) + (a + b) * δ) + ε := by grind
      have hG1 : (1 : Rat) ≤ G := by grind
      have hug := mul_le_mul_r hx (by grind : (0:Rat) ≤ G)
      have hGη := mul_le_mul_r (by grind : (1:Rat) ≤ (1 + u) * G) hη
      rw [e2, Rat.pow_succ, hG]
      have ec : (((l.ops + r.ops + 1 : Nat)) : Rat) = (l.ops : Rat) + (r.ops : Rat) + 1 := by
        simp
      rw [ec]
      have : G * (1 + u) * ((l.ops : Rat) + r.ops + 1) * η
          = (1 + u) * G * (l.ops * η + r.ops * η) + (1 + u) * G * η := by grind
      rw [this]
      grind

/-- Tolerance with underflow allowances `η` (internal) and `η_o` (storage). -/
def tolU (u uo η ηo : Rat) (n : Nat) (S : Rat) : Rat :=
  tol u uo n S + (1 + u) ^ n * (2 * n) * η * (1 + uo) + ηo

/-- **Honest values pass, underflow included.** -/
theorem honest_passes_underflow {u uo η ηo δo εo : Rat} (hu : 0 ≤ u) (hη : 0 ≤ η)
    (huo : rabs δo ≤ uo) (hεo : rabs εo ≤ ηo) {e : SumTree} {v : Rat} (h : RoundedU u η e v) :
    rabs (v * (1 + δo) + εo - e.exact) ≤ tolU u uo η ηo e.terms.length e.absSum := by
  have h1 := rounded_error_underflow hu hη h
  have hx : (1 : Rat) ≤ 1 + u := by grind
  have hpow := pow_mono_ge1' hx (SumTree.height_le_length e)
  have g1 := one_le_pow hx e.height
  generalize hGh : (1 + u) ^ e.height = Gh at hpow g1 h1
  generalize hG : (1 + u) ^ e.terms.length = G at hpow
  have hS := SumTree.absSum_nonneg e
  have hn : (e.ops : Rat) ≤ 2 * (e.terms.length : Rat) := by
    have := SumTree.ops_succ e
    have : e.ops ≤ 2 * e.terms.length := by omega
    have := (Rat.natCast_le_natCast (a := e.ops) (b := 2 * e.terms.length)).mpr this
    simp at this; grind
  have hk : (0 : Rat) ≤ (e.ops : Rat) := by
    have := (Rat.natCast_le_natCast (a := 0) (b := e.ops)).mpr (Nat.zero_le _); grind
  have hA : Gh * e.ops * η ≤ G * (2 * e.terms.length) * η := by
    have a1 := mul_le_mul_r hpow (Rat.mul_nonneg hk hη)
    have a2 := Rat.mul_le_mul_of_nonneg_left (mul_le_mul_r hn hη) (by grind : (0:Rat) ≤ G)
    have : Gh * e.ops * η = Gh * (e.ops * η) := by grind
    have : G * (2 * e.terms.length) * η = G * (2 * e.terms.length * η) := by grind
    grind
  have h2 := mul_le_mul_r (by grind : Gh - 1 ≤ G - 1) hS
  generalize hE : G * (2 * (e.terms.length : Rat)) * η = E at hA
  have hE0 : 0 ≤ E := by
    rw [← hE]
    have : (0:Rat) ≤ (e.terms.length : Rat) := by
      have := (Rat.natCast_le_natCast (a := 0) (b := e.terms.length)).mpr (Nat.zero_le _); grind
    exact Rat.mul_nonneg (Rat.mul_nonneg (by grind) (by grind)) hη
  have herr : rabs (v - e.exact) ≤ (G - 1) * e.absSum + E := by grind
  have hv : rabs v ≤ G * e.absSum + E := by
    have := rabs_add_le e.exact (v - e.exact)
    have := SumTree.rabs_exact_le e
    have ev : v = e.exact + (v - e.exact) := by grind
    rw [ev]; grind
  have huo0 : 0 ≤ uo := by have := rabs_nonneg δo; grind
  have hm := rabs_mul_le (t := v) huo
  have hm2 := mul_le_mul_r hv huo0
  have t := rabs_add_le (v - e.exact) (v * δo)
  have t2 := rabs_add_le ((v - e.exact) + v * δo) εo
  have e3 : v * (1 + δo) + εo - e.exact = ((v - e.exact) + v * δo) + εo := by grind
  unfold tolU tol; rw [hG, hE, e3]
  grind

/-- **Non-linear elements with absolute library error** (`η`, `η'`, e.g. near underflow): the
check `(1-ν')|a-b| ≤ (ν+ν')(|b|+η') + (1-ν')(η+η')` never fails an honest worker. -/
theorem nonlinear_honest_passes_underflow {a b f ν ν' η η' : Rat} (hν : 0 ≤ ν) (hν' : 0 ≤ ν')
    (hν1 : ν' ≤ 1) (ha : rabs (a - f) ≤ ν * rabs f + η) (hb : rabs (b - f) ≤ ν' * rabs f + η') :
    (1 - ν') * rabs (a - b) ≤ (ν + ν') * (rabs b + η') + (1 - ν') * (η + η') := by
  have t1 := rabs_add_le (a - f) (f - b)
  rw [rabs_sub_comm f b] at t1
  have hf : (1 - ν') * rabs f ≤ rabs b + η' := by
    have t2 := rabs_add_le b (f - b)
    rw [rabs_sub_comm f b] at t2
    have ef : b + (f - b) = f := by grind
    rw [ef] at t2; grind
  have e1 : a - f + (f - b) = a - b := by grind
  rw [e1] at t1
  have h1 : rabs (a - b) ≤ (ν + ν') * rabs f + (η + η') := by grind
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

/-! ## 6. State trajectory tree (refinement 1)

The original layout put θ, m, v and g for every step into each step's trace tree, so a
coordinate-trajectory site needed `4 × 500` separate openings with their own paths.  The
refinement keeps the optimizer state only in one tree `TR` per local run: an outer tree over
16-coordinate blocks whose leaves are the roots of inner trees over the `k` steps.  A
trajectory site opens one whole inner tree (`128 000` bytes) plus one outer path.  The trace
trees of the steps keep two link tensors (`wlink`: the bf16 weight copy, `glink`: the summed
weight gradient); a link site compares a trace value with the matching `TR` entry, exactly.

`nested_binding` shows a two-level opening is bound to the committed value; `root_inj` and
`trajectory_is_committed` show that a whole opened inner tree of the committed shape whose
root verifies against the outer root is the committed inner tree, so every step of the
trajectory is the committed one. -/

section StateTree
variable {α : Type}

theorem nested_binding (node : α → α → α)
    (hinj : ∀ a b c d, node a b = node c d → a = c ∧ b = d) {x y : α}
    (p p' q q' : List (Bool × α)) (hp : p.map Prod.fst = p'.map Prod.fst)
    (hq : q.map Prod.fst = q'.map Prod.fst)
    (h : climb node (climb node x p) q = climb node (climb node y p') q') : x = y :=
  climb_binding node hinj p p' hp (climb_binding node hinj q q' hq h)

def MTree.sameShape : MTree α → MTree α → Prop
  | .leaf _, .leaf _ => True
  | .node l r, .node l' r' => MTree.sameShape l l' ∧ MTree.sameShape r r'
  | _, _ => False

theorem MTree.root_inj (node : α → α → α)
    (hinj : ∀ a b c d, node a b = node c d → a = c ∧ b = d) :
    ∀ t u : MTree α, MTree.sameShape t u → t.root node = u.root node → t = u
  | .leaf a, .leaf b, _, h => by simp only [MTree.root] at h; rw [h]
  | .node l r, .node l' r', hs, h => by
      simp only [MTree.sameShape] at hs
      simp only [MTree.root] at h
      have hh := hinj _ _ _ _ h
      rw [MTree.root_inj node hinj l l' hs.1 hh.1, MTree.root_inj node hinj r r' hs.2 hh.2]
  | .leaf _, .node _ _, hs, _ => by simp [MTree.sameShape] at hs
  | .node _ _, .leaf _, hs, _ => by simp [MTree.sameShape] at hs

theorem trajectory_is_committed (node : α → α → α)
    (hinj : ∀ a b c d, node a b = node c d → a = c ∧ b = d)
    {big t u : MTree α} {ds : List Bool}
    (hblk : big.get ds = some (t.root node)) (hs : MTree.sameShape u t)
    {q : List (Bool × α)} (hq : q.map Prod.fst = ds)
    (hv : climb node (u.root node) q = big.root node) : u = t :=
  MTree.root_inj node hinj u t hs (opening_is_committed node hinj hblk hq hv)

end StateTree

/-! ## 7. Two-sided tolerances for checks against committed intermediates (refinement 2)

With the softmax statistics (`lse`, `D`) committed per token and head, an attention output
element is a sum of `n` terms `p_j v_j` whose weights `p_j = exp(s_j - lse)` the verifier
recomputes with its own library (relative error `η`), so both the worker's value and the
verifier's reference carry error.  `weighted_honest_passes` bounds the gap between the honest
worker's value `a` and the verifier's sum, in terms of what the verifier can compute
(`Σ|t'|`): the verifier accepts when `(1-η)·|a - Σt'| ≤ (η_w + η)·Σ|t'|`.  `row_sum_pass`
covers the check that recomputed probabilities of one row sum to 1. -/

theorem two_sided {a b x e₁ e₂ : Rat} (h₁ : rabs (a - x) ≤ e₁) (h₂ : rabs (b - x) ≤ e₂) :
    rabs (a - b) ≤ e₁ + e₂ := by
  have t := rabs_add_le (a - x) (x - b)
  rw [rabs_sub_comm x b] at t
  have e : a - x + (x - b) = a - b := by grind
  rw [e] at t
  grind

theorem perturbed_sum {η : Rat} : ∀ L : List (Rat × Rat),
    (∀ p ∈ L, rabs (p.2 - p.1) ≤ η * rabs p.1) →
    rabs (lsum (L.map Prod.snd) - lsum (L.map Prod.fst)) ≤
      η * lsum (L.map (fun p => rabs p.1))
  | [], _ => by simp only [List.map, lsum]; unfold rabs; split <;> grind
  | p :: L, h => by
      have h1 := h p (by simp)
      have h2 := perturbed_sum L (fun q hq => h q (by simp [hq]))
      simp only [List.map, lsum]
      have t := rabs_add_le (p.2 - p.1) (lsum (L.map Prod.snd) - lsum (L.map Prod.fst))
      have e : p.2 - p.1 + (lsum (L.map Prod.snd) - lsum (L.map Prod.fst)) =
          p.2 + lsum (L.map Prod.snd) - (p.1 + lsum (L.map Prod.fst)) := by grind
      rw [e] at t
      grind

theorem rel_lower {t t' η : Rat} (h : rabs (t' - t) ≤ η * rabs t) :
    (1 - η) * rabs t ≤ rabs t' := by
  have a := rabs_add_le t' (t - t')
  rw [rabs_sub_comm t t'] at a
  have e : t' + (t - t') = t := by grind
  rw [e] at a
  grind

theorem rel_lower_sum {η : Rat} : ∀ L : List (Rat × Rat),
    (∀ p ∈ L, rabs (p.2 - p.1) ≤ η * rabs p.1) →
    (1 - η) * lsum (L.map (fun p => rabs p.1)) ≤ lsum (L.map (fun p => rabs p.2))
  | [], _ => by simp [lsum]
  | p :: L, h => by
      have h1 := rel_lower (h p (by simp))
      have h2 := rel_lower_sum L (fun q hq => h q (by simp [hq]))
      simp only [List.map, lsum]
      grind

theorem weighted_honest_passes {a ηw η : Rat} (L : List (Rat × Rat))
    (hw : 0 ≤ ηw) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hL : ∀ p ∈ L, rabs (p.2 - p.1) ≤ η * rabs p.1)
    (ha : rabs (a - lsum (L.map Prod.fst)) ≤ ηw * lsum (L.map (fun p => rabs p.1))) :
    (1 - η) * rabs (a - lsum (L.map Prod.snd)) ≤
      (ηw + η) * lsum (L.map (fun p => rabs p.2)) := by
  have h1 := perturbed_sum L hL
  have h2 := two_sided ha h1
  have h3 := rel_lower_sum L hL
  have e1 := Rat.mul_le_mul_of_nonneg_left h2 (by grind : (0:Rat) ≤ 1 - η)
  have e2 := Rat.mul_le_mul_of_nonneg_left h3 (by grind : (0:Rat) ≤ ηw + η)
  grind

theorem lsum_rabs_of_nonneg : ∀ L : List (Rat × Rat), (∀ p ∈ L, 0 ≤ p.1) →
    lsum (L.map (fun p => rabs p.1)) = lsum (L.map Prod.fst)
  | [], _ => by simp [lsum]
  | p :: L, h => by
      have h1 := h p (by simp)
      have h2 := lsum_rabs_of_nonneg L (fun q hq => h q (by simp [hq]))
      have e : rabs p.1 = p.1 := by unfold rabs; simp [h1]
      simp only [List.map, lsum]
      rw [e, h2]

theorem row_sum_pass {η : Rat} (L : List (Rat × Rat)) (hpos : ∀ p ∈ L, 0 ≤ p.1)
    (hsum : lsum (L.map Prod.fst) = 1) (hL : ∀ p ∈ L, rabs (p.2 - p.1) ≤ η * rabs p.1) :
    rabs (lsum (L.map Prod.snd) - 1) ≤ η := by
  have h := perturbed_sum L hL
  rw [lsum_rabs_of_nonneg L hpos, hsum] at h
  grind

/-! ## 8. Communication at trillion scale (arithmetic only)

Reference configuration (inputs, not theorems): `1T` parameters as `4995` expert groups of
about `200M` (`N_g = 201 277 440`), `5` replicas per group per epoch, audit probability
`25 %`, committee of `7` with at least `4` honest members, `72` trained weight tensors,
`k ≤ 500` local steps.  Each `Variant` lists, from the tensor inventory in the design
document: the number `M` of sampled trace tensors per step, the sum and maximum over those
tensors of the bytes of one opened site (values plus Merkle paths), the bytes of one
coordinate-trajectory site, and the bytes a worker hashes per step.

* `original`: the first layout, corrected to include the transposed copies (with link
  tensors) that column reads need, so `M = 1230` (the first count, `1014`, left them out).
* `stateTree`: refinement 1 (§6).
* `withStats`: refinement 1 plus committed softmax statistics.
* `withProbs`: refinement 1 plus committed attention probabilities and their gradients. -/

structure Variant where
  tensors : Nat
  siteSum : Nat
  siteMax : Nat
  coordSite : Nat
  hashed : Nat

def groups : Nat := 4995
def replicas : Nat := 5
def auditBps : Nat := 2500
def groupParams : Nat := 201277440
def weightTensors : Nat := 72

def original : Variant := ⟨1230, 135118884, 1586592, 500 * (16 * 4 * 4 + 4 * 32 * 24),
  275297632256⟩
/-- Trajectory site: the whole inner tree (`500` leaves of 16 coordinates × 4 values × 4 bytes),
one outer path of depth 24, and the check of θ₀ against the global model. -/
def stateTree : Variant := ⟨1158, 134508180, 1586592, 500 * 256 + 32 * 24 + 832, 277310406656⟩
def withStats : Variant := ⟨1206, 96818868, 1071808, 129600, 277511733248⟩
def withProbs : Variant := ⟨1302, 8479900, 203456, 129600, 586900373504⟩

/-- Trace sites `s_w = 2M` and trajectory sites `s_c = 2·M_w`, split over the committee so
that the (at least four) honest members together draw at least `s_w` and `s_c`. -/
def Variant.traceSites (v : Variant) : Nat := (2 * v.tensors + 3) / 4
def coordSitesPerMember : Nat := (2 * weightTensors + 3) / 4

/-- Expected bytes per member per audit, times `M` (a uniform tensor, so the expected trace
site is `siteSum / M`). -/
def Variant.memberExpTimesM (v : Variant) : Nat :=
  v.traceSites * v.siteSum + coordSitesPerMember * v.coordSite * v.tensors
/-- Bytes per member per audit when every trace site is the largest kind. -/
def Variant.memberWorst (v : Variant) : Nat :=
  v.traceSites * v.siteMax + coordSitesPerMember * v.coordSite
/-- Per epoch, whole committee, at the expected audit count, times `10000 · M`. -/
def Variant.epochExpScaled (v : Variant) : Nat :=
  groups * replicas * auditBps * (7 * v.memberExpTimesM)
/-- Per epoch at the expected audit count with worst-case sites, times `10000`. -/
def Variant.epochWorstSitesScaled (v : Variant) : Nat :=
  groups * replicas * auditBps * (7 * v.memberWorst)
/-- Per epoch if every commitment were audited, worst-case sites (no scaling). -/
def Variant.epochAllAudited (v : Variant) : Nat := groups * replicas * (7 * v.memberWorst)

/-- Today's re-execution audit at the expected audit count, times `10000`:
`36` bytes per group parameter per member. -/
def epochOldScaled : Nat := groups * replicas * auditBps * (7 * (36 * groupParams))

/-- The honest members (at least 4) together draw at least `2M` trace sites and `2·M_w`
trajectory sites in every variant, which is what `beta_two_rounds` and `sampled_audit_deters`
need; so the detection and deterrence results of §2–§3 hold unchanged for each variant. -/
theorem honest_cover :
    2 * original.tensors ≤ 4 * original.traceSites ∧
    2 * stateTree.tensors ≤ 4 * stateTree.traceSites ∧
    2 * withStats.tensors ≤ 4 * withStats.traceSites ∧
    2 * withProbs.tensors ≤ 4 * withProbs.traceSites ∧
    2 * weightTensors ≤ 4 * coordSitesPerMember := by decide

/-- **Old scheme: above 300 TB per epoch.** -/
theorem old_epoch_over_300TB : 300 * 10 ^ 12 * 10000 < epochOldScaled := by decide

/-- **Expected per epoch**: under 5.6 TB (original layout), 3.2 TB (state tree), 2.4 TB
(state tree + softmax statistics), 0.4 TB (state tree + attention probabilities). -/
theorem epoch_expected_bounds :
    original.epochExpScaled < 56 * 10 ^ 11 * 10000 * original.tensors ∧
    stateTree.epochExpScaled < 32 * 10 ^ 11 * 10000 * stateTree.tensors ∧
    withStats.epochExpScaled < 24 * 10 ^ 11 * 10000 * withStats.tensors ∧
    withProbs.epochExpScaled < 4 * 10 ^ 11 * 10000 * withProbs.tensors := by decide

/-- **Expected audit count, worst-case sites**: under 46, 41, 29 and 6 TB per epoch.  The
audit count is fixed at its expectation; see `epoch_all_audited_bounds`. -/
theorem epoch_worst_sites_bounds :
    original.epochWorstSitesScaled < 46 * 10 ^ 12 * 10000 ∧
    stateTree.epochWorstSitesScaled < 41 * 10 ^ 12 * 10000 ∧
    withStats.epochWorstSitesScaled < 29 * 10 ^ 12 * 10000 ∧
    withProbs.epochWorstSitesScaled < 6 * 10 ^ 12 * 10000 := by decide

/-- **Every commitment audited, worst-case sites**: under 182, 162, 114 and 24 TB per epoch.
This bounds both the audit draw and the site draw. -/
theorem epoch_all_audited_bounds :
    original.epochAllAudited < 182 * 10 ^ 12 ∧
    stateTree.epochAllAudited < 162 * 10 ^ 12 ∧
    withStats.epochAllAudited < 114 * 10 ^ 12 ∧
    withProbs.epochAllAudited < 24 * 10 ^ 12 := by decide

/-- The recommended variant (state tree + softmax statistics) moves under 1/130 of today's
bytes, and under half of the original layout's. -/
theorem withStats_compare :
    130 * withStats.epochExpScaled < epochOldScaled * withStats.tensors ∧
    2 * withStats.epochExpScaled * original.tensors <
      original.epochExpScaled * withStats.tensors := by decide

/-- Worker cost: the recommended variant hashes under 1 % more per step than the original
layout; committing attention probabilities more than doubles it. -/
theorem hashing_compare :
    100 * withStats.hashed < 101 * original.hashed ∧
    2 * original.hashed < withProbs.hashed := by decide

#print axioms step_miss
#print axioms beta_two_rounds
#print axioms total_detect
#print axioms deviation_never_pays
#print axioms sampled_audit_deters
#print axioms rounded_error
#print axioms honest_passes
#print axioms nonlinear_honest_passes
#print axioms honest_passes_underflow
#print axioms nonlinear_honest_passes_underflow
#print axioms opening_is_committed
#print axioms trajectory_is_committed
#print axioms weighted_honest_passes
#print axioms row_sum_pass
#print axioms honest_cover
#print axioms old_epoch_over_300TB
#print axioms epoch_expected_bounds
#print axioms epoch_worst_sites_bounds
#print axioms epoch_all_audited_bounds
#print axioms withStats_compare
#print axioms hashing_compare

end FlchainFormal.AuditScale
