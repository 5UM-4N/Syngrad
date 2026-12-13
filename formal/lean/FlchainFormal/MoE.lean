import FlchainFormal.Params
import FlchainFormal.Collateral
import FlchainFormal.Detection

/-!
# Distributed path-MoE: what the design's key claims rest on

Checks the claims of the design document "Syngrad 分布式 MoE 训练设计方案"
(written against `4c585472baac`; this file was built against main
`f4e5d00c0f1b`, which differs from it only in two CI workflow files).

Each section states its assumptions in its docstring. Probabilities are
basis-point parameters, as in `Collateral.lean`. Cryptography (VRF, hashes),
floating-point reproducibility of training steps and real training dynamics
are hypotheses, never conclusions.

Theorems whose name starts with `break_` are machine-checked
counterexamples to a property one might want.
-/

namespace FlchainFormal.MoE

open FlchainFormal.Params

/-! ## 1. Path locality: frozen backbone, expert groups do not interfere

Model. Expert-group parameters are a function `θ : Nat → α` (group id to
that group's experts). The backbone `b : β` (embeddings, attention, norms,
router) is frozen. One local training run of group `g` on data `d` is
`step g b (θ g) d`: it reads the backbone, ONLY group `g`'s experts and the
data, and writes only group `g`'s experts.

Assumption carried by the type of `step` (call it *path locality*): routing
is document level and the per-token router inside each layer is masked to
group `g`'s experts; no auxiliary loss (load balancing, z-loss) couples
groups; the backbone receives no update. Under it the theorems below say:
the verifier of group `g` needs only `(b, θ g, d)`; updates of different
groups commute; an epoch's result is independent of the order in which the
groups' runs are folded in. `break_coupled_updates_order_dependent` shows
that the order independence fails as soon as an update reads another
group. -/

section PathLocality

variable {α β δ : Type}

/-- Replace group `g`'s parameters. -/
def setGroup (θ : Nat → α) (g : Nat) (v : α) : Nat → α :=
  fun h => if h = g then v else θ h

/-- One local training run of group `g`. -/
def trainGroup (step : Nat → β → α → δ → α) (b : β) (θ : Nat → α) (g : Nat) (d : δ) :
    Nat → α :=
  setGroup θ g (step g b (θ g) d)

theorem trainGroup_self (step : Nat → β → α → δ → α) (b : β) (θ : Nat → α) (g : Nat) (d : δ) :
    trainGroup step b θ g d g = step g b (θ g) d := by
  simp [trainGroup, setGroup]

theorem trainGroup_other (step : Nat → β → α → δ → α) (b : β) (θ : Nat → α) {g h : Nat}
    (d : δ) (hne : h ≠ g) : trainGroup step b θ g d h = θ h := by
  simp [trainGroup, setGroup, hne]

/-- **Verifier locality.** Re-executing group `g`'s run gives the same
result for any two global states that agree on group `g`: the verifier needs
the backbone, group `g`'s experts and the batch, and nothing of other
groups. -/
theorem verify_local (step : Nat → β → α → δ → α) (b : β) (θ θ' : Nat → α) (g : Nat) (d : δ)
    (hg : θ g = θ' g) : trainGroup step b θ g d g = trainGroup step b θ' g d g := by
  simp [trainGroup_self, hg]

/-- **Non-interference.** Runs of two different groups commute. -/
theorem trainGroup_comm (step : Nat → β → α → δ → α) (b : β) (θ : Nat → α) {g h : Nat}
    (d e : δ) (hgh : g ≠ h) :
    trainGroup step b (trainGroup step b θ g d) h e
      = trainGroup step b (trainGroup step b θ h e) g d := by
  funext x
  have hhg : h ≠ g := Ne.symm hgh
  by_cases hx : x = h
  · subst hx
    simp [trainGroup, setGroup, hhg]
  · by_cases hx' : x = g
    · subst hx'
      simp [trainGroup, setGroup, hgh]
    · simp [trainGroup, setGroup, hx, hx']

/-- Fold a list of `(group, data)` jobs into the global state. -/
def trainAll (step : Nat → β → α → δ → α) (b : β) (θ : Nat → α) : List (Nat × δ) → Nat → α
  | [] => θ
  | (g, d) :: js => trainGroup step b (trainAll step b θ js) g d

theorem trainAll_not_mem (step : Nat → β → α → δ → α) (b : β) (θ : Nat → α) (g : Nat) :
    ∀ js : List (Nat × δ), g ∉ js.map Prod.fst → trainAll step b θ js g = θ g
  | [], _ => rfl
  | (g0, d0) :: js, h => by
    have hne : g ≠ g0 := fun e => h (by simp [e])
    have hrest : g ∉ js.map Prod.fst := fun hm => h (by simp at hm ⊢; exact Or.inr hm)
    simp only [trainAll]
    rw [trainGroup_other step b _ d0 hne]
    exact trainAll_not_mem step b θ g js hrest

/-- With at most one job per group, group `g` ends at `step g b (θ g) d`
for its job `(g, d)`: it starts from the epoch's global state, whatever
other groups did before or after. -/
theorem trainAll_mem (step : Nat → β → α → δ → α) (b : β) (θ : Nat → α) :
    ∀ (js : List (Nat × δ)), (js.map Prod.fst).Nodup → ∀ g d, (g, d) ∈ js →
      trainAll step b θ js g = step g b (θ g) d
  | [], _, _, _, h => by simp at h
  | (g0, d0) :: js, hnd, g, d, hmem => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hg0, hnd'⟩ := hnd
    simp only [trainAll]
    rcases List.mem_cons.mp hmem with e | hin
    · cases e
      rw [trainGroup_self, trainAll_not_mem step b θ _ js hg0]
    · have hne : g ≠ g0 := by
        intro e
        apply hg0
        rw [← e]
        exact List.mem_map.mpr ⟨(g, d), hin, rfl⟩
      rw [trainGroup_other step b _ d0 hne]
      exact trainAll_mem step b θ js hnd' g d hin

/-- **Order independence.** Two orderings of the same jobs (one job per
group) give the same epoch result. -/
theorem trainAll_perm (step : Nat → β → α → δ → α) (b : β) (θ : Nat → α)
    (js js' : List (Nat × δ)) (hp : js.Perm js') (hnd : (js.map Prod.fst).Nodup) :
    trainAll step b θ js = trainAll step b θ js' := by
  have hnd' : (js'.map Prod.fst).Nodup := (hp.map Prod.fst).nodup_iff.mp hnd
  funext g
  by_cases hg : g ∈ js.map Prod.fst
  · obtain ⟨⟨g', d⟩, hin, rfl⟩ := List.mem_map.mp hg
    rw [trainAll_mem step b θ js hnd _ d hin,
      trainAll_mem step b θ js' hnd' _ d (hp.mem_iff.mp hin)]
  · have hg' : g ∉ js'.map Prod.fst := fun h => hg ((hp.map Prod.fst).mem_iff.mpr h)
    rw [trainAll_not_mem step b θ g js hg, trainAll_not_mem step b θ g js' hg']

end PathLocality

/-- A coupled update: group `g` reads the sum of groups 0 and 1 (stands for
an unmasked token router, a shared auxiliary loss, or a trained backbone). -/
def coupled (g : Nat) (θ : Nat → Nat) : Nat → Nat := setGroup θ g (θ 0 + θ 1)

/-- BREAK: once one group's update reads another group, the epoch result
depends on the order of the runs (here group 0 ends at 2 or at 3). -/
theorem break_coupled_updates_order_dependent :
    coupled 1 (coupled 0 (fun _ => 1)) 0 = 2 ∧ coupled 0 (coupled 1 (fun _ => 1)) 0 = 3 := by
  decide

/-! ## 2. Per-group collateral deters every fabrication pattern

Model: `Collateral.lean` §3 (finite joint audit distribution `Ω`, any
correlation; each commitment audited with marginal exactly `P`; a selected
fabrication is always caught; honest work always passes). Each element of
the list is one commitment `(worker, task, epoch, group)`; a worker holding
several groups, or several workers in one group, are just several elements.
Each group `g` has its own reward `R_g`, declared cost `C_g` and true cost
`c_g`, and its collateral is computed from `(R_g, C_g)`. -/

open FlchainFormal.Collateral

/-- Economics of one expert group. -/
structure GroupEcon where
  R : Nat
  C : Nat
  c : Nat

/-- The commitment a worker makes on group `e`, with per-group collateral. -/
def groupCommitment (P m : Nat) (e : GroupEcon) : Commitment :=
  { R := e.R, c := e.c, C := e.C, K := collateralNat P m e.R e.C }

theorem groupCommitment_well (P m : Nat) (hP0 : 0 < P) (e : GroupEcon) (hc : e.c ≤ e.C)
    (hR : 0 < e.R) : WellCollateralised P m (groupCommitment P m e) :=
  ⟨collateralNat_sufficient P m e.R e.C hP0, hc, hR⟩

/-- **Per-group deterrence.** For any multiset of group commitments, any set
of them fabricated, any joint audit distribution with marginal `P`, and any
non-negative extra bond loss, the expected total payoff is strictly below
honest work on all of them. -/
theorem per_group_any_fabrication_strictly_loses (P m : Nat) (hP0 : 0 < P) (hP : P ≤ 10000)
    (hm : 100 ≤ m) (Ω : List World) (hW : 0 < totalWeight Ω)
    (hmarg : ∀ i, 10000 * auditWeight i Ω = P * totalWeight Ω)
    (σ : Nat → Bool) (gs : List GroupEcon) (hgs : ∀ e ∈ gs, e.c ≤ e.C ∧ 0 < e.R)
    (hex : ∃ j, j < gs.length ∧ σ j = true) (slash : (Nat → Bool) → Nat) :
    expect (fun a => realizedTotal σ a 0 (gs.map (groupCommitment P m)) - (slash a : Int)) Ω
      < expect (fun a => realizedTotal allHonest a 0 (gs.map (groupCommitment P m))) Ω := by
  apply any_fabrication_strictly_loses P m hP0 hP hm Ω hW hmarg σ _ _ _ slash
  · intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact groupCommitment_well P m hP0 e (hgs e he).1 (hgs e he).2
  · simpa using hex

/-- BREAK: a task-level collateral does not protect a better-paid group.
The runtime collateral for `R = 100, C = 125` is `K = 1500`. A group paid
`600` per commitment under that same `K` makes full fabrication strictly
profitable against abstaining, and better than honest work whenever the
group's true cost exceeds `525`. So `K` must be computed from each group's
own `R_g` (and `C_g`), as the design says. -/
theorem break_task_level_collateral_big_group :
    commitmentCollateral auditProbabilityBps marginX100 baseRewardPerCommitment 125 = some 1500 ∧
    0 < fabPayoffGen auditProbabilityBps 0 600 1500 0 ∧
    honestPayoff 600 526 < fabPayoffGen auditProbabilityBps 0 600 1500 0 := by
  decide

/-- **The admission rule caps every group's economics at the current bond.**
`ensure_economically_deterred` checks
`B * P * f * 100 >= m * max(C * 10^4, R * (10^4 - P)) * 10^4` with
`B = MinWorkerBond`. At runtime constants that holds exactly when the
declared per-commitment cost is at most 125 and the per-commitment reward at
most 166. Keeping `MinWorkerBond = 15000` therefore caps `C_g <= 125` and
`R_g <= 166` for every group, whatever its size. -/
theorem runtime_bond_inequality_iff (R C : Nat) :
    BondInequality minWorkerBond auditProbabilityBps auditFailureSlashBps marginX100 R C
      ↔ C ≤ 125 ∧ R ≤ 166 := by
  unfold BondInequality required
  simp only [minWorkerBond, auditProbabilityBps, auditFailureSlashBps, marginX100]
  rw [Nat.max_def]
  split <;> omega

/-- Combined with the reward constant (`MaxRewardPerCommitment = 100`): on a
group whose true cost per commitment is above 100, honest work has negative
expected payoff, so no rational worker serves it honestly. -/
theorem break_group_cost_above_reward (c : Nat) (h : 100 < c) :
    honestPayoff baseRewardPerCommitment c < 0 := by
  rw [honest_negative_iff]
  simp only [baseRewardPerCommitment]
  omega

/-! ## 3. The routing check must tolerate floating-point disagreement

Model. Worker and verifier compute router scores `sw h`, `sv h` for every
group `h < G` (on different hardware). Bounded disagreement: every score
differs by at most `ε`. The worker routes a record to its own top-scoring
group. The design's rule "route(record) != g ⇒ FAIL" uses the verifier's
argmax; the corrected rule FAILs only when some other group beats `g` by
more than `2ε` on the verifier's scores. -/

/-- Worker's router scores in the counterexample. -/
def swEx (h : Nat) : Int := if h = 0 then 1 else 0

/-- Verifier's router scores in the counterexample. -/
def svEx (h : Nat) : Int := if h = 0 then 0 else 1

/-- BREAK: an honest worker can be failed by the exact-argmax rule. Two
groups, `ε = 1`: the worker's scores `(1, 0)` route to group 0, the
verifier's `(0, 1)` (each within `ε`) route to group 1. -/
theorem break_exact_routing_check_fails_honest :
    (∀ h, svEx h ≤ swEx h + 1 ∧ swEx h ≤ svEx h + 1) ∧ swEx 1 < swEx 0 ∧ svEx 0 < svEx 1 := by
  refine ⟨fun h => ?_, by decide, by decide⟩
  by_cases h0 : h = 0 <;> simp [swEx, svEx, h0]

/-- Margin rule, soundness for honest workers: if `g` is the worker's top
group and the verifier sees some `h` beating `g` by more than `2ε`, the
disagreement bound is violated. So an honest worker is never failed. -/
theorem margin_rule_never_fails_honest (sw sv : Nat → Int) (ε : Int) (g h : Nat)
    (hclose : ∀ x, sv x ≤ sw x + ε ∧ sw x ≤ sv x + ε)
    (htop : sw h ≤ sw g) : ¬ (sv g + 2 * ε < sv h) := by
  have h1 := hclose g
  have h2 := hclose h
  omega

/-- Margin rule, completeness: a record the worker filed under `g` while the
honest score of some `h` is more than `4ε` above `g` (worker's own
computation) is flagged on the verifier's scores. -/
theorem margin_rule_catches_clear_misroute (sw sv : Nat → Int) (ε : Int) (g h : Nat)
    (hclose : ∀ x, sv x ≤ sw x + ε ∧ sw x ≤ sv x + ε)
    (hmis : sw g + 4 * ε < sw h) : sv g + 2 * ε < sv h := by
  have h1 := hclose g
  have h2 := hclose h
  omega

/-- If the worker's top group wins by more than `2ε`, worker and verifier
agree on the route. -/
theorem argmax_agrees_beyond_margin (sw sv : Nat → Int) (ε : Int) (g h : Nat)
    (hclose : ∀ x, sv x ≤ sw x + ε ∧ sw x ≤ sv x + ε)
    (hgap : sw h + 2 * ε < sw g) : sv h < sv g := by
  have h1 := hclose g
  have h2 := hclose h
  omega

/-- A misrouted step is caught exactly like a skipped step: if `j` of `k`
steps carry at least one misrouted record and the check on an opened step
is certain, the three uniform anchors catch it with probability at least
`j / k` (`Detection.detect_ge_linear`). -/
theorem misrouted_steps_detect_ge_linear {k j : Nat} (hj : j ≤ k) :
    j * Detection.evadeDen k ≤ k * (Detection.evadeDen k - Detection.evadeNum k j) :=
  Detection.detect_ge_linear hj

/-! ## 4. Splitting a reward pool across groups: conservation up to dust

Model: a pool is split across groups by weights `w_g` with floor division,
as every payout in `rewards` rounds down. -/

/-- Group shares with floor division. -/
def shares (pool W : Nat) (ws : List Nat) : List Nat := ws.map (fun w => pool * w / W)

theorem shares_mul_le (pool W : Nat) :
    ∀ ws : List Nat, W * (shares pool W ws).sum ≤ pool * ws.sum
  | [] => by simp [shares]
  | w :: ws => by
    have ih := shares_mul_le pool W ws
    have h1 : W * (pool * w / W) ≤ pool * w := Nat.mul_div_le (pool * w) W
    simp only [shares, List.map_cons, List.sum_cons] at ih ⊢
    rw [Nat.mul_add, Nat.mul_add]
    omega

theorem shares_mul_ge (pool W : Nat) (hW : 0 < W) :
    ∀ ws : List Nat, pool * ws.sum + ws.length ≤ W * ((shares pool W ws).sum + ws.length)
  | [] => by simp [shares]
  | w :: ws => by
    have ih := shares_mul_ge pool W hW ws
    have h1 := Nat.div_add_mod (pool * w) W
    have h2 := Nat.mod_lt (pool * w) hW
    simp only [shares, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have e : W * (pool * w / W + (List.map (fun w => pool * w / W) ws).sum + (ws.length + 1))
        = W * (pool * w / W) + W * ((List.map (fun w => pool * w / W) ws).sum + ws.length)
          + W := by
      simp only [Nat.mul_add, Nat.mul_one]; omega
    have hq : pool * w + 1 ≤ W * (pool * w / W) + W := by omega
    rw [e, Nat.mul_add pool w]
    omega

/-- **Conservation.** Splitting never pays out more than the pool. -/
theorem shares_le_pool (pool : Nat) (ws : List Nat) (hW : 0 < ws.sum) :
    (shares pool ws.sum ws).sum ≤ pool := by
  have h := shares_mul_le pool ws.sum ws
  rw [Nat.mul_comm pool] at h
  exact Nat.le_of_mul_le_mul_left h hW

/-- **Dust bound.** What stays unpaid is less than the number of groups, so
a conserving split needs an explicit dust bucket (or the remainder carried
over), not an exact-equality check. -/
theorem pool_lt_shares_add_groups (pool : Nat) (ws : List Nat) (hW : 0 < ws.sum)
    (hne : ws ≠ []) : pool < (shares pool ws.sum ws).sum + ws.length := by
  have h := shares_mul_ge pool ws.sum hW ws
  have hlen : 0 < ws.length := List.length_pos_iff.mpr hne
  have h2 : ws.sum * pool < ws.sum * ((shares pool ws.sum ws).sum + ws.length) := by
    rw [Nat.mul_comm ws.sum pool]; omega
  exact Nat.lt_of_mul_lt_mul_left h2

/-- The dust is real: three equal groups sharing a pool of 100 are paid 99. -/
theorem break_exact_split :
    (shares 100 ([1, 1, 1] : List Nat).sum [1, 1, 1]).sum = 99 := by decide

/-! ## 5. The epoch barrier: safety is free, liveness decays with the number of groups

Model: an epoch closes only when every group `g < G` has closed its round
(`docs/PER_SHARD_ROUNDS.md`). `a g = true` in a weighted world means group
`g` is stuck this epoch. -/

/-- Some group below `G` is stuck. -/
def anyStuck (a : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => a n || anyStuck a n

/-- Weight of the worlds where the epoch stalls. -/
def stallWeight (G : Nat) : List World → Nat
  | [] => 0
  | (w, a) :: rest => (if anyStuck a G then w else 0) + stallWeight G rest

/-- Sum over groups of the weight of worlds where that group is stuck. -/
def sumStuck (Ω : List World) : Nat → Nat
  | 0 => 0
  | n + 1 => auditWeight n Ω + sumStuck Ω n

theorem anyStuck_ind_le (a : Nat → Bool) (w : Nat) :
    ∀ G, (if anyStuck a G then w else 0) ≤ sumStuck [(w, a)] G
  | 0 => by simp [anyStuck, sumStuck]
  | n + 1 => by
    have ih := anyStuck_ind_le a w n
    simp only [anyStuck, sumStuck, auditWeight, Nat.add_zero]
    rcases Bool.eq_false_or_eq_true (a n) with ha | ha
    · simp [ha]
    · simp only [ha, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ih

theorem sumStuck_cons (w : Nat) (a : Nat → Bool) (rest : List World) :
    ∀ G, sumStuck ((w, a) :: rest) G = sumStuck [(w, a)] G + sumStuck rest G
  | 0 => rfl
  | n + 1 => by
    simp only [sumStuck, auditWeight, Nat.add_zero]
    rw [sumStuck_cons w a rest n]
    omega

/-- **Union bound, no independence assumed.** The probability that the
epoch stalls is at most the sum of the groups' stall probabilities. -/
theorem stall_le_sum (G : Nat) : ∀ Ω : List World, stallWeight G Ω ≤ sumStuck Ω G
  | [] => by simp [stallWeight]
  | (w, a) :: rest => by
    simp only [stallWeight]
    rw [sumStuck_cons]
    have := anyStuck_ind_le a w G
    have := stall_le_sum G rest
    omega

/-- With independent groups each stuck with probability 1 %, 16 groups
close the epoch only about 85 % of the time: `0.85 <= 0.99^16 < 0.86`. -/
theorem barrier_sixteen_groups_one_percent :
    85 * 100 ^ 16 ≤ 100 * 99 ^ 16 ∧ 100 * 99 ^ 16 < 86 * 100 ^ 16 := by decide

/-- And 64 groups (`MaxTaskShards`) only about 52 % of the time. -/
theorem barrier_sixty_four_groups_one_percent :
    52 * 100 ^ 64 ≤ 100 * 99 ^ 64 ∧ 100 * 99 ^ 64 < 53 * 100 ^ 64 := by decide

/-! ## 6. Replica and shard limits at runtime constants -/

/-- `MaxAssignmentsPerTask = 64` and `MaxVerifiedCommitmentsPerTask = 64`
(`chain/runtime/src/lib.rs:590`, `:881`); `MinRobustCohort = 5`. -/
def maxPerTask : Nat := 64

/-- With 5 replicas per group (so the MAD statistic runs), at most 12 groups
fit the current per-task caps; 16 groups need 80. -/
theorem replicas_fit_iff (G : Nat) : minRobustCohort * G ≤ maxPerTask ↔ G ≤ 12 := by
  simp only [minRobustCohort, maxPerTask]; omega

theorem sixteen_groups_exceed_caps : maxPerTask < minRobustCohort * 16 := by decide

/-! ## 7. Audit cost: linear in group size, invariant under how the experts are split

Model. A group of `n` parameters is audited with probability `P` bps by a
committee of `q` verifiers; each verifier downloads `b * n` bytes (`b` bytes
per parameter for the opened states). The worker uploads `u * n` bytes per
commitment. `r` replicas per group. -/

/-- Expected verifier download for one commitment, times `10_000`. -/
def auditBytes (P q b n : Nat) : Nat := P * q * b * n

/-- Expected verifier download for all commitments of an epoch, times `10_000`. -/
def epochAuditBytes (P q b r : Nat) (sizes : List Nat) : Nat :=
  (sizes.map (fun n => r * auditBytes P q b n)).sum

theorem epochAuditBytes_eq (P q b r : Nat) :
    ∀ sizes : List Nat, epochAuditBytes P q b r sizes = r * P * q * b * sizes.sum
  | [] => by simp [epochAuditBytes]
  | n :: ns => by
    have ih := epochAuditBytes_eq P q b r ns
    simp only [epochAuditBytes, auditBytes, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Nat.mul_add]
    simp only [Nat.mul_assoc]

/-- **Partition invariance.** Two ways of cutting the same total number of
expert parameters into groups cost the verifiers the same per epoch.
Smaller groups lower the cost of ONE audit, never the total. -/
theorem epochAuditBytes_partition_invariant (P q b r : Nat) (xs ys : List Nat)
    (h : xs.sum = ys.sum) : epochAuditBytes P q b r xs = epochAuditBytes P q b r ys := by
  rw [epochAuditBytes_eq, epochAuditBytes_eq, h]

/-- Ratio of verifier traffic to worker upload, `P * q * b / (10_000 * u)`,
at runtime `P = 25 %`, `q = 7`, FP32 uploads (`u = 4`):
* `b = 36` (three opened start states of weights plus Adam moments, the
  design's own estimate) gives 15.75;
* `b = 80` (five opened steps, each with `θ_{i-1}`, two Adam moments and
  `θ_i` in FP32, the shape the current reveal format documents) gives 35. -/
theorem audit_traffic_ratio :
    auditBytes auditProbabilityBps minAuditCommitteeSize 36 1 * 100 = 1575 * (10000 * 4) ∧
    auditBytes auditProbabilityBps minAuditCommitteeSize 80 1 = 35 * (10000 * 4) := by
  decide

/-! ## 8. What a trillion-parameter model needs under path-MoE -/

/-- To keep each group at or below `2 * 10^8` trainable parameters (the
design's 24 GB-per-node point) with a `10^9` backbone, a `10^12` model needs
at least 4 995 groups. -/
theorem trillion_needs_groups (G : Nat) (h : 10 ^ 12 ≤ 10 ^ 9 + G * (2 * 10 ^ 8)) :
    4995 ≤ G := by
  omega

/-- With 5 replicas, that is at least 24 975 commitments per task and
epoch, 390 times the current per-task cap of 64. -/
theorem trillion_commitments : 5 * 4995 = 24975 ∧ 390 * maxPerTask < 24975 := by decide

/-- Conversely, with at most `MaxTaskShards = 64` groups each group holds at
least `(10^12 - 10^9) / 64 > 1.5 * 10^10` parameters: about 250 GB of FP32
AdamW state (16 bytes per parameter) per node. -/
theorem trillion_with_64_groups (n : Nat) (h : 10 ^ 12 ≤ 10 ^ 9 + 64 * n) :
    15 * 10 ^ 9 < n ∧ 240 * 10 ^ 9 < 16 * n := by
  omega

/-- Per epoch at that scale (`10^12 - 10^9` expert parameters, 5 replicas,
`P = 25 %`, committee 7, `b = 36`): verifiers download more than `3 * 10^14`
bytes (300 TB), whatever the split. -/
theorem trillion_epoch_audit_bytes :
    3 * 10 ^ 14 * 10000 ≤ 5 * auditProbabilityBps * minAuditCommitteeSize * 36 * (10 ^ 12 - 10 ^ 9) := by
  decide

/-! ## 9. Linking the shared-backbone commitment to the expert commitment

Assumption: the transcript root is a binding commitment, modelled as an
injective function `H` on transcripts (collision resistance, not proved).
Both commitments of one run carry the same root `r`. -/

/-- Any two openings accepted against the same root are the same transcript. -/
theorem linked_openings_agree {T Rt : Type} (H : T → Rt) (hinj : Function.Injective H)
    (r : Rt) (o₁ o₂ : T) (h₁ : H o₁ = r) (h₂ : H o₂ = r) : o₁ = o₂ :=
  hinj (h₁.trans h₂.symm)

/-- Weight of worlds where commitment `i` or `j` is audited. -/
def eitherWeight (i j : Nat) : List World → Nat
  | [] => 0
  | (w, a) :: rest => (if a i || a j then w else 0) + eitherWeight i j rest

/-- Linked commitments are checked at least as often as either one alone,
for any joint distribution. -/
theorem eitherWeight_ge (i j : Nat) :
    ∀ Ω : List World, auditWeight i Ω ≤ eitherWeight i j Ω ∧ auditWeight j Ω ≤ eitherWeight i j Ω
  | [] => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | (w, a) :: rest => by
    have ih := eitherWeight_ge i j rest
    simp only [auditWeight, eitherWeight]
    cases a i <;> cases a j <;> simp <;> omega

/-! ## 10. Arithmetic of the design's memory estimates -/

/-- Backbone `10^9` in BF16 is 2 GB; a group of `2 * 10^8` trainable
parameters at 16 bytes is 3.2 GB; 16 such groups make `4.2 * 10^9`
parameters, of which a node holds `1.2 * 10^9`. -/
theorem design_memory_arithmetic :
    10 ^ 9 * 2 = 2 * 10 ^ 9 ∧ 2 * 10 ^ 8 * 16 = 32 * 10 ^ 8 ∧
    10 ^ 9 + 16 * (2 * 10 ^ 8) = 42 * 10 ^ 8 ∧ 10 ^ 9 + 2 * 10 ^ 8 = 12 * 10 ^ 8 := by
  decide

end FlchainFormal.MoE

section Axioms
open FlchainFormal.MoE
#print axioms trainGroup_comm
#print axioms trainAll_perm
#print axioms verify_local
#print axioms break_coupled_updates_order_dependent
#print axioms per_group_any_fabrication_strictly_loses
#print axioms break_task_level_collateral_big_group
#print axioms runtime_bond_inequality_iff
#print axioms break_group_cost_above_reward
#print axioms break_exact_routing_check_fails_honest
#print axioms margin_rule_never_fails_honest
#print axioms margin_rule_catches_clear_misroute
#print axioms argmax_agrees_beyond_margin
#print axioms misrouted_steps_detect_ge_linear
#print axioms shares_le_pool
#print axioms pool_lt_shares_add_groups
#print axioms break_exact_split
#print axioms stall_le_sum
#print axioms barrier_sixteen_groups_one_percent
#print axioms barrier_sixty_four_groups_one_percent
#print axioms replicas_fit_iff
#print axioms sixteen_groups_exceed_caps
#print axioms epochAuditBytes_partition_invariant
#print axioms audit_traffic_ratio
#print axioms trillion_needs_groups
#print axioms trillion_commitments
#print axioms trillion_with_64_groups
#print axioms trillion_epoch_audit_bytes
#print axioms linked_openings_agree
#print axioms eitherWeight_ge
#print axioms design_memory_arithmetic
end Axioms
