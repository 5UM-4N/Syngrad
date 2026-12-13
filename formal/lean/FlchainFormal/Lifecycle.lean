import FlchainFormal.Spec52.Lifecycle
import FlchainFormal.Rewards

/-!
Spec 54. Unchanged committee voting and challenge transitions use the original
integer model. A request below represents a successful enqueue followed by
the delayed draw. `funded` includes any existing reservation. Rejected requests
are transactional. The sealed round and eligibility checks are external.
-/
namespace FlchainFormal.Lifecycle
open FlchainFormal.Spec52.Lifecycle hiding step run
open FlchainFormal.Params

structure Gates where
  funded : Bool := true
  queueSpace : Bool := true
  halted : Bool := false
  credited : Bool := true

def reserve (K : Nat) (s : State) : State :=
  { s with collateral := some (s.collateral.getD K), reaudited := true }

def step (K : Nat) (g : Gates) (s : State) : Event → Option State
  | .retryTimeout =>
    if s.phase = .noCommittee ∧ s.clock = .late then
      some (closeInconclusive false .unavailable s)
    else none
  | .anomalyRequest n =>
    if (s.phase = .clear ∨ s.phase = .dropped) ∧ g.funded ∧ g.queueSpace ∧ n ≤ maxAuditVotes then
      some (openAudit n (reserve K s))
    else none
  | .settleReward =>
    if g.halted || !g.credited then none
    else Spec52.Lifecycle.step s .settleReward
  | e => Spec52.Lifecycle.step s e

def run (K : Nat) (g : Gates) (s : State) : List Event → Option State
  | [] => some s
  | e :: es => (step K g s e).bind fun t => run K g t es

theorem retry_without_policy (K : Nat) (s : State)
    (phase : s.phase = .noCommittee) (late : s.clock = .late)
    (locked : s.collateral = some K) :
    ∃ t, step K {} s .retryTimeout = some t ∧ t.phase = .unavailable ∧
      t.withheld = true ∧ t.collateral = none ∧ t.slashBps = s.slashBps ∧
      t.burned = s.burned ∧ t.released = K + s.released := by
  simp [step, phase, late, closeInconclusive, settleCollateral, locked]

theorem anomaly_rollback (s : State) (K n : Nat) (g : Gates)
    (h : g.funded = false ∨ g.queueSpace = false) :
    step K g s (.anomalyRequest n) = none := by
  rcases h with h|h <;> simp [step, h]

theorem anomaly_reserves_once (s t : State) (K n : Nat) (g : Gates)
    (ok : step K g s (.anomalyRequest n) = some t) :
    t.collateral = some (s.collateral.getD K) ∧ t.phase.unresolved = true := by
  simp only [step] at ok
  split at ok
  · obtain rfl := Option.some.inj ok
    unfold openAudit
    split <;> simp [reserve, Phase.unresolved]
  · contradiction

theorem terminal_no_redraw (s : State) (K n : Nat) (g : Gates)
    (h : s.phase = .unavailable ∨ s.phase = .undecided ∨
         s.phase = .finalFail ∨ s.phase = .finalPass ∨ s.phase = .missed) :
    step K g s (.anomalyRequest n) = none := by
  rcases h with h|h|h|h|h <;> simp [step, h]

theorem reaudited_failure_burns (K : Nat) :
    ∃ s, run K {} (init K true)
      [.resolveNotSelected, .anomalyRequest 7, .publishReveal, .tick, .castVotes 0 5,
       .tick, .closeVote, .tick, .tick, .pruneSettled] = some s ∧
      s.phase = .finalFail ∧ s.forfeits = 1 ∧ s.burned = K ∧ s.released = K := by
  have h : tally true 7 0 5 = some false := by decide
  simp [run, step, Spec52.Lifecycle.step, init, reserve, openAudit, Clock.next,
    h, finalize, settleCollateral, maxAuditVotes]

theorem reaudited_missing_burns (K : Nat) :
    ∃ s, run K {} (init K true)
      [.resolveNotSelected, .anomalyRequest 7, .tick, .tick, .closeVote] = some s ∧
      s.phase = .missed ∧ s.forfeits = 1 ∧ s.burned = K ∧ s.released = K := by
  have h : tally false 7 0 0 = none := by decide
  simp [run, step, Spec52.Lifecycle.step, init, reserve, openAudit, Clock.next,
    h, closeInconclusive, settleCollateral, maxAuditVotes]

theorem no_settlement (s : State) (K : Nat) (g : Gates)
    (h : g.halted = true ∨ g.credited = false ∨ s.phase.unresolved = true) :
    step K g s .settleReward = none := by
  rcases h with h|h|h <;> simp [step, h, Spec52.Lifecycle.step, Phase.final]

/-- One FL liability. Counts are in units of the funded base reward.
Halt freezes existing rights, including unpaid pre-halt contributions.
No automatic attestation of who can lift the halt is assumed here. -/
structure Rights where
  halted : Bool
  credits : Nat
  pending : Nat
  claimable : Nat
  paid : Nat
  deriving DecidableEq

def newCredit (r : Rights) (escrow : Nat) : Rights :=
  if r.halted || Rewards.draw baseRewardPerCommitment escrow == 0 then r
  else { r with credits := r.credits + 1 }

def settle (r : Rights) : Rights :=
  if r.halted then r else { r with credits := 0, pending := r.pending + r.credits }

def mature (r : Rights) : Rights :=
  if r.halted then r else { r with pending := 0, claimable := r.claimable + r.pending }

def claim (r : Rights) : Rights :=
  if r.halted then r else { r with claimable := 0, paid := r.paid + r.claimable }

theorem halted_freezes (r : Rights) (h : r.halted = true) (e : Nat) :
    newCredit r e = r ∧ settle r = r ∧ mature r = r ∧ claim r = r := by
  simp [newCredit, settle, mature, claim, h]

theorem no_backfill_on_resume (r : Rights) (e : Nat) :
    { (newCredit { r with halted := true } e) with halted := false } =
    { r with halted := false } := by simp [newCredit]

theorem resume_preserves_rights (r : Rights) :
    (claim (mature (settle { r with halted := false }))).paid =
    r.paid + r.claimable + r.pending + r.credits := by
  simp [settle, mature, claim, Nat.add_assoc]

#print axioms retry_without_policy
#print axioms anomaly_rollback
#print axioms anomaly_reserves_once
#print axioms terminal_no_redraw
#print axioms reaudited_failure_burns
#print axioms reaudited_missing_burns
#print axioms no_settlement
#print axioms halted_freezes
#print axioms no_backfill_on_resume
#print axioms resume_preserves_rights
end FlchainFormal.Lifecycle
