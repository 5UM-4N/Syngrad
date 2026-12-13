---- MODULE Spec54 ----
EXTENDS CollateralLifecycle

\* One FL commitment. Base actions implement commit/reveal and challenge.
\* paid in the base model denotes an accepted settlement, before maturity.
\* The gate represents an authorized governance transition. It does not
\* model the signing quorum or existing customer-funded compute contracts.
VARIABLES halted, admitted, funded, slot, rejected, pending, claimable, claimed,
          policy, beacon, expired

extra == <<halted, admitted, funded, slot, rejected, pending, claimable,
           claimed, policy, beacon, expired>>
state == <<vars, extra>>
liability == <<admitted, paid, settled, pending, claimable, claimed>>
Init54 ==
  /\ Init
  /\ halted \in BOOLEAN
  /\ admitted = ~halted
  /\ funded \in BOOLEAN
  /\ slot \in BOOLEAN
  /\ policy \in BOOLEAN
  /\ beacon \in BOOLEAN
  /\ expired = FALSE
  /\ rejected = FALSE
  /\ pending = FALSE
  /\ claimable = FALSE
  /\ claimed = FALSE

Switch ==
  /\ halted' = ~halted
  /\ UNCHANGED <<vars, admitted, funded, slot, rejected, pending, claimable,
                 claimed, policy, beacon, expired>>

Audit ==
  /\ \/ NotSelected \/ SelectedNoSlot \/ SelectedNoCommittee
     \/ (policy /\ beacon /\ ~expired /\ SelectedWithCommittee)
     \/ (expired /\ CommitteeTimeout)
     \/ WorkerPublishesReveal \/ CloseNoDigest \/ CloseNoQuorum
     \/ ClosePass \/ CloseFail \/ WindowExpires \/ Prune \/ Challenge
     \/ ChallengeDecides("pass") \/ ChallengeDecides("fail") \/ ChallengeUndecided
  /\ UNCHANGED extra

ReachHorizon ==
  /\ phase = "noCommittee" /\ ~expired
  /\ expired' = TRUE
  /\ UNCHANGED <<vars, halted, admitted, funded, slot, rejected, pending,
                 claimable, claimed, policy, beacon>>

\* A rejected anomaly request leaves the reserve and queue untouched.
\* The aggregation evidence gate cannot authorize payment on that path.
Request ==
  /\ phase = "clear" /\ ~settled /\ ~anomalyUsed /\ ~rejected
  /\ IF funded /\ slot
     THEN AnomalyReaudit /\ UNCHANGED extra
     ELSE /\ rejected' = TRUE
          /\ UNCHANGED <<vars, halted, admitted, funded, slot, pending, claimable,
                         claimed, policy, beacon, expired>>

Credit ==
  /\ ~halted /\ admitted /\ ~rejected
  /\ Settle
  /\ pending' = paid'
  /\ UNCHANGED <<halted, admitted, funded, slot, rejected, claimable,
                 claimed, policy, beacon, expired>>

Mature ==
  /\ ~halted /\ pending
  /\ pending' = FALSE /\ claimable' = TRUE
  /\ UNCHANGED <<vars, halted, admitted, funded, slot, rejected, claimed,
                 policy, beacon, expired>>

Claim ==
  /\ ~halted /\ claimable
  /\ claimable' = FALSE /\ claimed' = TRUE
  /\ UNCHANGED <<vars, halted, admitted, funded, slot, rejected, pending,
                 policy, beacon, expired>>

Next54 == Switch \/ Audit \/ ReachHorizon \/ Request \/ Credit \/ Mature \/ Claim
Spec54 == Init54 /\ [][Next54]_state

NoBackfill == ~admitted => ~(settled \/ pending \/ claimable \/ claimed)
NoDoubleClaim ==
  /\ paid = (pending \/ claimable \/ claimed)
  /\ ~(pending /\ claimable) /\ ~(pending /\ claimed) /\ ~(claimable /\ claimed)
RejectedIsAtomic == rejected => (~paid /\ ~anomalyUsed /\ coll = "released" /\ settles = 1)
ReauditFunded == anomalyUsed => funded /\ slot
NoEarlyTimeout == expired => (phase \in {"noCommittee", "undecided"})
TimeoutEnabled == (expired /\ phase = "noCommittee") => ENABLED (CommitteeTimeout /\ UNCHANGED extra)
FrozenWhileHalted == [][halted => UNCHANGED liability]_state
PreserveOnHalt == [][(~halted /\ halted') => UNCHANGED liability]_state
====
