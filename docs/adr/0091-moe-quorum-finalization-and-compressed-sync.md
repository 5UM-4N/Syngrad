# ADR 0091 — MoE rounds for slow home links: quorum finalization and compressed sync

## Status

**Proposed (2026-12-14), design only.** Amends ADR 0090 by combining its
option (d), quorum finalization, with the adopted option (c), deadline release
with a stall penalty. No runtime, protocol or client code changes here. The
guarantees below are proved in `formal/lean/FlchainFormal/Bandwidth.lean`.

## Context

The goal is that ordinary participants, many with home links well below
100 Mbit/s, can train a trillion-parameter path-MoE model together. The
reference configuration is the one used for the audit estimates: 4995 expert
groups of 201,277,440 trainable parameters, 5 replicas per group, 500 local
steps of 65,536 tokens per round, a 25 % audit rate and a 7-member committee.
A round takes at least about 55 minutes, because the chain needs that long to
include the round's 24,975 commitments; an RTX 4090 trains a round in about
30 minutes.

Estimated traffic per round, at 80 % of the nominal link rate (minutes):

| Link (down/up Mbit/s) | Trainer upload, int8 | Audited trainer upload, lazy / eager trace | First join download | Leader send, int8, star / relay tree |
|---|---|---|---|---|
| 1000/1000 | 0.03 | 0.01 / 0.1 | 0.3 | 0.2 / 0.1 |
| 300/50 | 0.7 | 0.2 / 1.2 | 1.1 | 3.4 / 1.4 |
| 100/20 | 1.7 | 0.4 / 3.1 | 3.4 | 8.5 / 3.4 |
| 50/10 | 3.4 | 0.9 / 6.2 | 6.7 | 17 / 6.8 |
| 20/5 | 6.8 | 1.8 / 12.4 | 17 | 34 / 14 |
| 10/3 | 11.3 | 3.0 / 20.6 | 34 | 56 / 23 |
| 4/1 | 34 (int4: 18) | 9.0 / 62 | 84 | not suitable |

* **Trainer.** No traffic per local step. Once per round it uploads one
  pseudo-gradient (fp32 805 MB, bf16 403 MB, int8 203 MB, int4 107 MB) and
  downloads the merged parameters and 66 MB of token ids. Joining downloads
  the frozen backbone and the group's parameters once, about 2.0 GB.
* **Audited trainer.** Serves the committee's openings: 54 MB under the lazy
  trace commitment, 372 MB under the eager trace of the current audit design.
* **Leader.** Receives the replicas' pseudo-gradients and sends the merge back:
  five payloads each way in a star, two outgoing through a fan-out-2 relay
  tree.
* **Verifier.** About 8 MB per member-audit under the lazy trace (53 MB
  eager). With 5000 verifiers that is about 9 member-audits, 67 MB, per round.
* **Validator.** Commitments, receipts and verdicts are small extrinsics; link
  speed does not matter beyond following the chain.

A slow link is therefore not a problem for training itself. It is a problem
for three rules:

1. **All replicas must keep.** Under ADR 0090 any member that misses an owed
   message releases its group's round and is slashed
   `π = max(G + 1, (n − 1)·R) ≥ 4R`. If each replica is late with probability
   `q`, a round lands with probability `(1 − q)^5`: 77 % at `q = 5 %`, 59 % at
   `q = 10 %`. An honest member participates profitably only when
   `c/R < 1 − 5q` (`honest_payoff_with_miss_iff` in `MoE.lean`): `0.5` at
   `q = 10 %`, never at `q = 20 %`.
2. **Leaders need fast links.** A star leader sends five payloads per round.
3. **Eager audit openings are large** for an audited trainer on a slow uplink.

## Threats

* **Honest exclusion.** Members with unreliable links lose money and leave,
  which narrows participation to data-centre operators.
* **Wasted work.** A released round discards the work of every replica in the
  group, not only the late one.
* **Forced release.** A coalition can still stall to make honest members work
  unpaid; ADR 0090's penalty must keep covering this.
* **Hiding from audit by lateness.** A member must not escape an audit by
  arriving late.
* **Drift from compression.** Quantized pseudo-gradients must not bias the
  model over many rounds.
* **Unverifiable compression.** A worker must not send something other than the
  quantization of what it committed.

## Decision

### 1. Quorum finalization, penalty kept for releases

* A group's round **finalizes** when at least `k` members kept all their owed
  messages by the deadline `D`. The default is a majority,
  `k = ⌊n/2⌋ + 1`, so `k = 3` for 5 replicas.
* The merge uses exactly the pseudo-gradients of the on-time members, each
  behind an on-chain availability receipt, weighted by tokens. The leader owes
  a merge of every on-time receipted pseudo-gradient; dropping one is a missed
  obligation under ADR 0090.
* In a finalized round, keepers are paid `R`. A **late member** is paid nothing
  and **not slashed**; its pseudo-gradient is not merged.
* If fewer than `k` members kept, the round is **released** exactly as in
  ADR 0090: keepers are paid `κ = R`, stallers are slashed `π`, the remainder
  goes to the treasury.
* A member that posted a commitment and is selected for audit owes its
  openings whether or not it was late. Missing them is the withholding slash
  (ADR 0056), so lateness never hides a commitment from audit.

### 2. Compressed pseudo-gradients with error feedback

* A trainer sends `m = Q(x + e)`, where `x` is its pseudo-gradient, `e` its
  residual and `Q` a deterministic quantizer (int8 with one fp16 scale per 256
  values; int4 with one per 64 for the slowest tier). It keeps
  `e' = x + e − m` as derived state for the next round.
* `m` and `e'` are deterministic functions of committed data, so they are
  sampled as audit sites like any other tensor in the trace.

### 3. Roles and deadlines by bandwidth

* A member declares its uplink rate `B` at admission. It is admitted to a tier
  only if `μ·S ≤ B·W`, where `S` is the tier's payload, `W` the network window
  of the round and `μ` a margin (default 3).
* Leaders and aggregators are drawn only from members with at least
  100 Mbit/s symmetric links. Slower members serve as trainers and verifiers.
* The merge is broadcast through a fan-out-2 relay tree. Shard-wise
  reduce-scatter (each replica sends and receives 1.6 payloads, no heavy node)
  is the fallback when no fast leader is available; it is paced by the slowest
  replica.
* The round leaves at least 20 minutes of network window. The suggested
  trainer minimum is 3 Mbit/s uplink (int8 in about 11 minutes); 1 Mbit/s
  needs int4 (about 18 minutes).

## Guarantees (proved)

* `ef_telescope`, `ef_residual_bounded`, `ef_no_drift`: for any quantizer with
  error band `ε`, the total sent differs from the total produced by at most `ε`
  however many rounds pass. `naive_drift` is the counterexample without
  feedback: the error grows with the number of rounds.
* `ef_site_sound`: a quantization site passes exactly when the message and the
  residual are the honest computation. `miss_bernoulli`: sampling `t`
  coordinates misses a wrong fraction `p` with probability at most
  `1/(1 + t·p)`.
* `quorum_keeper_paid`, `quorum_late_loses_only_reward`,
  `quorum_release_staller_slashed`: keepers are paid `R` in every case; a late
  member of a finalized round loses only its reward; a staller of a released
  round is still slashed `π`.
* `honest_quorum_cannot_be_released`: if `k` honest members keep, no other seat
  can force a release.
* `quorum_late_ge_adr`, `quorum_bar_lower`, `quorum_bar_no_release`: a late
  honest member is never worse off than under ADR 0090 alone, the
  participation bar is never higher, and when the quorum holds it is
  `(1 − q)·R > c` with no penalty term.
* `quorum_lands_more`, `five_replicas_example`: for any `k ≤ n` the landing
  probability is at least `p^n`; with 5 replicas each on time with
  probability 0.9, all five arrive with probability 59.049 %, at least three
  with 99.144 %.
* `tier_deadline_met`: a member admitted with margin `μ` delivers within the
  window as long as its real rate stays at or above `1/μ` of what it declared.

## Assumptions (not proved)

* **Late probability.** `q` and its independence across replicas are
  assumptions; no measurement backs the numbers above.
* **Declared bandwidth.** A member can over-declare. Tiers should be adjusted
  from each member's on-time history or an off-chain measurement.
* **Convergence.** Error feedback bounds the accumulated error; it does not
  show that int8 or int4 sync converges as fast as uncompressed sync.
* **Fewer replicas merged.** A finalized round with 3 of 5 replicas uses less
  data that round; its effect on model quality is not modelled.
* **Inclusion.** As in ADR 0090, a member that sends its messages in time has
  them included before `D`. These messages are small, so link speed does not
  affect this assumption.
* **Traffic figures** are estimates from the reference configuration.

## Consequences

* With `q = 10 %` per replica, landed rounds rise from 59 % to 99 %, and the
  honest participation bar relaxes from `c/R < 0.5` to `c/R < 0.9`.
* Forced release needs `n − k + 1` stalling seats (3 of 5) instead of one,
  and each still pays `π`.
* Trainer uplink requirement falls to about 3 Mbit/s; leaders still need fast
  links, or the network falls back to reduce-scatter.
* Implementing this needs runtime work (quorum tracking, receipt-based merge
  obligations, quantized sync, bandwidth tiers), to be specified in a later ADR
  with a spec bump.
