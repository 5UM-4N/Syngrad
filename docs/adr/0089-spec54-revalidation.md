# ADR 0089 — Revalidate audit admission and replay after the dependency update

## Invariant

Spec 54 and FL protocol 13 require the assigned worker and its audit committee
to support the task policy's runtime fingerprint. Every selected step must
be re-executed for PASS. An unavailable verifier abstains. Production
rewards stay halted throughout this qualification.

## Threats

A flat vector can match a SCALE fixture yet fail to encode against the
node's one-field `BoundedVec` metadata. A CPU batch on a CUDA routing
probe makes an otherwise supported replay inconclusive. An audit model
with obsolete rounding, collateral or reward transitions can also overstate
what current tests establish.

## Decision

* Exercise the existing SCALE bytes through the metadata wrapper and a
  local signed declaration. Give the isolated development chain a local
  runtime fingerprint and a visibly uncalibrated seed policy. Require
  both binding flags on finalized state. Check a dataset precommit, the
  precise ineligible-epoch error, permissionless recovery and a missing
  transcript on the next epoch. Only the existing development setup uses
  privileged calls. The probes and recovery path use ordinary signers.
* Do not train a fresh V2 round until the local dataset and the finalized
  receipt authority agree at the same block. A first-epoch rejection after
  training leaves the local privacy journal pending with no admitted chain
  commitment. Check the PRF sample count before the watchdog starts. Do
  not alter the batch size, truncate counts or discard prepared material
  in response to this check. For a new development task the strict smoke
  explicitly selects 50 steps of two records from the 128-record fixture.
* Reuse the verifier model's device for every replay branch. Keep all
  tolerances, selected steps, domains, and public formats unchanged.
  Rebuild both sides and collect disjoint calibration and validation
  evidence. A different implementation hash requires a new campaign.
* Check current Lean entry points, bounded state transitions and independent
  sampling arithmetic. Keep the historical models to reproduce earlier
  findings. The tests do not establish compiler equivalence, unpredictable
  beacons, independent operators or calibrated fleet coverage.

## Alternatives rejected

Removing runtime identity checks, allowing partial replays, silently
changing the tolerance, or treating an RPC failure as a rejection would
hide real deployment failures. A development seed policy cannot establish
production eligibility. Existing production genesis and halt state remain
unchanged. No storage migration or reset is required.
