# ADR 0094: Worker-signed commitment batches

Status: proposed (runtime spec 57)

## Context

With storage priced (spec 55, ADR 0092) and the verifier fingerprint index
(spec 56, ADR 0093), one commitment costs about 11.1 ms of block weight end
to end: about 6.3 ms to submit, about 2.05 ms as its share of the audit
queue, and about 2.73 ms as its share of the audit votes at the 25 % audit
rate. A block holds about 90 commitments and a 24,975-commitment round
takes about 280 blocks (about 14 min).

Most of the submission cost does not depend on the commitment. Every
`submit_commitment` reads the task, its assignments, its flags, the parent
hash, the verified-commitment list and the epoch range, and rewrites the
list and the range. It also verifies one sr25519 VRF proof (charged at
0.35 ms before the x3 margin).

## Decision

* New call `FlPow.submit_commitment_batch(task_id, epoch, leaves)`
  (call index 21). `leaves` holds 1 to `MaxBatchLeaves` (32 in the runtime)
  `SignedLeafData { commitment, signature }`.
* The sender (the leader) must be a worker assigned to the task. It cannot
  change a leaf: each leaf carries its own worker's signature over
  `batch_leaf_message`, the blake2_256 digest of
  `("FLCHAIN-BATCH-LEAF-V1", genesis_hash, commitment)`. The signature type
  is the runtime's `MultiSignature`, checked against the leaf's worker
  account.
* Each leaf must name the batch's task and epoch, and must leave
  `submitted_at` at 0 and `vrf_output` at its default (the chain sets the
  first and the second is not used on this path).
* Every leaf goes through the same admission as a single submission: the
  same dedup key, assignment and cohort, capabilities, bond, DP policy and
  budget, dataset, transcript and payload checks, the same per-commitment
  collateral reserve from the leaf's worker, the same queued audit
  selection and the same reward observer. `submit_commitment` and
  `submit_commitment_batch` now share these helpers
  (`ensure_not_submitted`, `submission_scope`, `admit_commitment`,
  `store_verified_commitments`, `record_commitment`), and the manifest
  check requires both paths to call them.
* The leaf digest takes the place of the VRF pre-output in the leaf's
  delayed audit selection. The leaf joins the existing selection queue as an
  ordinary entry, so the queue, its drain and its integrity budget are
  unchanged.
* The call is `#[transactional]`. Each leaf is recorded before the next is
  checked, so a key repeated inside a batch, or already stored by either
  path, fails the whole batch.
* The task-level reads and writes happen once per batch: the verified list
  and the V2 shard index are rewritten once.

## Security argument

* **Framing.** A leaf counts only if its worker signed exactly that
  commitment on this chain. The domain tag separates it from every other
  signed message; the genesis hash stops replay on another chain; every
  field of the commitment is under the signature.
* **Replay on this chain.** The signed commitment names its task and epoch,
  and the dedup key is the same as on the single path, so a leaf can be
  stored once. A second posting of the same leaf, by any leader, fails.
* **Leader power.** A leader can choose which signed leaves to include and
  when, but cannot alter one. A worker it leaves out submits alone with
  `submit_commitment`. A leader can grief only by not posting, which a
  worker answers the same way.
* **Audit selection.** The selection mixes the leaf digest with entropy
  pinned `AuditEntropyDelayBlocks` (5 blocks) after inclusion. The digest is
  fixed before that entropy exists, exactly as the VRF pre-output is on the
  single path, so varying the commitment's bytes does not let a worker or a
  leader steer which leaves are audited. Each leaf keeps its own entry, so
  two leaves never share one draw.
* **Money.** Collateral, the DP charge and the reward observer stay per
  commitment and are charged to the leaf's worker; the leader pays only the
  transaction fee.

## Proof and tests

`formal/lean/FlchainFormal/BatchRoot.lean` proves, in core Lean with no
`sorry`: accepted leaves are signed by the worker they name
(`accepted_signed`, `unsigned_rejected`); one failing leaf leaves the state
unchanged (`batch_fails_if_any_leaf_fails`, `commit_unchanged_on_failure`,
`batch_ok_all_pass`); no key is stored twice under any interleaving of
single and batch submissions (`accept_nodup`), a batch with a stored or a
repeated key is rejected whole (`batch_stored_rejected`,
`batch_dup_rejected`), and an omitted worker can still submit alone
(`omitted_can_submit`); distinct leaves get distinct draw inputs when the
digest is injective (`draw_inputs_distinct`) and a batch queues at most one
audit per leaf (`selected_le`); and the per-block figures below follow from
the measured inputs. It also proves the invariant of a standing bond
(`bond_invariant`, `bond_covers`), which is a follow-up and not in spec 57.

Unforgeable signatures, a collision-resistant hash and the delayed entropy
are assumptions. The fl-pow tests check the Rust against the model:
`a_signed_batch_lands_every_leaf_like_a_single_submission`,
`a_batch_leaf_must_carry_its_own_workers_signature_over_the_exact_commitment`,
`a_batch_is_all_or_nothing_and_dedups_within_and_across_paths`,
`a_batch_rejects_malformed_leaves_and_outside_leaders`,
`batched_leaves_resolve_one_by_one_through_the_audit_queue`,
`a_batch_leaf_needs_a_registered_worker_record` and
`batch_leaf_digest_is_bound_to_genesis_and_every_field`.

## Measurements

`frame-omni-bencher` on the runtime WASM, `submit_commitment_batch` for
1 to 32 leaves (32 steps, 20 repeats), every leaf a real sr25519 signature,
reward escrow funded, DP budget charged, transcript and payload roots
required, `VerifiedCommitments` prefilled to its bound:

| | Compute | Reads | Writes | Proof |
|---|---|---:|---:|---|
| Measured | 206-233 us + 221-239 us per leaf | 29 + 15 b | 16 + 15 b | 19.9 KB + 406 B per leaf |
| Charged | 3 x (250 us + 245 us per leaf) | 29 + 15 b | 17 + 15 b | 32 KiB + 2 KiB per leaf |

A full 32-leaf batch is charged about 86.7 ms, about 2.71 ms per leaf
against about 6.33 ms for `submit_commitment`. End to end, with the audit
queue and vote shares unchanged, a batched commitment costs about 7.5 ms
instead of about 11.1 ms: about 133 commitments per block instead of
about 90 (1.48x), and a 24,975-commitment round takes about 188 blocks
(about 9.4 min) instead of about 280 (about 14 min).

The improvement study's scratch batch measured 2.2x. It skipped the
per-leaf dedup, collateral, queue entry, DP charge and reward observer that
the real call keeps; 1.48x is the figure for the call as written.

## Consequences

* Clients that do not batch are unaffected; the single path behaves as
  before. No existing call, event, error or storage layout changes. New
  call 21, new errors `EmptyCommitmentBatch`, `InvalidLeafSignature`,
  `BatchLeafMismatch`, `BatchLeaderNotAssigned`, new event
  `CommitmentBatchSubmitted`, new constant `MaxBatchLeaves`.
* The Python client accepts spec 57 only. It does not build batches yet.

## Follow-ups

* Client support: workers sign leaves and hand them to a leader; the
  leader posts them and falls back to single submission for any worker
  whose leaf it could not post.
* A standing bond per worker in place of per-commitment collateral removes
  one reserve and two writes per leaf (`BatchRoot.lean` section 5 proves
  the bound it needs).
* One queue entry per batch instead of one per leaf, and merged audit
  votes, attack the remaining shares (queue and votes are now about two
  thirds of a batched commitment's cost).

## Alternatives rejected

* **One Merkle root per batch, leaves revealed on audit.** Cheaper to store
  but every leaf still needs its own dedup key, collateral and reward
  record, and the reward observer needs each commitment on chain.
* **Leader-signed batches without worker signatures.** A leader could post
  commitments in a worker's name and lock that worker's collateral.
