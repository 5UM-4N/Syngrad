# Signed commitment and audit measurements

These tests cover admission, delayed selection and **unchallenged** audit
settlement on spec 58 / FL 14. They do not train a distributed expert,
establish a WAN capacity target, or settle a training reward. For the
threshold data plane and the gate between replay and aggregation, run
[the committee exercise](committee-replay.md) separately. See
[the upgrade exercise](runtime-upgrade.md) for database cutover.

## Reproduction

In **Live smoke**, enable `signed_capacity` for an optional Linux matrix.
The cases share the release binary and privacy wheel built from that
revision. Each machine runs one fresh development chain. For a local run,
use a trusted Linux release node built from the reviewed revision, the
matching privacy wheel, Python 3.11 with CPU Torch and `fl[substrate,privacy,dev]`.
Run from the repository root with no signer, sudo or client version
overrides. Use a separate process and a new output path per case.

```bash
export FLCHAIN_DEPLOYMENT_MODE=local CHAIN_ALLOW_DEV_KEYS=1
export OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
node=target/release/flchain-node
python -m scripts.signed_capacity --node "$node" --case handoff --workers 5 --output evidence/handoff
python -m scripts.signed_capacity --node "$node" --case scheduling --workers 320 --output evidence/queue
python -m scripts.signed_capacity --node "$node" --workers 80 --batch-size 0 --output evidence/single
python -m scripts.signed_capacity --node "$node" --workers 80 --batch-size 32 --output evidence/batch
```

The harness has no endpoint option. It runs private development nodes,
only uses development keys and keeps the seed audit policy visible. It
binds the local implementation fingerprint at genesis. Each worker has a
separate VRF, accountant, transcript, opening and prepared update. Root
is used only to initialize development worker records. The operator uses
ordinary signed calls for assignments and finalization. Both strict flags
and the reward halt must be true. Private data stays in a temporary
directory. Only `enroll.json` and `evidence.json` go to the output.

Use one clean distribution across all runs. The fingerprint covers raw
bytes of Python sources. Line-ending conversion alone can split otherwise
compatible declarations. A fresh checkout pins these inputs to LF. Check
actual client fingerprints before starting. Changing a checkout does not
rewrite the audit policy in an existing database.

Group reports by the full `environment.profile`. Identical source hashes,
Python, Torch and intra-op settings can still yield different fingerprints.
The report records `torch_threads`, `torch_interop_threads` and
`torch_default_dtype` from the process. For example, setting
`OMP_NUM_THREADS=1` and `MKL_NUM_THREADS=1` does not pin the inter-op
pool. The harness observes those settings without changing them. A
diagnostic comparison of different profiles cannot authorize replay
across them or serve as calibration.

## What the cases establish

* **Handoff**. One worker times out and submits its own single. The same
  worker's leaf appears at the end of a five-leaf batch. Require a
  finalized duplicate dispatch and unchanged reservations, collateral and
  uniqueness bits for the other four workers. A relay posts three of the
  remaining leaves without returning a receipt to their owners. Recreate
  all five workers from private state. Recover the four finalized records,
  park the missing one, then explicitly authorize its owner to retry once.
  Match all five canonical signed digests and verify that all five local
  privacy ledgers are unchanged. The relay callback is in-process. Network
  transport, malicious relays and public-chain reorg behavior need separate
  tests.
* **Scheduling**. After registration, enqueue 64 additional zero-budget
  tasks for the same target epoch. Each has 16 shards. Each signed call
  requests 64 attempts. Require the queue to shrink by eight, 80 distinct
  accounts per task and five per shard. Count unique accounts across the
  64 tasks, peak tasks per account and assignments above 16. Check the
  empty reward index and false overflow flag on this halted development
  chain. Per-task distinctness gives no cross-task hardware reservation.
  A high count of assigned tasks signals potential overbooking. No reward
  or penalty follows from an assignment alone.
* **Capacity**. Use 5, 80, 160 or 320 workers. Size 0 uses worker-signed
  single calls with fresh VRF proofs. Sizes 1, 5, 20 and 32 use worker-signed
  leaves and an assigned sender. The five-worker fixture accepts 0, 1 or 5.
  Batches stay inside one task and training epoch. A page of 80 with size 32
  produces 32, 32 and 16. All cohorts run the same small demo model with 50
  local steps. Hardware calibration requires its own workload. Cohorts are registered
  in groups of at most 80. Later groups have a higher bandwidth score to
  ensure the next placement uses the new accounts. The harness rejects
  overlap here. Use the scheduling case to test uncontrolled reuse.
* Every selection requires seven signed vote commits, seven reveals, a
  close and a separate finalization after the challenge deadline. Each
  vote must have replayed every selected step. An inconclusive outcome
  fails this positive test without voting against a worker. A random
  draw of zero records zero replays and no selected latency. Never count
  it as a successful committee run.

## Reading the evidence

With three-second blocks the voting and challenge periods alone take
about 40 minutes. Allow time for enrollment, the empty first epoch,
training, delayed selection, finality, relays and real node startup.
There is no shortened deadline. A single RPC client serializes access to
a shared metadata cache. The seven identities have separate vote journals
but run in one Python process. These measurements include that bottleneck.

* Match pool hashes to locally signed bytes, finalized block bodies,
  dispatch outcomes and any development enrollment inner result. The
  signer nonce is tracked by its 32-byte public key across SS58 address
  prefixes. The experiment records transaction hash, signer, index, bytes, dispatched
  weight, block hash and chain timestamp. A failed trial exits nonzero.
* Separate enrollment, restarts and verifier declarations from measured
  stages. `inclusive_blocks` includes gaps between first and last
  inclusion. `occupied_blocks` counts only blocks with that stage. Neither
  number is a sustained service rate. `observed_upper_bound_s` includes
  time spent sending the rest of the wave and reading finalized receipts.
* Sum normal reference time over single or batch admission, digest,
  committed, revealed, close and finalize. Divide by 10^9 for charged
  milliseconds. Report mandatory block weight separately. It includes
  other initialization work too. Neither counter is measured wall time.
  The 750 ms normal-call budget does not apply to the mandatory weight.
* Reconstruct collateral in finalized event order and verify against the
  keyed stakes, named reserves, open work and committee liability counts.
  `peak_locked` is in native smallest balance units. Selected and unselected
  latency use lock-to-release chain timestamps and nearest-rank percentiles.
  A selected release must match the final verdict height. A provisional
  vote, a pool acknowledgement or a local timeout cannot release a stake.
  Completion here stops at audit closure. Issuing rewards, the full model
  checkpoint, independent challengers and steady multi-round traffic are
  outside this measurement.
