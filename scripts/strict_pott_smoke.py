"""Strict PoTT probes for three_daemon_smoke.sh on ephemeral dev genesis."""

from __future__ import annotations

import os

from flchain_fl.chain_client import (
    SubstrateRPCClient,
    _ExtrinsicDispatchFailure,
    _hash32_bytes,
)
from flchain_fl.model_zoo import build_trainer
from flchain_fl.runtime_profile import (
    build_runtime_profile,
    runtime_profile_fingerprint,
)


def fingerprint(model: str) -> bytes:
    profile = build_runtime_profile(
        build_trainer(model, batch_size=2, max_grad_norm=0.0008),
        model_name=model,
        batch_size=2,
        max_grad_norm=0.0008,
        scale_log2=16,
    )
    return bytes.fromhex(runtime_profile_fingerprint(profile))


def check_admission(task: dict, epoch: int, account: str) -> None:
    """Require a specific executed error on both sides of the epoch barrier."""
    if os.environ["CHAIN_RPC_URL"] != "ws://127.0.0.1:9944":
        raise RuntimeError("strict admission probes require the local development RPC")
    worker = SubstrateRPCClient(
        os.environ["CHAIN_RPC_URL"], signer_uri="//Charlie", auto_seal=False
    )
    if worker.account_id != account or task["epoch"] != epoch or epoch not in (1, 2):
        raise RuntimeError("unexpected development worker or epoch")
    # Exercise the gates preceding DP and VRF verification. No transcript,
    # valid attestation or proof is generated for this negative control.
    root = list(range(32))
    probe = dict(
        worker=worker.account_id,
        task_id=task["id"],
        shard_index=0,
        epoch=epoch,
        num_samples=50,
        num_steps=50,
        dp_sigma_quantized=800000,
        dp_noise_commitment=[0] * 32,
        vrf_output=dict(pre_output=[0] * 32, proof=[0] * 64),
        submitted_at=0,
        model_hash=list(_hash32_bytes(task["model_hash"])),
        verification_profile="V2Sketch",
        update_root=root,
        masked_payload_hash=root,
        params_id=list(_hash32_bytes(task["sketch_config"]["params_id"])),
        vector_meta=dict(
            vector_len=256, chunk_count=1, quantization_version=1, payload_root=root
        ),
        dp_policy=None,
        transcript_meta=None,
    )
    call = worker._substrate.compose_call(
        call_module="FlPow",
        call_function="submit_commitment",
        call_params={"commitment": probe},
    )
    expected = "DatasetCommitmentMissing" if epoch == 1 else "TranscriptMetaMissing"
    try:
        worker._submit_call(call, keypair=worker._signer)
    except _ExtrinsicDispatchFailure as exc:
        if exc.error_name != expected:
            raise
        print({"strict_admission": expected, "epoch": epoch}, flush=True)
    else:
        raise RuntimeError(f"incomplete submission accepted at epoch {epoch}")


def check_gates(chain: SubstrateRPCClient, head: str) -> None:
    for module, key in (
        ("FlPow", "RequireTranscript"),
        ("FlPow", "RequirePayloadRoot"),
        ("ComputeGovernance", "RewardsHalted"),
    ):
        if chain._query_value(module, key, block_hash=head) is not True:
            raise RuntimeError(f"strict development gate {key} unavailable or disabled")


def strict_cohort_ready(chain: SubstrateRPCClient, task_id: int, head: str) -> bool:
    """Require one bound, finalized submission per assigned worker in epoch two."""
    check_gates(chain, head)
    assignments = chain._query_value(
        "TaskRegistry", "TaskAssignments", [task_id], block_hash=head
    )
    assigned = {str(a["worker_id"]) for a in assignments if a["shard_index"] == 0}
    if len(assigned) != 3:
        raise RuntimeError("strict smoke requires three assigned workers")
    seen = set()
    for record in chain.list_commitments(task_id, block_hash=head):
        if record["epoch"] == 1:
            raise RuntimeError("epoch one must remain empty")
        if record["epoch"] != 2 or record["shard_index"] != 0:
            continue
        owner = str(record["worker"])
        meta = record["transcript_meta"]
        if owner not in assigned or owner in seen or not meta:
            raise RuntimeError("unexpected worker or missing transcript binding")
        if meta["num_leaves"] != record["num_steps"] or record["num_steps"] != 50:
            raise RuntimeError("unexpected transcript length")
        if record["num_samples"] != 100:
            raise RuntimeError("expected 50 batches of two records")
        seen.add(owner)
    return seen == assigned
