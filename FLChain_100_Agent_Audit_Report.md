# FLChain (Syngrad) 全量 100 构件深度检查报告：当前状态与未来开发需求

> [!IMPORTANT]
> **审计基线与方法论**
> - **目标仓库与提交**：`PatrickEleeve/Syngrad`，Git `HEAD = 91bc0ea`（位于本地标签 `v0.5.0` / `7a7e340` 之后，工作区干净）。
> - **协议基线**：Runtime `spec_version = 54`（`transaction_version = 2`），`FL_PROTOCOL_VERSION = 13`，共 19 个 Runtime Pallets（11 个 FRAME 标准模块 + 8 个自研业务模块），Python 客户端锁定 `MIN_SUPPORTED_SPEC_VERSION = MAX_SUPPORTED_SPEC_VERSION = 54`（见 [lib.rs](chain/runtime/src/lib.rs#L184-L245)、[current-capabilities.json](protocol/current-capabilities.json#L3-L37)、[chain_client.py](fl/flchain_fl/chain_client.py#L1912-L1916)）。
> - **执行架构**：通过 `/swarm` 编排 **5 波 × 20 个 = 100 个独立 `gemini-helium-xhigh` 审计 Agent**，按零重叠原则覆盖全仓所有 Rust Node/Runtime/Pallets/Vendors、`privacy` 密码学库与 PyO3 绑定、Protobuf 与协议清单、Lean 4 / TLA+ 形式化证明、Python 联邦学习核心栈、原生算力市场与通用因果大模型（General LM）、CI/CD 与容器/云端 IaC、运维与实验套件、治理/安全文档/ADR（0032–0089）/实验证据包及白皮书。

---

## 一、项目整体状态总评（Executive Summary）

### 1.1 当前总体定位：**功能架构高度完备的“无奖励预演候选版”（Uncalibrated No-Reward Testnet Candidate）**

FLChain（Syngrad）已完成从早期“PoW/VSS 概念原型”向**“解耦式 DPoS + Aura/GRANDPA 共识 + 分片轮次状态机 + PoTT 训练轨迹重放 + 双秘密阈值解掩码（Threshold Unmask v6）+ 原生托管算力市场（Compute Market）”**双轨架构的系统性演进，并配备了罕见的高规格工程护栏（319 条无 `sorry` 的 Lean 4 定理、`Spec54.tla` 模型检验、`check_protocol_manifest.py` 源码级协议清单提取器与 `check_prod_spec.py` 创世规范门禁）。

与此同时，**项目当前尚不具备开启真实代币激励或生产主网上线的条件**，代码库在创世配置中诚实地处于“安全熔断锁定（Fail-Closed Halted）”状态：
1. **奖励全局熔断默认开启**：[production-genesis-patch.json](chain/specs/production-genesis-patch.json#L2-L5) 将 `computeGovernance.rewardsHalted` 设为 `true`（ADR-0088），冻结链上 FL 承诺记账、奖励结算、成熟解锁与申领。
2. **原生算力市场默认关闭**：`computeSettlement.enabled = false`，`computeGovernance` 理事会与安全委员会成员列表为空，[compute_governance.rs](chain/runtime/src/compute_governance.rs#L43-L73) 在非测试编译下硬编码预算额度为 `0`。
3. **生产审计策略仍为种子占位符**：`production-genesis-patch.json` 仍使用 `0x01..01` / `0x02..02` 占位指纹与未校准 `epsilonQuantized = 8_000_000`，不加 `--allow-seed-audit-policy` 运行 [check_prod_spec.py](scripts/check_prod_spec.py) 直接返回 `exit 1`（`NOT production-safe`）。

```mermaid
flowchart TD
    subgraph L1["Wave 1: 区块链与密码学层 (01-20)"]
        N1["Node & Runtime spec=54 / FL=13<br/>状态: Testnet-ready (缺权重/费率错配)"]
        N2["FL 核心 Pallets (dpos/task/fl-pow/agg/rewards)<br/>状态: Testnet-ready (含 P0 选择性遗漏死锁)"]
        N3["算力 Pallets (settlement/economics/gov)<br/>状态: Experimental (生产默认关闭)"]
        N4["Privacy Rust + PyO3 & Lean4/TLA+<br/>状态: Testnet-ready (缺 Zeroize / RDP 相消)"]
    end

    subgraph L2["Wave 2: Python 联邦学习核心层 (21-40)"]
        F1["Worker / Aggregator / Verifier / ChainClient<br/>状态: Testnet-ready (含 P0 模型门控与计数器崩溃)"]
        F2["PoTT v4 / Reveal v5 / Threshold Unmask v6<br/>状态: Testnet-ready (仅支持 SGD, N=255 存瓶颈)"]
        F3["DP-SGD / RDP / DA / S3 & GCS & IPFS<br/>状态: Partial (Opacus 未接线, IPFS 静默降级)"]
    end

    subgraph L3["Wave 3: 原生算力市场与大模型层 (41-60)"]
        C1["Compute Control / API / PG / Signer / PKI<br/>状态: Experimental Pilot (P0 收据幂等投毒)"]
        C2["OCI Executor / 13M CUDA / CPU Gloo DDP<br/>状态: Testnet Pilot (仅限 sm86 / 2节点 CPU)"]
        C3["General Causal LM & Multi-Host GPU & Sim<br/>状态: Local-Dev Only (仿真基于退役模型)"]
    end

    subgraph L4["Wave 4 & 5: 工程运维、云 IaC、文档与证据 (61-100)"]
        O1["GitHub CI / Release / Docker / Cloud IaC<br/>状态: Testnet-ready (P0 HTTPS 短路 & 审计漏检)"]
        O2["B4 机队校准 / A5 云端验收 / 72h WAN Soak<br/>状态: 未执行 (历史证据停留在 spec=51 / Torch 2.10)"]
        O3["ADRs 0032-0089 / 安全文档 / 学术白皮书<br/>状态: 架构清晰但存在多处参数与公式漂移"]
    end

    L1 --> L2
    L1 --> L3
    L2 --> L4
    L3 --> L4
```

### 1.2 工作区现场实测验证结果（Slice 80 实测）

| 检查项 | 执行命令 | 实测结果 | 结论 |
|---|---|---|---|
| 协议能力清单校验 | `python3 scripts/check_protocol_manifest.py --check` | `exit 0` (`OK`) | 代码与 `current-capabilities.json` 同步 |
| 文档生成块同步校验 | `python3 scripts/update_docs_from_manifest.py --check` | `exit 0` (`up to date`) | 3 份核心文档自动生成表最新 |
| 生产创世规范严格校验 | `python3 scripts/check_prod_spec.py chain/specs/production-genesis-patch.json` | `exit 1` (`1 violation`) | 被 `[1;32]`/`[2;32]` 种子审计策略阻断 |
| 无奖励预演创世校验 | `python3 scripts/check_prod_spec.py --allow-seed-audit-policy ...` | `exit 0` (`1 warning`) | 无奖励测试网结构合规 |
| 静态安全脚本检查 | `python3 scripts/security_audit.py` | `exit 0` (`passed`) | **假阳性通过**（漏检全部 `Dockerfile.*`，见 P0-9） |

---

## 二、`AGENTS.md` 十大硬性不变量合规性核查

| # | 硬性不变量 | 审计结论 | 核查详情与违规点定位 |
|---|---|---|---|
| **1** | DPoS / Aura / GRANDPA 出块共识与 FL 计算验证保持解耦 | **基本合规（存在 1 处耦合残留）** | [service.rs](chain/node/src/service.rs#L37-L319) 与 `pallet-dpos` 无任何 FL 计算钩子；但 **ADR-0054 未落地**，[runtime/src/lib.rs](chain/runtime/src/lib.rs#L712-L723) 仍将 `AttestationCommittee` 绑定在 `DposAttestationCommittee`（21 个出块验证者直接控制聚合终局与 Loss 报告）。 |
| **2** | 贡献闭环严格保持 `commit → mask → opening → propose → attest → settle`，无旁路铸币 | **完全合规** | 全部奖励仅经 `FlPowObserver::on_verified_commitment` 划转任务托管资金，旧 `fund_account`（index 0）已墓碑化（[rewards/src/lib.rs](chain/pallets/rewards/src/lib.rs#L1057-L1066)）；算力市场 `pallet-compute-*` 仅使用预存托管转账，零增发。 |
| **3** | `pallet-aggregation` 分片级 Epoch Barrier 不可绕过 | **机制存在但含死分片越界缺陷** | 正常路径由 `complete_epoch_barrier` 严格门控；但在非排空期，当某一已提交承诺的分片耗尽重试进入 `Closed` 时，`fail_attempt`（[aggregation/src/lib.rs](chain/pallets/aggregation/src/lib.rs#L4326-L4351)）会将其移出活跃集并推进 `task.epoch`，导致该分片上的诚实 Worker 在 `pallet-rewards` 被误判 `MissingSketchOpening` 罚没。 |
| **4** | PoTT 审计 `PASS` 必须重放每一个被抽中步 | **主链路合规（旧守护进程例外）** | [transcript_audit.py](fl/flchain_fl/transcript_audit.py#L268-L290) 强制校核 `reexecuted_steps` 才允许 `PASS`；但遗留 [settlement.py](fl/flchain_fl/settlement.py#L218-L241) 中 `AuditorDaemon` 忽略 `transcript` 仅验 DP 声明即投 `PASS`（且 CI `three_daemon_smoke.sh` 未开启 `VERIFIER_POTT=1`）。 |
| **5** | 无法判定的审计结果必须为 `INCONCLUSIVE` 并弃权，基础设施故障绝不可判 Worker `FAIL` | **部分违规（4 处实现缺口）** | ① [privacy/python/src/lib.rs](privacy/python/src/lib.rs#L356-L358) 将内部 `make_bytes` 故障映射为 `PyValueError`，被 [chain_client.py](fl/flchain_fl/chain_client.py#L4759-L4761) 当作 `False` 判 Worker `FAIL`；② [audit_committee.py](fl/flchain_fl/audit_committee.py#L431-L456) 将 RPC 返回的 `commitment` 缺键异常判 `_fail()`；③ 链上投票揭示（[fl-pow/src/lib.rs](chain/pallets/fl-pow/src/lib.rs#L2307-L2317)）仅接受 `passed: bool`，已 commit 后遭遇基础设施故障无法揭示弃权；④ [leader.py](fl/flchain_fl/leader.py#L429-L432) 在 `list_commitments` RPC 异常时返回空集，提前关闭 openings。 |
| **6** | 生产链规范必须通过 `check_prod_spec.py` 与清单/文档检查 | **未满足严格生产门禁** | 清单与生成文档通过；`production-genesis-patch.json` 因种子审计策略未替换，不带 `--allow-seed-audit-policy` 无法通过；且 CUDA 环境变量 `CUBLAS_WORKSPACE_CONFIG=:4096:8` 被 `check_prod_spec.py` 白名单遗漏。 |
| **7** | 严禁复用已退役或已占用的 Pallet Call Index | **完全合规** | 全部 8 个自定义 Pallet 的 `#[pallet::call_index]` 均保持单调与墓碑隔离（如 `TaskRegistry` 保留 8/9，`FlPow` 保留 0/4，`Rewards` 保留 0）。 |
| **8** | 存储与 SCALE 布局变更必须具备迁移或重置说明 | **合规** | `ComputeGovernance` v0→v1、`TaskRegistry` v0→v1、`Rewards` 历史迁移均已在代码与 [COMPAT.md](docs/COMPAT.md) 记录（需补充 `try-runtime` CI 校验）。 |
| **9** | 线格式、收据、签名或证明域变更需同步升级协议版本 | **违规（子协议版本分裂引发死锁）** | Runtime 已升至 `FL_PROTOCOL_VERSION = 13`，但完成收据（`receipts.py:92`）、远程审计揭示 v5（`audit_reveal_v5.py:26`）、阈值解掩码（`aggregator.py:177`）仍停留在 `8`，直接导致链上 `SelectiveOmissionV3` 挑战死锁（见 P0-2）。 |
| **10** | 生产安全开关不得为测试便利静默 Fail-Open | **存在多处默认 Fail-Open** | ① `ComputeGovernance::GenesisConfig::default()` 默认 `rewards_halted: false`（[compute-governance/src/lib.rs](chain/pallets/compute-governance/src/lib.rs#L323-L336)）；② `worker.py` / `aggregator.py` / `entrypoint-node.sh` / `audit_committee.py:_peek_reveal` 在未设置 `FLCHAIN_DEPLOYMENT_MODE` 时默认 `"local"`，且 `worker.py:6378-6408` 在 `production` 下仍允许 `FLCHAIN_ALLOW_INSECURE_GRPC=1` 与 `FLCHAIN_ALLOW_SIMPLE_AGG=1`；③ `ipfs_client.py:129-145` 连接失败静默回退至 `/tmp`。 |

---

## 三、全项目 100 个构件逐项检查总表

### 3.1 Wave 1：区块链节点、Runtime、Pallets、密码学库与形式化验证（01–20）

| 编号 | 构件切片 | 核心路径 | 成熟度 | 关键现状与核心发现 |
|---|---|---|---|---|
| 01 | Workspace & Node | [Cargo.toml](Cargo.toml), [chain/node/src/](chain/node/src/service.rs) | Testnet-ready | Rust `1.96.1` + Aura/GRANDPA 接线完整；`main.rs:104` 回滚漏接 `sc_consensus_grandpa::revert`；`chain_spec.rs:514` Sudo 重叠检查未校核 Aura 公钥，且未限制验证者数量 `<=21`/`<=128`；`rpc.rs` 未暴露 `system_accountNextIndex`/`grandpa_*`。 |
| 02 | Runtime Core | [chain/runtime/src/lib.rs](chain/runtime/src/lib.rs) | Testnet-ready | **[P0]** `IdentityFee` 单笔交易费（`0.02 CMP`）远超 FL 奖励（`100` plancks）与质押（`15,000` plancks）6–8 个数量级；`BlocksPerYear=5,256,000` 误按 6s 出块计算（实际 3s）；`AnomalyAuditTimeoutBlocks=1600 < 1805` 最大挑战周期；大量 Pallet 使用 `WeightInfo=()` 或测试默认配置。 |
| 03 | Runtime Compute & Prod Spec | [compute_governance.rs](chain/runtime/src/compute_governance.rs), [production-genesis-patch.json](chain/specs/production-genesis-patch.json) | Testnet (Gated) | `FixedSupplyFilter` 与创世账本全量校验严谨；但种子策略 `[1;32]`/`[2;32]` 未替换；`related_parties()` 漏掉 `unit.challenger` 利益回避；治理激活封禁 `Sudo` 后会使 `EnsureRoot` 的紧急暂停入口永久孤立。 |
| 04 | Pallet DPoS | [chain/pallets/dpos/src/lib.rs](chain/pallets/dpos/src/lib.rs) | Testnet-ready | `run_election` 立即覆盖 `ActiveDelegates` 导致与 `Session::validators()` 在 1.5–2 个 Session 内不一致并双倍递增 `ElectionRound`；`slash_offender` 不罚没委托人且不清退作恶节点；无最小委托额导致全局 `Delegations` 扫描可阻塞候选人退网。 |
| 05 | Pallet Task-Registry | [chain/pallets/task-registry/src/lib.rs](chain/pallets/task-registry/src/lib.rs) | Testnet-ready | 双阶段排空完结与数据集不可变承诺扎实；但被罚没至低于 `MinWorkerBond` 的 Worker 仍留在 `ActiveWorkers` 并被调度进不可变分片导致死锁；缺 `AggregatorUnbondGuard`；`auto_assign` 失败会残留已固定的审计策略；`WorkerDatasetCommitments` 完结后未清理。 |
| 06 | Pallet FL-PoW (承诺与抽样) | [chain/pallets/fl-pow/src/lib.rs](chain/pallets/fl-pow/src/lib.rs) | Testnet-ready | **[P0]** `commit_audit_reveal` 与投票共享截止块且仅校验 32B 非零摘要，末块或无包体提交可逃避 `MissedAuditReveals` 罚没并退回抵押品；`register_vrf_key` 依赖仅 Root 可建的 `WorkerRecord`；审计熵源仍为 3 区块哈希折叠。 |
| 07 | Pallet FL-PoW (投票与罚没) | [chain/pallets/fl-pow/src/lib.rs](chain/pallets/fl-pow/src/lib.rs#L2265-L3159) | Testnet-ready | 投票揭示无 `Abstain` 选项；`PendingAuditSelections` 按全局区块号限容 64，跨任务同块提交可触发 `TooManyPendingAudits` 且 `on_initialize` 峰值权重达 `~51 MiB` PoV；被抽中但完全不提交 commit 的验证者零惩罚；重试挑战未排除前序挑战者。 |
| 08 | Pallet Aggregation (状态机) | [chain/pallets/aggregation/src/lib.rs](chain/pallets/aggregation/src/lib.rs) | Testnet-ready | 分片状态机与 ADR-0057 空轮次跳过完整；但死分片关闭释放 Barrier 会导致诚实 Worker 被 `pallet-rewards` 误判 `MissingSketchOpening` 罚没；`fail_attempt` 重试与 `skip_empty_task_epoch` 绕过 `Paused` 开关；单个 `vector_len: None` 承诺可降级整分片跳过 Sketch 校验。 |
| 09 | Pallet Aggregation (阈值与证明) | [chain/pallets/aggregation/src/lib.rs](chain/pallets/aggregation/src/lib.rs#L2975-L3165) | Testnet-ready | **[P0]** `SelectiveOmission` / `SelectiveOmissionV3` 在 `FL_PROTOCOL_VERSION=13` 下永久不可达，且 `RoundAuditPending` 期间未禁止补交 Opening 存在诬陷诚实 Leader 隐患；ADR-0054 未实现；`submit_openings`/`attest_round` 权重严重低估。 |
| 10 | Pallet Rewards | [chain/pallets/rewards/src/lib.rs](chain/pallets/rewards/src/lib.rs) | Testnet-ready | 托管资金池偿付能力不变量与 `PendingSlashDebt` 严谨；但同 Epoch 参与 `>16` 个任务触发 `task_index_overflow` 可逃避 25%–30% Sketch 罚没；同时触发 `AuditFailure`(10%) 与 `PayloadInconsistency`(30%) 时按低档 10% 罚没；熔断期间延迟罚没仍会扣减冻结余额。 |
| 11 | Pallet Compute-Economics | [chain/pallets/compute-economics/src/lib.rs](chain/pallets/compute-economics/src/lib.rs) | Experimental | 8 资金池预算与比例分润无溢出；但 `DeliveryPeriods` 每年仅能封账一次且总 `(job, recipient)` 上限为 `MaxRecipients=64`，全年超 64 条分润记录即无法完整封账；`settle_delivery` 权重低估达 64 倍；`IssuanceLedger` 未接线。 |
| 12 | Pallet Compute-Governance | [chain/pallets/compute-governance/src/lib.rs](chain/pallets/compute-governance/src/lib.rs) | Testnet-ready | 紧急窗口 `Resume` 不清理 `EmergencyWindowCeiling`/`ActiveIncident` 导致后续独立事故无法走快速暂停；`AttestSession` 将非委员会收款人塞入 `MaxMembers=64` 的 `conflicts` 导致满员拒绝；`execute_with_preimage` 4 MiB WASM 升级权重严重低估。 |
| 13 | Pallet Compute-Settlement | [chain/pallets/compute-settlement/src/lib.rs](chain/pallets/compute-settlement/src/lib.rs) | Experimental | 角色同意（ADR-0066）与双签等价罚没清晰；但 `SuccessOnly` 子合约未约束 `arbitrate_by >= parent.arbitrate_by`，可导致子单死锁或费用逃逸；未校验 `beneficiary` 与 `verifier`/`arbitrator`/主权池地址冲突；无状态裁剪与基准权重。 |
| 14 | Chain Vendored Crates | [chain/vendor/](chain/vendor/README.md) | Testnet-ready | 9 个回移植 crate（Wasmtime 36.0.24、Hickory 0.26 等）；`sc-executor-wasmtime` 将非确定性 `wasm_relaxed_simd` 绑定在 `wasm_simd` 上；`libp2p-dns` 含 `.expect()` 崩溃点；未激活的 `litep2p/webrtc` 漏验 `identity_sig`。 |
| 15 | Privacy Crate (DP) | [privacy/src/dp/](privacy/src/dp/accountant.rs) | Partial | 仅含裁剪与 RDP 记账（无 CSPRNG 噪声采样器）；`log_sum_exp` 在极小采样率 `q <= 1e-8` 下发生浮点灾难性相消产生**负 RDP 增量**；`calibrate_gaussian_sigma` 对 `delta = -0.0` 返回 `NaN` 且在 `epsilon > 1.0` 时噪声不足；`alpha` 无上限可致 OOM。 |
| 16 | Privacy Crate (SecureAgg) | [privacy/src/secure_agg/](privacy/src/secure_agg/masking.rs) | Testnet-ready | X25519 低阶点拒绝与 V2 签名转录扎实；但全库未启用 `zeroize` 且密钥结构体派生 `Debug`/`Copy`；`shamir::reconstruct_secret` 仅插值前 `t` 份份额，恶意分发者掺入 1 份伪造签名份额可配合 `aggregator.py` 卡死整轮恢复；`start_index + i` 发行版溢出回绕。 |
| 17 | Privacy Python Bindings | [privacy/python/src/lib.rs](privacy/python/src/lib.rs) | Testnet-ready | VRF 与链上字节级一致；但 `py_verify_sr25519_vrf` 将内部错误映射为 `PyValueError` 导致被上游误判为 Worker `FAIL`；`count: usize` 无上限可触发 OOM `SIGABRT`；全程持 GIL 无 `py.detach`；测试仅 6 个用例。 |
| 18 | Protobuf & Wire Contracts | [proto/](proto/worker.proto), [fl/flchain_fl/proto/](fl/flchain_fl/proto/) | Testnet / Dead | `flchain.proto` 与 `worker.proto` 同步，而 `chain.proto`（8 RPC）与 `task.proto`（6 RPC）完全未实现；`ExchangeThresholdShares` 508 条×8192B 加上头部达 `4.19–4.36 MiB`，超出 4 MiB gRPC 默认上限；`SlashReason` 缺 `MissingAuditReveal`。 |
| 19 | Protocol Manifest & Vectors | [current-capabilities.json](protocol/current-capabilities.json), [check_protocol_manifest.py](scripts/check_protocol_manifest.py) | Testnet-ready | 自动提取器有效锁定了核心 FL 不变量；但完全未覆盖 `Compute*` 与 `Dpos` 调用布局，未扫描 `compute_governance.rs`，自扫描注释污染了 `"FLCHAIN-LOCAL-"` 域分隔符，且黄金向量仅覆盖 7 个算力签名域中的 2 个。 |
| 20 | Formal Verification (Lean4/TLA+) | [formal/lean/](formal/lean/FlchainFormal.lean), [Spec54.tla](formal/tla/Spec54.tla) | Testnet-grade | 319 个公理检查零 `sorry`；不仅证明了 Spec 54 修复，还**形式化证明了当前协议仍敞开的博弈反例**（无数据摘要截留、尾块哈希研磨、1–2 报告者中位数翻转、跨任务信号抵消）；此外发现链上熔断时仍允许延迟罚没，违背 `Spec54.tla` `FrozenWhileHalted`。 |

### 3.2 Wave 2：Python 核心联邦学习、PoTT、安全聚合、隐私与数据面（21–40）

| 编号 | 构件切片 | 核心路径 | 成熟度 | 关键现状与核心发现 |
|---|---|---|---|---|
| 21 | FL Packaging, CLI & Config | [fl/pyproject.toml](fl/pyproject.toml), [config.py](fl/flchain_fl/config.py), [deployment.py](fl/flchain_fl/deployment.py) | Partial | `uv.lock` 175 包全哈希锁定；但 `deployment.py` 仅支持 devnet（硬编码 `//Alice` 与明文 gRPC，IPv6 解析损坏）；多处未设 `FLCHAIN_DEPLOYMENT_MODE` 时回退 `"local"`；`VerificationConfig.profile` 仍默认已禁用的 `"v1_norm"`。 |
| 22 | Chain Client & Openings Pump | [chain_client.py](fl/flchain_fl/chain_client.py), [chain_openings.py](fl/flchain_fl/chain_openings.py) | Testnet-ready | 终局区块锚定读取扎实；但 `_submit_call` 仅回扫 64 块（小于 `era=128`），`_reconnect` 未与并发 RPC 共享锁，`_audit_vote_nonce` 在无私钥时回退公钥破坏承诺隐藏性，S6b 轮询未锁同一区块头且每次重复重建整棵 Merkle 树。 |
| 23 | Internal Substrate Layer | [fl/flchain_fl/_substrate/](fl/flchain_fl/_substrate/keypair.py) | Testnet-ready | **[P0]** `keypair.py:515` `encrypt_message` 默认参数在导入时生成固定 24B Nonce；`verify()` 回退 `<Bytes>` 包装削弱域分离；WebSocket 消息队列无界、重连不关旧句柄，`init_runtime` 在拉取成功前提前污染缓存。 |
| 24 | Encoding, Receipts & Bindings | [_encoding.py](fl/flchain_fl/_encoding.py), [receipts.py](fl/flchain_fl/receipts.py), [update_binding.py](fl/flchain_fl/update_binding.py) | Testnet-ready | **[P0]** 收据版本锁在 `8`/`{6,7,8}` 与链上 v13 死锁；`worker_registration_digest` 未绑定 `genesis_hash`/`task_id`/聚合器身份；`ReceiptStore` 遇单行撕裂日志即永久停止压缩裁剪。 |
| 25 | FL Worker & Admission | [worker.py](fl/flchain_fl/worker.py), [training_admission.py](fl/flchain_fl/training_admission.py) | Testnet-ready | **[P0]** `worker.py:8215-8231` 在全局模型校验前提前赋值 `registered_epoch = epoch`，校验失败重试时直接在旧权重上训练导致 PoTT 被罚没，且未解除 `round_watchdog`；生产模式下仍接受 `FLCHAIN_ALLOW_INSECURE_GRPC=1` 与 `FLCHAIN_ALLOW_SIMPLE_AGG=1`。 |
| 26 | FL Aggregator, State & Leader | [aggregator.py](fl/flchain_fl/aggregator.py), [aggregator_round_state.py](fl/flchain_fl/aggregator_round_state.py), [leader.py](fl/flchain_fl/leader.py) | Testnet / Partial | SQLite 状态表按 `(task_id, epoch)` 建键缺少 `shard_index`，多分片状态互相串扰且放弃轮次硬编码分片 `0`；重试轮次会被旧 attempt 残留行触发 `_round_state_fault`；全局 `self._lock` 内执行 `deepcopy` 与密码学恢复；`StreamGradientChunks` 验签前即可挤占合法会话。 |
| 27 | FL Verifier, Committee & Watchdog | [verifier.py](fl/flchain_fl/verifier.py), [audit_committee.py](fl/flchain_fl/audit_committee.py), [round_watchdog.py](fl/flchain_fl/round_watchdog.py) | Testnet / Partial | 双重 SCALE 投票日志健全；但 `DpEnvelopeEvaluator` 将承诺缺字段异常误判为 Worker `FAIL`；`_pending` 从不清理消失的审计直至触及 2 MiB 上限锁死状态保存；`_peek_reveal` 默认 `"local"`；全仓**无任何自动化欺诈挑战触发器**（`challenge_audit_verdict`/`submit_round_challenge` 零调用）。 |
| 28 | PoTT, Step Reexec & Audit | [pott.py](fl/flchain_fl/pott.py), [step_reexec.py](fl/flchain_fl/step_reexec.py), [transcript_audit.py](fl/flchain_fl/transcript_audit.py) | Testnet (SGD) | PoTT v4 + SGD 动量连续性与分支平局重放扎实；**AdamW 审计完全未实现**；复用的 `PottSession` 未清空 `RoundStateStore._steps`，步数缩减时会打开上一轮尾部状态导致误判 `FAIL`；`hyper_hash` 采用 `2^-16` 定点量化导致 `lr=1e-6`、`7e-6` 与 `0.0` 哈希碰撞。 |
| 29 | Audit Reveal v5 & Stores | [audit_reveal_v5.py](fl/flchain_fl/audit_reveal_v5.py), [audit_object_store.py](fl/flchain_fl/audit_object_store.py), [audit_object_store_gcs.py](fl/flchain_fl/audit_object_store_gcs.py) | Testnet-ready | 链上锚定揭示 v5 闭环清晰；但 S3 与 GCS 客户端均未配置连接/读取超时与重试上限；回读校验未绑定 `VersionId`/`generation`；单个 64 MiB 信封被重复序列化 3–4 次易致 512 MiB 内存峰值。 |
| 30 | SecureAgg & Threshold v6 | [secure_agg.py](fl/flchain_fl/secure_agg.py), [threshold_unmask.py](fl/flchain_fl/threshold_unmask.py), [threshold_unmask_relay_state.py](fl/flchain_fl/threshold_unmask_relay_state.py) | Testnet-ready | X25519 + ChaCha20-Poly1305 双秘密机制健全；但在 `MAX_COHORT_SIZE=255` 时单轮产生 129,540 个信封（JSON >170 MiB），直接突破 `DEFAULT_MAX_RELAY_STATE_BYTES=128 MiB` 硬上限；`prune_rounds_through_epoch` 未按 `task_id` 隔离，会误删其他任务未结算状态；域标签在二进制与 JSON 编码间复用。 |
| 31 | Python DP & DP Audit | [dp.py](fl/flchain_fl/dp.py), [dp_audit.py](fl/flchain_fl/dp_audit.py) | Bookkeeping Only | **真正的逐样本 DP-SGD（`attach_dp_to_model`）在业务代码中零调用**（且默认 `secure_mode=False`），Worker 仅对公开标量范数加噪；链上 `dp_budget.rs` 的 zCDP 公式在 `σ=0.8, k=50` 等参数下实际上**低估**了 Python RDP 消耗（81.48 vs 88.95）。 |
| 32 | Trainer, Pretraining & Profile | [trainer.py](fl/flchain_fl/trainer.py), [pretraining.py](fl/flchain_fl/pretraining.py), [loss_eval.py](fl/flchain_fl/loss_eval.py), [runtime_profile.py](fl/flchain_fl/runtime_profile.py) | Testnet (CPU) | CUDA Profile 强制要求的 `CUBLAS_WORKSPACE_CONFIG=:4096:8` 被 `check_prod_spec.py` 拒绝；`pretraining.py` 的 `byte-lm-local-v1` 被 `runtime_profile.py` 拒绝；`loss_eval.py` 在 LoRA 评估时未关闭配置 Dropout 且未锁定 HuggingFace `revision`。 |
| 33 | Model Zoo, Sharding & Global | [model_zoo.py](fl/flchain_fl/model_zoo.py), [model_sharding.py](fl/flchain_fl/model_sharding.py), [global_model.py](fl/flchain_fl/global_model.py) | Testnet / Mixed | `global_model.py:86-95` 在遇到 ADR-0057 空轮次跳过（无 `epoch-1` 记录）时会将全局权重**静默归零**；多分片拼接未校验重叠窗口与重复分片；`model_zoo.py` 解压 MNIST IDX 缺少 gzip 炸弹上限。 |
| 34 | Vector Agg, Compression & Sketch | [vector_agg.py](fl/flchain_fl/vector_agg.py), [gradient_quantizer.py](fl/flchain_fl/gradient_quantizer.py), [sketch.py](fl/flchain_fl/sketch.py) | Testnet-ready | 量化配置与链上 `binding.rs` 允许 `i128`，但 `secure_agg.py`、`vector_agg.py` 与 Protobuf 截断在 `i64`（`2^64`），溢出时导致诚实聚合触发 `sketch_mismatches`；`aggregator.py` 多处调用未模回绕的 `aggregate_sketches`。 |
| 35 | Payload v4, Transport & Data | [payload_manifest.py](fl/flchain_fl/payload_manifest.py), [prepared_payload.py](fl/flchain_fl/prepared_payload.py), [weight_transport.py](fl/flchain_fl/weight_transport.py), [data_loader.py](fl/flchain_fl/data_loader.py) | Testnet / Exp | `prepared_payload.py:1269` 误用跟随软链的 `os.path.exists`；`weight_transport.py` 编码用默认 2 MiB Zstd 窗口而解码限死 64 KiB，大于 64 KiB 的模型自解码会失败；Merkle 证明按块 O(N²) 重复建树；`data_loader.py` 无内存快照防篡改绑定。 |
| 36 | DA, Checkpoints & Storage | [da_manifest.py](fl/flchain_fl/da_manifest.py), [object_store.py](fl/flchain_fl/object_store.py), [ipfs_client.py](fl/flchain_fl/ipfs_client.py), [storage_health.py](fl/flchain_fl/storage_health.py) | Testnet / Partial | `ipfs_client.py` 初始化失败静默降级至 `/tmp/flchain_checkpoints` 且健康检查仍报健康；`FLCHAIN_S3_ENDPOINT` 与 `VERIFIER_DA_URL` 缺少协议/SSRF 过滤与流式读取大小限制；检查点大小上限在三处不一致（512/100/64 MiB）。 |
| 37 | Settlement, Local FL & Soak | [settlement.py](fl/flchain_fl/settlement.py), [federated_local.py](fl/flchain_fl/federated_local.py), [soak.py](fl/flchain_fl/soak.py), [ops_report.py](fl/flchain_fl/ops_report.py) | Partial | **[P0]** `ops_report.py` 缺少 `aggregator.py:3608,3655` 调用的两个计数器导致运行期 `ValueError`；`is_epoch_settled` 吞掉异常返回 `False` 可触发 1024 笔付费空交易；`soak.py` 仅比对首尾块高并吞掉斜杠查询错误。 |
| 38 | FL Tests 1 (Worker/Verifier/PoTT) | `fl/tests/test_worker*.py`, `test_verifier*.py`, `test_pott*.py` (21 文件, 480 测试) | Unit-strong | 单元覆盖厚实，但大量用 `sha512` 替身绕过真实 sr25519、用 `__new__` 绕过生产初始化，且放行了种子策略 `0x01*32` 在 `production` 模式下的预检。 |
| 39 | FL Tests 2 (Crypto/DP/Vectors) | `fl/tests/test_threshold_*.py`, `test_dp*.py`, `fl/tests/vectors/` (16 文件) | Unit-strong | **gRPC 真实掉线恢复（`PAIRWISE_DH_SK` 重构）在集成测试中为零覆盖**（`dropped=set()`）；`test_threshold_unmask.py` 仍在测已废弃的 v1 接口；Payload v4/v5 与阈值转录缺 Rust 侧黄金向量对测。 |
| 40 | FL Tests 3 (Integration/Chaos) | `fl/tests/test_v2_*.py`, `test_s6b_*.py`, `test_e2e.py`, `test_grpc_*.py` (17 文件) | Harness-only | **全套 pytest 无任何用例连接真实 Substrate 节点**（全部基于 `InMemoryChainClient`）；`test_grpc_fuzz.py` 漏测全部 4 个 `ThresholdUnmask` RPC；`InMemoryChainClient` 掩盖了链上 `RoundExcluded` 删除导致的 S6b 语义漂移。 |

### 3.3 Wave 3：原生算力市场、分布式 DDP/CUDA 执行与通用因果大模型（41–60）

| 编号 | 构件切片 | 核心路径 | 成熟度 | 关键现状与核心发现 |
|---|---|---|---|---|
| 41 | Compute Control & Admission | [compute/admission.py](fl/flchain_fl/compute/admission.py), [compute/control.py](fl/flchain_fl/compute/control.py) | Experimental | `receive_admission()` 无租约围栏且未校验 `reservation_id` 派生，注入高 `generation`（`2^32-1`）即可永久锁死 `authorize_unit()`；`refresh()` 漏验 `image_digest`/`input_manifest_hash` 且在链头停滞时将缓存有效期放大至 2 倍。 |
| 42 | Compute Inventory, Job & Metrics | [compute/inventory.py](fl/flchain_fl/compute/inventory.py), [inventory_probe.py](fl/flchain_fl/compute/inventory_probe.py), [metrics.py](fl/flchain_fl/compute/metrics.py) | Experimental | 硬件探测调用裸 `"nvidia-smi"`（无 TPM/TEE 远程证明、无空闲显存/MIG 检查）；活跃租约期间禁止刷新节点测量时间戳导致长任务超时失效；`spec_hash` 直接对 JSON 哈希无域分隔符。 |
| 43 | Compute Scheduler & Service | [compute/scheduler.py](fl/flchain_fl/compute/scheduler.py), [compute/service.py](fl/flchain_fl/compute/service.py) | Testnet (Single) | `WorkerLoop` 在执行/验证/签名全流程中从不续租 `coordinator` 锁；`_check_intent_scope` 对缺失字段静默放行；`run_forever` 无异常捕获与退避，单次数据库抖动即杀死守护进程。 |
| 44 | Compute PostgreSQL Layer | [compute/postgres.py](fl/flchain_fl/compute/postgres.py), [postgres_schema.sql](fl/flchain_fl/compute/postgres_schema.sql) | Prototype | 单连接无连接池、无重连/超时，使用全库硬编码 `pg_advisory_xact_lock(731427891)` 串行化所有写事务；`PostgreSQLFenceReader` 以 **20Hz 频率每次新建 PG 连接**（连接耗尽 DoS）；`postgres_schema.sql` 与运行期 `ALTER TABLE` 漂移。 |
| 45 | Compute API, RPC & Protocol | [compute_api.py](fl/flchain_fl/compute_api.py), [compute_rpc.py](fl/flchain_fl/compute_rpc.py), [compute_protocol.py](fl/flchain_fl/compute_protocol.py) | Exp / Testnet | **[P0]** `POST /v1/receipts` 在验签前按 `receipt_id` 写入幂等日志，单次伪造签名请求即可永久 `409` 阻断合法重试；`configured_api` 漏调 `enable_read_reconnect`；单线程阻塞式 `HTTPServer(backlog=8)` 易受慢速连接 DoS；WSGI 直透 `HTTP_TLS_PEER_SHA256`。 |
| 46 | Compute Chain & Receipt Signer | [compute_chain.py](fl/flchain_fl/compute_chain.py), [compute_receipt_signer.py](fl/flchain_fl/compute_receipt_signer.py) | Testnet Pilot | SQLite WAL 签名防重放有效；但 `sign()` 在 `BEGIN IMMEDIATE` 写锁内调用两次 `_authorize()`（包含网络 RPC 与重放验证）；`ROLLBACK` 未检查 `in_transaction`；私钥常驻进程内存无独立签名隔离。 |
| 47 | Cluster PKI, Artifacts & Store | [compute_cluster_pki.py](fl/flchain_fl/compute_cluster_pki.py), [compute_artifact_transport.py](fl/flchain_fl/compute_artifact_transport.py), [compute_checkpoint_store.py](fl/flchain_fl/compute_checkpoint_store.py) | Experimental | 开发级明文 CA 私钥，无 CRL/OCSP/吊销轮换；`ArtifactHTTPServer` 将 64 MiB×16 槽位全量缓存在内存且无请求总超时；24h 令牌签发后不随链上租约失效吊销；`obligations=()` 工件永久泄漏无法回收。 |
| 48 | OCI Executor & 13M CUDA Ref | [compute_executor.py](fl/flchain_fl/compute_executor.py), [compute_workloads.py](fl/flchain_fl/compute_workloads.py), [compute_cuda_reference.py](fl/flchain_fl/compute_cuda_reference.py) | Testnet Pilot | `seccomp` 子串检查误放行 `profile=unconfined`；`_cancel_name` 在持 `_launch_lock` 时重入 `flock` 必败；`verify_builtin_output` 读 `result.json`/`torch.load` 缺大小与 zip 炸弹限制；CUDA 参考重放仅支持单卡 `sm86` + `2.10.0+cu128` 且浮点 `timeout` 参数会导致子进程 `int()` 崩溃。 |
| 49 | Distributed DDP/Gloo & Gang | [compute_distributed.py](fl/flchain_fl/compute_distributed.py), [compute_gang_transport.py](fl/flchain_fl/compute_gang_transport.py), [compute_service_gang.py](fl/flchain_fl/compute_service_gang.py) | 2-Host CPU Only | **高危安全面**：`torch.distributed` `TCPStore`/Gloo/NCCL 无会话认证且调用 `gather_object`/`all_gather_object`（明文网络 **pickle 反序列化 RCE**）；`GangNodeAPI` 状态更新存在解锁后 TOCTOU 覆盖竞态；长任务期间不续租协调器锁。 |
| 50 | Remote Worker & OCI Service | [compute_remote.py](fl/flchain_fl/compute_remote.py), [compute_remote_worker.py](fl/flchain_fl/compute_remote_worker.py), [compute_service_oci.py](fl/flchain_fl/compute_service_oci.py) | Experimental | `heartbeat()` 单次失败即自取消、泄漏 SQLite 连接并可无条件把 `uploaded` 覆盖回 `cancelling`；`configured_worker` 漏开 `enable_read_reconnect`；`_write_once` 60s 后盲目重广播交易。 |
| 51 | Compute & DDP Verifiers | [compute_verification.py](fl/flchain_fl/compute_verification.py), [compute_training_verifier.py](fl/flchain_fl/compute_training_verifier.py), [compute_ddp_verifier.py](fl/flchain_fl/compute_ddp_verifier.py) | Fixed-Fixture | `compute_service_oci.py:885` 将声明的 `binding.spec.image_digest` 直接作为实测镜像摘要传入验证器，使镜像测量形同虚设；验证子进程未加 `python -I` 与最小环境变量隔离；无 GPU DDP 重放验证器。 |
| 52 | General Model & GPU Service | [compute_general_model.py](fl/flchain_fl/compute_general_model.py), [compute_general_gang.py](fl/flchain_fl/compute_general_gang.py), [compute_general_gpu_service.py](fl/flchain_fl/compute_general_gpu_service.py) | Local-Dev Only | `compute_general_gang.py` 每次尝试新建独立 `gang.sqlite` 使跨尝试世代锁失效，且磁盘满写 `failure.json` 抛异常会跳过 `_terminate_group` 泄漏 GPU 进程；`GPUReferenceStore` 非原子写文件，崩溃后重试永久报 `FileExistsError`。 |
| 53 | General LM Core & Shards | [general_lm.py](fl/flchain_fl/general_lm.py), [general_lm_capacity.py](fl/flchain_fl/general_lm_capacity.py), [general_lm_shards.py](fl/flchain_fl/general_lm_shards.py), [general_lm_launch.py](fl/flchain_fl/general_lm_launch.py) | Experimental | `paid_eligible=False` 护栏有效；但 `general_lm.py` 漏设 `cudnn.deterministic=True`，`general_lm_launch.py` `.resolve()` 绕过软链检查，`general_lm_shards.py` 将优化器状态留在 GPU 且原地恢复无回滚。 |
| 54 | General LM Exchange & Settle | [general_lm_checkpoint.py](fl/flchain_fl/general_lm_checkpoint.py), [general_lm_exchange.py](fl/flchain_fl/general_lm_exchange.py), [general_lm_verifier.py](fl/flchain_fl/general_lm_verifier.py), [general_lm_settlement.py](fl/flchain_fl/general_lm_settlement.py) | Local-Dev Only | `receipt_intent()` + `journal.sign()` 触发 **3 次完整 `torchrun` 重放**（其中 2 次在 SQLite `BEGIN IMMEDIATE` 写锁内，耗时可达 240s > 30s 超时）；`exchange_files` 将 256 MiB 分片一次性读入内存；重放要求 `device_name` 字符串完全一致，不支持异构 GPU 验证。 |
| 55 | Compute Tests 1 (API/PKI/Chain) | `fl/tests/test_compute_api.py`, `test_compute_chain.py`, `test_compute_receipt_signer*.py` (14 文件) | Unit / Mocked | `test_compute_auth_hardening.py` 缺失；`Settlement.is_customer` 在测试中恒返回 `True`；8 个 Postgres 测试在无 `COMPUTE_TEST_POSTGRES_DSN` 时静默跳过；`compute_chain.py` 19 个方法中 6 个未测。 |
| 56 | Compute Tests 2 (Remote/OCI) | `fl/tests/test_compute_distributed.py`, `test_compute_remote*.py`, `test_compute_service_*.py` (15 文件) | Localhost Only | Docker/GPU/链全部被 Mock 或跳过；故障矩阵使用无持久日志的假签名器；`test_compute_distributed.py` 部分用例缺少 `importorskip("torch")` 且污染工作目录。 |
| 57 | Compute Tests 3 (Replay/CUDA) | `fl/tests/test_compute_training_verifier.py`, `test_compute_ddp_verifier.py`, `test_compute_cuda_reference.py` (7 文件) | CPU Loopback | Mock `Popen` 掩盖了 `compute_cuda_reference.py` 浮点超时崩溃 Bug；验证测试直接调私有 `_verify()` 绕过了子进程 `RLIMIT_*` 与线程限制。 |
| 58 | General LM & WAN Tests | `fl/tests/test_general_lm*.py`, `test_wan_acceptance_bridge.py`, `test_gpu_runtime_profile.py` (8 文件) | Mock / CPU | `test_compute_general_model.py:324` 仍硬编码旧 `expected_spec_version: 51`；FSDP 仅在 CPU 上跑线性玩具层；WAN 测试仅在 `127.0.0.1` 切分单个 256 KiB 文件；模块级导入耦合曾导致 `torchrun` 子进程崩溃。 |
| 59 | Economic, Property & Model Tests | `fl/tests/test_properties.py`, `test_sim_incentives.py`, `test_model_*.py`, `test_trainer.py` (10 文件) | Sparse / Mixed | `test_benchmark.py` 缺失；属性测试开启 `FLCHAIN_ALLOW_SIMPLE_AGG=1` 未测真实 DH 掩码；文件顶层 `importorskip("torch")` 连带跳过了纯 Python 描述符测试。 |
| 60 | Protocol & Economic Simulations | [simulation/](simulation/sim_incentives.py) (7 文件) | Stale / Retired | **严重滞后于 Spec 54**：`sim_incentives.py` 仍模拟已退役的 Shapley 分润池与低于 `MinWorkerBond` 的初始质押；`sim_secagg_overhead.py` 仍引用已删除的 VSS 单掩码；`analysis.ipynb` 在 `n=10` 报 `TypeError`；白皮书脚本把 91 个漏网拜占庭更新计入“诚实更新接受数”。 |

### 3.4 Wave 4：CI/CD、Docker、云端 IaC、运维校准脚本与实验工具链（61–80）

| 编号 | 构件切片 | 核心路径 | 成熟度 | 关键现状与核心发现 |
|---|---|---|---|---|
| 61 | GitHub Actions CI, Smoke & Lean | [.github/workflows/ci.yml](.github/workflows/ci.yml), [smoke.yml](.github/workflows/smoke.yml), [storage-and-lean.yml](.github/workflows/storage-and-lean.yml) | Testnet-ready | Action 全部 40 位 SHA 固定，Lean 4 + TLC 强制门禁；但 `ci.yml` 漏设最小只读 `permissions` 与 `persist-credentials: false`，`cargo`/`maturin` 未加 `--locked`，禁用了 `shellcheck`，且 Postgres/S3/GCS/LoRA/Docker-live/GPU/try-runtime 在 CI 中均未执行。 |
| 62 | Release, Images & Wheels CI | [release.yml](.github/workflows/release.yml), [images.yml](.github/workflows/images.yml), [wheels.yml](.github/workflows/wheels.yml) | Partial | **无任何 Cosign / SLSA / GPG 签名验证**；失败回滚仅删 GitHub Draft Release 却遗留已推送的 GHCR `v*` 镜像标签；Linux PyO3 Wheel 未加 `--manylinux`（绑定 glibc 2.39）且版本号仍为 `0.1.0`（主包 `0.5.0`）。 |
| 63 | Core FL Docker & Compose | [docker/Dockerfile.node](docker/Dockerfile.node), [entrypoint-node.sh](docker/entrypoint-node.sh), [docker-compose.yml](docker/docker-compose.yml) | Testnet (Local) | 基础镜像零 `@sha256:` 固定；`entrypoint-node.sh` 未引用的 `FLCHAIN_NODE_EXTRA_ARGS` 存在分词注入且漏拦 `--rpc-cors all`/`--dev`；`docker-compose.yml` 中 `aggregator` 漏传 `FLCHAIN_DEPLOYMENT_MODE` 导致静默回退 `"local"` 且 `FLCHAIN_POTT:-0` 默认关闭。 |
| 64 | Compute & GPU Docker & Locks | [Dockerfile.compute](docker/Dockerfile.compute), [Dockerfile.general-gpu](docker/Dockerfile.general-gpu), [Dockerfile.general-operator](docker/Dockerfile.general-operator) | Partial | 3 份 lockfile 100% SHA256 锁定；但 `Dockerfile.general-operator` 全程 `USER root` 且漏拷 `flchain_fl`；`Dockerfile.general-gpu` 在 CUDA `2.10.0+cu128` 之上混装 CPU lockfile 且未跑 `pip check`；`general-service.lock` 无 `.in` 源文件且混入 `ruff`。 |
| 65 | Observability & Dashboards | [prometheus.yml](docker/prometheus.yml), [grafana-dashboard.json](docker/grafana-dashboard.json), [monitor.py](scripts/monitor.py), [dashboard.html](scripts/dashboard.html) | Partial | `dashboard.html` 多处 `innerHTML`/SVG 未转义拼接链上账户与错误文本（**DOM XSS**）；`prometheus.yml` **零告警规则**；Grafana 面板引用 4 个不存在的指标且缺少偿付能力与算力市场面板；`/readyz` 恒返 `200`。 |
| 66 | Cloud IaC (S3 & GCS Reveal) | [audit-reveal-gcs-base.tf.json](scripts/audit-reveal-gcs-base.tf.json), [audit-reveal-s3-cloudformation.json](scripts/audit-reveal-s3-cloudformation.json), `check_audit_reveal_*.py` | Testnet-ready | WORM 锁定与读写角色分离设计良好；但 GCS 自定义 IAM `role_id` 在 `northamerica-northeast1` 等区域达 **65 字符**（超出 GCP 64 字符上限导致部署失败）；`check_audit_reveal_s3.py` 未拒绝额外 `Allow` 语句且未检查 KMS Key Policy；缺少 `accept_audit_reveal_s3.py` 与真实云端证据。 |
| 67 | Prod Spec & Security Gates | [check_prod_spec.py](scripts/check_prod_spec.py), [security_audit.py](scripts/security_audit.py), [validate_deployment_env.py](scripts/validate_deployment_env.py) | Mixed | **[P0]** `security_audit.py` 因 `TEXT_SUFFIXES` 过滤跳过了全部 8 个 `Dockerfile.*` 与 9/11 个 Compose 文件；`validate_deployment_env.py` 解析 `.env` 保留行尾 `# 注释`（`CHAIN_ALLOW_DEV_KEYS=1 # x` 可绕过检查）；`check_prod_spec.py` 未检查 `chainType=="Live"` 与 GRANDPA ed25519 开发密钥。 |
| 68 | Packaging & Image Verify Scripts | [release.sh](scripts/release.sh), [release-assets.sh](scripts/lib/release-assets.sh), [check_distribution.py](scripts/check_distribution.py), [verify_public_images.py](scripts/verify_public_images.py) | Testnet-ready | **[P0]** `release-assets.sh:166,526,544` 在 `|| exit $?` 中调用下载函数抑制了 `set -e`，导致非 HTTPS URL 检查失败后仍继续调用 `urlopen` 下载；`native_python_lock.py` 未校验包名/域名；`check_python_runtime.py` 将 `+cu*` CUDA 版 Torch 误判为 `cpu_only:true`。 |
| 69 | Operator Loops & Faucet | [auditor_settle_loop.py](scripts/auditor_settle_loop.py), [leader_loop.py](scripts/leader_loop.py), [verifier_loop.py](scripts/verifier_loop.py), [faucet.py](scripts/faucet.py) | Partial | `run_worker.sh:72` 默认把 `CHAIN_SIGNER_URI` 赋给 `CHAIN_SUDO_URI`；`verifier_loop.py` 未调 `normalize_deployment_mode` 且漏传 LoRA 环境变量；`leader_loop.py`/`verifier_loop.py` 内部捕获异常使外层重连逻辑失效；`faucet.py` 允许无鉴权 `GET /drip` 且吞掉 `ImportError` 跳过密钥校验。 |
| 70 | Local Testnet, Smoke & Soak | [three_daemon_smoke.sh](scripts/three_daemon_smoke.sh), [local_testnet.sh](scripts/local_testnet.sh), [phase4_chaos.py](scripts/phase4_chaos.py), [soak_check.py](scripts/soak_check.py) | Partial | CI 核心烟雾测试 `three_daemon_smoke.sh` **未开启 `VERIFIER_POTT=1`**（未测试验证者步级重放）且仅跑单节点 `--dev`；`phase4_chaos.py` 仍在测旧版内存标量 DH，完全未测链、V2Sketch、PoTT 与阈值 v6。 |
| 71 | Testnet Acceptance & Rehearsal | [testnet_validator_acceptance.py](scripts/testnet_validator_acceptance.py), [testnet_release_preflight.py](scripts/testnet_release_preflight.py), [testnet_governance_rehearsal.py](scripts/testnet_governance_rehearsal.py) | Consensus Only | 治理演练仅覆盖 6 条轨道中的 2 条和 16 种动作中的 3 种（未演练 `HaltRewards`/`ResumeRewards`、`AdoptSupplyFreeze`、代码升级与 `Balances.force_*` 拦截）；验证者验收未校验 `spec_version`、不等权 GRANDPA 权重及多观察者分叉连续性。 |
| 72 | PoTT & Fleet Calibration Scripts | [calibrate_audit_epsilon.py](scripts/calibrate_audit_epsilon.py), [fleet_calibration.sh](scripts/gcp/fleet_calibration.sh), [verify_13m_cuda_baseline.sh](scripts/verify_13m_cuda_baseline.sh) | Pre-production | Clopper-Pearson + Bonferroni 统计框架严谨；但同样漏掉 `CUBLAS_WORKSPACE_CONFIG` 阻断 CUDA 校准，未强制校准分片完整性，`fleet_calibration.sh` 存在未引用变量远程命令注入隐患及跨可用区 CPU 型号分层碰撞。 |
| 73 | Compute & Gang Smoke Scripts | [compute_gang_preflight.py](scripts/compute_gang_preflight.py), [compute_cluster_smoke.py](scripts/compute_cluster_smoke.py), [build_compute_cpu_image.py](scripts/build_compute_cpu_image.py) | Dev Harness | `compute_gang_preflight.py` 允许 `-` 开头的 `user@host`（SSH `ProxyCommand` 选项注入）；镜像构建脚本未被 CI 调用且未固定 `--platform linux/amd64`；烟雾脚本将基础设施错误统一报 `FAIL`。 |
| 74 | General GPU & WAN Scripts | [general_gpu_service_deploy.py](scripts/general_gpu_service_deploy.py), [general_lm_chain_smoke.py](scripts/general_lm_chain_smoke.py), [general_lm_sign_once.py](scripts/general_lm_sign_once.py), [general_lm_wan_transfer.py](scripts/general_lm_wan_transfer.py) | Experimental | 部署生成脚本在每台 GPU 节点目录签发 `"intruder"` 证书并明文写入高权限 PG DSN（同目录含根 CA 私钥）；`startswith("ws://127.0.0.1:")` 可被 `ws://127.0.0.1:1@evil/` 绕过；断言失败被 `except BaseException` 掩盖为 `INCONCLUSIVE`。 |
| 75 | Benchmark, Tables & Bootstrap | [benchmark_weights.sh](scripts/benchmark_weights.sh), [make_whitepaper_tables.py](scripts/make_whitepaper_tables.py), [fetch_mnist.py](scripts/fetch_mnist.py), [setup.sh](scripts/setup.sh) | Partial | Runtime `define_benchmarks!` 漏注册 `TaskRegistry`/`Rewards`/`Compute*`；`fetch_mnist.py` 无 SHA256 校验且允许 `http://`/`file://`；`setup.sh`/`setup.ps1` 安装 CPU Torch 无哈希校验；`make_whitepaper_tables.py` 存在未转义 `_` 与旧标题。 |
| 76 | PoTT Audit Campaign & Reports | [experiments/audit_campaign/](experiments/audit_campaign/run.py), [reports/audit_campaign_v1/](reports/audit_campaign_v1/README.md) | L0 Historical | 锁定在旧 `spec_version=39`/`FL=6`/`m=3`（单台 macOS arm64 CPU，`dp_sigma=0`）；实测揭示 PoTT 记录开销为裸训练的 **58.7 倍**（单轮 315 MB 临时状态）；`replay.py` 漏传字段跳过了 ADR-0045 更新绑定校验；CI 未加 `--check` 运行 `summarize.py`。 |
| 77 | Dual-GPU Acceptance Harness | [experiments/dual_gpu_acceptance/](experiments/dual_gpu_acceptance/guard.py) | Experimental | Vast.ai 计费看门狗 `guard.py` 遇单次空 `/instances/` 响应即误判已销毁退出，或遇字段缺失抛未捕获异常退出导致付费实例失控计费；`build_bundle.py` 漏打包 `compute/`、`proto/`、`_substrate/` 子包。 |
| 78 | GPU Rental & WAN Harnesses | [experiments/general_gpu_service/](experiments/general_gpu_service/rental.py), [experiments/network_acceptance/](experiments/network_acceptance/run_nat.sh) | Experimental | `rental.py` 单个实例删除失败即中断循环遗漏其余到期 GPU；`bootstrap_vm.sh` 未校验 GPG 指纹；`run_nat.sh` 在同一 `/16` 二层网桥模拟，并非真实跨运营商 CGNAT/丢包抖动环境。 |
| 79 | Replay Overflow & Ops Tests | [experiments/replay_overflow/](experiments/replay_overflow/run.py), `fl/tests/test_deployment*.py`, `test_faucet.py` (24 文件) | Partial | `replay_overflow/test_harness.py` 未接入 CI 且匹配已废弃错误文案；`test_faucet.py` 未测 HTTP Handler；`test_deployment_security.py` 仅做文本子串匹配而非 `docker compose config` 渲染检查。 |
| 80 | Live Workspace & Toolchain | 工作区实测与环境探针 | Verified Live | 4 项只读校验通过（严格 `check_prod_spec.py` 如预期阻断种子策略）；当前开发机缺 `protoc` 与 Python 虚拟环境依赖（`torch`、`scalecodec`、`flchain_privacy`、`grpcio`）。 |

### 3.5 Wave 5：顶层治理、安全文档、数学审查、ADR 0032–0089、证据包与白皮书（81–100）

| 编号 | 构件切片 | 核心路径 | 成熟度 | 关键现状与核心发现 |
|---|---|---|---|---|
| 81 | Top-Level Governance & Entry | [README.md](README.md), [ROADMAP.md](ROADMAP.md), [AGENTS.md](AGENTS.md), [CLAUDE.md](CLAUDE.md) | Mixed | `README.md`/`ROADMAP.md` 对 `v0.5.0` 无奖励预演定位诚实；但 `CLAUDE.md` 严重过时（`m=3`、S6b 延后、宣称不存在的 EVM/DeepSpeed/Megatron/K8s）；`CITATION.cff`/`GOVERNANCE.md` 漏标 `chain/node/` 的 `GPL-3.0-or-later` 双许可；单维护者托管。 |
| 82 | Security & Threat Posture Docs | [SECURITY.md](SECURITY.md), [THREAT_MODEL.md](docs/THREAT_MODEL.md), [FLPOW_SECURITY.md](docs/FLPOW_SECURITY.md), [CRYPTO_AUDIT_SCOPE.md](docs/CRYPTO_AUDIT_SCOPE.md) | Stale Sections | 明确声明尚未经第三方密码学审计；`THREAT_MODEL.md` 与 `FLPOW_SECURITY.md` 仍将 S6b 个体剔除描述为现行机制（实际 Spec 52 已改为整轮证据门控中止），多处混用 `m=3`/spec 46-48，`CRYPTO_AUDIT_SCOPE.md` 漏列 PoTT/阈值 v6/算力 Pallet。 |
| 83 | Core Protocol, Consensus & Compat | [ARCHITECTURE.md](docs/ARCHITECTURE.md), [CONSENSUS.md](docs/CONSENSUS.md), [COMPAT.md](docs/COMPAT.md), [V2_DESIGN.md](docs/V2_DESIGN.md) | Tables Synced / Prose Stale | 自动生成表与 Spec 54 一致，但正文仍写 `FL_PROTOCOL_VERSION=3`、`m=3`、`MissedAuditRevealSlashBps=500`、错误描述 DPoS 选举公式及保留 VSS/Shapley 叙述；聚合器去中心化中的链上端点发现默认关闭（`FLCHAIN_ENDPOINT_FROM_CHAIN=0`）。 |
| 84 | Privacy, Tokenomics & Scaling | [PRIVACY.md](docs/PRIVACY.md), [TOKENOMICS.md](docs/TOKENOMICS.md), [SCALING.md](docs/SCALING.md), [API.md](docs/API.md) | Prose Stale | `PRIVACY.md`/`TOKENOMICS.md` 仍按 `m=3`、`15%` 罚没撰写；`SCALING.md` 宣称 `~100` Worker（实际链上限 `64`、CRT 槽位 `48`）；`API.md` 漏列 3 个核心 `worker.proto` RPC 且误称 manifest 已锁定揭示摘要。 |
| 85 | Prod Readiness, Release & Soak | [PRODUCTION_READINESS.md](docs/PRODUCTION_READINESS.md), [DEPLOYMENT.md](docs/DEPLOYMENT.md), [SOAK_M1_RESULTS.md](docs/SOAK_M1_RESULTS.md) | Honest Gatekeeper | 清晰列出 A5/B1/B2/B4 未闭环门禁；`SOAK_M1_RESULTS.md` 实为 2026 年 7 月 Spec 9 之前的局域网开发网记录（`soak-run3.jsonl` 中含未记录的 7.42 小时 Epoch 停滞 `1823→1825`）；`DEPLOYMENT.md` 残留已删除的 RSA/VSS 参数说明。 |
| 86 | Math Reviews & Open Issues | [MATH_REVIEW_2026-11-12.md](docs/MATH_REVIEW_2026-11-12.md), [OPEN_ISSUES_2026-11-12.md](docs/OPEN_ISSUES_2026-11-12.md) | High Signal | Spec 53 的 8 项数学修复均已在 Spec 54 与 Lean 4 中落地；同时确认**无数据摘要截留、3/7 沉默阻塞、`<21` 验证者不可挑战、`MinRobustCohort(5) > MinWorkersPerShard(3)`、`MaxSlashHistory=16` 截断最高罚没至 50%** 等问题仍处于敞开状态。 |
| 87 | Fleet Calibration & Research Docs | [FLEET_CALIBRATION.md](docs/FLEET_CALIBRATION.md), [AUDIT_REVEAL_GCS.md](docs/AUDIT_REVEAL_GCS.md), [RESEARCH_REPRODUCIBILITY.md](docs/RESEARCH_REPRODUCIBILITY.md) | Runbook Only | `RESEARCH_REPRODUCIBILITY.md:88-99` 描述的 7,376 轮 CPU 校准在仓内无任何归档证据；`MaxBatchSizePerStep=256` 在 `m=5` 下超过 PoTT 单轮 `256` 条记录上限（最大允许 batch `51`）。 |
| 88 | Compute Market Design & Supply | [COMPUTE_DESIGN_COVERAGE.md](docs/COMPUTE_DESIGN_COVERAGE.md), [COMPUTE_SUPPLY_GOVERNANCE.md](docs/COMPUTE_SUPPLY_GOVERNANCE.md) | Dev Pilot | 停留在 `spec 51 / FL 12`，未纳入 ADR-0088 `RewardsHalted`，且误称已实现“延迟收款人轮换”（`pallet-compute-settlement` 中不存在）。 |
| 89 | Remote & DDP Compute Docs | [COMPUTE_REMOTE_COORDINATOR.md](docs/COMPUTE_REMOTE_COORDINATOR.md), [COMPUTE_TRAINING_REPLAY_ACCEPTANCE.md](docs/COMPUTE_TRAINING_REPLAY_ACCEPTANCE.md) | Stale Configs | 示例配置写死 `"expected_spec_version": 51`（启动即报错拒绝）；重放验收文档指导安装 `torch==2.10.0` 运行断言 `2.13.0+cpu` 的测试。 |
| 90 | General Model & WAN Docs | [GENERAL_COMPUTE.md](docs/GENERAL_COMPUTE.md), [GENERAL_TWO_HOST_GPU_CANDIDATE.md](docs/GENERAL_TWO_HOST_GPU_CANDIDATE.md), `WAN_*.md` | Honest Scope | 诚实界定所有通用大模型与 WAN 验证仅限 `local-dev`、微型 1 层 GPT-2/Llama；GPU 参考与训练在同一组机器顺序执行，尚无独立验证节点、FSDP-v2 GPU 或真实跨运营商 CGNAT 验证。 |
| 91 | ADRs 0032–0043 | `docs/adr/0032-*.md` .. `0043-*.md` | Implemented / Evolved | 奠定链控审计策略、托管奖金池、Payload v4、Reveal v5 与 Threshold v6；ADR-0041（链上 VSS/范数）已被 ADR-0055 取代但缺少头部取代标注。 |
| 92 | ADRs 0044–0055 | `docs/adr/0044-*.md` .. `0055-*.md` | 8 Live / 1 Partial / 3 Unimpl | **重大未落地 ADR**：**ADR-0053**（抗研磨审计熵源）、**ADR-0054**（从独立验证者池抽取聚合证明委员会）、**ADR-0051**（AdamW 状态审计）均处于**已接受但代码未实现**状态！ |
| 93 | ADRs 0056–0065 | `docs/adr/0056-*.md` (×2) .. `0065-*.md` | Implemented (Gated) | 存在两个重号的 `0056-*.md`；ADR-0058 记载 `500 bps` 揭示缺失罚没而现行代码已改为 `1,000 bps` + 递增升级；固定供应迁移尚不支持非全新创世链。 |
| 94 | ADRs 0066–0077 | `docs/adr/0066-*.md` .. `0077-*.md` | Implemented (Dev) | 角色同意、单调重入、签名隔离、13M CUDA v2 与 CPU Gloo DDP 均已对齐实现；遗留 CPU(`2.13.0`) 与 CUDA(`2.10.0+cu128`) 双 PyTorch 版本分裂及 Experiments A–D 未跑。 |
| 95 | ADRs 0078–0089 | `docs/adr/0078-*.md` .. `0089-*.md` | Current (Spec 54) | 准确反映最新有界检查点恢复、最佳优先连续重放搜索（64 步展开）、GCS 揭示后端、数学边界收敛、链上奖励熔断开关（0088）与 Spec 54 形式化复验（0089）。 |
| 96 | Evidence Part 1 (Gov/Gloo/PR133) | `docs/evidence/compute-governance-*`, `compute-pr133-*` | Historical (Spec 51) | 全部基于 2026-10-31 `specVersion=51` / `torch 2.10.0+cpu` 单机容器；9/15 核心文件哈希已漂移，squash 前提交哈希在仓库历史中不可达。 |
| 97 | Evidence Part 2 (CUDA/GCP DDP) | `docs/evidence/fixed-13m-cuda-*`, `funded-ddp-gcp-*`, `paid-faults-gcp-*` | Historical (Spec 51) | 13M CUDA v2 仅在单台 WSL2 笔记本 RTX 3070 (`sm86`) 离线通过（无链结算、无数据中心 L4/A100/H100）；GCP 双机 DDP 实测 RTT `16.56ms` 超默认 `5ms` 门限靠覆盖配置通过，且 8/17 故障用例缺原始终局事件归档。 |
| 98 | Evidence Part 3 (Dual-GPU/WAN) | `docs/evidence/dual-gpu-*`, `general-two-host-gpu-*`, `wan-*`, `vast-*` | Historical (Spec 51) | 全部 6 组链上运行均为 `specVersion=51` Dev 链（`test_job=true`）；`wan-recovery` 状态为 `PARTIAL`；`wan-paid` 为 WSL CPU + Mac Tailscale 转发而非跨广域网 GPU DDP 集合通信。 |
| 99 | Academic Whitepaper & LaTeX | [docs/whitepaper/](docs/whitepaper/main.tex) | Outdated Draft | 难度调整公式写反（`t_actual/t_target` vs 代码 `target/actual`）；4 张自动生成表与当前 `simulation/*.py` 严重失真（隐私预算表偏差达 **7.1 倍**，共识耗时 `3.10s` vs `21.78s`）；仍写 64 采样点/余弦 `0.95`、单掩码 VSS 与 4 个自定义 Pallet。 |
| 100 | Master Readiness & Gap Matrix | 全栈发布门禁交叉核验 | Gatekeeper | 明确划分立即可用能力、公开激励测试网阻断项与生产主网/算力市场阻断项（完整融入下文第四、五章）。 |

---

## 四、核心缺陷与高优风险深度剖析（按严重度分级）

> [!CAUTION]
> 以下 **10 项 `[P0]` 级阻断问题** 会直接导致链上经济激励失灵、惩罚机制死锁、诚实节点被误罚没、安全门禁失效或服务拒绝，**必须在任何激励测试网或生产发布前优先清零**。

### 4.1 `[P0]` 阻断级问题（10 项）

1. **链上手续费与 FL 经济参数存在 6–8 个数量级错配**（[chain/runtime/src/lib.rs](chain/runtime/src/lib.rs#L369-L1072)）
   - `1 CMP = 10^12` plancks，`WeightToFee = IdentityFee` 按 `1 planck / ref_time` 计费，单笔 `submit_commitment` 手续费超过 `2×10^10` plancks（`0.02 CMP`）；而 `BaseRewardPerCommitment = 100` plancks、`MinWorkerBond = 15,000` plancks、`MinTaskRewardBudget = 10,000` plancks（与算力市场 `ValidationLiability = 10^12` 相差 8–10 个数量级）。Worker 提交一轮承诺的 Gas 费相当于 **2 亿轮奖励**，质押罚没对作恶毫无经济威慑。
2. **协议 v13 下选择性遗漏罚没（`SelectiveOmissionV3`）双向死锁 + 潜在诬陷诚实 Leader 漏洞**（[aggregation/src/lib.rs](chain/pallets/aggregation/src/lib.rs#L2354-L3132), [receipts.py](fl/flchain_fl/receipts.py#L92-L97)）
   - 链上 `SelectiveOmission` 拒绝 `FlProtocolVersion >= 6`；而 `SelectiveOmissionV3` 第 3050 行要求 `protocol_version == 13`（当前 Runtime 版本），第 3130 行却要求 `matches!(protocol_version, 6..=8)`，Python 端亦硬编码 `{6,7,8}`，导致 20% 聚合器审查罚没路径完全不可达。
   - **连带风险**：一旦解除版本锁，`do_submit_openings`（第 2354 行）未检查 `!RoundAuditPending`，被标记为 `dropped` 的恶意 Worker 可在 1600 块异常审计窗口内补交合法 Opening，从而满足 `SelectiveOmissionV3` 全部条件反过来诬陷并罚没诚实 Leader 20% 质押！
3. **无数据摘要截留（Digest-Only Withholding）与尾块审计熵研磨开放攻击面**（[fl-pow/src/lib.rs](chain/pallets/fl-pow/src/lib.rs#L2715-L3591), [Selection.lean](formal/lean/FlchainFormal/Selection.lean#L469-L628)）
   - `commit_audit_reveal` 接受任意非零 32B 摘要且与委员会 commit 共用同一截止高度；恶意 Worker 提交随机摘要但不上传真实揭示包（或卡在 `deadline - 1` 提交），审计因无法定人数判为 `INCONCLUSIVE`，但因 `reveal_missing == false` **全额退还抵押品 `K` 且免于 `MissedAuditReveals` 罚没**，白拿 `(1-P)*R` 期望收益。同时 ADR-0053 未落地，`audit_entropy()` 仍由 3 个区块哈希折叠，尾块验证者可研磨抽样。
4. **Python Worker 全局模型校验门控绕过导致诚实节点被 PoTT 罚没**（[worker.py](fl/flchain_fl/worker.py#L8215-L8231)）
   - `registered_epoch = epoch` 在 `_load_verified_global_model()` 之前执行；若全局模型尚未就绪返回 `False` 并 `continue`，下一轮循环因 `epoch == registered_epoch` 跳过加载，直接在旧基准权重上训练并提交承诺，重放审计必败（被罚没），同时 `round_watchdog`（180s 后 `os._exit(75)`）在 `continue` 分支未解除武装。
5. **Python Aggregator 在异常中止与未评分折叠路径必现 `ValueError` 崩溃**（[aggregator.py](fl/flchain_fl/aggregator.py#L3608-L3655), [ops_report.py](fl/flchain_fl/ops_report.py#L25-L56)）
   - `aggregator.py` 递增 `rounds_abandoned_statistical_anomaly` 与 `rounds_folded_unscored_cohort`，但二者均未加入 `ops_report.py` 的 `COUNTER_FIELDS` 白名单，触发统计异常或未评分队列折叠时直接抛出未捕获 `ValueError`。
6. **内置 Substrate 密钥层静态 Nonce 复用漏洞**（[_substrate/keypair.py](fl/flchain_fl/_substrate/keypair.py#L515)）
   - `encrypt_message(..., nonce=secrets.token_bytes(24))` 在模块导入时仅生成一次随机数，任何省略 `nonce` 的调用将在进程生命周期内复用同一 XSalsa20-Poly1305 Nonce，彻底破坏机密性。
7. **原生算力市场 API 验签前写入幂等日志导致收据永久 `409` 拒绝服务**（[compute_api.py](fl/flchain_fl/compute_api.py#L760-L1208)）
   - `POST /v1/receipts` 在校核 sr25519 签名、`genesis_hash`、`usage_counter == 0` 与金额之前就按 `receipt_id` 锁定请求指纹；攻击者抢先发一笔错误签名的同 `receipt_id` 请求即可永久阻断合法收据提交。
8. **发布资产下载脚本 `set -e` 被短路导致 HTTPS 强制校验失效**（[release-assets.sh](scripts/lib/release-assets.sh#L166-L544)）
   - `flchain_download_file ... || exit $?` 调用方式在 Bash 中禁用了函数体内的 `set -e`，导致 `flchain_require_release_url` 对 `http://` 或 `file://` 返回非零后不会中止，继续落入 `urllib.request.urlopen` 执行明文/本地文件读取。
9. **安全审计门禁脚本 `security_audit.py` 因文件后缀过滤静默漏检全部 `Dockerfile.*`**（[security_audit.py](scripts/security_audit.py#L14-L75)）
   - `TEXT_SUFFIXES` 未包含 `.node`/`.worker`/`.compute`/`.general-operator` 等后缀，导致 `check_docker_images()` 对全部 8 个 Dockerfile 成为死代码，漏检了 `Dockerfile.general-operator` 的 `USER root` 及未摘要锁定的基础镜像。
10. **生产校准（B4）、云端审计存储实网验收（A5）空白及历史实验证据代际失效**（[production-genesis-patch.json](chain/specs/production-genesis-patch.json#L12-L79), `docs/evidence/*`）
    - B4 机队 `ε` 校准与 A5 S3/GCS WORM/IAM 实网验收尚未产出；全部既有算力/DDP/双 GPU/WAN 证据均采自 `specVersion = 51` 与 `torch == 2.10.0`，与当前拒绝 `!= 54` 的 `chain_client.py` 及要求 `2.13.0` 的 CPU 验证器不兼容。

---

### 4.2 `[P1]` 高危架构、安全与正确性缺陷汇总（精选核心项）

- **链与 Runtime 层**
  - **时间基准减半**：`ComputeEconomics::BlocksPerYear = 5_256_000` 按 6s 出块设定，在 3s Aura 槽位下把 1 年缩短为 182.5 天，团队解锁与年度预算周期整体快进一倍（[runtime/src/lib.rs](chain/runtime/src/lib.rs#L391-L2201)）。
  - **跨 Pallet 超时倒挂**：`AnomalyAuditTimeoutBlocks = 1600` 小于两轮可重试挑战审计最坏耗时 `1805` 块，且 `close_openings` 忽略 `AnomalyAudit::request` 返回值，导致正常挑战中的轮次被提前强制中止（[runtime/src/lib.rs](chain/runtime/src/lib.rs#L769-L954), [aggregation/src/lib.rs](chain/pallets/aggregation/src/lib.rs#L2542-L2585)）。
  - **死分片误罚诚实节点**：多分片任务中某分片重试耗尽关闭后释放 Epoch Barrier，导致该分片诚实 Worker 因无 `EpochSketchStatus` 被 `pallet-rewards` 按 `MissingSketchOpening` 罚没（[aggregation/src/lib.rs](chain/pallets/aggregation/src/lib.rs#L4326-L4351)）。
  - **罚没逃逸与降档**：同 Epoch 加入 `>16` 个任务触发 `task_index_overflow` 可逃避 25%–30% Sketch 罚没；同时触发 `AuditFailure`(10%) 与 `PayloadInconsistency`(30%) 时仅按 10% 执行（[rewards/src/lib.rs](chain/pallets/rewards/src/lib.rs#L2065-L2142)）。
  - **算力封账与治理容量上限死锁**：`ComputeEconomics` 每年仅允许一次 `seal_delivery_period` 且全年度总角色条目上限为 `MaxRecipients = 64`，超过 64 条即无法通过治理封账（[compute-economics/src/lib.rs](chain/pallets/compute-economics/src/lib.rs#L536-L570)）。
  - **全栈基准权重缺失**：除 `dpos` 部分接口、`fl-pow` 2/20 接口、`aggregation` 1/13 接口外，其余自定义与核心 FRAME Pallets 均使用手写估算权重、`WeightInfo = ()` 或 `proof_size = 0`。
- **密码学与 Python 核心 FL 层**
  - **Rust RDP 灾难性相消与密钥未清零**：`privacy/src/dp/accountant.rs:92,174` 在 `q <= 1e-8` 时算出负 RDP 增量；`privacy` 全库未启用 `zeroize`；Shamir 恢复未校验第 `t+1..` 份份额的多项式一致性。
  - **多分片/多任务/空轮次状态串扰**：`aggregator_round_state.py` SQLite 缺 `shard_index` 列；`threshold_unmask.py` 跨任务按本地 `epoch` 误删未结算轮次；`global_model.py` 在空轮次跳过后将已训练模型归零。
  - **大规模队列（`N=255`）与量化位宽瓶颈**：`N=255` 时中继 JSON 状态超 170 MiB 撞击 128 MiB 硬上限，且 `ExchangeThresholdShares` 满批超 4 MiB gRPC 限制；量化配置允许 `i128` 而安全聚合与 Protobuf 截断在 `i64`。
  - **PoTT 与 DP 语义缺口**：`PottSession` 复用不清空旧 `_steps`；`hyper_hash` `2^-16` 量化碰撞微学习率；Opacus 逐样本 DP-SGD 未接入训练主链路；链上 zCDP 公式在部分区间低估真实 RDP 消耗；CUDA `CUBLAS_WORKSPACE_CONFIG` 被 `check_prod_spec.py` 与 `calibrate_audit_epsilon.py` 双重漏配。
- **原生算力市场、CI/IaC 与运维层**
  - **远程 Pickle RCE 风险**：[compute_distributed.py](fl/flchain_fl/compute_distributed.py#L1368-L1398) 在无认证的 `torch.distributed` 数据面上使用 `gather_object`/`all_gather_object` 反序列化不可信节点数据。
  - **控制面与数据库瓶颈**：`receive_admission` 无围栏可被高 `generation` 投毒；`PostgreSQLFenceReader` 20Hz 无连接池狂建连接；`ReceiptSignerJournal` 在 SQLite 写锁内执行最多 2 次完整 `torchrun` 重放；`compute_service_oci.py:885` 把声明镜像摘要当实测摘要传入验证。
  - **云端 IaC、运维与供应链漏洞**：`audit-reveal-gcs-base.tf.json` 在部分 GCP 区域 IAM `role_id` 达 65 字符超限；`dashboard.html` 存在 DOM/SVG XSS；`faucet.py` 暴露 `GET /drip` 状态变更；`validate_deployment_env.py` 被行内 `#` 注释绕过；`compute_gang_preflight.py` 与 `fleet_calibration.sh` 存在 SSH/Shell 参数注入风险；发布产物缺少 Cosign/SLSA 签名。

---

## 五、未来开发需求与分阶段演进路线图（Future Development Roadmap）

### Phase 0：紧急阻断缺陷清零与协议一致性修复（P0 Hotfix Sprint）

1. **重定链上经济量纲与时间常数**：
   - 将 `WeightToFee` 从 `IdentityFee` 调整为按 `ExtrinsicBaseWeight` 缩放的 `Polynomial` / 动态费率乘数，并将 `MinWorkerBond`、`MinAggregatorBond`、`MinVerifierBond`、`MinCandidateStake`、`BaseRewardPerCommitment` 统一提升至 `10^12` plancks（`CMP`）量级；将 `BlocksPerYear` 及相关锁定期按 3s 出块（`10_512_000` blocks/year）修正。
2. **修复 `SelectiveOmissionV3` 死锁与 `RoundAuditPending` 诬陷漏洞**：
   - 在 [aggregation/src/lib.rs](chain/pallets/aggregation/src/lib.rs#L2354-L3132) 中拒绝 `RoundAuditPending` 期间的 `submit_openings`，并将完成收据协议版本统一升级对齐至 `FL_PROTOCOL_VERSION`（含 Rust↔Python 黄金向量测试）。
3. **修复 Python 核心崩溃与误罚没缺陷**：
   - 在 [ops_report.py](fl/flchain_fl/ops_report.py#L25-L56) 补齐 `rounds_abandoned_statistical_anomaly` 与 `rounds_folded_unscored_cohort` 并加 CI 对齐测试；
   - 在 [worker.py](fl/flchain_fl/worker.py#L8215-L8231) 将 `registered_epoch = epoch` 移至 `_load_verified_global_model` 成功后，并在所有 `continue` 分支解除 `round_watchdog`；在生产模式下硬性禁止 `FLCHAIN_ALLOW_INSECURE_GRPC` 与 `FLCHAIN_ALLOW_SIMPLE_AGG`；
   - 修复 [_substrate/keypair.py](fl/flchain_fl/_substrate/keypair.py#L515) 默认 `nonce=None` 动态生成随机 Nonce，移除 `verify()` 的 `<Bytes>` 静默回退；
   - 修复 `global_model.py` 空轮次归零、`aggregator_round_state.py` 缺失 `shard_index`、`threshold_unmask.py` 跨任务误删、`PottSession` 未清空 `_steps`，以及死分片 Barrier 释放导致诚实 Worker 被误罚没的问题。
4. **修复算力 API 验签顺序与工程安全门禁**：
   - 在 [compute_api.py](fl/flchain_fl/compute_api.py#L1153-L1208) 先完成 sr25519 验签与合约条款校验再写入 `IdempotencyJournal`；
   - 修复 [release-assets.sh](scripts/lib/release-assets.sh#L166) 的 `set -e` 短路 Bug、[security_audit.py](scripts/security_audit.py#L14) 对全部 `Dockerfile.*` 与 Compose 覆盖文件的扫描、[validate_deployment_env.py](scripts/validate_deployment_env.py#L628) 的 `.env` 注释绕过、[dashboard.html](scripts/dashboard.html#L148) 的 DOM XSS 与 [faucet.py](scripts/faucet.py#L543) 的 POST/鉴权加固；
   - 在 `check_prod_spec.py` 与 `calibrate_audit_epsilon.py` 补入 CUDA `CUBLAS_WORKSPACE_CONFIG=:4096:8` 数字环境白名单，并缩短 `audit-reveal-gcs-base.tf.json` 的 IAM `role_id` 至 ≤64 字符。

### Phase 1：公开准入制/激励测试网就绪冲刺（Incentivized Testnet Readiness）

1. **闭环 `INCONCLUSIVE` 不变量与密码学加固**：
   - 链上 `reveal_audit_vote` 增加显式 `Abstain`/`Inconclusive` 枚举分支；修正 `py_verify_sr25519_vrf`、`audit_committee.py`、`leader.py` 中的异常映射；为 `privacy` crate 全量启用 `zeroize` + `ZeroizeOnDrop`、修复 `RdpAccountant` 极小 `q` 数值精度及 Shamir 全份额多项式一致性校验；统一 `i64`/`i128` 量化位宽与 `wrap_i128` 哈希。
2. **完成 A5 云端审计存储实网验收与 B4 跨机队 `ε` 校准**：
   - 在真实 AWS S3（Object Lock Compliance + KMS）与 GCP GCS（Locked Retention + CMEK）执行读写/覆写拒绝/生命周期验收（补齐 `accept_audit_reveal_s3.py` 并归档 `docs/evidence/`）；
   - 在冻结的 `spec_version >= 54` 摘要锁定镜像上运行跨微架构 CPU（Intel/AMD/ARM64）与目标 GPU 的 B4 统计校准战役（≥2,995 轮/分层），生成带 `--require-calibration-provenance` 的正式策略替换 `[1;32]`/`[2;32]` 种子占位符，并在全 CI/发布流水线移除 `--allow-seed-audit-policy`。
3. **完成 B1 全量 FRAME 硬件基准权重（`frame-benchmarking`）**：
   - 为全部 8 个自定义 Pallets 及 `pallet_session`/`pallet_balances`/`pallet_grandpa` 补齐 `runtime-benchmarks`（包含精确的 PoV `proof_size`），修正 `PendingAuditSelections` 为分任务/每块有界排空，消除 `on_initialize` 峰值阻塞；将 `AnomalyAuditTimeoutBlocks` 调增至 `> 1805` 块。
4. **真实节点端到端 CI、可观测性告警与供应链签名**：
   - 新增连接真实多验证者 Aura+GRANDPA 节点的 Python E2E CI（开启 `VERIFIER_POTT=1`、`>=3` Workers/Shard、真实阈值掉线恢复与 V2Sketch 混沌故障注入）；
   - 为所有发布镜像、节点二进制、Wheel（升级为 `--manylinux` 并统一 `0.5.x` 版本号）及 `SHA256SUMS` 接入无密钥 **Cosign + SLSA Build Provenance** 签名与 `verify_public_images.py` 强制验签；
   - 在 Prometheus 补齐偿付能力、委员会枯竭、`INCONCLUSIVE` 激增、终局停滞告警规则。

### Phase 2：无准入主网与去中心化安全加固（Permissionless Mainnet Hardening）

1. **封堵形式化证明揭示的博弈论攻击面**：
   - **解决无数据摘要截留**：引入存储后端/委员会多签可用性回执（Availability Receipt），或对“已交摘要但连续无可用包体导致无群体法定人数”实施递增抵押品扣罚，确保开放 Worker 准入下的激励相容；
   - **落地 ADR-0053（抗研磨随机信标）**：升级至 BABE VRF 随机信标或阈值 VRF / Commit-Reveal 熵源，消除尾块出块者对审计抽样与步索引的研磨空间；
   - **落地 ADR-0054（独立验证者池证明委员会）**：将 `pallet-aggregation` 的 `AttestationCommittee` 从 21 个 DPoS 出块节点切换至按指纹匹配抽签的独立质押验证者池，并对被抽中却沉默不投票的审计/证明委员引入活性扣罚；
   - **研发自动化挑战守护进程**：在验证者客户端实现自动监测异常聚合提案与错误基础审计裁决的 `submit_round_challenge` / `challenge_audit_verdict` 守护逻辑。
2. **隐私增强、优化器扩展与大规模队列扩展**：
   - **落地 ADR-0051（AdamW 可审计状态度量）** 并将 `hyper_hash` 升级为精确 IEEE-754 位模式哈希；
   - 将 Opacus `attach_dp_to_model(..., secure_mode=True)` 真正接入可选高隐私训练任务并统一链上/链下 RDP 预算上界；
   - 将阈值解掩码中继状态从单 JSON 全量重写迁移至分轮次 SQLite WAL 存储，并对 `ExchangeThresholdShares` 自动分批以稳定支持 `N=255` 满员队列；开启默认链上聚合器端点发现（`FLCHAIN_ENDPOINT_FROM_CHAIN=1`）与质押×信誉加权 Leader 轮换。
3. **治理去中心化交接、第三方审计与 B2 72 小时跨广域网压测**：
   - 配置非空多签 `CouncilMembers` / `SafetyMembers` / 6 轨道策略，补齐治理对紧急暂停开关的映射，演练完整 `AdoptSupplyFreeze` 仪式并彻底移除 `pallet-sudo`；
   - 完成独立第三方密码学、Substrate Pallets 与容器沙箱安全审计；完成跨多云/独立运营商的 72 小时 WAN TLS + 验证者轮换 Soak 验收。

### Phase 3：原生算力市场生产激活与大规模分布式大模型训练（Compute Market & General LM Scale-Up）

1. **算力控制面与数据面生产级重构**：
   - **消除远程 Pickle RCE**：用定长类型化字节帧替代 `torch.distributed` `gather_object`/`all_gather_object`，并为跨节点集合通信引入按任务隔离的加密隧道（mTLS / 动态 WireGuard）；
   - **高并发服务与数据库升级**：采用 `psycopg_pool` 连接池与行级 `FOR UPDATE` 锁替代全局单一 `pg_advisory_xact_lock`，将 `serve_mtls` / `ArtifactHTTPServer` 升级为带总超时与流式分块传输的多线程/异步服务器；将重放验证彻底移出 `ReceiptSignerJournal` 的 SQLite 写锁，并将签名私钥隔离至独立进程或 KMS/HSM；
   - **真实硬件与镜像测量**：在 `compute_service_oci.py` 读取本地 Docker 守护进程实测 `RepoDigests`，引入带根密钥轮换与 CRL/OCSP 吊销的生产 PKI，以及 NVIDIA GPU / TEE 硬件证明；解除 `ComputeEconomics` 年度封账 64 条目上限（支持按批次/按周期增量封账）。
2. **多卡/多机 GPU（L4 / A100 / H100）与大规模因果大模型认证**：
   - 统一或正式桥接 CPU/CUDA PyTorch 运行时基线，扩展非 `sm86` 数据中心 GPU 架构的确定性重放容差校准；
   - 完成多机 GPU NCCL、FSDP-v2 分片检查点、7B+ 级模型容量门控、训练中途节点崩溃恢复、独立硬件参考验证节点以及真实跨 ISP CGNAT/丢包广域网下的 `spec_version >= 54` 全矩阵实网验收；
   - 全面刷新 `CLAUDE.md`、架构/安全/算力文档、`simulation/` 仿真模型与学术白皮书（`docs/whitepaper/`）中的公式与实验表格，并在 CI 中增加仿真表格同步门禁。
