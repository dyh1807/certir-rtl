# 更新日志（CHANGELOG）

本文件以清晰易懂的方式记录 `CertIR-RTL` 每个版本的重大功能新增、改进、修复及兼容性影响。
如需快速上手指南、架构图与一键复现命令，请阅读 [docs/v0.3_upgrade_guide.md](docs/v0.3_upgrade_guide.md)（v0.2 变更见 [docs/v0.2_upgrade_guide.md](docs/v0.2_upgrade_guide.md)）。

---

## [Unreleased]

### 新增（Added）

1. **统一 v0.1 / v0.2 / v0.3 综合契约感知 IR Linter（`c2ir/ir_lint.py`、`docs/ir_spec.md`）**
   - 统一支持组合 Hardware IR v0.1/v0.2（`nodes`）与有状态 Hardware IR v0.3（`comb_nodes`），复用 `ir_core` 的 `validate_seq_ir` / `get_comb_nodes` / `is_stateful_ir`；在严重度排序中引入 `info`（rank 0），使综合契约提示在不阻断 `--strict-opt` 门禁的前提下完整呈现。
   - 在原有 6 条结构反模式规则基础上新增 5 条综合契约规则（共 11 条，`<50 ms`）：
     - `DP_OP_FUSIBLE_CLUSTER`（`info`）：识别无中间位切片打断的连续字级加减簇（可触发商业 datapath `DP_OP` 融合，提醒避免被原始开源映射延迟误淘汰）；
     - `DP_OP_SLICING_BREAK`（`error`）：拦截加法器之间的中间位切片截断（防止打碎全局 CSA 融合）；
     - `DP_OP_CSA_FRAGMENTATION`（`error`）：拦截显式门级 FA/HA 或密集 1-bit `bit_xor`+`bit_and` 手工 CSA 树（防止遮蔽商业 `DP_OP` 提取并诱发开源排序反转）；
     - `SELECT_OP_BALANCABLE`（`info`）：标注商业工具可自动平衡的扁平 1-bit 优先扫描（防止开源线性模型低估其速度）；
     - `SERIAL_COMPARE_CHAIN`（`error`）：拦截深度 `≥8` 的线性多位比较-多路选择级联链（商业综合器无法自动平衡，须重写为平衡归约树）。
   - 提供模型无关的 CAKE JSON 诊断格式（`cake.ir_lint.v1` / `cake.ir_lint_batch.v1`，支持 `--json-out` 与 `lint_ir_report`），便于自动化 DSE 与 Agent-in-the-Loop 闭环直接消费。
2. **零调参混合 PPA 代理 `Y2_DP_Hybrid_ZeroTune`（`eval_ppa/hybrid_proxy.py`、`docs/ppa_methodology.md`）**
   - 新增 100% 本地可复现、零拟合参数的混合代理，结合开源标准单元门级映射延迟（默认 `eval_ppa/cmos4_12nm_proxy.lib`，支持任意自定义 `--lib` 与 `--target-delay-ps`）与字级 RTLIL `dp_csa_ratio` 数据通路融合折减系数，修复算术 datapath 上的开源排序反转；兼容 Ubuntu 24.04 `Yosys 0.33` 与 `0.53+`，自动经环境变量 `YOSYS` / `YOSYS_ABC` 或 `PATH` 发现工具。
   - 合并 `<50 ms` `ir_lint` 综合契约诊断与混合代理指标为统一 CAKE JSON 反馈接口（`cake.hybrid_proxy.v1` / `cake.hybrid_proxy_ranking.v1`），并提供 Python API（`evaluate_candidate`、`rank_candidates`、`analyze_rtlil_dp_op`、`run_yosys_gate_map`、`compute_y2_dp_hybrid`）与单候选/批量排序 CLI（`--sv` / `--rank-manifest`）。
3. **综合契约与混合代理单元/集成测试套件（`tests/test_synth_contract.py`）**
   - 覆盖 v0.3 有状态 `comb_nodes` lint（含 `ir_core.seq_models` 真实模型）、全部 5 条新增综合契约规则正反向夹具测试，以及基于 `cmos4_12nm_proxy.lib` 的 `Y2_DP_Hybrid_ZeroTune` 算术排序反转修正端到端测试。

### 改进（Changed）

- **CI 与 Harness 门禁自动覆盖 v0.3 IR Linting（`Makefile` & `.github/workflows/ci.yml`）**：新增 `make seq-lint` 门禁（对 `out/ir_v03` 执行 `--strict-opt` 综合契约与反模式检查并输出 `out/ir_v03_lint_summary.json`）并接入 `make check`（共 12 道门禁）与 GitHub Actions CI（Gate 7 `make seq-ir seq-lint seq-tv`），零显著耗时增加且保持 `make clean` 彻底清理。
- **同步更新 Pillar 1 + Pillar 2 文档**：更新 `docs/ir_spec.md`、`docs/ppa_methodology.md` 与 `README.md`，统一说明综合契约感知静态检查、`Y2_DP_Hybrid_ZeroTune` 代理、CAKE JSON 反馈接口与有状态 IR v0.3 双层机械形式化验证架构。

---

## [v0.3.0] — 有状态 Hardware IR v0.3、机械 Lean 4 导出与单步外翻触发器 SV 翻译验证

### 新增（Added）

1. **有状态 Hardware IR v0.3 规范与构建器（`ir_core/seq.py`、`ir_core/seq_models.py`、`docs/ir_spec.md`）**
   - 在 `docs/ir_spec.md` 与 `ir_core/seq.py`（`SeqIRBuilder`、`validate_ir`）中引入一等时序状态表示：`state_regs`、`reset_map`、`comb_nodes`、`next_state_map`、`output_map`，以及状态/位宽原语 `state_read`、`zext`、`trunc`，完整兼容 `"ir_version": "0.1" | "0.2" | "0.3"`。
   - 新增 `ir_core/seq_models.py`，确定性生成 33 份 IR v0.3 模型（`out/ir_v03/`）：2 级带同周期 `flush` 推测冲刷的 `valid/ready` 弹性流水线（`stage1_ref_W16`、`stage2_spec_pipe_W16` 及 Fault 1 对照变体 `stage2_spec_pipe_W16_bug_flush_prio`）、`N ∈ {8, 16, 32, 64, 128}` 有状态 4 路重命名与自由表（`fifo_freelist_rename_N{N}` 与 `ff4_freelist_rename_N{N}`）及组合扩展基线。
2. **确定性有状态 SV 生成器与 Layer B 单步外翻触发器 SV TV（`c2ir/ir_to_sv_seq.py`、`c2ir/sv_step_tv.py` / `make seq-ir seq-tv`）**
   - `c2ir/ir_to_sv_seq.py` 将有状态 IR v0.3 确定性编译为可综合 SystemVerilog（零 `(* keep *)`），并内置 Fault 2 缺陷注入测试钩子。
   - `c2ir/sv_step_tv.py` 独立生成朴素参考步进核 `RefSV(IR)`（与 `ir_to_sv_seq.py` 零代码共享），借助 Yosys `proc -noopt; expose -evert-dff -sep __ t:$dff; opt_clean` 与 `select -assert-none t:$*dff* t:$*sdff* t:$*adff* t:$*dlatch*` 断言零隐藏锁存器/异步触发器，并在全 `(cur_state, rst, inputs)` 空间上证明次态、同步复位值、输出与时钟逐位等价（**33/33 PASS**，兼容 Ubuntu 24.04 Yosys 0.33+，失败时自动拆分 `rst=1`/`rst=0` 精确诊断）。
3. **Layer A 机械 IR→Lean 4 导出器、纯 `rfl` 绑定与 65 定理全量公理审计（`lean_equiv/` / `make seq-lean`）**
   - 新增 `lean_equiv/ir_to_lean_mech.py`：零人工抄写将任意 IR v0.3 JSON 确定性编译为 `lean_equiv/generated_v03/Gen_<module>.lean`（内嵌源 JSON SHA-256 摘要、`State`/`Input`/`Output`、`initState` 与 `step`）。
   - 新增 `lean_equiv/gen_mech_bindings.py`：生成 `Bind_rename_N{8,16,32,64,128}.lean`，以纯定义等价（`rfl`）直接挂接导出模块。
   - 新增 4 个零 `sorry`、零 `bv_decide` 核心 Lean 4.36.0 模块：`IRPrimitives.lean`（3 定理）、`StatefulRenameBisim.lean`（16 定理，任意规模 `PhysPerm N` 置换双模拟 + 精确工作守恒 + 6 类事件 + PRF 观测等价 + `opFindFirst4Tree` 规格证明）、`HWRenameRefinement.lean`（4 定理，`∀ iw ≥ 3` 位精确硬件精化）、`SpeculativePipeRefinement.lean`（12 定理，`∀ W` 2 级推测冲刷弹性流水线精化 + 直接绑定 `Gen_stage1_ref_W16`/`Gen_stage2_spec_pipe_W16` + Fault 1 3 周期幽灵提交形式化反例）。
   - 新增 `lean_equiv/run_mech_proofs.py`：在临时编译目录隔离 `.olean` 产物，执行全部 **65/65** 公开定理的 `#print axioms` 审计（严格子集 `{propext, Classical.choice, Quot.sound}`，禁止 `sorry`/`sorryAx`/`Lean.ofReduceBool`/`bv_decide`）并校验 Fault 1 被 Lean 4 核拒绝。
4. **v0.3 单元与双向故障注入测试套件（`tests/test_v03_seq.py`、`tests/test_v03_lean.py`）与升级文档（`docs/v0.3_upgrade_guide.md`）**
   - 覆盖有状态 IR 校验、SV 零 `(* keep *)` 确定性、**6/6 Fault 2** 后端 SV 缺陷 fail-closed 检测、机械 Lean 导出确定性/SHA-256 溯源、静态零 `sorry`/零 `bv_decide` 检查与 **Fault 1** Lean 拒绝测试。

### 改进（Changed）

- **扩展 Harness 门禁与 CI（`Makefile` & `.github/workflows/ci.yml`）**：新增 `make seq-ir`、`make seq-tv`、`make seq-lean` 目标并接入 `make check`（共 11 道门禁）与 GitHub Actions CI（`timeout-minutes: 30`）；`make clean` 与 `.gitignore` 同步覆盖 `lean_equiv/generated_v03/` 与 `*.olean` 产物。
- **同步更新仓库文档**：更新 `docs/ir_spec.md`、`docs/architecture.md`、`docs/harness.md`、`README.md` 与 `AGENTS.md` 以反映有状态 IR v0.3 与双层机械形式化验证架构。

### 迁移与向后兼容影响（Migration & Compatibility）

- **100% 向后兼容 v0.1 / v0.2**：所有原有 `c_src/`、`ir_core/builder.py`、`c2ir/` 组合流水线、`eval_ppa/` 与 v0.2 Lean 4 证明文件均保持原样运行，`make c2ir`、`make lint-ir`、`make tv`、`make cosim`、`make ppa`、`make lean` 行为不变。
- **零新增外部依赖**：完全复用现有 `python3`、`yosys`（含 `yosys-abc`，兼容 Ubuntu 24.04 Yosys 0.33+）与纯 `Lean 4.36.0`（零 Mathlib）。

---

## [v0.2.0] — 嵌入式 Core IR、纯布尔 `FindFirst4`、综合前结构 Linter、Yosys TV 与 Lean 4 契约/时序证明

### 新增（Added）

1. **嵌入式 Python Core IR 构建器（`ir_core/`）与 Hardware IR v0.2 规范（`docs/ir_spec.md`）**
   - 新增零外部依赖（纯 Python 标准库）的 `ir_core` 包（`ir_core/__init__.py`、`ir_core/builder.py`），提供类型安全的 `IRBuilder` / `Signal` / `Top4Signals` API，可直接构造并校验 Hardware IR v0.2 JSON，彻底解耦对 Clang AST 语法细节的依赖。
   - 新增独立示例 `ir_core/examples/freelist_alloc4_ir.py`，演示直接用 Python 构建 4 路自由表分配器（`freelist_alloc4`，覆盖 `N ∈ {8, 16, 32, 64}`），对比 `prefix_sum_chain`、`prefix_sum_tree` 与纯布尔 `find_first4_tree`（**0 个算术加法器**）。
   - 在 `docs/ir_spec.md`、重写器（`c2ir/rewrite_ir.py`）与 SV 生成器（`c2ir/ir_to_sv.py`）中新增认证原语 **`find_first4_tree`**（纯布尔平衡 `Top4` 归并树），以及结构原语 `onehot_mux_chain` / `onehot_select_tree`、`shl` / `shr`、`struct_rmw`。
2. **综合前结构反模式静态检查器（`c2ir/ir_lint.py` / `make lint-ir`）**
   - 新增毫秒级（`< 50 ms`）静态诊断门禁，在进入综合器前直接识别 6 类真实 12 nm 综合实验中反复出现的时序/面积反模式，并输出中英文定位与可执行认证重写建议：
     - `SERIAL_PRIORITY_CHAIN`（`O(N)` 串行优先扫描链）
     - `SERIAL_PREFIX_CHAIN`（`O(N)` 串行前缀累加链）
     - `ARITHMETIC_PREFIX_OVERHEAD`（`≤4` 路分配使用算术 `prefix_sum_tree` 带来的面积/时序开销与商业综合 `DP_OP` 排序反转风险）
     - `WIDE_BARREL_SHIFTER`（`≥32` 位动态移位综合出巨型桶形移位器）
     - `SERIAL_ONEHOT_IF_CHAIN`（独热掩码串行 `if`/MUX 级联链）
     - `HIGH_FANIN_STRUCT_RMW`（宽结构体多写口全宽读改写）
3. **Yosys 形式化等价验证门禁（`c2ir/verify_tv.py` / `make tv`）**
   - 新增自动化组合等价性检查（Translation Validation）门禁，采用 `equiv_make; equiv_simple; equiv_status -assert`（并在 `N=64` 算术前缀对上结合 canonical AIGER 符号表校验 + Yosys 自带 `yosys-abc cec`），跨 `N ∈ {8, 16, 32, 64}` 对 `naive === opt` 与 `naive === ff4` 完成全部 20 组位精确形式化证明。
   - 同时兼容 Ubuntu 24.04 CI 的 `Yosys 0.33`（使用 `flatten; delete t:$scopeinfo`）与本地新版 `Yosys 0.53`。
4. **Lean 4.36.0 形式化证明库大幅扩展（`lean_equiv/`，严格零 `sorry`、零 Mathlib）**
   - 新增 **`lean_equiv/ContractRefinement.lean`**（21 条公开定理 / 57 条总定理）：对任意规模 `∀ N` 证明饱和前缀等价（`sat4_prefix_equiv`）、纯布尔 `FindFirst4` 任意树与平衡树等价（`findFirst4_tree_equiv`、`findFirst4_balanced_equiv`）以及自由表分配契约（`alloc4_all_were_free`、`alloc4_disjoint`、`alloc4_work_conserving`、`alloc4_popcount_conservation`）。
   - 新增 **`lean_equiv/SequentialCert.lean`**（8 条公开定理 / 20 条总定理）：跨周期形式化证明自由表多周期轨迹守恒（`freelist_trace_conservation`）、控制面/数据面时序无干扰双模拟（`timing_abstraction_bisim`）及 `valid/ready` 流水线流精化（`pipe_valid_ready_stream_refinement`）。
   - 在 `lean_equiv/ir_to_lean.py` 与 `run_all_proofs.py` 中新增 `find_first4_tree` 翻译支持及 `ParamInst_findfirst4_N{8,16,32,64}.lean` `O(1)` 实例化校验。
5. **诚实 PPA 与 STA 方法论文档（`docs/ppa_methodology.md`）与升级指南（`docs/v0.2_upgrade_guide.md`）**
   - 系统阐述开源 `Yosys + ABC` 作为 `~100×` 快速粗筛器的定位与商业 12 nm 9T 标准单元综合中 `DP_OP` / CSA 重构导致算术排序反转的机理，说明为何 `find_first4_tree` 能以 `0 DP_OP` 规避排序反转并稳居帕累托前沿。
   - 确立四条 STA 严谨性准则：区分固定周期闭合与多点扫描 $T_{\min}^*$（`WNS ≥ 0 && 0 DRC`）、量化噪声底 $\delta = 10\text{ ps}$、禁止使用单点极端过约束面积/Vt 数据。
6. **v0.2 单元测试与失败闭环测试套件（`tests/test_v02.py` / `make test`）**
   - 覆盖 `IRBuilder` 边界校验、`find_first4_tree` 零加法器校验、全部 6 条 IR Linter 规则正反向测试、Yosys TV 正向通过 + 注入 1-bit 缺陷必拦截（fail-closed）测试、以及隐私卫生门禁自测。

### 改进（Changed）

- **统一 IR 校验真相源**：`c2ir/parse_c_to_ir.py` 直接复用 `ir_core/builder.py` 的校验器与诊断器，同时支持 `"ir_version": "0.1"` 与 `"0.2"`，消除多份实现漂移。
- **`c2ir/rewrite_ir.py` 与 `c2ir/ir_to_sv.py`**：保留全部 v0.1 产物生成路径，同时自动为符合 4 路自由表契约的模块生成 `*_ff4.ir.json` 与纯布尔 `*_ff4.sv`，并新增 `--ir/--sv/--top` 单文件命令行接口方便 `ir_core/` 直接调用。
- **`eval_ppa/run_yosys_ppa.py`**：新增 `FindFirst4 (pure-boolean) vs. Prefix-Sum Tree` 自动对比表，一并评估 `rename_freelist_prefix_N*_ff4.sv` 与 `freelist_alloc4_N*_{naive,opt,ff4}.sv`。
- **加固隐私卫生门禁（`scripts/check_hygiene.py`）**：新增对常见专有工艺单元库前缀、专有 Vt 库词、内部计算节点名及专有综合二进制库产物与引用的拦截，覆盖 `ir_core/`、`tests/` 及全部受追踪目录。
- **扩展 Harness 门禁与 CI（`Makefile` & `.github/workflows/ci.yml`）**：`make check` 升级为 8 道完整门禁：`hygiene -> c2ir -> lint-ir -> tv -> cosim -> ppa -> lean -> test`。

### 修复（Fixed）

- **工具路径可移植性**：`c2ir/parse_c_to_ir.py` 与 `c2ir/run_verilator_bench.py` 改为优先通过环境变量 `CLANG` 或 `PATH` 查找 `clang`，不再仅硬编码 `/usr/bin/clang`。

### 迁移与向后兼容影响（Migration & Compatibility）

- **100% 向后兼容 v0.1**：`c_src/` 未做破坏性改动，所有 v0.1 目标（`make hygiene`、`make c2ir`、`make cosim`、`make ppa`、`make lean`）与全部 `"ir_version": "0.1"` IR 文件保持原样通过。
- **无需新增第三方依赖**：沿用 v0.1 的 `clang`、`g++`、`verilator`、`yosys`（含自带 `yosys-abc`）、`python3`（标准库）与纯 `Lean 4.36.0`（零 Mathlib）。

---

## [v0.1.0] — 初始 CertIR-RTL 原型闭环

- 跑通 `iq_priority_select`、`rename_freelist_prefix` 与有状态包装器 `ooo_mini_ctrl`（`N ∈ {8, 16, 32, 64}`）的 `C++17 → Clang AST → Hardware IR v0.1 → IR 重写 → SystemVerilog` 闭环。
- 接入 Verilator 同周期对拍（120 万周期零误差）、Yosys+ABC 12 nm 代理库 PPA 评估（`Spearman ρ = 0.897`）、Lean 4 `ParamProofs.lean` 参数化定理与 `bv_decide`（17/17 零 `sorry`）及 GitHub Actions CI。
