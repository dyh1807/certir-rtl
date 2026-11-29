# PPA 评估方法论与 STA 严谨性指南（PPA Methodology）

本文档沉淀了我们在开源 `Yosys + ABC`（含代理库与真实 12 nm NLDM 标准单元库）与商业 12 nm 9T 标准单元综合流程交叉对标中验证过的工程与科研方法论，避免在硬件 DSE 与论文报告中落入常见的 PPA 假象。

---

## 1. 为什么开源 `Yosys + ABC` 是“百倍速粗筛器”，但不能直接替代商业综合做算术候选的最终排序裁决？

在 `CertIR-RTL` 中，开源 `Yosys + ABC`（`make ppa`）单轮完整评估仅需数秒至百秒级，相比商业 12 nm 9T 标准单元综合的多点周期扫描快约 **`~100×`**，非常适合 CI 门禁、回归监控和大规模候选粗筛。

但我们在 4-wide 64 项自由表分配器（`freelist_alloc4`, `N=64`）上对 7 种位精确等价实现（串行 `for`、Kogge-Stone 前缀和、3-bit 饱和前缀、纯布尔 `FindFirst4` 及 3 种对应 HLS 变体）进行商业 12 nm 9T 标准单元多点周期扫描对标后，证实了一个**本质性排序反转（Rank Inversion）机制**：

| 现象 | 开源 `Yosys + ABC`（代理库 & 真实 12 nm NLDM `.lib`） | 商业 12 nm 9T 标准单元综合（真实多点扫描 $T_{\min}^*$） | 根因解释 |
|---|---|---|---|
| **串行 `for` (`B0`) vs Kogge-Stone (`B1`) 时序** | 预测 `B0` 比 `B1` **慢 `2.8×–3.6×`** | 实际 `B0`（`675 ps`）比 `B1`（`740 ps`）**快 `65 ps`** | 商业综合器将整段串行累加识别并重组为单个全局 Datapath CSA/Wallace 压缩树（`1` 个 `DP_OP`）；而显式展开的 Kogge-Stone 被切碎为 `24` 个孤立 `DP_OP`，阻碍跨级进位压缩 |
| **串行 `for` (`B0`) vs Kogge-Stone (`B1`) 面积** | 预测 `B0` 比 `B1` **小 `1.8×–1.9×`** | 实际 `B0` 膝点面积比 `B1` **大 `1.68×`** | 商业综合器为把串行累加压到 `675 ps`，激进展开并联 CSA 树并上调驱动尺寸 |
| **朴素 C+HLS (`H0`) vs 手写串行 SV (`B0`)** | 预测两者几乎相等（`H0` 甚至略快） | 实际 `B0`（`675 ps`）领先 `H0`（`1150 ps`）**`475 ps`（`1.70×`）** | HLS 导出的逐级裁剪位宽切片（`2b..7b`）打断了商业综合器的全局 `DP_OP` 融合，使其碎片化为 `13` 个串行 datapath 块 |
| **纯布尔 `FindFirst4` (`B3` / `H2`) vs 全部算术方案** | **稳居 Top-1**（延迟与面积均大幅领先） | **稳居真实 12 nm Pareto 前沿**（`490 ps`，`0 DP_OP`，面积仅为算术方案的 `1/3` 至 `1/6`） | **彻底消除不必要的算术加法器**（`0 DP_OP`），使综合结果不再依赖商业 datapath 代数重构的脆弱启发式 |

### 工程与算法设计结论

1. **不要把排序反转归咎于“缺少真实 `.lib`”**：即便给开源 `Yosys + ABC` 接入包含数百个真实 12 nm 9T 纯 RVT 组合单元的 NLDM `.lib` 与最小延迟映射脚本（`dch; map -D` / `&nf -D`），只要工具缺少代数级 `DP_OP` / CSA 重构或 `SELECT_OP` 选择器平衡能力，同一模块族内的算术与优先级候选排序反转依然存在。多模块族盲测清晰划分出三类结构区间：
   - **纯多位比较/控制逻辑（`DP_OP = 0`）**：调优后的开源门级映射与商业综合时序排序高度一致；多位数值比较串行链（`SERIAL_COMPARE_CHAIN`）商业工具同样无法自动平衡，必须在 IR 层改写为平衡归约树。
   - **CAM + 扁平 1-bit 优先转发（`DP_OP = 0`，`SELECT_OP` 选择器平衡）**：商业综合器可将扁平 1-bit 优先扫描折叠为平衡 AOI/OAI 树（对应 `SELECT_OP_BALANCABLE` 提示），而开源映射按线性链建模可能低估其商业速度。
   - **算术/数据通路归约（`DP_OP = 1`）**：商业综合器将连续无截断的字级加减（`DP_OP_FUSIBLE_CLUSTER`）融合为单个全局 `DP_OP` 风格 CSA/Wallace 压缩树，而手写门级 XOR/AND/FA 压缩树（`DP_OP_CSA_FRAGMENTATION`）会遮蔽 `DP_OP` 提取导致真实时序与面积双劣化，却被开源门级映射误判为最快——引发完全排序反转。
2. **用算法与 IR 层消除多余算术（`find_first4_tree`）或借助零调参混合代理纠正排序反转**：对于 `K ≤ 4` 路自由表/槽位分配问题，`c2ir/ir_lint.py` 通过 `ARITHMETIC_PREFIX_OVERHEAD` 引导重写为纯布尔 `find_first4_tree`（`0 DP_OP`），彻底免疫排序反转；而对于本质上需要算术加法规约的数据通路模块，则采用下节所述的零调参混合代理 `Y2_DP_Hybrid_ZeroTune`（`eval_ppa/hybrid_proxy.py`）与综合契约 Linter 联合排序。

---

## 2. 零调参混合代理 `Y2_DP_Hybrid_ZeroTune`（`eval_ppa/hybrid_proxy.py`）

为在不引入任何拟合超参数、不依赖任何专有工艺库的前提下修复算术数据通路上的开源排序反转，本仓库提供 100% 本地可复现的零调参混合代理 **`eval_ppa/hybrid_proxy.py`**，将开源标准单元门级映射延迟与字级 RTLIL `DP_OP` 融合分析结合，并同屏输出 `<50 ms` 综合契约静态诊断（模型无关的 CAKE JSON 反馈接口）。

### 2.1 `dp_csa_ratio` 数据通路融合修正公式（零拟合参数）

给定候选模块的可综合 SystemVerilog（`--sv`，可选 `--extra-sv`、`--top`），`eval_ppa/hybrid_proxy.py` 执行三步确定性分析（兼容 Ubuntu 24.04 `Yosys 0.33` 与 `0.53+`，自动通过环境变量 `YOSYS` / `YOSYS_ABC` 或 `PATH` 发现工具，使用 `flatten; delete t:$scopeinfo` 避免 0.42+ 专用选项）：

1. **开源标准单元门级映射（`run_yosys_gate_map`）**：
   使用指定标准单元 NLDM Liberty 库（默认 `eval_ppa/cmos4_12nm_proxy.lib`，亦可通过 `--lib` 替换为任意本地自定义 `.lib` 库）运行 Yosys + ABC 最小延迟映射流程（`dch; map -D <target_delay_ps>; topo; buffer; upsize -D <target_delay_ps>; dnsize -D <target_delay_ps>; stime`，默认 `--target-delay-ps 1`），提取 `raw_comb_delay_ps`、`abc_comb_area_um2`、`chip_area_um2` 与 `total_cells`。
2. **字级 RTLIL 连续加减簇识别与 `dp_csa_ratio` 估算（`analyze_rtlil_dp_op`）**：
   - 将候选模块展开为扁平字级 RTLIL DAG（`proc; flatten; delete t:$scopeinfo; opt_expr; opt_clean; opt_muxtree; opt_clean; write_json`，触发器作为静态时序切分点分别计入 `num_ff_cells` 与 `num_comb_cells`），按冻结的教科书级 FO4 比例权重计算未融合关键路径 `ir_unfused_delay`。
   - 在组合 `$add` / `$sub` 子图上提取最大可融合连续簇：当加法器 $u$ 的完整输出位向量无中间位切片地直接馈入加法器 $v$ 的 `A` 或 `B` 输入端，且 $u$ 无非加法器/主输出扇出或与 $v$ 等宽时，建立融合边 $(u, v)$。
   - 对每个包含 `num_add_cells >= 2` 且外部叶子加数 $K = \text{leaf\_addends} \ge 3$（最大位宽 $W = \text{max\_width}$）的连通簇，按标准 3:2 CSA/Wallace 压缩树级数与终级进位传播加法器（CPA）估算融合后延迟：
     $$\text{csa\_stages}(K) = \left\lceil \frac{\ln K}{\ln 1.5} \right\rceil, \qquad \text{fused\_delay} = 2.5 \cdot \text{csa\_stages}(K) + \left(2.0 + \left\lceil \log_2(\max(W, 2)) \right\rceil\right)$$
   - 将每个可融合簇折叠为 `fused_delay` 后重算全图关键路径 `ir_dp_fused_delay`，定义数据通路融合折减系数与零调参混合代理得分（`compute_y2_dp_hybrid`）：
     $$\text{dp\_csa\_ratio} = \frac{\text{ir\_dp\_fused\_delay}}{\text{ir\_unfused\_delay}}, \qquad \text{y2\_dp\_hybrid\_delay\_ps} = \mathrm{round}\!\left(\text{raw\_comb\_delay\_ps} \times \min(1.0,\ \text{dp\_csa\_ratio}),\ 2\right)$$
3. **融合 `<50 ms` IR 综合契约反馈**：
   若同时提供 `--ir <file.ir.json>`，自动调用 `c2ir/ir_lint.py::lint_ir_report` 并将 `cake.ir_lint.v1` 诊断内嵌至 `ir_lint` 与 `dse_feedback`（包含 `blocking_rules`、`advisory_or_info_rules` 与 `actionable_hints`）。

### 2.2 为什么它能纠正算术排序反转（以及诚实边界）

- **修正串行字级累加 vs 手工门级 CSA 的排序反转**：在连续字级累加设计上，`ir_unfused_delay` 随项数 $N$ 线性增长而 `ir_dp_fused_delay` 随 $\log_{1.5}(N)$ 对数压缩，得到 `dp_csa_ratio < 1.0`，自动将可融合字级归约提权至手写门级 XOR/AND/FA 压缩树之前（后者因为显式门级拆解遮蔽了字级 `$add` 簇，其 `dp_csa_ratio = 1.0`，同时被 `DP_OP_CSA_FRAGMENTATION` 报错拦截）。
- **对非算术控制逻辑零扰动**：不含可融合加减簇的纯控制/比较/转发模块自然保持 `dp_csa_ratio = 1.0`，`y2_dp_hybrid_delay_ps == raw_comb_delay_ps`。
- **诚实边界说明**：零调参公式在平衡显式字级加法树上可能出现 `dp_csa_ratio >= 1.0`（截断为 `1.0`），且不对 `SELECT_OP` 类优先选择器平衡施加硬编码经验系数；因此 `eval_ppa/hybrid_proxy.py` 在输出 `Y2_DP_Hybrid_ZeroTune` 数值的同时，始终并行附带 `c2ir/ir_lint.py` 的综合契约诊断（`DP_OP_FUSIBLE_CLUSTER`、`DP_OP_SLICING_BREAK`、`DP_OP_CSA_FRAGMENTATION`、`SELECT_OP_BALANCABLE`、`SERIAL_COMPARE_CHAIN`），让下游 DSE 或工程师在保留筛选池时同时看到定量分数与定性综合契约提示。

### 2.3 本地运行方式（默认开源代理库、自定义 `--lib` 与批量排序）

```bash
# 1. 使用内置开源 12 nm 代理库（eval_ppa/cmos4_12nm_proxy.lib）评估单候选并输出 cake.hybrid_proxy.v1 JSON
python3 eval_ppa/hybrid_proxy.py \
  --sv out/sv/freelist_alloc4_N64_ff4.sv \
  --top freelist_alloc4_N64_ff4 \
  --ir out/ir/freelist_alloc4_N64_ff4.ir.json \
  --json-out out/hybrid_proxy_feedback.json

# 2. 替换为任意本地自定义标准单元 NLDM .lib（仓库外路径，切勿提交专有库至 git），支持 --extra-sv / --target-delay-ps / --candidate-id
python3 eval_ppa/hybrid_proxy.py \
  --sv candidate.sv \
  --extra-sv helper.sv \
  --top candidate_top \
  --lib /path/to/custom_stdcell.lib \
  --target-delay-ps 1 \
  --candidate-id cand_word_add \
  --json-out out/hybrid_proxy_feedback.json

# 3. 批量排序多个候选（manifest 为 [{id, sv, top, ir?}, ...] 或 {"candidates": [...]}）并输出 cake.hybrid_proxy_ranking.v1 JSON
python3 eval_ppa/hybrid_proxy.py \
  --rank-manifest candidates.json \
  --lib eval_ppa/cmos4_12nm_proxy.lib \
  --json-out out/hybrid_proxy_ranking.json
```

亦可在 Python DSE 脚本中直接导入 `eval_ppa/hybrid_proxy.py` 提供的 `evaluate_candidate(...)`、`rank_candidates(...)`、`analyze_rtlil_dp_op(...)`、`run_yosys_gate_map(...)` 与 `compute_y2_dp_hybrid(...)`。

- **单候选 JSON 契约（`schema_version: "cake.hybrid_proxy.v1"`、`proxy_model: "Y2_DP_Hybrid_ZeroTune"`）**：
  - `ppa`：`raw_comb_delay_ps`、`dp_csa_ratio`、`y2_dp_hybrid_delay_ps`、`abc_comb_area_um2`、`chip_area_um2`、`total_cells`、`yosys_map_wall_s`、`rtlil_diag_wall_s`、`total_wall_s`；
  - `rtlil_dp_op`：`top`、`num_rtlil_cells`、`num_comb_cells`、`num_ff_cells`、`num_add_cells`、`max_add_chain_depth`、`num_fusible_csa_clusters`、`fusible_csa_clusters`、`ir_unfused_delay`、`ir_dp_fused_delay`、`dp_csa_ratio`、`ir_area_proxy`；
  - `ir_lint`：内嵌 `cake.ir_lint.v1` 或 `null`；
  - `dse_feedback`：`primary_delay_metric`（`"y2_dp_hybrid_delay_ps"`）、`primary_delay_ps`、`primary_area_um2`、`dp_fusion_adjusted`、`lint_clean_no_errors`、`blocking_rules`、`advisory_or_info_rules`、`actionable_hints`。
- **多候选排序 JSON 契约（`schema_version: "cake.hybrid_proxy_ranking.v1"`）**：
  包含 `candidate_count`、`top1_candidate`、`raw_top1_candidate`、`rank_inversion_corrected` 及 `ranked_candidates[]`（每项保留完整单候选字段并附带 `rank` 与 `raw_rank`）。

---

## 3. STA 报告严谨性准则（绝对禁止的四类误报）

面向高频处理器控制面评估（如 2 GHz / `500 ps` 目标），所有 PPA 报告必须遵守以下四条硬性纪律：

### 准则 A：绝不把“固定周期闭合”等同于“本征最高主频 $F_{\max}$”
- 在固定目标周期 `500 ps` 下综合通过（`WNS = +0.1 ps`），只能说明该模块**满足 `500 ps`（2 GHz）约束**，**不能**用 `500 ps - WNS` 宣称这就是该电路的本征极限延迟或本征 $F_{\max}$。综合器在满足 `WNS >= 0` 后会立刻停止提速，转而回收面积与低漏电单元（RVT 比例上升）。

### 准则 B：必须以多点周期扫描 $T_{\min}^*$（`WNS >= 0 && 0 DRC`）作为真实速度真值
- 真实可达最小周期 $T_{\min}^*$ 必须通过**多点周期扫描（先粗扫、再二分细化至步长 $\le 10\text{ ps}$）**获得，且要求每个通过点同时满足：
  1. `WNS >= 0.00 ps`；
  2. **零设计规则违例（`0 max_fanout`、`0 max_transition`、`0 max_capacitance` DRC）**；
  3. 边界寄存器与时钟不确定度（`clock_uncertainty`）、输入/输出边界约束完全锁定一致。
- 同时报告 **$T_{\min}^*$ 处面积** 与 **膝点（约 `1.05×`–`1.12×` $T_{\min}^*$）处的面积与 Vt 分布**，避免只看极限压榨点的陡峭面积拐点。

### 准则 C：禁止用单点极端过约束（如 `100 ps`）的面积 / Vt 比例做对比
- 实测审计表明，直接下发 `100 ps` 极端过约束虽然有时能近似估计 `eff_period = 100 ps - WNS`，但会产生严重的副产物失真：
  - **总面积虚增 `+6.7%` 至 `+25.8%`**（相对放松膝点甚至高达 **`+61.2%`**）；
  - **低阈值单元（LVT）面积占比虚增 `+11` 至 `+32` 个百分点**；
  - 在多组算术设计上诱发虚假的 `max_fanout` DRC 违例，甚至出现非单调退化（`250 ps` 约束下等效周期反比 `550 ps` 更差 `+92.8 ps`）。
- 因此，**严禁**将极端过约束单点跑出的面积或 Vt 占比当作真实 PPA 对比依据。

### 准则 D：必须量化工具综合噪声底 $\delta$，拒绝把噪声当收益
- 同一份位精确等价 RTL 仅做内部信号重命名与无关赋值重排，在商业综合器中仍会产生随机波动。
- 通过 3 组形式化等价扰动实测（全部经等价性检查证实 bit-exact），我们测得综合标准差 $\sigma_{\max} \approx 3.93\text{ ps}$，据此设定保守噪声底：
  $$\delta = \max(2\sigma_{\max},\ 10\text{ ps}) = 10.0\text{ ps}$$
- 任何 $|\Delta T| \le \delta$（`10 ps`）的周期差异均视为**统计平局（Tie）**，不得宣称“更快”或“显著优化”。

---

## 4. 本仓库的三层 PPA 评估阶梯

| 层级 | 工具与入口 | 单轮耗时 | 核心用途 | 已知边界 |
|---|---|---:|---|---|
| **Layer 0：静态结构与综合契约诊断** | `make lint-ir` / `make seq-lint` (`c2ir/ir_lint.py`) | **`< 50 ms`** | 统一覆盖 v0.1/v0.2 `nodes` 与 v0.3 `comb_nodes`，综合前拦截 6 类结构反模式 + 5 类综合契约结构（`DP_OP` 融合/截断/CSA 碎片化、`SELECT_OP` 平衡、串行多位比较链），输出模型无关 CAKE JSON | 静态结构诊断，不输出物理标准单元面积 |
| **Layer 1：开源代理 STA 与零调参混合代理** | `make ppa` (`eval_ppa/run_yosys_ppa.py`) & `eval_ppa/hybrid_proxy.py` | **秒级–十余秒** | 100% 开源可复现的 CI 门禁与本地 DSE 粗筛；`hybrid_proxy.py` 在 `cmos4_12nm_proxy.lib`（或自定义 `--lib`）上以 `dp_csa_ratio` 修正算术排序反转，并输出统一 CAKE JSON 反馈 | 零调参公式不建模商业工具专有布线与多 Vt 细节，平衡显式加法树与 `SELECT_OP` 平衡结合 Linter 诊断联合判别 |
| **Layer 2：本地商业 12 nm 签核** *(仓库外可选)* | 协作者本地 `results/`（严格 `.gitignore`） | 数十分钟至数小时 | 采用多点周期扫描 $T_{\min}^*$（`WNS >= 0 && 0 DRC`）与量化噪声底 $\delta$ 做最终物理签核 | 严禁将任何商业工艺库、专有单元名或综合二进制库提交至公开仓库 |
