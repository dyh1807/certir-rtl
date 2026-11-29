# Hardware IR v0.3 契约规范（IR Spec）

本文档是 `ir_core/`（嵌入式 Python Core IR v0.2 组合构建器与 v0.3 有状态构建器）、`c2ir/`（Clang AST 前端、IR 静态检查、认证重写、组合/有状态 SV 后端与 Yosys TV）、`lean_equiv/`（Lean 4 参数化/契约/时序证明与机械 IR→Lean 导出）以及 `eval_ppa/`（物理 PPA 对标）之间的**唯一接口真相源**。任何对字段、原语或验证契约的修改，必须同步更新本文档并通过 `make check`。

> **向后兼容承诺**：v0.3 完全向后兼容 v0.1 与 v0.2（`"ir_version"` 支持 `"0.1"`、`"0.2"` 与 `"0.3"`），所有 v0.1 C++ 控制面基准与 v0.2 组合优化/Lint/TV/Lean/PPA 门禁保持 100% 不变。

---

## 1. 确定性前端入口（均产出统一契约 IR JSON）

1. **有状态 Python Core IR v0.3 构建器（`ir_core/seq.py`，v0.3 新增）**：
   - 零外部依赖（纯 Python 标准库），通过 `SeqIRBuilder` / `SeqSignal` / `SeqTop4Signals`（在 `ir_core/__init__.py` 中与 v0.2 `Signal` / `Top4Signals` 并行导出，并在 `ir_core/seq.py` 内保留 `Signal` / `Top4Signals` 别名）一等支持时序状态（`state_regs`、`reset_map`、`comb_nodes`、`next_state_map`、`output_map`）；
   - 生成的 `*.ir.json` 直接接入综合前综合契约静态检查（`c2ir/ir_lint.py`），并同时驱动两条独立验证路径：机械编译至 Lean 4（`lean_equiv/ir_to_lean_mech.py`）与确定性生成可综合 SV + 单步外翻触发器 TV（`c2ir/ir_to_sv_seq.py` + `c2ir/sv_step_tv.py`）。
2. **组合嵌入式 Python Core IR v0.2 构建器（`ir_core/builder.py`，v0.2 保留）**：
   - 零外部依赖，面向快速组合微架构探索，与 `c2ir/ir_lint.py`、`c2ir/rewrite_ir.py`、`c2ir/ir_to_sv.py`、`c2ir/verify_tv.py`、`eval_ppa/` 无缝互通。
3. **受限周期精确 C++17 子集前端（`c_src/` + `c2ir/parse_c_to_ir.py`，v0.1 保留）**：
   - 基于 `clang -Xclang -ast-dump=json -fsyntax-only` 确定性解析；
   - 要求显式 `cur/next` 状态边界、静态有界数组/循环（如 `N ∈ {8, 16, 32, 64}`）、固定无符号位宽（`bool` / `uint8_t` / `uint32_t` / `uint64_t`）。

---

## 2. IR JSON 顶层结构（`*.ir.json`）

### 2.1 有状态 Hardware IR v0.3 结构（支持组合与时序）

```json
{
  "ir_version": "0.3",
  "module": "stage2_spec_pipe_W16",
  "variant": "stage2_spec_pipe",
  "params": {"DATA_W": 16, "C1": 23130, "C2": 1},
  "inputs": [
    {"name": "in_valid", "width": 1},
    {"name": "in_data", "width": 16},
    {"name": "out_ready", "width": 1},
    {"name": "flush", "width": 1}
  ],
  "outputs": [
    {"name": "in_ready", "width": 1},
    {"name": "out_valid", "width": 1},
    {"name": "out_data", "width": 16}
  ],
  "state_regs": [
    {"name": "s1_valid", "width": 1, "reset_value": 0},
    {"name": "s1_data", "width": 16, "reset_value": 0},
    {"name": "sk_valid", "width": 1, "reset_value": 0},
    {"name": "sk_data", "width": 16, "reset_value": 0},
    {"name": "s2_valid", "width": 1, "reset_value": 0},
    {"name": "s2_data", "width": 16, "reset_value": 0}
  ],
  "sram_ports": [],
  "reset_map": {
    "s1_valid": 0,
    "s1_data": 0,
    "sk_valid": 0,
    "sk_data": 0,
    "s2_valid": 0,
    "s2_data": 0
  },
  "comb_nodes": [
    {"id": "n0", "op": "input", "width": 1, "inputs": [], "attrs": {"port": "in_valid"}},
    {"id": "n4", "op": "state_read", "width": 1, "inputs": [], "attrs": {"reg": "s1_valid"}},
    "... 其余 SSA 组合节点 n5..n42 ..."
  ],
  "next_state_map": {
    "s1_valid": "n41",
    "s1_data": "n42",
    "sk_valid": "n39",
    "sk_data": "n40",
    "s2_valid": "n37",
    "s2_data": "n38"
  },
  "output_map": {
    "in_ready": "n15",
    "out_valid": "n16",
    "out_data": "n9"
  }
}
```

### 2.2 组合 Hardware IR v0.1 / v0.2 结构（完全向后兼容）

```json
{
  "ir_version": "0.2",
  "module": "freelist_alloc4",
  "variant": "naive_linear | opt_tree | opt_findfirst4",
  "params": {"N": 64, "IDX_W": 6, "W": 4},
  "inputs": [
    {"name": "free_mask", "width": 1, "array_len": 64},
    {"name": "req_valid", "width": 1, "array_len": 4}
  ],
  "outputs": [
    {"name": "alloc_ok", "width": 1, "array_len": 4},
    {"name": "alloc_idx", "width": 6, "array_len": 4},
    {"name": "next_mask", "width": 1, "array_len": 64}
  ],
  "state_regs": [],
  "sram_ports": [],
  "nodes": [ ... ],
  "output_map": {
    "alloc_ok[0]": "n_ok0",
    "alloc_idx[0]": "n_idx0",
    "next_mask[0]": "n_nm0"
  },
  "realizability": {
    "bounded_arrays": true,
    "comb_loop_free": true,
    "port_conflict_free": true,
    "diagnostics": [ ... ]
  }
}
```

### 2.3 字段契约与校验规则（`ir_core/seq.py::validate_seq_ir` / `validate_ir` & `ir_core/builder.py`）

- `ir_version`：`"0.1"`、`"0.2"` 或 `"0.3"`。
- `module`：合法硬件标识符（`[A-Za-z_][A-Za-z0-9_]*`）。
- `variant`：非空字符串：
  - v0.1/v0.2 组合变体：`"naive_linear"`、`"opt_tree"`、`"opt_findfirst4"`；
  - v0.3 有状态/流水线变体：`"stage1_ref"`、`"stage2_spec_pipe"`、`"stage2_spec_pipe_bug_flush_prio"`、`"fifo_freelist"`、`"ff4_freelist"` 等（对应 `fifo_freelist_rename_N{N}` / `ff4_freelist_rename_N{N}` 等模块）。
- `params`：`str → 正整数` 字典。
- `inputs` / `outputs`：每项声明 `{"name", "width"}` 及可选正整数 `"array_len"`；端口名全局唯一，不得与 `state_regs` 或节点 ID 重名。
- `state_regs`：
  - 组合模块为空列表 `[]`；
  - v0.3 有状态模块声明标量或定长数组寄存器 `{"name", "width", "array_len"?, "reset_value"?}`（v0.2 静态 lint 亦允许附加 `"reset"`、`"write_ports"` 字段以诊断宽结构体多写口 RMW）。
- `reset_map` *(v0.3 新增)*：
  - 当 `state_regs` 非空时**必填**，必须精确覆盖全部展开寄存器键（标量 `"r"`、数组元素 `"r[0]" .. "r[L-1]"`）；
  - 每个复位值为整数且严格满足 `0 <= rv < 2^width`，在同步高有效复位 `rst = 1` 时加载；
  - 当 `state_regs` 为空时，必须为空对象 `{}` 或省略。
- `comb_nodes` / `nodes`：
  - v0.3 使用 `"comb_nodes"`（v0.1/v0.2 使用 `"nodes"`，v0.3 解析器 `get_comb_nodes()` 同时兼容两者）；
  - 严格按拓扑序排列的组合 SSA DAG：每个节点的 `inputs` 只能引用之前已定义的节点 `id`，天然保证无组合环。
- `next_state_map` *(v0.3 新增)*：
  - 当 `state_regs` 非空时**必填**，必须精确覆盖全部展开寄存器键，且驱动节点位宽与对应寄存器位宽完全一致；
  - 当 `state_regs` 为空时，必须为空对象 `{}` 或省略。
- `output_map`：
  - 标量输出直接映射为 `"port": "node_id"`；数组输出支持按索引展开键 `"port[0]": "n0"` 或定长列表 `"port": ["n0", ...]`；驱动节点位宽必须与输出端口位宽一致。
- `realizability` *(可选，v0.1/v0.2 静态诊断)*：`diagnostics[]` 每条包含 `severity`、`node_id`、`class`、`depth_est_fo4`、`delay_est_ns` 与可读的 `message`。

---

## 3. 核心原语集合（`node.op`）

### 3.1 基础标量、位宽与状态原语

| 原语 `op` | 引入版本 | 输入个数与位宽约束 | 必需/可选 `attrs` | 语义说明 |
|---|---|---|---|---|
| `const` | v0.1 | `0` 个输入 | `value` (`0 <= value < 2^width`) | 无符号常向量 |
| `input` | v0.1 | `0` 个输入，位宽等于端口位宽 | `port`；数组端口必选 `index` | 读取模块输入端口（或数组元素） |
| `state_read` | **v0.3** | `0` 个输入，位宽等于寄存器位宽 | `reg`；数组寄存器必选 `index` | 读取当前周期触发器现态 `q` |
| `bit_and` / `bit_or` / `bit_xor` | v0.1 | `2` 个等宽输入 `[W, W] → W` | — | 按位与 / 或 / 异或 |
| `bit_not` | v0.1 | `1` 个输入 `[W] → W` | — | 按位取反 |
| `add` / `sub` | v0.1 | `2` 个等宽输入 `[W, W] → W` | — | 模 $2^W$ 无符号加 / 减 |
| `eq` / `lt` | v0.1 | `2` 个等宽输入 `[W, W] → 1` | — | 无符号相等 / 小于比较 |
| `mux` | v0.1 | `3` 个输入 `[1, W, W] → W` | — | `sel ? when_true : when_false` |
| `shl` / `shr` | v0.2 | `2` 个输入 `[W, S>=1] → W` | — | 逻辑左移 / 逻辑右移（宽位宽动态移位由 `ir_lint.py` 标记 `WIDE_BARREL_SHIFTER`） |
| `zext` | **v0.3** | `1` 个输入 `[W_in] → W_out`（`W_in <= W_out`） | — | 无符号零扩展至 `W_out` 位 |
| `trunc` | **v0.3** | `1` 个输入 `[W_in] → W_out`（`lo + W_out <= W_in`） | `lo`（默认 `0`，`>= 0`） | 提取位切片 `[lo + W_out - 1 : lo]` |

### 3.2 结构化硬件宏原语（支持认证重写与跨层形式化证明）

| 朴素原语 (`naive_linear`) | 认证优化原语 (`opt_tree` / `opt_findfirst4` / v0.3) | 语义契约与关键属性 | 对应 Lean 4 形式化定理 / 原语 |
|---|---|---|---|
| `priority_chain` | `balanced_select_tree` | 输入 `N` 路 1-bit 有效位（`N = 2^k >= 2`）；`attrs.entries = N`，`attrs.result ∈ {"valid", "index"}`，位宽 `1` 或 `log2(N)` | `ParamProofs.lean::balancedSelectTree_eq_priorityChain` / `IRPrimitives.lean::opBalancedSelectTree` |
| `prefix_sum_chain` | `prefix_sum_tree` | 输入 `N` 位掩码（`N = 2^k >= 2`）；`attrs.entries = N`，`attrs.index = i` 输出包含第 `i` 位的前缀和 $\sum_{j=0}^{i} \text{mask}[j]$，位宽 `log2(N) + 1` | `ParamProofs.lean::prefixSumTree_eq_prefixSumChain` / `IRPrimitives.lean::opPrefixSumTree` |
| `prefix_sum_chain` (`i = N-1`) | `popcount_tree` | 输入 `N` 位掩码（`N = 2^k >= 2`）；`attrs.entries = N`，输出总置位数，位宽 `log2(N) + 1` | `ParamProofs.lean::popcountTree_eq_popcountChain` / `IRPrimitives.lean::opPopcountTree` |
| `prefix_sum_chain` (4-way alloc) | **`find_first4_tree`** *(v0.2+)* | 输入 `N` 位掩码（`N = 2^k >= 4`）；`attrs.entries = N`，`attrs.result ∈ {"valid", "index"}`，`attrs.slot ∈ {0, 1, 2, 3}`。纯布尔平衡归并树输出前 4 个置位索引（`Top4`），**0 算术加法器** | `ContractRefinement.lean::findFirst4_balanced_equiv` + `StatefulRenameBisim.lean::opFindFirst4Tree_spec` |
| `onehot_mux_chain` *(v0.2+)* | `onehot_select_tree` *(v0.2+)* | 输入 `2N` 路（`N >= 2`，前 `N` 路 1-bit 独热选择位 + 后 `N` 路等宽 `W` 数据）；`attrs.entries = N`。平衡 AND-OR 树选择 | Yosys TV + `IRPrimitives.lean::opOnehotSelectTree` |
| `struct_rmw` *(v0.2 诊断原语)* | 拆分/分体写口数组 | 输入 `(old_struct, new_field)`；`attrs.{struct_width, field_width, write_ports, field_offset}`。用于宽结构体局部字段改写诊断 | — |

---

## 4. v0.3 双层机械形式化验证契约（Layer A + Layer B）

对于跨状态编码优化（如环形 `FIFO` 自由表 ↔ 位向量 `FindFirst4` 自由表）与改变流水延迟的优化（如 1 级组合参考 ↔ 2 级带同周期 `flush` 冲刷的 `valid/ready` 弹性流水线），优化前后并不存在逐周期位精确的组合 SV 等价。Hardware IR v0.3 通过同一份 **SHA-256 锚定的 IR JSON** 传递闭环两层验证：

```
SV_before <--(Layer B: evert-DFF 1-step TV)--> RefSV(IR_before) --- IR_before
                                                                       │ (SHA-256 机械导出)
                                                                       ▼
                                                                 Gen_before.lean
                                                                       ║ (Layer A: Lean 4 核)
                                                                       ▼
                                                                 Gen_after.lean
                                                                       ▲ (SHA-256 机械导出)
SV_after  <--(Layer B: evert-DFF 1-step TV)--> RefSV(IR_after)  --- IR_after
```

### 4.1 Layer A — SHA-256 机械 Lean 4 导出契约（`lean_equiv/ir_to_lean_mech.py`）

- 任意通过 `validate_ir` 的 IR v0.3 JSON 由 `lean_equiv/ir_to_lean_mech.py` 确定性编译为 `lean_equiv/generated_v03/Gen_<module>.lean`（**零人工抄写、零模块特判**），固定导出：
  1. `def irSha256 : String`：源 `.ir.json` 文件原始字节的 SHA-256 哈希；
  2. `structure State`、`structure Input`、`structure Output`（标量 → `BitVec w`，数组 → `List (BitVec w)`）；
  3. `def initState : State`（直接由 `reset_map` 导出）；
  4. `def step (s : State) (inp : Input) : State × Output`（直接将 `comb_nodes`、`next_state_map`、`output_map` 编译至 `lean_equiv/IRPrimitives.lean`）。
- 绑定与公理审计门禁（`lean_equiv/run_mech_proofs.py`）：
  - `Bind_rename_N{8,16,32,64,128}.lean` 与 `SpeculativePipeRefinement.lean` 直接导入机械生成的 `Gen_*.lean`，以纯定义等价（`rfl`）建立精确对应并组合参数化双模拟/精化定理；
  - 全部公开定理强制通过 `#print axioms` 审计，依赖公理严格限定于 `{propext, Classical.choice, Quot.sound}`，禁止 `sorry`、`sorryAx`、`Lean.ofReduceBool`、`Lean.trustCompiler` 与 `bv_decide`。

### 4.2 Layer B — 有状态单步外翻触发器 SV 翻译验证契约（`c2ir/sv_step_tv.py`）

- **有状态 SV 接口与命名契约**（`c2ir/ir_to_sv_seq.py`）：
  - 若 `state_regs` 非空，顶层模块自动声明同步单时钟与高有效同步复位端口 `input wire clk, input wire rst`，零 `(* keep *)` 综合属性；
  - 寄存器在 SV 中声明为 `<name>_q`（数组元素为 `<name>_<i>_q`），全部状态更新在 `always_ff @(posedge clk)` 中以 `if (rst)` 加载精确 `reset_map` 常量、`else` 加载 `next_state_map` 驱动。
- **独立参考步进核 `RefSV(IR)`**：
  - 由 `c2ir/sv_step_tv.py` 直接从 IR JSON 独立生成，与 `c2ir/ir_to_sv_seq.py` **零代码共享**；所有宏原语（`find_first4_tree`、`popcount_tree`、`onehot_select_tree`、`balanced_select_tree`、`prefix_sum_tree`）在 `RefSV(IR)` 中以朴素线性扫描实现，用于独立交叉验证后端平衡树展开。
- **Yosys 触发器外翻与单步组合等价门禁**：
  - 对 `gold`（`RefSV(IR)`）与 `gate`（导出 SV）统一执行触发器外翻（`proc -noopt; expose -evert-dff -sep __ t:$dff; opt_clean`），将每个触发器 `r` 展开为 `r__q`（现态输入）、`r__d`（次态输出，包含 `rst=1` 与 `rst=0` 选择逻辑）及 `r__c`（时钟引脚）；
  - 执行 `select -assert-none t:$*dff* t:$*sdff* t:$*adff* t:$*dlatch*` 严格断言**零隐藏锁存器、零异步/残留触发器**；
  - 通过 Yosys `equiv_make; equiv_simple; equiv_status -assert` 或规范符号表 AIGER + `yosys-abc cec` 对全部 `(cur_state, rst, inputs)` 证明 `SV_step ≡_comb RefSV(IR)`；任一失配均自动拆分 `rst=1` 与 `rst=0` 精确诊断 `RESET_VALUE_MISMATCH`、`NEXT_STATE_OR_OUTPUT_MISMATCH` 或 `RESET_AND_TRANSITION_MISMATCH`（fail-closed）。

---

## 5. 综合前结构反模式与综合契约静态检查规则（`c2ir/ir_lint.py`，统一支持 v0.1 / v0.2 / v0.3）

`c2ir/ir_lint.py` 统一通过 `ir_core` 校验器与节点提取接口（`validate_seq_ir` / `get_comb_nodes` / `is_stateful_ir`）同时支持**组合 Hardware IR v0.1/v0.2（`nodes`）**、**有状态 Hardware IR v0.3（`comb_nodes` + `state_regs`）**以及含扩展综合契约原语（`slice`、`concat`、`fa_sum`、`fa_carry`、`ha_sum`、`ha_carry`、`le`、`gt`、`ge`、`ne`、`priority_chain_data`）的组合/有状态 IR 文档。

- **命令行入口**：
  ```bash
  python3 c2ir/ir_lint.py [targets ...] [--strict-opt] [--fail-on {none,error,warning,advisory,info}] [--json-out PATH]
  ```
  支持一次传入单个或多个文件/目录（例如同时检查 `out/ir out/ir_v03`，或分别由 `make lint-ir` 与 `make seq-lint` 执行），单目录静态扫描耗时 `<50–100 ms`。
- **Python API**：`lint_ir(ir, *, source_label="<memory>") -> list[LintFinding]` 与 `lint_ir_report(ir, *, source_label="<memory>") -> dict`（输出 `cake.ir_lint.v1` 结构化报告）。
- **4 级严重度排序（`SEVERITY_RANK`）**：
  - `info`（rank `0`）：综合契约提示（商业综合器可触发 `DP_OP` 融合或 `SELECT_OP` 平衡的结构特征）；在文本与 JSON 报告中完整输出，**不导致** `--strict-opt` 或 `--fail-on error` 门禁失败。
  - `advisory`（rank `1`）：算法级优化建议（如 `≤4` 路分配仍采用算术前缀树）。
  - `warning`（rank `2`）：潜在高扇入/面积膨胀风险。
  - `error`（rank `3`）：明确的时序/面积反模式或破坏商业综合器 datapath 融合契约的结构缺陷。
- **`--strict-opt` 门禁语义**：
  - `opt_findfirst4` 变体：强制 **0 `error` / 0 `warning` / 0 `advisory`**（允许 `info`）；
  - `naive_linear` 基线变体：校验 Linter 确实命中至少一条串行反模式规则（`SERIAL_PRIORITY_CHAIN`、`SERIAL_PREFIX_CHAIN`、`SERIAL_COMPARE_CHAIN` 或 `SERIAL_ONEHOT_IF_CHAIN`），不因基线预期报错而阻断门禁；
  - `opt_tree` 与全部非基线 v0.3 有状态/组合变体：强制 **0 `error` / 0 `warning`**（允许 `advisory` 与 `info`）。

### 5.1 结构反模式规则（6 条，覆盖 v0.1 / v0.2 `nodes` 与 v0.3 `comb_nodes`）

| 规则 ID | 默认级别 | 触发条件 | 根因与推荐认证重写 |
|---|---|---|---|
| `SERIAL_PRIORITY_CHAIN` | `error` | 存在 `priority_chain` 节点 | `O(N)` 串行优先级扫描；重写为 `balanced_select_tree` |
| `SERIAL_PREFIX_CHAIN` | `error` | 存在 `prefix_sum_chain` 节点 | `O(N)` 串行进位链；4 路分配优先重写为 `find_first4_tree`，全前缀场景重写为 `prefix_sum_tree` |
| `ARITHMETIC_PREFIX_OVERHEAD` | `advisory` | 在 `≤4` 路分配模块中使用 `prefix_sum_tree` | 算术前缀树面积/延迟偏高且易在商业综合器 datapath 重构中触发排序反转；推荐重写为纯布尔 `find_first4_tree` |
| `WIDE_BARREL_SHIFTER` | `error` | `shl`/`shr` 位宽 `≥32` 且移位量非常量 | 宽位向量按动态索引置位（如 `x \| (1 << idx)`）会综合出巨型桶形移位器；改为按索引寻址的 1-bit 数组或独热译码 |
| `SERIAL_ONEHOT_IF_CHAIN` | `error` | 存在 `entries ≥ 8` 的 `onehot_mux_chain`，或深度 `≥8` 的非比较类串行宽位（`width ≥ 2`）`mux` 级联链 | 独热掩码串行 `if` 链综合为 `O(N)` 多路选择器链；重写为 `onehot_select_tree`（平衡 AND-OR 树） |
| `HIGH_FANIN_STRUCT_RMW` | `error` / `warning` | `struct_rmw`（`struct_width ≥ 128` 且 `write_ports > 2` 或 `field_width * 2 ≤ struct_width ∧ write_ports ≥ 2`）或 `state_regs` 中 `width ≥ 128 ∧ array_len ≥ 16 ∧ write_ports > 2` | 局部字段更新触发整个宽结构体读改写与宽写口膨胀；拆分热字段至独立分体数组 |

### 5.2 综合契约感知规则（5 条，`SYNTH_CONTRACT_RULES`）

针对开源门级映射（`Yosys + ABC`）与商业综合器 datapath / 选择器重构之间已证实的排序反转机理（详见 [docs/ppa_methodology.md](ppa_methodology.md)），`c2ir/ir_lint.py` 在综合前静态识别 5 类综合契约结构：

| 规则 ID | 默认级别 | 触发条件 | 综合契约根因与推荐动作 |
|---|---|---|---|
| `DP_OP_FUSIBLE_CLUSTER` | `info` | 最大连续字级 `add`/`sub` 连通簇（经直接边或 `concat`/`zext` 连接）含 `≥8` 个加减节点且中间缩窄位切片断点 `<4` 处 | 商业 datapath 综合可将连续字级加减融合为单个全局 `DP_OP` 风格 CSA/Wallace 压缩树，而开源门级映射不会执行跨加法器 CSA 融合；保留零 `(* keep *)` 的干净字级 `+` 簇，并通过 `eval_ppa/hybrid_proxy.py`（`Y2_DP_Hybrid_ZeroTune`）评估，避免被开源原始延迟误淘汰 |
| `DP_OP_SLICING_BREAK` | `error` | 存在 `≥4` 处位于 `add`/`sub` 之间的中间缩窄位切片/截断断点（`slice`/`trunc` 输出位宽小于源加法器并直接或经 `concat`/`zext` 馈入下游 `add`/`sub`） | 中间位切片截断会打碎商业综合器的全局 `DP_OP` 风格 CSA 融合，退化为多段碎片化进位链；保持连续统一位宽或零扩展字级加法规约 |
| `DP_OP_CSA_FRAGMENTATION` | `error` | 存在 `≥8` 个显式门级 CSA 节点（`fa_sum`/`fa_carry`/`ha_sum`/`ha_carry`），或 `≥32` 个 1-bit `bit_xor` 与 `≥32` 个 1-bit `bit_and`（且 `add`/`sub` `≤4` 个）经 `concat`/位打包逻辑馈入末级 `add`/`sub` | 手工门级 CSA/Wallace 树会遮蔽商业综合器的 `DP_OP` 提取（真实延迟与面积双劣化），同时诱骗开源门级映射误将其排在第一；改为干净的连续字级加法规约并用 `Y2_DP_Hybrid_ZeroTune` 排序，或在 `≤4` 路分配中改用纯布尔 `find_first4_tree` |
| `SELECT_OP_BALANCABLE` | `info` | 存在平坦 1-bit 选择优先扫描（`priority_chain` / `priority_chain_data`），且输入扫描锥中不含深度 `≥8` 的串行多位比较-选择链 | 商业综合器的选择器平衡（`SELECT_OP` 类提取）可将平坦 1-bit 优先扫描折叠为平衡 AOI/OAI 树，而开源门级映射按线性模型估算可能低估其速度；可保留在 DSE 筛选池中与 `balanced_select_tree` / `onehot_select_tree` 并列评估 |
| `SERIAL_COMPARE_CHAIN` | `error` | 存在深度 `≥8` 的线性 `O(N)` 数值比较-多路选择级联链（`lt`/`le`/`gt`/`ge` 驱动线性 `mux` 级联） | 与平坦 1-bit 优先扫描不同，商业综合器无法自动平衡多位数值大小比较链，延迟随 `N` 线性劣化；必须重写为 `O(log N)` 平衡二叉比较归约树或按高位优先的逐位锦标赛树 |

### 5.3 模型无关的 CAKE JSON 反馈契约

为支持自动化微架构 DSE 与 Agent-in-the-Loop 闭环（完全模型无关、确定性无随机成分），`c2ir/ir_lint.py` 与 `eval_ppa/hybrid_proxy.py` 定义了 4 个带版本号的 JSON 契约：

1. **单模块 IR 诊断报告（`schema_version: "cake.ir_lint.v1"`，`c2ir/ir_lint.py::lint_ir_report`）**：
   ```json
   {
     "schema_version": "cake.ir_lint.v1",
     "file": "out/ir_v03/ff4_freelist_rename_N16.ir.json",
     "ir_version": "0.3",
     "module": "ff4_freelist_rename_N16",
     "variant": "ff4_freelist",
     "stateful": true,
     "node_count": 312,
     "state_reg_count": 7,
     "wall_ms": 0.842,
     "counts": {"error": 0, "warning": 0, "advisory": 0, "info": 0},
     "clean_no_errors": true,
     "synthesis_contract": {
       "has_dp_op_fusible_cluster": false,
       "has_dp_op_slicing_break": false,
       "has_dp_op_csa_fragmentation": false,
       "has_select_op_balancable": false,
       "has_serial_compare_chain": false
     },
     "findings": [
       {
         "rule": "DP_OP_FUSIBLE_CLUSTER",
         "severity": "info",
         "file": "...",
         "module": "...",
         "variant": "...",
         "node_id": "n10",
         "message_en": "...",
         "message_zh": "...",
         "suggestion": "...",
         "est_depth_fo4": null,
         "est_delay_ns": null
       }
     ]
   }
   ```
2. **批量 IR 门禁报告（`schema_version: "cake.ir_lint_batch.v1"`，`c2ir/ir_lint.py --json-out`）**：
   顶层字段为 `schema_version`、`files_checked`、`wall_ms`、`counts`（`error`/`warning`/`advisory`/`info`）、`strict_opt`、`passed`、`gate_failures`、`files[]`（每项含 `file`、`ir_version`、`module`、`variant`、`stateful`、`node_count`、`finding_count`、`counts`、`rules`、`synthesis_contract`）与 `findings[]`。
3. **单候选混合代理 + 综合契约统一反馈（`schema_version: "cake.hybrid_proxy.v1"`，`eval_ppa/hybrid_proxy.py --sv ... --json-out`）**：
   顶层字段为 `schema_version`、`proxy_model`（`"Y2_DP_Hybrid_ZeroTune"`）、`candidate_id`、`top`、`sv`、`ir`、`liberty`、`target_delay_ps`、`ppa`、`rtlil_dp_op`、`ir_lint`（内嵌 `cake.ir_lint.v1` 或 `null`）与 `dse_feedback`（含 `primary_delay_metric`、`primary_delay_ps`、`primary_area_um2`、`dp_fusion_adjusted`、`lint_clean_no_errors`、`blocking_rules`、`advisory_or_info_rules`、`actionable_hints`）。
4. **多候选排序报告（`schema_version: "cake.hybrid_proxy_ranking.v1"`，`eval_ppa/hybrid_proxy.py --rank-manifest ... --json-out`）**：
   顶层字段为 `schema_version`、`proxy_model`、`candidate_count`、`top1_candidate`、`raw_top1_candidate`、`rank_inversion_corrected` 与 `ranked_candidates[]`（每项包含单候选完整字段并附加 `rank` 与 `raw_rank`）。各指标定义详见 [docs/ppa_methodology.md](ppa_methodology.md)。

---

## 6. 新增原语的扩展流程

1. 先在 `docs/ir_spec.md` 登记新原语的精确输入/输出位宽、属性与语义契约。
2. 在 `lean_equiv/`（v0.2 组合重写库及/或 v0.3 `IRPrimitives.lean` + `ir_to_lean_mech.py`）补齐语义定义与参数化定理（严格零 `sorry`，v0.3 严格标准公理）。
3. 在 `ir_core/builder.py`、`ir_core/seq.py`、`c2ir/ir_to_sv.py`、`c2ir/ir_to_sv_seq.py`、`c2ir/sv_step_tv.py`（独立 `RefSV` 实现）与 `c2ir/ir_lint.py` 同步实现确定性构造、检查、生成与独立校验。
4. 在 `tests/` 补充正向与 fail-closed 缺陷注入测试，并运行 `make check`，确保全部 v0.2 与 v0.3 门禁全绿。
