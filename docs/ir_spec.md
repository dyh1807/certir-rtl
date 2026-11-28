# Hardware IR v0.2 契约规范（IR Spec）

本文档是 `ir_core/`（嵌入式 Python Core IR 构建器）、`c2ir/`（Clang AST 前端、IR 静态检查、认证重写、SV 后端与 Yosys TV）、`lean_equiv/`（Lean 4 形式化证明）与 `eval_ppa/`（物理 PPA 对标）之间的**唯一接口真相源**。任何对字段或原语的修改，必须同步更新本文档并通过 `make check`。

> **向后兼容承诺**：v0.2 完全兼容 v0.1（`"ir_version": "0.1"` 与 `"0.2"` 均被全部消费者原生接受），所有 v0.1 C++ 控制面基准与门禁保持 100% 不变。

---

## 1. 两条确定性前端路径（均产同一份 IR JSON）

1. **嵌入式 Python Core IR 构建器（`ir_core/`，v0.2 新增，推荐用于快速探索与复杂结构）**：
   - 零外部依赖（纯 Python 标准库），彻底解耦 Clang AST 模板/语法细节；
   - 提供类型安全的 `IRBuilder` / `Signal` 接口，直接构造满足本规范的 `*.ir.json`，与 `c2ir/ir_to_sv.py`、`c2ir/ir_lint.py`、`c2ir/verify_tv.py`、`eval_ppa/`、`lean_equiv/` 无缝互通。
2. **受限周期精确 C++17 子集前端（`c_src/` + `c2ir/parse_c_to_ir.py`，v0.1 保留）**：
   - 基于 `clang -Xclang -ast-dump=json -fsyntax-only` 确定性解析；
   - 要求显式 `cur/next` 状态边界、静态有界数组/循环（如 `N ∈ {8, 16, 32, 64}`）、固定无符号位宽（`bool` / `uint8_t` / `uint32_t` / `uint64_t`）。

---

## 2. IR JSON 顶层结构（`*.ir.json`）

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

### 字段约定

- `ir_version`：`"0.1"` 或 `"0.2"`。
- `variant`：
  - `"naive_linear"`：朴素线性链（`priority_chain` / `prefix_sum_chain`），作为功能参考与优化起点；
  - `"opt_tree"`：并行树形优化（`balanced_select_tree` / `prefix_sum_tree` / `popcount_tree`）；
  - `"opt_findfirst4"`（v0.2 新增）：纯布尔 4 路前导选择树（`find_first4_tree`），**0 算术加法器**，彻底消除多路分配中的算术前缀开销。
- `state_regs`（可选，组合基准为空 `[]`）：每项可声明 `{"name", "width", "array_len", "reset", "write_ports"}`，供 `c2ir/ir_lint.py` 静态拦截宽结构体多写口 RMW 反模式。
- `outputs` 与 `output_map`：标量输出直接映射为 `"port": "node_id"`；数组输出支持按索引展开键 `"alloc_ok[0]": "n0"` 或列表映射 `"alloc_ok": ["n0", ...]`。
- `realizability.diagnostics[]`：每条诊断包含 `severity`、`node_id`、`class`、`depth_est_fo4`、`delay_est_ns` 与可读的 `message`。

---

## 3. 核心原语集合（`node.op`）

### 3.1 基础标量与位级原语
- `const`（`attrs.value`）、`input`（`attrs.port` + 数组端口必选 `attrs.index`）
- `bit_and`、`bit_or`、`bit_xor`、`bit_not`
- `add`、`sub`、`eq`、`lt`、`mux`（3 输入：`sel, when_true, when_false`）
- `shl`、`shr`（v0.2 新增，2 输入：`value, shift_amt`；宽位宽动态移位由 `ir_lint.py` 标记为 `WIDE_BARREL_SHIFTER`）

### 3.2 结构化硬件宏原语（支持认证重写）

| 朴素原语 (`naive_linear`) | 认证优化原语 (`opt_tree` / `opt_findfirst4`) | 语义契约与关键属性 | 对应 Lean 4 形式化定理 |
|---|---|---|---|
| `priority_chain` | `balanced_select_tree` | 输入 `N` 路有效/就绪位；`attrs.entries = N`，`attrs.result ∈ {"valid", "index"}` | `ParamProofs.lean::balancedSelectTree_eq_priorityChain` |
| `prefix_sum_chain` | `prefix_sum_tree` | 输入 `N` 位掩码；`attrs.entries = N`，`attrs.index = i` 输出包含第 `i` 位的前缀和 $\sum_{j=0}^{i} \text{mask}[j]$ | `ParamProofs.lean::prefixSumTree_eq_prefixSumChain` + `renameAlloc_tree_eq_chain` |
| `prefix_sum_chain` (`i = N-1`) | `popcount_tree` | 输入 `N` 位掩码；`attrs.entries = N`，输出总置位数（`COUNT_W = log2(N) + 1`） | `ParamProofs.lean::popcountTree_eq_popcountChain` |
| `prefix_sum_chain` (4-way alloc) | **`find_first4_tree`** *(v0.2 新增)* | 输入 `N` 位掩码（2 的幂且 `N ≥ 4`）；`attrs.entries = N`，`attrs.result ∈ {"valid", "index"}`，`attrs.slot ∈ {0, 1, 2, 3}`。纯布尔平衡归并树输出前 4 个置位索引（`Top4`），**0 算术加法器** | `ContractRefinement.lean::findFirst4_tree_equiv` + `findFirst4_balanced_equiv` + `sat4_prefix_equiv` |
| `onehot_mux_chain` *(v0.2 新增)* | `onehot_select_tree` *(v0.2 新增)* | 输入 `2N` 路（前 `N` 路 1-bit 独热选择位 + 后 `N` 路等宽数据）；`attrs.entries = N`。从 `O(N)` 串行优先级链重写为 `O(log N)` 平衡 AND-OR 树 | Yosys TV + 独热契约 |
| `struct_rmw` *(v0.2 结构诊断)* | 拆分/分体写口数组 | 输入 `(old_struct, new_field)`；`attrs.{struct_width, field_width, write_ports, field_offset}`。用于宽结构体局部字段改写诊断 | — |

---

## 4. 综合前结构反模式静态检查规则（`c2ir/ir_lint.py`，v0.2 新增）

`make lint-ir` 在综合前亚秒级（`<100 ms`）扫描 IR JSON，拦截真实综合实验中反复暴露的 6 类时序/面积反模式：

| 规则 ID | 默认级别 | 触发条件 | 根因与推荐认证重写 |
|---|---|---|---|
| `SERIAL_PRIORITY_CHAIN` | `error` | 存在 `priority_chain` 节点 | `O(N)` 串行优先级扫描；重写为 `balanced_select_tree` |
| `SERIAL_PREFIX_CHAIN` | `error` | 存在 `prefix_sum_chain` 节点 | `O(N)` 串行进位链；4 路分配优先重写为 `find_first4_tree`，全前缀场景重写为 `prefix_sum_tree` |
| `ARITHMETIC_PREFIX_OVERHEAD` | `advisory` | 在 `≤4` 路分配模块中使用 `prefix_sum_tree` | 算术前缀树面积/延迟偏高且易在商业综合器 datapath 重构中触发排序反转；推荐重写为纯布尔 `find_first4_tree` |
| `WIDE_BARREL_SHIFTER` | `error` | `shl`/`shr` 位宽 `≥32` 且移位量非常量 | 宽位向量按动态索引置位（如 `x \| (1 << idx)`）会综合出巨型桶形移位器；改为按索引寻址的 1-bit 数组或独热译码 |
| `SERIAL_ONEHOT_IF_CHAIN` | `error` | 存在 `entries ≥ 8` 的 `onehot_mux_chain`，或深度 `≥8` 的串行 `mux` 级联链 | 独热掩码串行 `if` 链综合为 `O(N)` 多路选择器链；重写为 `onehot_select_tree`（平衡 AND-OR 树） |
| `HIGH_FANIN_STRUCT_RMW` | `error` / `warning` | `struct_rmw`（`struct_width ≥ 128` 且 `write_ports > 2` 或局部窄字段改写）或 `state_regs` 中 `width ≥ 128 ∧ array_len ≥ 16 ∧ write_ports > 2` | 局部字段更新触发整个宽结构体读改写与宽写口膨胀；拆分热字段至独立分体数组 |

---

## 5. 新增原语的扩展流程

1. 先在 `docs/ir_spec.md` 登记新原语的精确输入/输出位宽、属性与语义契约。
2. 在 `lean_equiv/` 补齐对应的参数化 `∀ N` 等价/契约定理（严格零 `sorry`），必要时扩展 `ir_to_lean.py`。
3. 在 `ir_core/builder.py`、`c2ir/parse_c_to_ir.py`、`c2ir/rewrite_ir.py`、`c2ir/ir_to_sv.py`、`c2ir/ir_lint.py` 实现确定性构造、检查、重写与 SV 生成。
4. 在 `tests/test_v02.py` 补充正向与失败闭环测试，并运行 `make check`，确保 `hygiene`、`c2ir`、`lint-ir`、`tv`、`cosim`、`ppa`、`lean`、`test` 全绿。
