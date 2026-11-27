# Hardware IR v0.1 契约规范（IR Spec）

本文档是 `c2ir/`（前端解析与 RTL 生成）、`lean_equiv/`（形式化等价证明）与 `eval_ppa/`（物理 PPA 对标）之间的**唯一接口真相源**。任何对字段或原语的修改，必须同步更新本文档并通过 `make check`。

---

## 1. 受限周期精确 C++17 子集要求

被 `c2ir/parse_c_to_ir.py`（基于 `clang -Xclang -ast-dump=json -fsyntax-only`）确定性解析的硬件控制面函数须满足：

1. **显式状态边界**：组合逻辑与时序逻辑分离；有状态模块使用显式 `cur`（现态输入/寄存器）与 `next`（次态寄存器/输出）结构体。
2. **静态有界**：所有数组长度与循环边界均为编译期常量（如模板参数 `N ∈ {8, 16, 32, 64}`），禁止动态内存分配、指针算术、递归与无界循环。
3. **固定位宽**：使用 `bool`、`uint8_t`、`uint16_t`、`uint32_t`、`uint64_t` 等显式无符号整数类型。

---

## 2. IR JSON 顶层结构（`*.ir.json`）

```json
{
  "ir_version": "0.1",
  "module": "iq_priority_select",
  "variant": "naive_linear | opt_tree",
  "params": {"N": 32, "IDX_W": 5},
  "inputs": [
    {"name": "valid", "width": 1, "array_len": 32},
    {"name": "ready", "width": 1, "array_len": 32}
  ],
  "outputs": [
    {"name": "grant_valid", "width": 1},
    {"name": "grant_idx", "width": 5}
  ],
  "state_regs": [],
  "sram_ports": [],
  "nodes": [ ... ],
  "output_map": {"grant_valid": "n_v", "grant_idx": "n_idx"},
  "realizability": {
    "bounded_arrays": true,
    "comb_loop_free": true,
    "port_conflict_free": true,
    "diagnostics": [ ... ]
  }
}
```

### 字段约定

- `variant`：取值为 `"naive_linear"`（朴素线性 lower）或 `"opt_tree"`（树形结构优化后）。
- `outputs` 与 `output_map`：标量输出直接映射为 `"port": "node_id"`；数组输出支持列表映射 `"alloc_ok": ["n0", ...]` 或按索引展开键 `"alloc_ok[0]": "n0"`（`lean_equiv/ir_to_lean.py` 原生兼容两种表示）。
- `realizability.diagnostics[]`：每条诊断包含 `severity`、`node_id`、`class`（如 `SERIAL_PRIORITY_CHAIN` / `SERIAL_PREFIX_CHAIN`）、`depth_est_fo4`、`delay_est_ns` 与可读的 `message`。

---

## 3. 核心原语集合（`node.op`）

### 3.1 基础标量与位级原语
- `const`（`attrs.value`）、`input`（`attrs.port` + 可选 `attrs.index`）
- `bit_and`、`bit_or`、`bit_xor`、`bit_not`
- `add`、`sub`、`eq`、`lt`、`mux`（3 输入：`sel, when_true, when_false`）

### 3.2 结构化硬件宏原语（支持认证重写）
| 朴素线性原语 (`naive_linear`) | 认证优化原语 (`opt_tree`) | 语义契约 | 对应 Lean 4 参数化定理 |
|---|---|---|---|
| `priority_chain` | `balanced_select_tree` | 输入 `N` 路有效/就绪位；输出最低有效索引（`attrs.result`: `"valid"`/`"grant_valid"` 或 `"index"`/`"grant_idx"`） | `balancedSelectTree_eq_priorityChain` |
| `prefix_sum_chain` | `prefix_sum_tree` | 输入 `N` 位 `free_mask`；`attrs.index = i` 输出包含第 `i` 位的累加和 $\sum_{j=0}^{i} \text{mask}[j]$ | `prefixSumTree_eq_prefixSumChain` + `renameAlloc_tree_eq_chain` |
| `prefix_sum_chain` (`i = N-1`) | `popcount_tree` | 输入 `N` 位掩码；输出总置位数 | `popcountTree_eq_popcountChain` |

---

## 4. 新增原语的扩展流程

1. 先在 `docs/ir_spec.md` 登记新原语的精确输入/输出位宽与语义契约。
2. 在 `lean_equiv/ParamProofs.lean` 补齐对应的参数化 `∀ N` 等价定理，并在 `ir_to_lean.py` 中接入该原语翻译。
3. 在 `c2ir/parse_c_to_ir.py`、`rewrite_ir.py`、`ir_to_sv.py` 实现确定性解析、重写与 SV 生成。
4. 运行 `make check`，确保 Verilator 对拍、Yosys+ABC PPA 与 Lean 4 证明全绿。
