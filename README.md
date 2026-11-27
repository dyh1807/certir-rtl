# CertIR-RTL

**面向周期精确 C++ 控制面模型的硬件可实现 IR、Lean 4 形式化等价认证与确定性 RTL 生成框架**

> **核心理念（双层分工，互不干扰）**：
> - **C++ 层做架构探索（追 IPC）**：保持干净、高速、字级（word-level）的 trace-driven `cur/next` 周期精确描述，专注微架构策略、流水线切分、队列/缓存容量与算法 DSE，绝不为了讨好综合器把 C++ 写丑、写慢。
> - **Hardware IR 层做结构级 PPA 优化（追 Fmax / Area）**：通过 Clang AST **100% 确定性**提取类型化硬件 IR，亚秒级输出本地化结构诊断（精准定位 `O(N)` 串行链、端口冲突、组合环），再做 `O(N) → O(log N)` 树形重构并确定性导出可综合 SystemVerilog RTL。
> - **Lean 4 守等价底线（保正确）**：同时支持 **参数化 `∀ N` 结构归纳证明**（一次证完、任意宽度/深度 `O(1)` 实例化，彻底解决固定位宽 SAT/EC 随 `N` 指数爆炸的痛点）与 **固定位宽 `bv_decide`**，严格零 `sorry`，同时也支持验证两份功能等价 C++ 改写之间的等价性。

---

## 1. 整体架构

```mermaid
flowchart LR
  C["受限周期精确 C++17 (cur/next 控制面)\n高速原生仿真 · 架构级 DSE"] -->|"Clang AST 确定性解析"| IR0["Hardware IR (Naive)\n有界数组 / 无组合环 / 端口检查\n亚秒级本地化 PPA 诊断"]
  IR0 -->|"结构级重写\n(树形选择 / 并行前缀树)"| IR1["Hardware IR (Optimized)"]
  IR0 <-->|"Lean 4 等价认证 (零 sorry)\n参数化 ∀ N 归纳 + bv_decide"| IR1
  IR1 -->|"确定性代码生成"| SV["可综合 SystemVerilog RTL"]
  SV --> VER["Verilator\n100% 周期位精确对拍"]
  SV --> PPA["Yosys + ABC\n12nm 代理 STA / 面积验证"]
```

详见：[docs/architecture.md](docs/architecture.md) · [docs/ir_spec.md](docs/ir_spec.md) · [docs/harness.md](docs/harness.md) · [docs/collaboration.md](docs/collaboration.md)

---

## 2. 首个可行性原型实测结果（全部经 `make check` 本地实跑验证）

我们在两个典型的乱序处理器（OoO）高频控制面瓶颈模块上跑通了完整闭环：`iq_priority_select`（发射队列优先选择）与 `rename_freelist_prefix`（4-wide 重命名自由表前缀分配），以及组合两者的有状态控制包装器 `ooo_mini_ctrl`（覆盖 `N ∈ {8, 16, 32, 64}`）：

### 2.1 12nm 代理物理综合时序收益（Yosys 0.71 + ABC + 开源 Logical-Effort 代理库）

| 模块 | 规模 `N` | 朴素线性链延迟 | 认证树形优化延迟 | 时序缩短 | 逻辑深度 (`LTP`) |
|---|---:|---:|---:|---:|---:|
| `iq_priority_select` | 32 | `316.9 ps` | **`128.1 ps`** | **-59.6%** (`2.47×`) | `32 → 7` |
| `iq_priority_select` | 64 | `613.2 ps` | **`154.3 ps`** | **-74.8%** (`3.97×`，面积同时 `-64.1%`) | `64 → 8` |
| `rename_freelist_prefix` | 32 | `1290.9 ps` | **`489.2 ps`** | **-62.1%** (`2.64×`，闭环 `<500 ps / 2 GHz`) | `47 → 27` |
| `rename_freelist_prefix` | 64 | `2672.2 ps` | **`845.6 ps`** | **-68.4%** (`3.16×`) | `82 → 32` |
| `ooo_mini_ctrl` (有状态) | 32 | `1285.2 ps` | **`437.8 ps`** | **-65.9%** (`2.94×`，闭环 `2.28 GHz`) | `47 → 27` |
| `ooo_mini_ctrl` (有状态) | 64 | `2590.2 ps` | **`852.3 ps`** | **-67.1%** (`3.04×`) | `82 → 32` |

- IR 亚秒级解析诊断与映射后 Yosys+ABC 12nm 代理延迟的跨 16 模块排序相关性达 **`Spearman ρ = 0.897`**。

### 2.2 Lean 4.36.0 形式化等价证明：参数化 `∀ N` vs 逐实例位爆破（`bv_decide`）

全部 **17/17** Lean 4 证明通过，**零 `sorry`**（`ParamProofs.lean` 一次性证明 4 个参数化 `∀ N` 定理仅需 **`1.06 s` / `692 MB` 峰值内存**）：

| `rename_freelist_prefix` 规模 `N` | 逐实例位爆破 `bv_decide` (类 SAT/EC) | **Lean 4 参数化 `∀ N` 实例化 (`ParamInst`)** | 加速比 |
|---:|---:|---:|---:|
| `8` | `1.33 s` (`692 MB`) | **`1.08 s`** (`651 MB`) | `1.2×` |
| `16` | `1.94 s` (`738 MB`) | **`1.08 s`** (`649 MB`) | `1.8×` |
| `32` | `5.42 s` (`835 MB`) | **`0.99 s`** (`649 MB`) | `5.5×` |
| `64` | `37.51 s` (`1120 MB`) | **`0.99 s`** (`652 MB`) | **`37.9×`** |

### 2.3 Verilator 同周期位精确对拍与仿真速度实测

- 全部 **24/24** 生成 SV 模块零警告通过 `verilator --lint-only -Wall`。
- 在 `N ∈ {16, 32, 64}` × `{naive, opt}` 共 **120 万周期** 联合仿真中：**`0` 输出不匹配、`0` 校验和不匹配**。
- **关键实证（为何把结构重写留在 IR 层而非硬改 C++）**：在 `N=64` 上，干净线性的 `naive` C++ 跑 **`3,777 KIPS`**（`g++` 编译仅 `0.68 s` vs Verilator `3.4 s`），而在 C++ 源码里硬写树形结构反而拖慢 **`3.43×`**（跌至 `1,101 KIPS`）。将时序结构重写下沉至 IR + Lean 4，才能兼得高速 C++ 仿真与高频 RTL。

---

## 3. 快速开始

### 环境依赖
- **C++ / AST**：`clang` / `clang++`（推荐 18+）、`g++`、`python3`（3.10+）
- **RTL 仿真与综合**：`verilator`（5.x）、`yosys`（0.40+，自带 ABC）
- **形式化验证**：纯 **Lean 4**（无需 `Mathlib4`，仅需 `elan` + `leanprover/lean4:stable`，约 `~3 GB` 磁盘、证明内存 `<1.2 GB`）：
  ```bash
  curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain leanprover/lean4:stable
  export PATH="$HOME/.elan/bin:$PATH"
  ```

### 一键运行全套 Harness 门禁
```bash
make check          # 依次运行：hygiene -> c2ir/cosim -> ppa -> lean (零 sorry)
```

分步执行：
```bash
make hygiene        # 静态隐私、硬编码路径与零 sorry 检查
make c2ir           # Clang AST -> Hardware IR -> IR 重写 -> SystemVerilog
make cosim          # Verilator lint + 20 万周期位精确对拍 + 100 万周期测速
make ppa            # Yosys + ABC 12nm 代理库综合时序/面积评估
make lean           # Lean 4 参数化 (∀ N) + bv_decide 等价验证
```

---

## 4. 目录结构与协作分工

- `c_src/`：受限周期精确 `cur/next` C++17 控制面基准
- `c2ir/`：确定性 Clang AST 解析器、IR 重写器、SV 生成器与 Verilator 对拍脚本
- `lean_equiv/`：Lean 4 参数化定理库（`ParamProofs.lean`）、IR→Lean 翻译器与自动化证明门禁
- `eval_ppa/`：开源 12nm 代理库与 Yosys+ABC 自动化 PPA 评估脚本
- `docs/`：中文架构设计、IR 契约、Harness 门禁与团队协作指南（[协作流程见此](docs/collaboration.md)）
- `scripts/`：仓库卫生与门禁校验脚本

所有 PR 必须先通过 `make check`，协作流程详见 [CONTRIBUTING.md](CONTRIBUTING.md) 与 [docs/collaboration.md](docs/collaboration.md)。
