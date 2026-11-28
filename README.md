# CertIR-RTL

**面向周期精确控制面模型的硬件可实现 IR、Lean 4 形式化认证、综合前反模式检查与确定性 RTL 生成框架**

> **v0.2 重大升级亮点**（详见 [更新日志 CHANGELOG.md](CHANGELOG.md) · [3 分钟看懂 v0.2 升级指南](docs/v0.2_upgrade_guide.md)）：
> - **嵌入式 Python Core IR 构建器（`ir_core/`）**：零外部依赖构造类型化 Hardware IR v0.2 JSON，彻底解耦 Clang AST（同时 100% 向后兼容 v0.1 `c_src/` C++17 前端）。
> - **纯布尔认证原语 `find_first4_tree`（0 算术加法器）**：4 路自由表分配 `N=64` 代理延迟直降 **`50.7%–60.0%`**（`845.6 → 417.3 ps`，直接闭合 `<500 ps / 2 GHz`）、面积直降 **`77.0%–78.5%`**，并免疫商业 12 nm 9T 标准单元综合中的 `DP_OP` 排序反转。
> - **综合前结构反模式 Linter（`make lint-ir`，`<50 ms`）**：在综合前自动拦截 6 类高频/面积反模式（串行优先级/前缀链、冗余算术前缀、宽桶形移位器、独热串行 `if` 链、宽结构体 RMW）。
> - **Yosys 形式化等价门禁（`make tv`）**：`20/20` 组合等价证明覆盖 `N ∈ {8, 16, 32, 64}` 的 `naive === opt` 与 `naive === ff4`（兼容 Yosys 0.33 与 0.53）。
> - **Lean 4.36.0 三大核心零 `sorry` 证明库（`make lean`）**：新增 `ContractRefinement.lean`（`∀ N` `FindFirst4` 等价与分配守恒）与 `SequentialCert.lean`（多周期轨迹守恒、控制/数据双模拟、valid/ready 流水精化），合计 **23 文件 / 69 公开定理 / 137 总定理 / 严格 0 `sorry`**。
> - **诚实 PPA & STA 方法论（[docs/ppa_methodology.md](docs/ppa_methodology.md)）**：系统说明开源代理粗筛 vs 商业综合 `DP_OP` 排序反转、多点周期扫描 $T_{\min}^*$（`WNS ≥ 0 && 0 DRC`）与噪声底 $\delta = 10\text{ ps}$。

> **核心理念（双层分工，互不干扰）**：
> - **高层模型做架构探索（追 IPC）**：保持干净、高速的 `cur/next` 控制面模型或 Python Core IR 描述，专注微架构策略与算法 DSE，绝不为了讨好综合器把模型写丑写慢。
> - **Hardware IR 层做结构级 PPA 优化（追 Fmax / Area）**：100% 确定性提取或构建类型化硬件 IR，毫秒级拦截 6 类结构反模式，再执行认证重写（平衡树 / 并行前缀树 / 纯布尔 `FindFirst4` 树）并确定性导出可综合 SystemVerilog。
> - **Lean 4 + Yosys TV 守等价底线（保正确）**：Lean 4 提供 **参数化 `∀ N` 结构归纳、契约精化与多周期时序证明**（严格零 `sorry`），Yosys TV 对最终生成的 SV 提供全输入空间组合等价兜底。

---

## 1. 整体架构（v0.2）

```mermaid
flowchart LR
  C["c_src/ 周期精确 C++17\n(Clang AST 确定性解析)"] --> IR0["Hardware IR v0.1/v0.2\n(docs/ir_spec.md)"]
  PY["ir_core/ Python Core IR\n(v0.2 · 零依赖直接构图)"] --> IR0
  IR0 --> LINT["ir_lint.py (make lint-ir)\n<50ms 拦截 6 类反模式"]
  IR0 -->|"认证结构重写\n(平衡树 / 前缀树 / FindFirst4)"| IR1["Hardware IR (Optimized / FF4)"]
  IR0 <-->|"Lean 4 证明库 (0 sorry)\nParamProofs + Contract + Sequential"| IR1
  IR1 -->|"确定性代码生成"| SV["可综合 SystemVerilog RTL"]
  SV --> TV["Yosys TV (make tv)\n20/20 形式化等价证明"]
  SV --> VER["Verilator (make cosim)\n120 万周期零误差对拍"]
  SV --> PPA["Yosys + ABC (make ppa)\n12nm 代理 STA / 面积对比"]
```

详见：[v0.2 升级指南](docs/v0.2_upgrade_guide.md) · [CHANGELOG.md](CHANGELOG.md) · [IR v0.2 规范](docs/ir_spec.md) · [PPA 方法论](docs/ppa_methodology.md) · [系统架构](docs/architecture.md) · [Harness 门禁](docs/harness.md) · [协作流程](docs/collaboration.md)

---

## 2. 实测结果（全部经 `make check` 本地实跑验证）

### 2.1 12 nm 代理物理综合时序与面积收益（含 v0.2 纯布尔 `FindFirst4`）

| 模块 | 规模 `N` | 朴素线性链 (`naive`) | 树形/前缀树 (`opt`) | **纯布尔 `FindFirst4` (`ff4`)** | 关键收益 |
|---|---:|---:|---:|---:|---|
| `iq_priority_select` | 32 | `316.9 ps` | **`128.1 ps`** | — | 延迟 **`-59.6%`** (`2.47×`)，`LTP: 32 → 7` |
| `iq_priority_select` | 64 | `613.2 ps` | **`154.3 ps`** | — | 延迟 **`-74.8%`** (`3.97×`)，面积 `-64.1%` |
| `rename_freelist_prefix` | 32 | `1290.9 ps` | `489.2 ps` (`4866 µm²`) | **`344.0 ps`** (`1462 µm²`) | 相对前缀树再降 **`-29.7%`** 延迟、**`-70.0%`** 面积 |
| `rename_freelist_prefix` | **64** | `2672.2 ps` | `845.6 ps` (`13138 µm²`) | **`417.3 ps`** (`3024 µm²`) | 相对前缀树再降 **`-50.7%`** 延迟、**`-77.0%`** 面积，**闭合 2 GHz** |
| `freelist_alloc4` *(Python Core IR, 0 加法器)* | **64** | `3041.7 ps` (`5948 µm²`) | `1177.5 ps` (`13857 µm²`) | **`471.4 ps`** (`2974 µm²`) | 相对前缀树降 **`-60.0%`** 延迟、**`-78.5%`** 面积，**闭合 2 GHz** |
| `ooo_mini_ctrl` (有状态) | 32 | `1290.0 ps` | **`501.9 ps`** | — | 延迟 **`-61.1%`** (`2.57×`) |

> 开源代理与外部商业 12 nm 9T 标准单元综合的排序关系、噪声底 $\delta = 10\text{ ps}$ 与多点扫描规范见 [docs/ppa_methodology.md](docs/ppa_methodology.md)。

### 2.2 Lean 4.36.0 形式化证明库与参数化加速（23/23 通过，严格 0 `sorry`）

| 证明模块 / 类别 | 覆盖定理 | 公开 / 总定理数 | 耗时 / 峰值 RSS |
|---|---|---:|---:|
| `ParamProofs.lean` | `∀ N` 优先选择树、Popcount 树、前缀和树等价 | `4 / 12` | `~1.4 s` / `679 MB` |
| `ContractRefinement.lean` *(v0.2)* | `∀ N` `sat4_prefix_equiv`、`findFirst4_tree_equiv`、`findFirst4_balanced_equiv`、分配守恒 | `21 / 57` | `~2.1 s` / `628 MB` |
| `SequentialCert.lean` *(v0.2)* | `freelist_trace_conservation`、`timing_abstraction_bisim`、`pipe_valid_ready_stream_refinement` | `8 / 20` | `~1.3 s` / `521 MB` |
| `ParamInst_findfirst4_N{8..64}` *(v0.2)* | `FindFirst4` 恒定 `O(1)` 实例化（`N = 8, 16, 32, 64`） | `12 / 12` | `0.97–0.98 s` / `461 MB` |
| `Equiv_*` + `ParamInst_*` *(v0.1 保留)* | 逐实例 `bv_decide` 对比参数化 `O(1)` 实例化（`N=64` 加速 **`~31–38×`**） | `24 / 36` | 全量 23 文件 **0 `sorry`** |

### 2.3 Yosys TV + Verilator 对拍与仿真速度实测

- **Yosys 形式化等价（`make tv`）**：**`20/20`** 组合等价证明全通过（覆盖 `N ∈ {8, 16, 32, 64}` 的 `naive === opt` 与 `naive === ff4`）。
- **Verilator 对拍（`make cosim`）**：全部生成 SV 零警告通过 `verilator --lint-only -Wall`；120 万周期联合仿真 **`0` mismatch**；`N=64` 下干净线性 `naive` C++ 达 **`~3,777 KIPS`**（在 C++ 源码里硬写树形反而慢 `3.43×`），验证了将结构重写下沉至 IR + Lean 4 的必要性。

---

## 3. 快速开始

### 环境依赖
- **C++ / AST / Python**：`clang` / `clang++`（推荐 18+）、`g++`、`python3`（3.10+，零第三方包依赖）
- **RTL 仿真、等价检查与综合**：`verilator`（5.x）、`yosys`（0.33+ / 0.53+，自带 `yosys-abc`）
- **形式化验证**：纯 **Lean 4**（无需 `Mathlib4`，仅需 `elan` + `leanprover/lean4:v4.36.0`，内存 `<1.2 GB`）：
  ```bash
  curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain leanprover/lean4:v4.36.0
  export PATH="$HOME/.elan/bin:$PATH"
  ```

### 一键运行全套 v0.2 Harness 门禁
```bash
make check          # 依次运行全部 8 道门禁：hygiene -> c2ir -> lint-ir -> tv -> cosim -> ppa -> lean -> test
```

分步执行：
```bash
make hygiene        # 静态隐私、硬编码路径、专有工艺词/编译库与零 sorry 检查
make c2ir           # C++17 Clang AST + Python Core IR -> IR 重写（含 FindFirst4）-> SystemVerilog
make ir-core        # 单独运行嵌入式 Python Core IR 构建器示例（freelist_alloc4_ir.py）
make lint-ir        # 综合前 <50ms 结构反模式静态检查（6 类规则）
make tv             # Yosys 形式化等价验证（20 组，覆盖 N=8..64）
make cosim          # Verilator lint + 20 万周期位精确对拍 + 100 万周期测速
make ppa            # Yosys + ABC 12nm 代理库综合时序/面积评估（含 FindFirst4 对比）
make lean           # Lean 4 三大核心模块 + 生成实例等价证明（严格零 sorry）
make test           # 运行 v0.2 Python 单元测试与 fail-closed 测试套件
```

---

## 4. 目录结构与协作分工

- `ir_core/`：嵌入式 Python Core IR v0.2 构建器与独立示例（`freelist_alloc4_ir.py`）
- `c_src/`：受限周期精确 `cur/next` C++17 控制面基准
- `c2ir/`：Clang AST 解析器、结构反模式 Linter（`ir_lint.py`）、认证重写器（`rewrite_ir.py`）、SV 生成器（`ir_to_sv.py`）、Yosys TV（`verify_tv.py`）与 Verilator 对拍脚本
- `lean_equiv/`：Lean 4 三大零 `sorry` 核心库（`ParamProofs.lean`、`ContractRefinement.lean`、`SequentialCert.lean`）、IR→Lean 翻译器与自动化证明门禁
- `eval_ppa/`：开源 12 nm 代理库与 Yosys+ABC 自动化 PPA 评估脚本
- `tests/`：v0.2 单元与集成测试套件（`test_v02.py`）
- `docs/`：中文架构设计、v0.2 升级指南、IR v0.2 契约、PPA 方法论、Harness 门禁与团队协作指南
- `scripts/`：仓库隐私卫生与门禁校验脚本

所有 PR 必须先通过 `make check`，协作流程详见 [CONTRIBUTING.md](CONTRIBUTING.md) 与 [docs/collaboration.md](docs/collaboration.md)。
