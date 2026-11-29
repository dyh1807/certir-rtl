# CertIR-RTL

**面向周期精确控制面模型的双支柱硬件 IR 框架：综合契约感知静态检查与零调参混合 PPA 代理（Pillar 1）× 有状态 IR v0.3、机械 Lean 4 形式化认证与单步外翻触发器 SV 翻译验证（Pillar 2）**

> **双支柱核心能力一览**（详见 [更新日志 CHANGELOG.md](CHANGELOG.md) · [IR 契约规范](docs/ir_spec.md) · [PPA 方法论](docs/ppa_methodology.md) · [v0.3 升级指南](docs/v0.3_upgrade_guide.md)）：
> - **Pillar 1 — 综合契约感知静态检查、零调参混合代理与模型无关 CAKE 反馈接口**：
>   - **统一 v0.1/v0.2/v0.3 IR 综合前检查（`c2ir/ir_lint.py`）**：同时支持组合 `nodes` 与有状态 `comb_nodes`，`<50 ms` 覆盖 **11 条规则**——6 条结构反模式规则 + 5 条综合契约规则（`DP_OP_FUSIBLE_CLUSTER`、`DP_OP_SLICING_BREAK`、`DP_OP_CSA_FRAGMENTATION`、`SELECT_OP_BALANCABLE`、`SERIAL_COMPARE_CHAIN`），并支持 `info`/`advisory`/`warning`/`error` 四级输出与结构化 JSON 诊断。
>   - **零调参混合代理 `Y2_DP_Hybrid_ZeroTune`（`eval_ppa/hybrid_proxy.py`）**：100% 本地可复现、零拟合参数，在开源标准单元映射延迟（默认 `eval_ppa/cmos4_12nm_proxy.lib`，支持任意自定义 `--lib`）上施加字级 RTLIL `dp_csa_ratio` 数据通路融合修正，修复算术 datapath 上的开源排序反转，并将混合代理分数与 `<50 ms` 综合契约 lint 诊断合并为模型无关的 **CAKE JSON 反馈接口**（兼容 Ubuntu 24.04 `Yosys 0.33` 与 `0.53+`）。
> - **Pillar 2 — 有状态 Hardware IR v0.3 与双层机械形式化验证闭环（Layer A + Layer B）**：
>   - **有状态 Hardware IR v0.3（`ir_core/seq.py` + `ir_core/seq_models.py`）**：一等支持 `state_regs`、`reset_map`、`comb_nodes`、`next_state_map`、`output_map`、`state_read`、`zext`、`trunc`，涵盖 33 个有状态/弹性流水线/组合模型（`stage1_ref`、`stage2_spec_pipe`、`fifo_freelist_rename_N{8..128}`、`ff4_freelist_rename_N{8..128}` 等），100% 向后兼容 v0.1 / v0.2。
>   - **Layer A — SHA-256 机械 IR→Lean 4 导出与零 `bv_decide` 证明库（`make seq-lean`）**：`lean_equiv/ir_to_lean_mech.py` 将 IR v0.3 JSON 确定性编译为 `Gen_<module>.lean`（零人工抄写），`gen_mech_bindings.py` 通过纯 `rfl` 绑定挂接参数化置换双模拟（`StatefulRenameBisim` + `HWRenameRefinement`）与 2 级推测冲刷弹性流水线精化（`SpeculativePipeRefinement`）；**65/65 公开定理**全量通过 `#print axioms` 审计（严格标准公理 `{propext, Classical.choice, Quot.sound}`，**0 `sorry`**、**0 `bv_decide`**）。
>   - **Layer B — 独立 `RefSV(IR)` + Yosys `expose -evert-dff` 单步 SV 翻译验证（`make seq-tv`）**：`c2ir/sv_step_tv.py` 独立于后端 `c2ir/ir_to_sv_seq.py`（零代码共享）生成参考步进核，经触发器外翻断言零隐藏锁存器/异步触发器并证明全部次态、同步复位值、输出与时钟逐位等价（**33/33 PASS**，兼容 Ubuntu 24.04 Yosys 0.33+）。
>   - **双向故障注入闭环（Fault 1 + Fault 2）**：实证两层验证缺一不可——**Fault 1**（跨周期 `flush`-vs-`alloc` 优先级缺陷）绕过局部单周期组合检查但被 Layer A Lean 4 核拒绝并构造 3 周期幽灵提交反例；**Fault 2**（6/6 后端 SV 1-bit 次态/复位/输出注入缺陷）对 Layer A 不可见但被 Layer B **6/6 fail-closed** 拦截。
> - **完整保留全部 v0.1 / v0.2 能力**：`ir_core/` 组合构建器、`c_src/` C++17 Clang AST 前端、纯布尔 `find_first4_tree`（`N=64` 代理延迟 `-50.7%–60.0%`、面积 `-77.0%–78.5%`，闭合 2 GHz）、20/20 组合 Yosys TV（`make tv`）、Verilator 120 万周期对拍（`make cosim`）、12 nm 代理 PPA（`make ppa`）与 v0.2 Lean 4 证明库（`make lean`）。

> **核心理念（双层分工 + 双支柱闭环，互不干扰）**：
> - **高层模型做架构探索（追 IPC）**：保持干净、高速的 `cur/next` 控制面模型或 Python Core IR（v0.2 组合 / v0.3 有状态）描述，专注微架构策略与算法 DSE，绝不为了讨好综合器把模型写丑写慢。
> - **Pillar 1 — 综合契约感知 PPA 筛选（追 Fmax / Area）**：100% 确定性提取或构建类型化硬件 IR，毫秒级运行 11 条结构反模式与综合契约检查，配合零调参 `Y2_DP_Hybrid_ZeroTune` 代理与模型无关 CAKE JSON 反馈指导认证重写，避免开源门级映射的算术排序反转。
> - **Pillar 2 — Lean 4（Layer A）+ Yosys TV（Layer B）闭合端到端可信基**：以 SHA-256 锚定的 IR JSON 为枢纽，Layer A 在 Lean 4 核内机械证明跨状态编码双模拟与改延迟流水线精化，Layer B 对最终导出 SV 完成单步外翻触发器与组合等价兜底。

---

## 1. 整体架构（Pillar 1 + Pillar 2）

```mermaid
flowchart LR
  C["c_src/ 周期精确 C++17\n(Clang AST 确定性解析)"] --> IR0["Hardware IR v0.1/v0.2/v0.3\n(docs/ir_spec.md · SHA-256 锚定)"]
  PY["ir_core/ Python Core IR\n(v0.2 组合 + v0.3 有状态)"] --> IR0
  IR0 --> LINT["Pillar 1: ir_lint.py\n(<50ms · 11 条结构+综合契约规则)"]
  IR0 -->|"v0.2 认证结构重写\n(平衡树 / 前缀树 / FindFirst4)"| IR1["Hardware IR (Optimized / FF4)"]
  IR0 -->|"Pillar 2 Layer A: 机械导出\n(ir_to_lean_mech.py)"| LEANM["Layer A: Lean 4.36.0 核 (make seq-lean)\n纯 rfl 绑定 · 65/65 定理 · 严格标准公理"]
  IR0 <-->|"v0.2 Lean 4 证明库 (make lean)\nParamProofs + Contract + Sequential"| IR1
  IR1 -->|"确定性 SV 生成\n(ir_to_sv.py)"| SV["可综合 SystemVerilog RTL"]
  IR0 -->|"有状态 SV 生成\n(ir_to_sv_seq.py)"| SVS["有状态 SystemVerilog RTL"]
  SV --> TV["Yosys 组合 TV (make tv)\n20/20 形式化等价证明"]
  SVS <-->|"Pillar 2 Layer B: RefSV + evert-DFF\n(make seq-tv · 33/33)"| IR0
  SV --> VER["Verilator (make cosim)\n120 万周期零误差对拍"]
  SV --> PPA["Yosys + ABC (make ppa)\n12nm 代理 STA / 面积对比"]
  SV --> HYB["Pillar 1: hybrid_proxy.py\n(Y2_DP_Hybrid_ZeroTune + CAKE JSON)"]
  LINT --> HYB
```

详见：[v0.3 升级指南](docs/v0.3_upgrade_guide.md) · [v0.2 升级指南](docs/v0.2_upgrade_guide.md) · [CHANGELOG.md](CHANGELOG.md) · [IR v0.3 规范](docs/ir_spec.md) · [PPA 方法论](docs/ppa_methodology.md) · [系统架构](docs/architecture.md) · [Harness 门禁](docs/harness.md) · [协作流程](docs/collaboration.md)

---

## 2. 实测结果（全部经 `make check` 自动化门禁验证）

### 2.1 v0.3 双层机械形式化验证闭环（`make seq-ir seq-tv seq-lean`）

| 验证层 / 套件 | 覆盖范围与门禁内容 | 验证结果 |
|---|---|---|
| **Layer B：单步外翻触发器 SV TV** (`make seq-tv`) | 独立 `RefSV(IR)` + Yosys `expose -evert-dff` + `select -assert-none` + `equiv_simple`/`yosys-abc cec`，覆盖弹性冲刷流水线、有状态 `FIFO`/`FindFirst4` 重命名（`N=8..128`）与组合基线 | **`33/33 PASS`**（次态、复位值、输出、时钟全覆盖，零隐藏锁存器） |
| **Layer A：机械 Lean 4.36.0 证明** (`make seq-lean`) | `IRPrimitives` (3) + `StatefulRenameBisim` (16) + `HWRenameRefinement` (4) + `SpeculativePipeRefinement` (12) + `Bind_rename_N{8..128}` (30，纯 `rfl` 绑定) | **`65/65` 公开定理 PASS**；`#print axioms` 严格标准公理，**`0 sorry` / `0 bv_decide`** |
| **Fault 1：跨周期 `flush` 优先级缺陷** (`seq-lean` + `test_v03_lean`) | `stage2_spec_pipe_W16_bug_flush_prio` 反转 `s1_valid_q` 冲刷优先级（局部单周期输出检查误放过） | **Layer A Lean 4 核拦截拒绝**并形式化证明 3 周期幽灵提交反例 |
| **Fault 2：后端 SV 1-bit/复位/输出缺陷** (`test_v03_seq`) | 在 `ir_to_sv_seq.py` 注入 `lsb_flip` / `reset_corrupt` / `out_lsb_flip`（`stage2_spec_pipe_W16` & `ff4_freelist_rename_N16`，Layer A 盲区） | **Layer B `6/6` fail-closed 拦截**并精准区分复位/次态/输出失配 |

### 2.2 12 nm 代理物理综合时序与面积收益（v0.2 纯布尔 `FindFirst4`）

| 模块 | 规模 `N` | 朴素线性链 (`naive`) | 树形/前缀树 (`opt`) | **纯布尔 `FindFirst4` (`ff4`)** | 关键收益 |
|---|---:|---:|---:|---:|---|
| `iq_priority_select` | 32 | `316.9 ps` | **`128.1 ps`** | — | 延迟 **`-59.6%`** (`2.47×`)，`LTP: 32 → 7` |
| `iq_priority_select` | 64 | `613.2 ps` | **`154.3 ps`** | — | 延迟 **`-74.8%`** (`3.97×`)，面积 `-64.1%` |
| `rename_freelist_prefix` | 32 | `1290.9 ps` | `489.2 ps` (`4866 µm²`) | **`344.0 ps`** (`1462 µm²`) | 相对前缀树再降 **`-29.7%`** 延迟、**`-70.0%`** 面积 |
| `rename_freelist_prefix` | **64** | `2672.2 ps` | `845.6 ps` (`13138 µm²`) | **`417.3 ps`** (`3024 µm²`) | 相对前缀树再降 **`-50.7%`** 延迟、**`-77.0%`** 面积，**闭合 2 GHz** |
| `freelist_alloc4` *(Python Core IR, 0 加法器)* | **64** | `3041.7 ps` (`5948 µm²`) | `1177.5 ps` (`13857 µm²`) | **`471.4 ps`** (`2974 µm²`) | 相对前缀树降 **`-60.0%`** 延迟、**`-78.5%`** 面积，**闭合 2 GHz** |
| `ooo_mini_ctrl` (有状态) | 32 | `1290.0 ps` | **`501.9 ps`** | — | 延迟 **`-61.1%`** (`2.57×`) |

> 开源代理与外部商业 12 nm 9T 标准单元综合的排序关系、噪声底 $\delta = 10\text{ ps}$ 与多点扫描规范见 [docs/ppa_methodology.md](docs/ppa_methodology.md)。

### 2.3 v0.2 Lean 4.36.0 证明库、组合 TV 与 Verilator 对拍实测

- **v0.2 Lean 4 证明库（`make lean`）**：**`23/23`** 文件通过、`69` 条公开定理 / `137` 条总定理、严格 **`0 sorry`**（`ParamProofs.lean` + `ContractRefinement.lean` + `SequentialCert.lean` + `ParamInst_*` / `Equiv_*`）。
- **组合 Yosys 形式化等价（`make tv`）**：**`20/20`** 组合等价证明全通过（覆盖 `N ∈ {8, 16, 32, 64}` 的 `naive === opt` 与 `naive === ff4`）。
- **Verilator 对拍（`make cosim`）**：全部生成 SV 零警告通过 `verilator --lint-only -Wall`；120 万周期联合仿真 **`0` mismatch**；`N=64` 下干净线性 `naive` C++ 达 **`~3,777 KIPS`**（在 C++ 源码里硬写树形反而慢 `3.43×`），验证了将结构重写下沉至 IR + Lean 4 的必要性。

---

## 3. 快速开始

### 环境依赖
- **C++ / AST / Python**：`clang` / `clang++`（推荐 18+）、`g++`、`python3`（3.10+，零第三方包依赖）
- **RTL 仿真、等价检查与综合**：`verilator`（5.x）、`yosys`（0.33+ / 0.53+，自带 `yosys-abc`）
- **形式化验证**：纯 **Lean 4**（无需 `Mathlib4`，仅需 `elan` + `leanprover/lean4:v4.36.0`，内存 `<1.5 GB`）：
  ```bash
  curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain leanprover/lean4:v4.36.0
  export PATH="$HOME/.elan/bin:$PATH"
  ```

### 一键运行全套 Harness 门禁
```bash
make check          # 依次运行全部 12 道门禁：hygiene -> c2ir -> lint-ir -> tv -> cosim -> ppa -> lean -> seq-ir -> seq-lint -> seq-tv -> seq-lean -> test
```

分步执行：
```bash
make hygiene        # 静态隐私、硬编码路径、专有工艺词/编译库与零 sorry 检查
make c2ir           # C++17 Clang AST + Python Core IR -> IR 重写（含 FindFirst4）-> SystemVerilog
make ir-core        # 单独运行嵌入式 Python Core IR v0.2 构建器示例（freelist_alloc4_ir.py）
make lint-ir        # 综合前 <50ms 结构反模式与综合契约检查（11 条规则，覆盖 out/ir）
make tv             # 组合 Yosys 形式化等价验证（20 组，覆盖 N=8..64）
make cosim          # Verilator lint + 20 万周期位精确对拍 + 100 万周期测速
make ppa            # Yosys + ABC 12nm 代理库综合时序/面积评估（含 FindFirst4 对比）
make lean           # v0.2 Lean 4 核心模块 + 生成实例等价证明（严格零 sorry）
make seq-ir         # v0.3 有状态 IR 模型生成（33 份 JSON）与确定性 SV 导出（零 (* keep *)）
make seq-lint       # v0.3 有状态 IR（out/ir_v03 comb_nodes）<50ms 结构反模式与综合契约检查
make seq-tv         # v0.3 Layer B：33/33 独立 RefSV + Yosys expose -evert-dff 单步 SV 翻译验证
make seq-lean       # v0.3 Layer A：机械 IR->Lean 导出 + 纯 rfl 绑定 + 65/65 定理公理审计 + Fault 1 检查
make test           # 运行全部 Python 单元测试、综合契约/混合代理测试与双向故障注入测试
```

单候选 / 多候选零调参混合代理（`Y2_DP_Hybrid_ZeroTune` + 模型无关 CAKE JSON 反馈）：
```bash
# 单候选评估（支持 --extra-sv / --lib / --target-delay-ps / --candidate-id）
python3 eval_ppa/hybrid_proxy.py \
  --sv out/sv/freelist_alloc4_N64_ff4.sv \
  --top freelist_alloc4_N64_ff4 \
  --ir out/ir/freelist_alloc4_N64_ff4.ir.json \
  --json-out out/hybrid_proxy_feedback.json

# 多候选排序（输出 cake.hybrid_proxy_ranking.v1）
python3 eval_ppa/hybrid_proxy.py \
  --rank-manifest candidates.json \
  --lib eval_ppa/cmos4_12nm_proxy.lib \
  --json-out out/hybrid_proxy_ranking.json
```

---

## 4. 目录结构与协作分工

- `ir_core/`：嵌入式 Python Core IR 构建器（v0.2 组合 `builder.py`、`examples/freelist_alloc4_ir.py` + v0.3 有状态 `seq.py`、`seq_models.py`）
- `c_src/`：受限周期精确 `cur/next` C++17 控制面基准
- `c2ir/`：Clang AST 解析器、统一 v0.1/v0.2/v0.3 结构反模式与综合契约 Linter（`ir_lint.py`）、认证重写器（`rewrite_ir.py`）、组合/有状态 SV 生成器（`ir_to_sv.py`、`ir_to_sv_seq.py`）、Yosys 组合与单步外翻触发器 TV（`verify_tv.py`、`sv_step_tv.py`）及 Verilator 对拍脚本
- `lean_equiv/`：Lean 4 零 `sorry` 证明库——v0.2 核心库（`ParamProofs.lean`、`ContractRefinement.lean`、`SequentialCert.lean`、`ir_to_lean.py`、`run_all_proofs.py`）与 v0.3 机械验证栈（`IRPrimitives.lean`、`StatefulRenameBisim.lean`、`HWRenameRefinement.lean`、`SpeculativePipeRefinement.lean`、`ir_to_lean_mech.py`、`gen_mech_bindings.py`、`run_mech_proofs.py`）
- `eval_ppa/`：开源 12 nm 代理库（`cmos4_12nm_proxy.lib`）、Yosys+ABC 自动化 PPA 评估脚本（`run_yosys_ppa.py`）与零调参混合代理 / CAKE 反馈接口（`hybrid_proxy.py`）
- `tests/`：单元与集成测试套件（`test_v02.py`、`test_v03_seq.py`、`test_v03_lean.py`、`test_synth_contract.py`）
- `docs/`：架构设计、v0.3/v0.2 升级指南、IR v0.3 契约与综合契约规范、PPA 方法论与混合代理指南、Harness 门禁与团队协作指南
- `scripts/`：仓库隐私卫生与门禁校验脚本

所有 PR 必须先通过 `make check`，协作流程详见 [CONTRIBUTING.md](CONTRIBUTING.md) 与 [docs/collaboration.md](docs/collaboration.md)。
