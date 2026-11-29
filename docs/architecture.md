# 系统架构与双层优化分工（Architecture）

## 1. 为什么需要“C++ 层优化”与“IR 层优化”双层正交分工？

在早期讨论中，一个核心问题是：**优化究竟应该在 C++ 源码上做，还是在 Hardware IR 上做？两者是否冲突？**

答案是：**二者完全不冲突，而是针对两类本质不同的硬件改动进行正交分工，共同构成完整闭环**：

| 优化层级 | 典型改动 | 是否改变周期行为 (IPC) | 为什么必须放在这一层？ | 正确性保障方式 |
|---|---|---|---|---|
| **C++ 控制面层** (`c_src/`) | 切流水/合流水、改队列/ROB/Cache 规模、改替换策略 (LRU→RRIP)、改唤醒/转发/重放策略 | **是**（直接决定 IPC） | C++ 字级 `cur/next` 写法直观、编译秒级、trace-driven 仿真快，极适合人与 Agent 高速做架构级 DSE | 功能测试 / ISS Co-Sim / 架构契约断言 |
| **Hardware IR 层** (`c2ir/` + `lean_equiv/`) | 线性优先链 → 平衡选择树、串行前缀累加 → 并行前缀树、MUX 因子分解、扇出复制 | **否**（严格同周期等价，直接决定 Fmax / Area） | **实测证明**：在 C++ 源码里硬写树形结构反而拖慢仿真 **`3.43×`**（`N=64`: `3777 → 1101 KIPS`）；留在 IR 层可让 C++ 保持最快最干净，同时导出高频 RTL | **Lean 4 形式化等价证明（零 `sorry`）**：参数化 `∀ N` 归纳 + `bv_decide` |

> **兼容支持**：如果 Agent 或开发者确实在 C++ 层写了两个同功能但不同结构的版本（例如 `iq_select_naive` vs `iq_select_tree`），`c2ir` 同样支持将两份 C++ 分别下放到 IR 后交给 Lean 4 证明等价——即**两条路径原生兼容**。

---

## 2. Control / Datapath 分离（借鉴 Trace-Driven 周期等价模型）

传统 HLS 试图把任意 C++（含指针、动态内存、64 位数据运算）直接变成整颗 CPU RTL，往往既失去 C++ 仿真速度又产不出高频微架构。`certir-rtl` 采用 **控制面与数据通路分离**：

- **控制面 / 时序骨架（`C → IR → RTL` 主战场）**：`Rename` 自由表与 RAT、`Issue Queue` 唤醒与年龄选择、`ROB` 指针与重定向、`LSU` Store-Queue 年龄转发 CAM、`MSHR` 与 Cache Tag 仲裁。真实高频 OoO 核 **>90% 的时序违例和复杂验证逃逸集中在控制面**，且控制面不依赖 64 位数据值，天然适配高速 trace-driven 周期精确仿真。
- **标准数据通路（模板挂载）**：`ALU / MUL / FPU / PRF / SRAM` 宏采用已知时序与面积契约的参数化模板，在类型化接口处与 IR 生成的控制面 RTL 无缝拼接。

---

## 3. 借鉴 CAKE（Kernel IR）的三项设计承诺

综合器（Yosys/ABC/DC）对人或 LLM Agent 往往是黑盒（只吐出一个冷冰冰的 `WNS = -0.65 ns`）。本框架把编译器-Agent 协同设计的三大原则落地到硬件领域：

1. **编辑/分析类型化硬件 IR，而非裸源码文本**：显式暴露 `Reg`、有界 `Array/SRAM`、端口数、`priority_chain / balanced_select_tree / prefix_sum_chain / prefix_sum_tree` 等字级硬件原语，在综合前即可静态拦截组合环、数组越界和端口冲突。
2. **返回本地化物理诊断，而非二值通过/失败**：IR 诊断器在毫秒级精确标出违例节点、估算逻辑深度（FO4）与延迟（ns）、归类根因（如 `SERIAL_PRIORITY_CHAIN`、`SERIAL_PREFIX_CHAIN`）并给出可执行的结构重写建议。
3. **验证与成本模型随迭代自进化**：将 Yosys+ABC 与真实综合中暴露的新时序反模式和系统性误差，持续沉淀为新的 IR 静态检查规则、新的 Lean 4 参数化认证重写模板与 FO4 校准系数。

---

## 4. 为什么引入 Lean 4，而不是只用 `yosys eqy` / 固定位宽 SAT？

固定位宽等价检查工具（`eqy`、`Bitwuzla`、`Formality`）在 `N` 较小时很有效，但在参数化 DSE 扫描（`N = 8 → 16 → 32 → 64 → 128`）中必须对每个具体配置反复重跑，且在前缀求和/算术类结构上呈指数级膨胀（实测 `rename_freelist_prefix` 在 `N=64` 上 `bv_decide` 已达 `37.51 s` / `1.12 GB`）。更根本的是，对于**跨状态编码等价**（如环形 `FIFO` ↔ 位向量 `FindFirst4` 物理寄存器置换双模拟 `∃ π : PhysPerm N`）以及**改变流水延迟的弹性精化**（1 级组合参考 → 2 级带同周期 `flush` 的 `valid/ready` 流水线），纯位级组合等价检查（`cec`）根本不适用，而无关系环境约束的位级时序等价检查（`dsec`）也会因物理寄存器编号差异或周期延迟差异直接报错。

**Lean 4 的核心护城河在于参数化 `∀ N` / `∀ W` 结构归纳与关系精化认证**：
- 在 v0.2 `lean_equiv/ParamProofs.lean` 与 `ContractRefinement.lean` 中，对任意队列深度 `N` 一次性证明组合等价，并以 `O(1)` 恒定开销实例化；
- 在 v0.3 机械验证套件（`StatefulRenameBisim.lean`、`HWRenameRefinement.lean`、`SpeculativePipeRefinement.lean`）中，完全摒弃 `bv_decide`，仅依赖严格标准公理（`propext`、`Classical.choice`、`Quot.sound`）完成任意规模置换双模拟与弹性流水线精化，并通过机械生成的纯 `rfl` 绑定直接挂接导出 IR。

---

## 5. v0.3 双层机械形式化闭环：为什么需要 Layer A + Layer B 联合兜底？

在有状态微架构与改延迟优化中，**单一验证层无法闭合端到端可信基（TCB）**。`certir-rtl v0.3` 以同一份 **SHA-256 锚定的有状态 Hardware IR v0.3 JSON**（`docs/ir_spec.md`）作为枢纽，构建传递闭环：

1. **Layer A — 机械 IR→Lean 4 精化与双模拟（`lean_equiv/ir_to_lean_mech.py` + `run_mech_proofs.py`）**：
   - 将 IR v0.3 JSON 确定性编译为 `lean_equiv/generated_v03/Gen_<module>.lean`（内嵌源 JSON 的 SHA-256 哈希，零人工抄写）；
   - 通过纯 `rfl` 绑定将机械导出的 `initState`/`step` 与参数化 Lean 4 定理无缝对接，验证跨周期协议、工作守恒、checkpoint/flush 语义与流精化；
   - **不可替代性（Fault 1 实证）**：当 `stage2_spec_pipe_W16_bug_flush_prio` 反转 `s1_valid_q` 的 `flush`-vs-`alloc` 优先级时，单周期输出对比全部误报通过，而 Layer A Lean 核直接拒绝并在核内构造出 3 周期幽灵提交反例。
2. **Layer B — 独立 `RefSV(IR)` + Yosys 触发器外翻单步 SV TV（`c2ir/sv_step_tv.py`）**：
   - 独立于 `c2ir/ir_to_sv_seq.py`（零代码共享）直接由 IR JSON 生成朴素线性参考步进核 `RefSV(IR)`；
   - 对 `RefSV` 与导出 SV 统一执行 `proc -noopt; expose -evert-dff -sep __ t:$dff; opt_clean` 及 `select -assert-none t:$*dff* t:$*sdff* t:$*adff* t:$*dlatch*`，在全部 `(cur_state, rst, inputs)` 空间上证明次态、同步复位值、输出与时钟归属逐位精确一致；
   - **不可替代性（Fault 2 实证）**：当后端 `ir_to_sv_seq.py` 存在单比特次态/复位/输出生成缺陷而 IR 未变时，Layer A 完全盲区，而 Layer B 以 **6/6 fail-closed** 精准拦截并定位失配类型。

由此，后端 SV 代码生成器（`c2ir/ir_to_sv_seq.py`）与微架构重写规则均被**移出 TCB**；保留在 TCB 内的仅有 Lean 4.36.0 标准核、Yosys/`yosys-abc` 单步组合等价器、小而可审计的 IR 语义桥（`IRPrimitives.lean` + `ir_to_lean_mech.py` ↔ `RefSV(IR)`）及由工具断言的同步单时钟复位契约。详见 [docs/v0.3_upgrade_guide.md](v0.3_upgrade_guide.md)。
