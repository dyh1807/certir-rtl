# 团队协作协议与演进路线图（Collaboration）

本文档明确 **`C → IR → RTL`（系统/架构侧）** 与 **`Lean 4`（形式化验证侧）** 的职责边界、接口契约与阶段路线图，确保两侧并行推进、互不阻塞。

---

## 1. 两侧职责与唯一接口契约

两侧通过唯一共享契约 **`docs/ir_spec.md`（`*.ir.json`）** 解耦：

| 模块 | 主要负责方向 | 核心交付物 | 验收标准 |
|---|---|---|---|
| **C → IR → RTL 与 PPA 侧** | `c_src/`、`c2ir/`、`eval_ppa/` | ① 受限周期精确 `cur/next` 控制面基准；② Clang AST 确定性前端与可扩展 Hardware IR；③ IR 亚秒级 PPA 诊断与结构重写 pass；④ 确定性 SV 后端、Verilator 测速/对拍与 Yosys/后端 PPA 校准 | `make cosim` 零告警、零周期误差；`make ppa` 验证优化后真实延迟显著下降 |
| **Lean 4 形式化与认证重写侧** | `lean_equiv/`、`docs/ir_spec.md`（形式语义） | ① Hardware IR 形式化语义定义；② **参数化 `∀ N` 认证重写定理库**（`ParamProofs.lean` 及后续扩展）；③ 自动化 `IR → Lean 4` 翻译与证明策略（`bv_decide` + 参数化实例化 + 未来多周期精化） | `make lean` 100% 通过、**严格零 `sorry`**、参数化实例保持 `O(1)` 证明开销 |

> **关键协同原则（避免“80/20 失衡”与“等接口”）**：
> - `lean_equiv/ir_to_lean.py` 内置了与 `ir_spec.md` 一致的 fixture 模式，Lean 侧无需等待新 C 前端落地即可先行设计和证明新原语定理；
> - 凡新增硬件原语（如 Store-Queue 年龄比较树、MSHR CAM 分配器、多周期流水线切分），双方先共同在 `docs/ir_spec.md` 敲定 10 行 JSON 契约，再各自开 `ir/*` 与 `lean/*` 分支并行实现。

---

## 2. 学术定位与防撞车要点

为了在体系结构顶会（ISCA / MICRO / HPCA / ASPLOS）或 EDA / PL 顶会（DAC / ICCAD / PLDI / OOPSLA）立住不可替代性，团队统一坚守三条红线：

1. **绝不为了凑热点把 Lean 4 用成固定位宽 `eqy` 替代品**：核心卖点是 **参数化 `∀ N` 认证重写 Pass**（一次证明，全 DSE 空间 `O(1)` 复用；已实测 `N=64` 比 `bv_decide` 快 **`37.9×`**）以及后续**跨周期流水线重定时精化证明**。
2. **绝不为了时序重写把 C++ 控制面写丑写慢**：C++ 侧保持干净高速的字级 `cur/next` 表达（专攻架构/IPC 探索），时序结构重写下沉到 IR 层并由 Lean 4 认证，从而兼得 C++ DSE 速度、高频 RTL 与零 `b_{M/R}` 模拟器-RTL 漂移。
3. **坚持真实 OoO 微架构瓶颈驱动**：优先攻克真实高频乱序核里综合器搞不定的字级结构瓶颈，而非玩具组合电路。

---

## 3. 分阶段路线图（Roadmap）

- **Phase 0（已完成，当前 `main`）**：
  - 跑通 `iq_priority_select`、`rename_freelist_prefix`、`ooo_mini_ctrl`（`N ∈ {8,16,32,64}`）完整闭环；
  - 达成 120 万周期 Verilator 零误差、12nm 代理时序 `-62% ~ -75%`、Lean 4 17/17 零 `sorry` 与 `37.9×` 参数化证明加速。
- **Phase 1（近期目标，1–2 周）**：
  - 新增 2–3 个真实 OoO 高难控制面模块：**LSU Store-Queue 年龄优先转发 CAM**、**MSHR 槽分配/合并仲裁器**、**多端口 SRAM 冲突检查与 Banking 改写**；
  - 接入 **CAKE 风格 Agent 迭代闭环**：由 IR 本地化诊断驱动 Agent 自动提议重写或从认证库挑选重写规则，用 Lean 4 自动验收。
- **Phase 2（进阶目标，3–5 周）**：
  - 探索 **跨周期精化（Pipelining / Retiming）**：在 Lean 4 中引入弹性/延迟不敏感接口契约，支持将单周期超频路径切分为两拍流水并验证吞吐/功能等价；
  - 扩展至精简端到端 trace-driven OoO 控制核的 **IPC × Fmax 联合 DSE**，并对标真实商业综合器签核结果。
