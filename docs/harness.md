# 自动化 Harness 门禁与验证体系（Harness）

本仓库借鉴 **Harnessed Oracle** 工程范式：任何微架构基准、IR 原语/重写 pass 或 Lean 证明改动，只有一次性通过 `make check` 全部自动化门禁才算完成。**严禁通过放宽阈值、跳过测试或写入 `sorry` 来让检查通过。**

---

## 1. 强制门禁矩阵（`make check`）

| 门禁 | 执行命令 | 检查内容 | 失败判定 |
|---|---|---|---|
| **Gate 1：静态卫生与隐私** | `make hygiene` (`scripts/check_hygiene.py`) | 扫描全部受追踪源码与文档（含 `ir_core/`、`tests/`）：禁止个人绝对路径（`/home/<user>`）、专有代工厂/工艺库/Vt 词、专有综合二进制库文件及引用、以及 `.lean` 中任何 `sorry`/`sorryAx` | 任意 1 处命中即报错退出 |
| **Gate 2：确定性 IR 编译链（v0.1/v0.2）** | `make c2ir` (`parse_c_to_ir.py` + `rewrite_ir.py` + `ir_core` + `ir_to_sv.py`) | Clang AST 与 Python Core IR 确定性生成 v0.1/v0.2 IR、执行 `tree` 与 `find_first4_tree` 认证重写并导出全部组合 SV | AST 不匹配、IR 校验失败或生成异常即失败 |
| **Gate 3：综合前结构反模式检查** | `make lint-ir` (`c2ir/ir_lint.py --strict-opt`) | `<100 ms` 静态扫描 6 类反模式（`SERIAL_PRIORITY_CHAIN`、`SERIAL_PREFIX_CHAIN`、`ARITHMETIC_PREFIX_OVERHEAD`、`WIDE_BARREL_SHIFTER`、`SERIAL_ONEHOT_IF_CHAIN`、`HIGH_FANIN_STRUCT_RMW`）；强制全部 `opt`/`ff4` IR 零错误、`ff4` 零告警/零建议 | 任一优化后 IR 存在反模式违例即失败 |
| **Gate 4：组合 Yosys 形式化等价（TV）** | `make tv` (`c2ir/verify_tv.py`) | 使用 Yosys（`equiv_make; equiv_simple; equiv_status -assert`，大位宽算术前缀辅以 canonical AIGER + `yosys-abc cec`）跨 `N ∈ {8, 16, 32, 64}` 形式化证明 `naive === opt` 与 `naive === ff4` 位精确等价（兼容 Yosys 0.33 与 0.53） | 任意 1 组等价检查失败或超时即失败 |
| **Gate 5：Verilator 同周期对拍** | `make cosim` (`c2ir/run_verilator_bench.py`) | 全部生成 SV 通过 `verilator --lint-only -Wall`；C++ 原生可执行程序与 Verilator 生成 RTL 对拍 20 万周期 + 100 万周期测速 | 任意 lint 告警或任意 1 周期输出/校验和不一致即失败 |
| **Gate 6：12 nm 代理物理综合 PPA** | `make ppa` (`eval_ppa/run_yosys_ppa.py`) | 使用 Yosys + ABC + 开源 Logical-Effort 12 nm 代理库（`eval_ppa/cmos4_12nm_proxy.lib`，目标 `500 ps`）映射全部 v0.1 与 v0.2 `FindFirst4` SV，输出延迟/深度/面积对比与 `Spearman ρ` | Yosys 报错、存在未映射单元或缺少延迟/面积字段即失败 |
| **Gate 7：Lean 4 组合/契约/时序证明（v0.2）** | `make lean` (`lean_equiv/run_all_proofs.py`) | 校验三大 v0.2 核心模块（`ParamProofs.lean`、`ContractRefinement.lean`、`SequentialCert.lean`）及全部自动生成的 `Equiv_*`、`ParamInst_*`（含 `ParamInst_findfirst4_*`），记录定理数、耗时与峰值 RSS | 任意证明失败或源码/输出含 `sorry`/`sorryAx` 即失败 |
| **Gate 8：有状态 IR v0.3 生成与 SV 导出** | `make seq-ir` (`ir_core.seq_models` + `c2ir/ir_to_sv_seq.py`) | 确定性生成 33 份 Hardware IR v0.3 JSON（`out/ir_v03/`，覆盖弹性冲刷流水线、有状态 `FIFO`/`FindFirst4` 重命名 `N=8..128` 及组合基线）并导出零 `(* keep *)` 可综合 SV（`out/sv_v03/`） | 任意 IR 校验失败或 SV 导出异常即失败 |
| **Gate 9：Layer B 单步外翻触发器 SV TV** | `make seq-tv` (`c2ir/sv_step_tv.py`) | 对全部 33 份 IR/SV 独立生成 `RefSV(IR)`，经 Yosys `expose -evert-dff` + `select -assert-none` + `equiv_simple`/`yosys-abc cec` 证明次态、同步复位值、输出与时钟逐位等价，写出 `out/sv_step_tv_summary.json` | 任意 1 个模块失配、残留触发器/锁存器或超时即失败 |
| **Gate 10：Layer A 机械 Lean 4 导出与公理审计** | `make seq-lean` (`lean_equiv/run_mech_proofs.py`) | 机械编译 33 份 `Gen_*.lean`（内嵌 SHA-256）并生成 5 份纯 `rfl` 绑定 `Bind_rename_N{8..128}.lean`；编译全部 v0.3 核心与绑定模块、对 **65/65** 公开定理执行 `#print axioms` 审计（严格标准公理、0 `sorry`、0 `bv_decide`）、并校验 Fault 1 被 Lean 拒绝，写出 `out/lean_v03_summary.json` | 任意定理失败、出现非标准公理/`sorry`/`bv_decide` 或 Fault 1 未被拒绝即失败 |
| **Gate 11：全量单元与双向故障注入测试** | `make test` (`tests/test_v02.py` + `tests/test_v03_seq.py` + `tests/test_v03_lean.py`) | 覆盖 v0.2 `IRBuilder`/Linter/TV/隐私测试、v0.3 有状态 IR 校验与 SV 确定性、**6/6 Fault 2** 后端缺陷 fail-closed 检测、以及机械 Lean 导出确定性/SHA-256/静态零 `sorry` 与 Fault 1 检测 | 任意 1 条测试失败即失败 |

---

## 2. PPA 评估方法论与三层阶梯

详见 [docs/ppa_methodology.md](ppa_methodology.md)：

1. **Layer 0（毫秒级，IR 静态检查）**：`make lint-ir` 在综合前直接拦截 6 类已知高频/面积反模式。
2. **Layer 1（秒级，Yosys+ABC 12 nm 代理层）**：`make ppa` 提供 100% 开源可复现的快速粗筛与 CI 门禁。
3. **Layer 2（可选本地扩展，商业 12 nm 9T 签核层）**：协作者可在本地未追踪目录 `tech/` 或 `results/` 中采用多点周期扫描 $T_{\min}^*$（`WNS >= 0 && 0 DRC`）与噪声底 $\delta = 10\text{ ps}$ 进行真实物理签核（严禁将商业库文件提交至公开仓库）。

---

## 3. 持续集成（GitHub Actions）

`.github/workflows/ci.yml` 在 Ubuntu 24.04（`yosys 0.33`、`leanprover/lean4:v4.36.0`、`verilator`、`clang`，超时上限 `30 min`）上对每次 `push` 到 `main` 与每次 PR 自动执行全部 11 道门禁：`make hygiene` → `make c2ir lint-ir` → `make tv` → `make cosim` → `make ppa` → `make lean` → `make seq-ir seq-tv` → `make seq-lean` → `make test`。
