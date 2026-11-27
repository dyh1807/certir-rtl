# 自动化 Harness 门禁与验证体系（Harness）

本仓库借鉴 **Harnessed Oracle** 工程范式：任何微架构基准、IR 重写 pass 或 Lean 证明改动，只有一次性通过 `make check` 全部四道自动化门禁才算完成。**严禁通过放宽阈值、跳过测试或写入 `sorry` 来让检查通过。**

---

## 1. 四道强制门禁（`make check`）

| 门禁 | 执行命令 | 检查内容 | 失败判定 |
|---|---|---|---|
| **Gate 1：静态卫生与隐私** | `make hygiene` (`scripts/check_hygiene.py`) | 扫描全部受追踪源码与文档：禁止个人绝对路径（`/home/<user>`）、禁止专有代工厂/工艺库词、禁止任何 `.lean` 中出现 `sorry`/`sorryAx` | 任意 1 处命中即报错退出 |
| **Gate 2：确定性编译与周期精确对拍** | `make cosim` (`c2ir/run_verilator_bench.py`) | ① Clang AST 确定性解析 → IR → 重写 → SV；② 全部 24 个 SV 通过 `verilator --lint-only -Wall`；③ C++ 原生可执行程序与 Verilator 生成 RTL 对拍 20 万周期 + 100 万周期测速 | 任意 lint 告警或任意 1 周期输出/校验和不一致即失败 |
| **Gate 3：12nm 代理物理综合 PPA** | `make ppa` (`eval_ppa/run_yosys_ppa.py`) | 使用 Yosys + ABC + 开源 Logical-Effort 12nm 代理库（`eval_ppa/cmos4_12nm_proxy.lib`，目标 `500 ps`）映射全部 24 个 SV，提取 `delay_ps`、`ltp_depth`、`cells`、`area_um2`，并与 IR 诊断计算 `Spearman ρ` | Yosys 报错、存在未映射单元或缺少延迟/面积字段即失败 |
| **Gate 4：Lean 4 形式化等价认证** | `make lean` (`lean_equiv/run_all_proofs.py`) | 编译验证 `ParamProofs.lean`（参数化 `∀ N` 归纳定理），并从实际生成的 `out/ir/*.ir.json` 自动生成并校验全部 `Equiv_*` (`bv_decide`) 与 `ParamInst_*` (`O(1)` 实例化)，记录耗时与峰值 RSS | 任意证明失败或输出含 `sorry`/`sorryAx` 即失败 |

---

## 2. PPA 模型与真实综合的阶梯校准机制

当前仓库自带**两层完全开源可复现的 PPA 评估阶梯**，并预留了本地私有签核扩展口（由 `.gitignore` 严格隔离，绝不入库）：

1. **Layer 0（毫秒级，IR 诊断层）**：`c2ir/parse_c_to_ir.py` 内置解析 FO4 深度/延迟模型，毫秒级定位 `O(N)` 串行链与端口冲突，当前与 Layer 1 相关性达 `Spearman ρ = 0.897`。
2. **Layer 1（秒级，Yosys+ABC 12nm 代理层）**：`eval_ppa/run_yosys_ppa.py` 提供基于开源教科书 Logical-Effort 表的门级映射延迟与面积真值。
3. **Layer 2（可选本地扩展，商业综合签核层）**：协作者可在本地未追踪目录 `tech/` 或 `results/` 中接入商业 DC/OpenROAD 签核流程，将真实误差反哺校准 Layer 0 的 FO4 系数（严禁将商业库 `.db`/`.lib` 提交至本公开仓库）。

---

## 3. 持续集成（GitHub Actions）

`.github/workflows/ci.yml` 在每次 `push` 到 `main` 与每次 PR 时自动运行：
- 静态卫生检查（`make hygiene`）
- `Clang AST → IR → 重写 → SystemVerilog` 生成验证（`make c2ir`）
- Lean 4 参数化定理与 `bv_decide` 零 `sorry` 校验（`make lean`）
- Verilator lint 与同周期对拍、Yosys+ABC 综合评估（安装轻量环境后执行）
