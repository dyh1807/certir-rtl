# 贡献与 GitHub 协作指南（CONTRIBUTING）

欢迎参与 `certir-rtl` 协作开发！为保持 `main` 分支始终绿色、代码与证明可复现，请严格遵循以下正规化 GitHub 工作流。

## 1. 分支规范

禁止直接向 `main` 推送未验证提交，请统一使用语义化短生命周期分支：

- `ir/<topic>`：Hardware IR 规范扩展、Clang AST 解析器、IR 重写 pass 或 SV 后端改动
- `lean/<topic>`：Lean 4 参数化定理库、IR→Lean 翻译器或 `bv_decide` 策略优化
- `ppa/<topic>`：IR 解析时序诊断模型校准、Yosys+ABC / 后端评估脚本更新
- `bench/<topic>`：新增周期精确 C++ 微架构控制面基准模块（如 LSU SQ、MSHR、ROB）
- `docs/<topic>` / `fix/<topic>`：文档更新与缺陷修复

## 2. 本地开发与提交流程

```bash
git checkout main && git pull
git checkout -b ir/add-sq-forwarding-cam

# 编写代码 / 修改 IR 契约 / 补全 Lean 证明

make check     # 必过：hygiene + cosim + ppa + lean（零 sorry）
git status     # 确认无 out/、generated/、临时日志混入暂存区
git add ...
git commit -m "ir(lsu): add store-queue age forwarding rewrite and Lean proof"
git push -u origin ir/add-sq-forwarding-cam
```

提交信息推荐使用 Conventional Commits 前缀：`ir:`、`lean:`、`ppa:`、`bench:`、`harness:`、`fix:`、`docs:`。

## 3. Pull Request 规范

- 打开 PR 时按 `.github/PULL_REQUEST_TEMPLATE.md` 逐项勾选。
- **跨接口变更规则**：凡涉及 `docs/ir_spec.md` 字段增改的 PR，必须在同一个 PR 中同步更新 `c2ir/` 与 `lean_equiv/` 的对应适配，保证 `make check` 全绿，避免阻塞另一侧协作者。
- **隐私红线**：本仓库为**公开仓库**，严禁提交任何个人绝对路径、未公开私有实验数据、商业工艺库名称/文件（`.db`/`.lib`/`.ddc`）或内部主机信息（`make hygiene` 会自动拦截）。

## 4. Code Review 要点

- `c2ir/` PR：重点审查 AST 解析确定性、生成 SV 的可综合性与无锁存器、`Verilator` 零告警与零对拍误差。
- `lean_equiv/` PR：重点审查**零 `sorry`**、优先提供参数化 `∀ N` 定理而非仅限固定位宽枚举、证明耗时与内存可控。
- `eval_ppa/` PR：重点审查时序/面积解析准确度及与真实映射网表的一致性。
