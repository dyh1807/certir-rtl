## 变更摘要

<!-- 简要描述本次 PR 解决的问题、核心设计改动或新增的基准/定理 -->

## 关联模块

- [ ] `c_src/`（周期精确 C++ 控制面基准）
- [ ] `c2ir/`（Clang AST 解析 / Hardware IR / 重写 / SV 后端）
- [ ] `lean_equiv/`（Lean 4 参数化定理 / IR→Lean / `bv_decide`）
- [ ] `eval_ppa/`（12nm 代理库 / Yosys+ABC PPA 评估）
- [ ] `docs/` 或 `scripts/`（文档 / IR 规范 / Harness 门禁）

## Harness 门禁自检清单（合并前必勾）

- [ ] `make hygiene` 通过（无个人绝对路径、无专有工艺词、无 `sorry`/`sorryAx`）
- [ ] `make cosim` 通过（Verilator 零告警、同周期对拍 `0` mismatch）
- [ ] `make ppa` 通过（Yosys+ABC 正常提取延迟/面积/深度）
- [ ] `make lean` 通过（全部 Lean 4 定理编译通过、严格零 `sorry`）
- [ ] 若修改了 IR 字段，已同步更新 `docs/ir_spec.md` 及两侧适配代码

## 关键实测指标（如适用）

<!-- 贴出本次改动前后的延迟 (ps)、面积 (µm²)、仿真 KIPS 或 Lean 证明耗时/内存对比 -->
