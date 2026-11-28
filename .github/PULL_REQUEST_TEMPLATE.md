## 变更摘要

<!-- 简要描述本次 PR 解决的问题、核心设计改动或新增的基准/定理 -->

## 关联模块

- [ ] `ir_core/`（嵌入式 Python Core IR 构建器与示例）
- [ ] `c_src/`（周期精确 C++ 控制面基准）
- [ ] `c2ir/`（Clang AST 解析 / Hardware IR / 结构 Linter / 重写 / SV 后端 / Yosys TV）
- [ ] `lean_equiv/`（Lean 4 参数化定理 / 契约精化 / 时序证明 / IR→Lean）
- [ ] `eval_ppa/`（12nm 代理库 / Yosys+ABC PPA 评估）
- [ ] `tests/`、`docs/` 或 `scripts/`（单元测试 / 文档 / IR 规范 / Harness 门禁）

## Harness 门禁自检清单（合并前必勾）

- [ ] `make hygiene` 通过（无个人绝对路径、无专有工艺词/编译库、无 `sorry`/`sorryAx`）
- [ ] `make c2ir` & `make lint-ir` 通过（确定性编译且全部优化/FF4 IR 零结构反模式）
- [ ] `make tv` 通过（Yosys 形式化等价证明 100% PASS）
- [ ] `make cosim` 通过（Verilator 零告警、同周期对拍 `0` mismatch）
- [ ] `make ppa` 通过（Yosys+ABC 正常提取延迟/面积/深度）
- [ ] `make lean` 通过（全部 Lean 4 核心与生成定理编译通过、严格零 `sorry`）
- [ ] `make test` 通过（`tests/test_v02.py` 全绿）
- [ ] 若修改了 IR 字段，已同步更新 `docs/ir_spec.md` 及全部消费者

## 关键实测指标（如适用）

<!-- 贴出本次改动前后的延迟 (ps)、面积 (µm²)、TV/Lean 定理数与耗时对比 -->
