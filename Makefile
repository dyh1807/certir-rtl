PYTHON ?= python3
N_LIST ?= 8 16 32 64

.PHONY: help check hygiene c2ir ir-core lint-ir tv cosim ppa lean seq-ir seq-lint seq-tv seq-lean test clean

help:
	@echo "CertIR-RTL v0.3 Harness Targets:"
	@echo "  make check    - 运行全部 12 道门禁（hygiene -> c2ir -> lint-ir -> tv -> cosim -> ppa -> lean -> seq-ir -> seq-lint -> seq-tv -> seq-lean -> test）"
	@echo "  make hygiene  - 静态卫生与隐私门禁（零绝对路径、零专有工艺词与编译库、零 sorry）"
	@echo "  make c2ir     - 运行确定性 C -> IR -> 重写（含 FindFirst4）-> SystemVerilog + Python Core IR 示例"
	@echo "  make ir-core  - 运行嵌入式 Python Core IR v0.2 构建器示例（freelist_alloc4_ir.py）"
	@echo "  make lint-ir  - 综合前结构反模式与综合契约检查（<100 ms，11 条规则，覆盖 out/ir）"
	@echo "  make tv       - 组合 Yosys 形式化等价验证门禁（naive vs opt / FindFirst4，覆盖 N=8..64）"
	@echo "  make cosim    - Verilator lint + 20 万周期同周期位精确对拍 + 100 万周期测速"
	@echo "  make ppa      - Yosys + ABC 12nm 代理库综合时序/面积评估（含 FindFirst4 对比）"
	@echo "  make lean     - v0.2 Lean 4 证明门禁（ParamProofs + ContractRefinement + SequentialCert + 生成实例，零 sorry）"
	@echo "  make seq-ir   - v0.3 有状态 IR 模型生成（33 份 JSON）与确定性 SV 导出（零 (* keep *)）"
	@echo "  make seq-lint - v0.3 有状态 IR 综合前检查（<100 ms，11 条规则，覆盖 out/ir_v03 comb_nodes）"
	@echo "  make seq-tv   - v0.3 Layer B：33/33 独立 RefSV + Yosys expose -evert-dff 单步 SV 翻译验证"
	@echo "  make seq-lean - v0.3 Layer A：机械 IR->Lean 导出 + 纯 rfl 绑定 + 65/65 定理公理审计 + Fault 1 拒绝校验"
	@echo "  make test     - 运行全部 v0.2、v0.3 与综合契约/混合代理 Python 单元测试（tests/test_*.py）"
	@echo "  make clean    - 清理所有构建与生成产物"

check: hygiene c2ir lint-ir tv cosim ppa lean seq-ir seq-lint seq-tv seq-lean test
	@echo "[CERTIR-RTL] ALL v0.2 & v0.3 HARNESS GATES PASSED."

hygiene:
	$(PYTHON) scripts/check_hygiene.py

c2ir:
	$(PYTHON) c2ir/parse_c_to_ir.py --ir-dir out/ir
	$(PYTHON) c2ir/rewrite_ir.py --ir-dir out/ir
	$(PYTHON) -m ir_core.examples.freelist_alloc4_ir --ir-dir out/ir --no-sv
	$(PYTHON) c2ir/ir_to_sv.py --ir-dir out/ir --sv-dir out/sv

ir-core:
	$(PYTHON) -m ir_core.examples.freelist_alloc4_ir --ir-dir out/ir --sv-dir out/sv

lint-ir: c2ir
	$(PYTHON) c2ir/ir_lint.py --strict-opt out/ir --json-out out/ir_lint_summary.json

tv: c2ir
	$(PYTHON) c2ir/verify_tv.py --sv-dir out/sv --json-out out/tv_summary.json

cosim:
	$(PYTHON) c2ir/run_verilator_bench.py

ppa: c2ir
	$(PYTHON) eval_ppa/run_yosys_ppa.py

lean: c2ir
	$(PYTHON) lean_equiv/run_all_proofs.py

seq-ir:
	$(PYTHON) -m ir_core.seq_models --ir-dir out/ir_v03
	$(PYTHON) c2ir/ir_to_sv_seq.py --ir-dir out/ir_v03 --sv-dir out/sv_v03

seq-lint: seq-ir
	$(PYTHON) c2ir/ir_lint.py --strict-opt out/ir_v03 --json-out out/ir_v03_lint_summary.json

seq-tv: seq-ir
	$(PYTHON) c2ir/sv_step_tv.py --ir-dir out/ir_v03 --sv-dir out/sv_v03 --json-out out/sv_step_tv_summary.json

seq-lean: seq-ir
	$(PYTHON) lean_equiv/run_mech_proofs.py --ir-dir out/ir_v03 --gen-dir lean_equiv/generated_v03 --json-out out/lean_v03_summary.json

test:
	$(PYTHON) -m unittest discover -s tests -p "test_*.py" -v

clean:
	rm -rf out lean_equiv/generated lean_equiv/generated_v03 \
	       lean_equiv/lean_proof_summary.json lean_equiv/lean_v03_summary.json \
	       lean_equiv/*.olean lean_equiv/*.olean.* lean_equiv/*.ilean \
	       eval_ppa/ppa_eval_summary.json eval_ppa/ppa_report.md \
	       c2ir/__pycache__ ir_core/__pycache__ ir_core/examples/__pycache__ \
	       lean_equiv/__pycache__ eval_ppa/__pycache__ scripts/__pycache__ tests/__pycache__
