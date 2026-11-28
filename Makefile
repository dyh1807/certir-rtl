PYTHON ?= python3
N_LIST ?= 8 16 32 64

.PHONY: help check hygiene c2ir ir-core lint-ir tv cosim ppa lean test clean

help:
	@echo "CertIR-RTL v0.2 Harness Targets:"
	@echo "  make check    - 运行全部 8 道门禁（hygiene -> c2ir -> lint-ir -> tv -> cosim -> ppa -> lean -> test）"
	@echo "  make hygiene  - 静态卫生与隐私门禁（零绝对路径、零专有工艺词与编译库、零 sorry）"
	@echo "  make c2ir     - 运行确定性 C -> IR -> 重写（含 FindFirst4）-> SystemVerilog + Python Core IR 示例"
	@echo "  make ir-core  - 运行嵌入式 Python Core IR 构建器示例（freelist_alloc4_ir.py）"
	@echo "  make lint-ir  - 综合前结构反模式静态检查（<100 ms，拦截 6 类时序/面积反模式）"
	@echo "  make tv       - Yosys 形式化等价验证门禁（naive vs opt / FindFirst4，覆盖 N=8..64）"
	@echo "  make cosim    - Verilator lint + 20 万周期同周期位精确对拍 + 100 万周期测速"
	@echo "  make ppa      - Yosys + ABC 12nm 代理库综合时序/面积评估（含 FindFirst4 对比）"
	@echo "  make lean     - Lean 4 证明门禁（ParamProofs + ContractRefinement + SequentialCert + 生成实例，零 sorry）"
	@echo "  make test     - 运行 v0.2 Python 单元测试套件（tests/test_v02.py）"
	@echo "  make clean    - 清理所有构建与生成产物"

check: hygiene c2ir lint-ir tv cosim ppa lean test
	@echo "[CERTIR-RTL] ALL v0.2 HARNESS GATES PASSED."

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

test:
	$(PYTHON) -m unittest discover -s tests -p "test_*.py" -v

clean:
	rm -rf out lean_equiv/generated lean_equiv/lean_proof_summary.json \
	       eval_ppa/ppa_eval_summary.json eval_ppa/ppa_report.md \
	       c2ir/__pycache__ ir_core/__pycache__ ir_core/examples/__pycache__ \
	       lean_equiv/__pycache__ eval_ppa/__pycache__ scripts/__pycache__ tests/__pycache__
