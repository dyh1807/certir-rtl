PYTHON ?= python3
N_LIST ?= 8 16 32 64

.PHONY: help check hygiene c2ir cosim ppa lean clean

help:
	@echo "CertIR-RTL Harness Targets:"
	@echo "  make check    - 运行全部 5 道门禁（hygiene -> c2ir/cosim -> ppa -> lean）"
	@echo "  make hygiene  - 静态卫生与隐私门禁（零绝对路径、零专有工艺词、零 sorry）"
	@echo "  make c2ir     - 运行确定性 C -> IR -> 重写 -> SystemVerilog 编译链"
	@echo "  make cosim    - 运行 Verilator lint + 20 万周期同周期位精确对拍 + 100 万周期测速"
	@echo "  make ppa      - 运行 Yosys + ABC 12nm 代理库综合时序/面积评估与 IR 相关性对标"
	@echo "  make lean     - 运行 Lean 4 参数化 (∀ N) + bv_decide 等价证明（严格零 sorry）"
	@echo "  make clean    - 清理所有构建与生成产物"

check: hygiene cosim ppa lean
	@echo "[CERTIR-RTL] ALL HARNESS GATES PASSED."

hygiene:
	$(PYTHON) scripts/check_hygiene.py

c2ir:
	$(PYTHON) c2ir/parse_c_to_ir.py --ir-dir out/ir
	$(PYTHON) c2ir/rewrite_ir.py --ir-dir out/ir
	$(PYTHON) c2ir/ir_to_sv.py --ir-dir out/ir --sv-dir out/sv

cosim:
	$(PYTHON) c2ir/run_verilator_bench.py

ppa: c2ir
	$(PYTHON) eval_ppa/run_yosys_ppa.py

lean: c2ir
	$(PYTHON) lean_equiv/run_all_proofs.py

clean:
	rm -rf out lean_equiv/generated lean_equiv/lean_proof_summary.json \
	       eval_ppa/ppa_eval_summary.json eval_ppa/ppa_report.md \
	       c2ir/__pycache__ lean_equiv/__pycache__ eval_ppa/__pycache__ scripts/__pycache__
