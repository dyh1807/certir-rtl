#!/usr/bin/env python3
"""Unit and integration tests for CertIR-RTL v0.3 Stateful IR, SV emitter, and one-step TV.

Covers:
  - Stateful Hardware IR v0.3 builder & JSON schema validation (plus v0.2 backward compat)
  - Deterministic generation of all 33 v0.3 IR JSON models
  - Deterministic synthesizable SV emission with zero `(* keep *)` attributes
  - One-step sequential Translation Validation (`RefSV(IR)` + Yosys `expose -evert-dff`
    + `equiv_simple` and `yosys-abc cec`) on representative stateful & combinational modules
  - All 6/6 Fault 2 backend SV emitter bug fail-closed detections (`lsb_flip`,
    `reset_corrupt`, `out_lsb_flip` across `stage2_spec_pipe_W16` and `ff4_freelist_rename_N16`)
    with accurate diagnostic classification (`RESET_VALUE_MISMATCH` vs
    `NEXT_STATE_OR_OUTPUT_MISMATCH`)
"""

from __future__ import annotations

import copy
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
for extra in (ROOT, ROOT / "c2ir"):
    if str(extra) not in sys.path:
        sys.path.insert(0, str(extra))

import ir_core  # noqa: E402
from ir_core import (  # noqa: E402
    IR_VERSION,
    SEQ_IR_VERSION,
    IRBuilder,
    IRValidationError,
    SeqIRBuilder,
    is_stateful_ir,
    read_seq_ir_json,
    validate_seq_ir,
    write_seq_ir_json,
)
from ir_core.seq_models import (  # noqa: E402
    build_comb_freelist_alloc4,
    build_ff4_freelist_rename,
    build_fifo_freelist_rename,
    build_stage1_ref,
    build_stage2_spec_pipe,
    generate_all,
)
from ir_to_sv_seq import SeqSVEmitter, emit_sv_file  # noqa: E402
from sv_step_tv import (  # noqa: E402
    resolve_yosys,
    resolve_yosys_abc,
    verify_sv_step,
    verify_transitive_pair,
)


class TestSeqIRv03Schema(unittest.TestCase):
    def test_v03_exports_and_v02_backward_compat(self) -> None:
        self.assertEqual(IR_VERSION, "0.2")
        self.assertEqual(SEQ_IR_VERSION, "0.3")
        self.assertIs(ir_core.IRValidationError, IRValidationError)
        self.assertIs(ir_core.builder.IRValidationError, ir_core.seq.IRValidationError)
        # Ensure v0.2 builder still functions identically.
        b = IRBuilder("compat_v02", variant="opt_tree", params={"N": 4, "IDX_W": 2})
        bits = b.input("v", 1, 4)
        assert isinstance(bits, list)
        b.output("gv", 1)
        b.output("gi", 2)
        gv, gi = b.balanced_select_tree(bits)
        b.bind_output("gv", gv)
        b.bind_output("gi", gi)
        doc = b.build()
        self.assertEqual(doc["ir_version"], "0.2")
        ir_core.validate_ir(doc)

    def test_all_33_models_generate_and_validate(self) -> None:
        with tempfile.TemporaryDirectory(prefix="test-v03-ir-") as td:
            ir_dir = Path(td)
            paths = generate_all(ir_dir)
            self.assertEqual(len(paths), 33)
            stateful_count = 0
            comb_count = 0
            for p in paths:
                doc = read_seq_ir_json(p)
                self.assertEqual(doc["ir_version"], "0.3")
                self.assertEqual(p.name, f"{doc['module']}.ir.json")
                if is_stateful_ir(doc):
                    stateful_count += 1
                    self.assertTrue(len(doc["reset_map"]) > 0)
                    self.assertEqual(set(doc["reset_map"]), set(doc["next_state_map"]))
                else:
                    comb_count += 1
                    self.assertEqual(doc["reset_map"], {})
                    self.assertEqual(doc["next_state_map"], {})
            self.assertEqual(stateful_count, 12)
            self.assertEqual(comb_count, 21)

    def test_validation_rejects_malformed_stateful_ir(self) -> None:
        base = build_stage2_spec_pipe(16)
        validate_seq_ir(base)

        # Missing reset_map entry
        bad_reset_missing = copy.deepcopy(base)
        del bad_reset_missing["reset_map"]["s1_valid"]
        with self.assertRaises(IRValidationError):
            validate_seq_ir(bad_reset_missing)

        # Out-of-range reset_map value for 1-bit reg
        bad_reset_range = copy.deepcopy(base)
        bad_reset_range["reset_map"]["s1_valid"] = 2
        with self.assertRaises(IRValidationError):
            validate_seq_ir(bad_reset_range)

        # Missing next_state_map entry
        bad_next_missing = copy.deepcopy(base)
        del bad_next_missing["next_state_map"]["s2_data"]
        with self.assertRaises(IRValidationError):
            validate_seq_ir(bad_next_missing)

        # Width mismatch in next_state_map (1-bit driver assigned to 16-bit reg)
        bad_next_width = copy.deepcopy(base)
        bad_next_width["next_state_map"]["s2_data"] = bad_next_width["next_state_map"]["s2_valid"]
        with self.assertRaises(IRValidationError):
            validate_seq_ir(bad_next_width)

        # Non-empty reset_map on stateless IR
        bad_stateless = copy.deepcopy(build_stage1_ref(16))
        bad_stateless["reset_map"] = {"phantom": 0}
        with self.assertRaises(IRValidationError):
            validate_seq_ir(bad_stateless)

        # Unknown register in state_read
        bad_state_read = copy.deepcopy(base)
        for node in bad_state_read["comb_nodes"]:
            if node["op"] == "state_read":
                node["attrs"]["reg"] = "nonexistent_reg"
                break
        with self.assertRaises(IRValidationError):
            validate_seq_ir(bad_state_read)

        # Out-of-order / cyclic comb_nodes dependency
        bad_cycle = copy.deepcopy(base)
        bad_cycle["comb_nodes"][0]["inputs"] = [bad_cycle["comb_nodes"][-1]["id"]]
        with self.assertRaises(IRValidationError):
            validate_seq_ir(bad_cycle)

        # Builder guards on zext/trunc
        b = SeqIRBuilder("bad_cast", variant="test")
        x = b.input("x", 8)
        assert not isinstance(x, list)
        with self.assertRaises(IRValidationError):
            x.zext(4)
        with self.assertRaises(IRValidationError):
            x.trunc(4, lo=6)


class TestDeterministicSeqSVEmission(unittest.TestCase):
    def test_deterministic_sv_and_zero_keep(self) -> None:
        docs = [
            build_stage1_ref(16),
            build_stage2_spec_pipe(16),
            build_fifo_freelist_rename(16),
            build_ff4_freelist_rename(16),
            build_comb_freelist_alloc4(16, ff4=True),
        ]
        for doc in docs:
            sv1 = SeqSVEmitter(doc).emit()
            sv2 = SeqSVEmitter(doc).emit()
            self.assertEqual(sv1, sv2, f"SV emission not deterministic for {doc['module']}")
            self.assertNotIn("(* keep *)", sv1, f"found (* keep *) in {doc['module']}")
            if is_stateful_ir(doc):
                self.assertIn("input wire clk", sv1)
                self.assertIn("input wire rst", sv1)
                self.assertIn("always_ff @(posedge clk) begin", sv1)
                self.assertIn("if (rst) begin", sv1)
            else:
                self.assertNotIn("always_ff", sv1)
                self.assertNotIn("input wire clk", sv1)


class TestOneStepSequentialTV(unittest.TestCase):
    def test_representative_stateful_and_comb_tv_pass(self) -> None:
        yosys_bin = resolve_yosys()
        abc_bin = resolve_yosys_abc(yosys_bin)
        models = [
            build_stage1_ref(16),
            build_stage2_spec_pipe(16),
            build_fifo_freelist_rename(8),
            build_ff4_freelist_rename(8),
            build_fifo_freelist_rename(16),
            build_ff4_freelist_rename(16),
        ]
        with tempfile.TemporaryDirectory(prefix="test-v03-tv-") as td:
            work = Path(td)
            paths: dict[str, tuple[Path, Path]] = {}
            for doc in models:
                mod = doc["module"]
                ir_p = work / f"{mod}.ir.json"
                sv_p = work / f"{mod}.sv"
                write_seq_ir_json(ir_p, doc)
                emit_sv_file(ir_p, sv_p)
                paths[mod] = (ir_p, sv_p)

                res = verify_sv_step(ir_p, sv_p)
                self.assertTrue(res.passed, f"TV failed for {mod}: {res.failure_kind} {res.detail}")
                self.assertTrue(res.reset_and_step_checked)
                self.assertIsNone(res.failure_kind)
                self.assertEqual(len(res.ir_sha256), 64)
                self.assertEqual(len(res.sv_sha256), 64)

            # Cross-check BOTH equiv_simple and abc_cec engines on stateful designs.
            if abc_bin is not None:
                for mod in ("stage2_spec_pipe_W16", "ff4_freelist_rename_N16"):
                    ir_p, sv_p = paths[mod]
                    r_eq = verify_sv_step(ir_p, sv_p, prefer_cec=False)
                    r_cec = verify_sv_step(ir_p, sv_p, prefer_cec=True)
                    self.assertTrue(r_eq.passed, f"equiv_simple failed on {mod}: {r_eq.detail}")
                    self.assertTrue(r_cec.passed, f"abc_cec failed on {mod}: {r_cec.detail}")

            # Verify transitive pair API on N=16 FIFO vs FF4 rename pair.
            ir_fifo, sv_fifo = paths["fifo_freelist_rename_N16"]
            ir_ff4, sv_ff4 = paths["ff4_freelist_rename_N16"]
            pair_res = verify_transitive_pair(ir_fifo, sv_fifo, ir_ff4, sv_ff4)
            self.assertTrue(pair_res["passed"])


class TestFault2BackendSVEmitterFailClosed(unittest.TestCase):
    def test_fault2_all_six_emitter_bugs_caught_fail_closed(self) -> None:
        """All 6/6 backend SV emitter 1-bit/reset/output bugs MUST be caught fail-closed."""
        targets = [
            ("stage2_spec_pipe_W16", build_stage2_spec_pipe(16)),
            ("ff4_freelist_rename_N16", build_ff4_freelist_rename(16)),
        ]
        bug_modes = (
            ("lsb_flip", "NEXT_STATE_OR_OUTPUT_MISMATCH"),
            ("reset_corrupt", "RESET_VALUE_MISMATCH"),
            # Combinational output corruption manifests under both rst=1 and rst=0.
            ("out_lsb_flip", "RESET_AND_TRANSITION_MISMATCH"),
        )
        caught = 0
        with tempfile.TemporaryDirectory(prefix="test-v03-fault2-") as td:
            work = Path(td)
            for mod, doc in targets:
                ir_p = work / f"{mod}.ir.json"
                write_seq_ir_json(ir_p, doc)
                # Source IR remains 100% valid and untouched across all emitter faults.
                validate_seq_ir(read_seq_ir_json(ir_p))
                for bug, expected_kind in bug_modes:
                    bug_sv = work / f"{mod}_{bug}.sv"
                    emit_sv_file(ir_p, bug_sv, module_name=mod, inject_bug=bug)
                    res = verify_sv_step(ir_p, bug_sv, top_name=mod)
                    self.assertFalse(
                        res.passed,
                        f"Fault 2 ({mod}, {bug}) MUST fail one-step TV!",
                    )
                    self.assertEqual(
                        res.failure_kind,
                        expected_kind,
                        f"Fault 2 ({mod}, {bug}) misclassified: got {res.failure_kind!r}, detail={res.detail}",
                    )
                    caught += 1
        self.assertEqual(caught, 6)

    def test_fault2_rejects_extra_hidden_flop_and_clock_bug(self) -> None:
        doc = build_stage2_spec_pipe(16)
        mod = doc["module"]
        clean_sv = SeqSVEmitter(doc).emit()
        with tempfile.TemporaryDirectory(prefix="test-v03-structural-fault-") as td:
            work = Path(td)
            ir_p = work / f"{mod}.ir.json"
            write_seq_ir_json(ir_p, doc)

            # 1. Inject an undeclared extra register driven by rst -> symbol mismatch fail-closed.
            extra_flop_sv = clean_sv.replace(
                "endmodule",
                "    reg hidden_q;\n"
                "    always_ff @(posedge clk) hidden_q <= rst;\n"
                "endmodule",
            )
            p_extra = work / f"{mod}_extra_flop.sv"
            p_extra.write_text(extra_flop_sv, encoding="utf-8")
            r_extra = verify_sv_step(ir_p, p_extra, top_name=mod)
            self.assertFalse(r_extra.passed, "undeclared extra register MUST fail one-step TV!")

            # 2. Clock corruption (clocking flops on in_valid instead of clk) -> fail-closed.
            bad_clk_sv = clean_sv.replace("always_ff @(posedge clk)", "always_ff @(posedge in_valid)", 1)
            self.assertNotEqual(bad_clk_sv, clean_sv)
            p_clk = work / f"{mod}_bad_clk.sv"
            p_clk.write_text(bad_clk_sv, encoding="utf-8")
            r_clk = verify_sv_step(ir_p, p_clk, top_name=mod)
            self.assertFalse(r_clk.passed, "corrupted clock connection MUST fail one-step TV!")


if __name__ == "__main__":
    unittest.main(verbosity=2)
