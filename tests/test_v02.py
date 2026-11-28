#!/usr/bin/env python3
"""Unit and integration tests for CertIR-RTL v0.2 components.

Covers:
  - Embedded Python Core IR builder (ir_core/) & v0.1/v0.2 validation
  - Pure-boolean find_first4_tree lowering & rewrite_to_findfirst4()
  - All 6 pre-synthesis structural anti-pattern linter rules (c2ir/ir_lint.py)
  - Yosys formal Translation Validation positive + fail-closed negative tests
  - Hardened repository hygiene gate (scripts/check_hygiene.py)
"""

from __future__ import annotations

from pathlib import Path
import re
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
for extra in (ROOT, ROOT / "c2ir", ROOT / "scripts"):
    if str(extra) not in sys.path:
        sys.path.insert(0, str(extra))

import check_hygiene  # noqa: E402
from ir_core import IRBuilder, IRValidationError, read_ir_json, validate_ir, write_ir_json  # noqa: E402
from ir_core.examples.freelist_alloc4_ir import (  # noqa: E402
    build_freelist_alloc4_findfirst4,
    build_freelist_alloc4_naive,
    build_freelist_alloc4_prefix_tree,
)
from ir_lint import lint_ir  # noqa: E402
from ir_to_sv import Emitter  # noqa: E402
from rewrite_ir import can_rewrite_findfirst4, rewrite, rewrite_to_findfirst4  # noqa: E402
from verify_tv import check_equiv_simple, resolve_yosys  # noqa: E402


class TestCoreIRBuilder(unittest.TestCase):
    def test_freelist_alloc4_variants_and_zero_adders(self) -> None:
        for n in (8, 16, 32, 64):
            naive = build_freelist_alloc4_naive(n)
            opt = build_freelist_alloc4_prefix_tree(n)
            ff4 = build_freelist_alloc4_findfirst4(n)
            for doc in (naive, opt, ff4):
                validate_ir(doc)
            # Pure-boolean ff4 must contain ZERO add / prefix_sum nodes.
            arith_ops = {"add", "sub", "prefix_sum_chain", "prefix_sum_tree"}
            self.assertEqual(
                [node for node in ff4["nodes"] if node["op"] in arith_ops],
                [],
                f"ff4 N={n} should have 0 arithmetic ops",
            )
            sv = Emitter(ff4, f"freelist_alloc4_N{n}_ff4").emit()
            # Ensure no arithmetic addition operator '+' appears outside indexed '+:'.
            sv_no_partselect = sv.replace("+:", "")
            self.assertNotIn("+", sv_no_partselect, f"ff4 N={n} SV must have 0 adders")

    def test_json_roundtrip_and_v01_compat(self) -> None:
        doc = build_freelist_alloc4_findfirst4(8)
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "alloc4.ir.json"
            write_ir_json(p, doc)
            loaded = read_ir_json(p)
            self.assertEqual(doc, loaded)
            validate_ir(loaded)

        # v0.1 IR document remains accepted by v0.2 validator.
        b = IRBuilder("tiny_v01", variant="opt_tree", params={"N": 8, "IDX_W": 3}, ir_version="0.1")
        v = b.input("valid", 1, 8)
        assert isinstance(v, list)
        b.output("grant_valid", 1)
        b.output("grant_idx", 3)
        gv, gi = b.balanced_select_tree(v)
        b.bind_output("grant_valid", gv)
        b.bind_output("grant_idx", gi)
        ir_v01 = b.build()
        self.assertEqual(ir_v01["ir_version"], "0.1")
        validate_ir(ir_v01)

    def test_validation_rejects_bad_ir(self) -> None:
        b = IRBuilder("bad_width", variant="opt_tree", params={"N": 8})
        a = b.input("a", 4)
        c = b.input("c", 5)
        assert not isinstance(a, list) and not isinstance(c, list)
        with self.assertRaises(IRValidationError):
            _ = a + c

        # Non-power-of-two macro length must fail.
        b2 = IRBuilder("bad_macro", variant="opt_findfirst4", params={"N": 6})
        bits = b2.input("m", 1, 6)
        assert isinstance(bits, list)
        with self.assertRaises(IRValidationError):
            b2.find_first4_tree(bits)

        # Out-of-order / cyclic dependency in raw dict must fail.
        good = build_freelist_alloc4_findfirst4(8)
        good["nodes"][0]["inputs"] = [good["nodes"][-1]["id"]]
        with self.assertRaises(IRValidationError):
            validate_ir(good)

    def test_rewrite_to_findfirst4(self) -> None:
        naive = build_freelist_alloc4_naive(16)
        self.assertTrue(can_rewrite_findfirst4(naive))
        opt = rewrite(naive)
        self.assertEqual(opt["variant"], "opt_tree")
        ff4 = rewrite_to_findfirst4(naive)
        self.assertEqual(ff4["variant"], "opt_findfirst4")
        validate_ir(ff4)
        self.assertTrue(any(n["op"] == "find_first4_tree" for n in ff4["nodes"]))
        self.assertFalse(any(n["op"] in {"add", "prefix_sum_chain", "prefix_sum_tree"} for n in ff4["nodes"]))


class TestPreSynthesisIRLinter(unittest.TestCase):
    def test_rule1_serial_priority_chain(self) -> None:
        b = IRBuilder("iq_bad", variant="naive_linear", params={"N": 32, "IDX_W": 5})
        bits = b.input("elig", 1, 32)
        assert isinstance(bits, list)
        b.output("gv", 1)
        b.output("gi", 5)
        gv, gi = b.priority_chain(bits)
        b.bind_output("gv", gv)
        b.bind_output("gi", gi)
        rules = {f.rule for f in lint_ir(b.build())}
        self.assertIn("SERIAL_PRIORITY_CHAIN", rules)

        b_ok = IRBuilder("iq_good", variant="opt_tree", params={"N": 32, "IDX_W": 5})
        bits2 = b_ok.input("elig", 1, 32)
        assert isinstance(bits2, list)
        b_ok.output("gv", 1)
        b_ok.output("gi", 5)
        gv2, gi2 = b_ok.balanced_select_tree(bits2)
        b_ok.bind_output("gv", gv2)
        b_ok.bind_output("gi", gi2)
        self.assertEqual(lint_ir(b_ok.build()), [])

    def test_rule2_and_rule3_prefix_and_overhead(self) -> None:
        naive_rules = {f.rule for f in lint_ir(build_freelist_alloc4_naive(32))}
        self.assertIn("SERIAL_PREFIX_CHAIN", naive_rules)

        opt_findings = lint_ir(build_freelist_alloc4_prefix_tree(32))
        self.assertEqual({f.rule for f in opt_findings}, {"ARITHMETIC_PREFIX_OVERHEAD"})
        self.assertEqual(opt_findings[0].severity, "advisory")

        ff4_findings = lint_ir(build_freelist_alloc4_findfirst4(32))
        self.assertEqual(ff4_findings, [])

    def test_rule4_wide_barrel_shifter(self) -> None:
        b = IRBuilder("shifter_bad", variant="naive_linear", params={"N": 64})
        mask = b.input("mask", 64)
        idx = b.input("idx", 6)
        assert not isinstance(mask, list) and not isinstance(idx, list)
        b.output("next_mask", 64)
        one = b.const(64, 1)
        b.bind_output("next_mask", mask | (one << idx))
        rules = {f.rule for f in lint_ir(b.build())}
        self.assertIn("WIDE_BARREL_SHIFTER", rules)

        # Constant shift should NOT trigger WIDE_BARREL_SHIFTER.
        b_ok = IRBuilder("shifter_const", variant="opt_tree", params={"N": 64})
        mask2 = b_ok.input("mask", 64)
        assert not isinstance(mask2, list)
        b_ok.output("next_mask", 64)
        b_ok.bind_output("next_mask", mask2 | (b_ok.const(64, 1) << b_ok.const(6, 3)))
        self.assertEqual(lint_ir(b_ok.build()), [])

    def test_rule5_serial_onehot_if_chain(self) -> None:
        # 5a. Explicit onehot_mux_chain >= 8
        b = IRBuilder("oh_explicit", variant="naive_linear", params={"N": 16})
        flags = b.input("oh", 1, 16)
        vals = b.input("tbl", 32, 16)
        assert isinstance(flags, list) and isinstance(vals, list)
        b.output("out", 32)
        b.bind_output("out", b.onehot_mux_chain(flags, vals))
        self.assertIn("SERIAL_ONEHOT_IF_CHAIN", {f.rule for f in lint_ir(b.build())})

        # Clean replacement: onehot_select_tree
        b_ok = IRBuilder("oh_tree", variant="opt_tree", params={"N": 16})
        flags2 = b_ok.input("oh", 1, 16)
        vals2 = b_ok.input("tbl", 32, 16)
        assert isinstance(flags2, list) and isinstance(vals2, list)
        b_ok.output("out", 32)
        b_ok.bind_output("out", b_ok.onehot_select_tree(flags2, vals2))
        self.assertEqual(lint_ir(b_ok.build()), [])

        # 5b. Implicit 10-deep serial mux cascade
        b_imp = IRBuilder("oh_implicit", variant="naive_linear", params={"N": 10})
        f3 = b_imp.input("oh", 1, 10)
        v3 = b_imp.input("tbl", 16, 10)
        assert isinstance(f3, list) and isinstance(v3, list)
        b_imp.output("out", 16)
        acc = b_imp.const(16, 0)
        for i in range(10):
            acc = b_imp.mux(f3[i], v3[i], acc)
        b_imp.bind_output("out", acc)
        self.assertIn("SERIAL_ONEHOT_IF_CHAIN", {f.rule for f in lint_ir(b_imp.build())})

    def test_rule6_high_fanin_struct_rmw(self) -> None:
        # 6a. Wide struct_rmw node
        b = IRBuilder("rmw_node", variant="naive_linear", params={"N": 64})
        old_s = b.input("old_entry", 256)
        new_f = b.input("new_target", 64)
        assert not isinstance(old_s, list) and not isinstance(new_f, list)
        b.output("updated", 256)
        b.bind_output("updated", b.struct_rmw(old_s, new_f, write_ports=4, field_offset=64))
        self.assertIn("HIGH_FANIN_STRUCT_RMW", {f.rule for f in lint_ir(b.build())})

        # 6b. Wide stateful register array with >2 write ports
        b_st = IRBuilder("rmw_state", variant="naive_linear", params={"N": 64})
        inp = b_st.input("x", 8)
        assert not isinstance(inp, list)
        b_st.output("y", 8)
        b_st.state_reg("payload_arr", 256, array_len=64, reset=False, write_ports=4)
        b_st.bind_output("y", inp)
        ir_st = b_st.build(allow_stateful=True)
        self.assertIn("HIGH_FANIN_STRUCT_RMW", {f.rule for f in lint_ir(ir_st)})


class TestYosysTranslationValidation(unittest.TestCase):
    def test_tv_positive_and_fail_closed_negative(self) -> None:
        yosys_bin = resolve_yosys()
        naive = build_freelist_alloc4_naive(8)
        ff4 = build_freelist_alloc4_findfirst4(8)
        naive_sv = Emitter(naive, "fa8_naive").emit()
        ff4_sv = Emitter(ff4, "fa8_ff4").emit()

        with tempfile.TemporaryDirectory() as td:
            work = Path(td)
            p_naive = work / "fa8_naive.sv"
            p_ff4 = work / "fa8_ff4.sv"
            p_buggy = work / "fa8_buggy.sv"
            p_naive.write_text(naive_sv, encoding="utf-8")
            p_ff4.write_text(ff4_sv, encoding="utf-8")

            # Positive: bit-exact equivalence must PASS.
            ok, _, detail = check_equiv_simple(yosys_bin, p_naive, "fa8_naive", p_ff4, "fa8_ff4")
            self.assertTrue(ok, f"expected TV pass, got: {detail}")

            # Negative (fail-closed): invert alloc_ok[0] and verify TV catches the bug!
            buggy_sv = re.sub(
                r"assign alloc_ok\[0\] = ([^;]+);",
                r"assign alloc_ok[0] = ~(\1);",
                ff4_sv,
                count=1,
            ).replace("module fa8_ff4", "module fa8_buggy")
            self.assertNotEqual(buggy_sv, ff4_sv)
            p_buggy.write_text(buggy_sv, encoding="utf-8")
            ok_bug, _, _ = check_equiv_simple(yosys_bin, p_naive, "fa8_naive", p_buggy, "fa8_buggy")
            self.assertFalse(ok_bug, "mutated SV MUST fail Yosys TV!")


class TestHygieneGate(unittest.TestCase):
    def test_banned_patterns_caught(self) -> None:
        samples = [
            ("/" + "home" + "/alice/work", False),
            ("foundry_" + "sm" + "ic12", False),
            ("cell_" + "sc" + "c012_rvt", False),
            ("lib_" + "u" + "lvt_ssg", False),
            ("synth_out." + "dd" + "c", False),
            ("stdcells." + "d" + "b", False),
            ("node_" + "ed" + "a-17", False),
            ("theorem foo : True := by " + "so" + "rry", True),
        ]
        for text, is_lean in samples:
            errs = check_hygiene.check_text("sample.txt", text, is_lean=is_lean)
            self.assertTrue(len(errs) > 0, f"hygiene failed to catch {text!r}")

        # Clean neutral phrasing must pass.
        clean = "Validated with commercial 12 nm 9T standard-cell synthesis."
        self.assertEqual(check_hygiene.check_text("docs/example.md", clean), [])


if __name__ == "__main__":
    unittest.main(verbosity=2)
