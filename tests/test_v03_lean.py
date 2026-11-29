#!/usr/bin/env python3
"""Unit and integration tests for CertIR-RTL v0.3 mechanical Lean 4 stack.

Covers:
  - Mechanical IR v0.3 -> Lean 4 exporter determinism & SHA-256 provenance embedding
  - Pure-`rfl` binding generator (`Bind_rename_N{8,16,32,64,128}.lean`) determinism
  - Zero-`sorry` / zero-`bv_decide` / zero-custom-axiom static audit across v0.3 Lean files
  - Fail-closed `#print axioms` parser and auditor validation
  - Live Lean 4 kernel rejection of Fault 1 (`stage2_spec_pipe_W16_bug_flush_prio`) and
    verification of its formal 3-cycle phantom-commit counterexample theorem
"""

from __future__ import annotations

import hashlib
import os
from pathlib import Path
import re
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
for extra in (ROOT, ROOT / "lean_equiv", ROOT / "scripts"):
    if str(extra) not in sys.path:
        sys.path.insert(0, str(extra))

import check_hygiene  # noqa: E402
from gen_mech_bindings import SIZES, generate_bindings  # noqa: E402
from ir_core.seq import write_ir_json  # noqa: E402
from ir_core.seq_models import (  # noqa: E402
    build_ff4_freelist_rename,
    build_fifo_freelist_rename,
    build_stage1_ref,
    build_stage2_spec_pipe,
)
from ir_to_lean_mech import export_ir_to_lean  # noqa: E402
from run_mech_proofs import (  # noqa: E402
    ALL_CORE_V03_MODULES,
    FAULT1_COUNTEREXAMPLE_THEOREM,
    FAULT1_LOCAL_CHECK_THEOREM,
    HERE as LEAN_DIR,
    audit_axiom_map,
    check_lean_file,
    parse_print_axioms,
    resolve_lean,
    static_audit_lean_files,
    verify_fault1_rejection,
)


class TestMechanicalLeanExporter(unittest.TestCase):
    def test_exporter_determinism_and_sha256_provenance(self) -> None:
        models = [
            build_stage1_ref(16),
            build_stage2_spec_pipe(16, bug_flush_priority=False),
            build_ff4_freelist_rename(8),
            build_fifo_freelist_rename(8),
        ]
        with tempfile.TemporaryDirectory(prefix="test_v03_export_") as td:
            work = Path(td)
            for doc in models:
                mod = doc["module"]
                ir_path = work / f"{mod}.ir.json"
                write_ir_json(ir_path, doc)
                expected_sha = hashlib.sha256(ir_path.read_bytes()).hexdigest()

                out1 = export_ir_to_lean(ir_path, work / "run1" / f"Gen_{mod}.lean")
                out2 = export_ir_to_lean(ir_path, work / "run2" / f"Gen_{mod}.lean")
                text1 = out1.read_text(encoding="utf-8")
                text2 = out2.read_text(encoding="utf-8")
                self.assertEqual(text1, text2, f"exporter not deterministic for {mod}")
                self.assertIn(f'def irModule : String := "{mod}"', text1)
                self.assertIn(f'def irSha256 : String := "{expected_sha}"', text1)
                self.assertIn(f"(sha256={expected_sha})", text1)

            # Mutating 1 byte of IR JSON must update embedded irSha256 provenance.
            ir_base = work / "stage1_ref_W16.ir.json"
            ir_mod = work / "stage1_ref_W16_padded.ir.json"
            ir_mod.write_bytes(ir_base.read_bytes() + b"\n")
            sha_base = hashlib.sha256(ir_base.read_bytes()).hexdigest()
            sha_mod = hashlib.sha256(ir_mod.read_bytes()).hexdigest()
            self.assertNotEqual(sha_base, sha_mod)
            out_mod = export_ir_to_lean(ir_mod, work / "Gen_stage1_ref_W16_padded.lean")
            self.assertIn(f'def irSha256 : String := "{sha_mod}"', out_mod.read_text(encoding="utf-8"))

    def test_binding_generator_determinism_and_sizes(self) -> None:
        with tempfile.TemporaryDirectory(prefix="test_v03_bind_") as td:
            work = Path(td)
            p1 = generate_bindings(work / "run1")
            p2 = generate_bindings(work / "run2")
            self.assertEqual([p.name for p in p1], [f"Bind_rename_N{n}.lean" for n in SIZES])
            for a, b, n in zip(p1, p2, SIZES):
                txt_a = a.read_text(encoding="utf-8")
                txt_b = b.read_text(encoding="utf-8")
                self.assertEqual(txt_a, txt_b, f"binding generator not deterministic for N={n}")
                self.assertIn(f"theorem mech_ff4_init_N{n}", txt_a)
                self.assertIn(f"theorem mech_fifo_init_N{n}", txt_a)
                self.assertIn(f"theorem mech_ff4_step_N{n}", txt_a)
                self.assertIn(f"theorem mech_fifo_step_N{n}", txt_a)
                self.assertEqual(len(re.findall(r"^#print axioms ", txt_a, re.M)), 6)


class TestStaticAndAxiomAudits(unittest.TestCase):
    def test_v03_lean_files_pass_static_and_hygiene_audits(self) -> None:
        core_paths = [LEAN_DIR / name for name in ALL_CORE_V03_MODULES]
        for p in core_paths:
            self.assertTrue(p.is_file(), f"missing core v0.3 Lean file: {p}")

        with tempfile.TemporaryDirectory(prefix="test_v03_audit_") as td:
            work = Path(td)
            bind_paths = generate_bindings(work / "binds")
            ir_path = work / "stage2_spec_pipe_W16.ir.json"
            write_ir_json(ir_path, build_stage2_spec_pipe(16, bug_flush_priority=False))
            gen_path = export_ir_to_lean(ir_path, work / "Gen_stage2_spec_pipe_W16.lean")

            all_paths = core_paths + bind_paths + [gen_path]
            audit = static_audit_lean_files(all_paths)
            self.assertTrue(audit["passed"], f"static audit failed: {audit['violations']}")
            self.assertEqual(audit["sorry_count"], 0)
            self.assertEqual(audit["bv_decide_count"], 0)

            for p in all_paths:
                errs = check_hygiene.check_text(
                    p.name, p.read_text(encoding="utf-8"), is_lean=True
                )
                self.assertEqual(errs, [], f"hygiene violation in {p.name}: {errs}")

    def test_static_audit_fails_closed_on_forbidden_tokens(self) -> None:
        bad_samples = [
            "theorem t : True := by " + "so" + "rry\n",
            "-- comment mentioning " + "so" + "rryAx\n",
            "theorem t : True := by " + "bv_" + "decide\n",
            "theorem t : True := by " + "native_" + "decide\n",
            "-- " + "Lean.of" + "ReduceBool\n",
            "axiom bogus_escape : False\n",
        ]
        with tempfile.TemporaryDirectory(prefix="test_v03_bad_") as td:
            work = Path(td)
            for idx, snippet in enumerate(bad_samples):
                p = work / f"Bad{idx}.lean"
                p.write_text(snippet, encoding="utf-8")
                res = static_audit_lean_files([p])
                self.assertFalse(res["passed"], f"static audit failed to reject sample {idx}")

    def test_axiom_parser_and_fail_closed_auditor(self) -> None:
        good_stdout = (
            "'A.t1' does not depend on any axioms\n"
            "'A.t2' depends on axioms: [propext, Classical.choice,\n"
            " Quot.sound]\n"
        )
        parsed = parse_print_axioms(good_stdout)
        self.assertEqual(parsed, {"A.t1": [], "A.t2": ["propext", "Classical.choice", "Quot.sound"]})
        ok_audit = audit_axiom_map(parsed, expected_theorems=["A.t1", "A.t2"])
        self.assertTrue(ok_audit["strictly_standard_only"])
        self.assertEqual(ok_audit["violations"], {})

        # Missing expected theorem must fail closed.
        missing_audit = audit_axiom_map(parsed, expected_theorems=["A.t1", "A.t2", "A.t3"])
        self.assertFalse(missing_audit["strictly_standard_only"])
        self.assertEqual(missing_audit["missing_theorems"], ["A.t3"])

        # Non-standard / forbidden axioms must fail closed.
        for bad_ax in ("so" + "rryAx", "Lean.ofReduceBool", "Lean.trustCompiler", "MyCustomAxiom"):
            bad_map = {"A.t1": ["propext", bad_ax]}
            bad_audit = audit_axiom_map(bad_map, expected_theorems=["A.t1"])
            self.assertFalse(bad_audit["strictly_standard_only"], f"failed to reject {bad_ax}")
            self.assertIn("A.t1", bad_audit["violations"])


class TestFault1LeanRejection(unittest.TestCase):
    def test_fault1_cross_cycle_flush_priority_rejected_by_lean(self) -> None:
        lean_bin = resolve_lean()
        self.assertTrue(lean_bin.is_file(), f"Lean binary not found: {lean_bin}")

        oleans_before = sorted(LEAN_DIR.rglob("*.olean"))

        with tempfile.TemporaryDirectory(prefix="test_v03_fault1_") as td:
            work = Path(td)
            ir_dir = work / "ir"
            gen_dir = work / "gen"
            build_dir = work / "build"
            build_dir.mkdir()

            pipe_models = [
                build_stage1_ref(16),
                build_stage2_spec_pipe(16, bug_flush_priority=False),
                build_stage2_spec_pipe(16, bug_flush_priority=True),
            ]
            gen_files: list[Path] = []
            for doc in pipe_models:
                mod = doc["module"]
                ir_path = ir_dir / f"{mod}.ir.json"
                write_ir_json(ir_path, doc)
                gen_files.append(export_ir_to_lean(ir_path, gen_dir / f"Gen_{mod}.lean"))

            env = dict(os.environ, LC_ALL="C")
            env["LEAN_PATH"] = os.pathsep.join(
                filter(None, [str(build_dir), env.get("LEAN_PATH")])
            )

            row_prim, _ = check_lean_file(
                lean_bin, LEAN_DIR / "IRPrimitives.lean", env, build_dir, emit_olean=True
            )
            self.assertTrue(row_prim["passed"], row_prim.get("error"))

            for gf in gen_files:
                row_g, _ = check_lean_file(lean_bin, gf, env, build_dir, emit_olean=True)
                self.assertTrue(row_g["passed"], f"{gf.name}: {row_g.get('error')}")

            row_pipe, ax_pipe = check_lean_file(
                lean_bin, LEAN_DIR / "SpeculativePipeRefinement.lean", env, build_dir, emit_olean=True
            )
            self.assertTrue(row_pipe["passed"], row_pipe.get("error"))
            self.assertIn(FAULT1_LOCAL_CHECK_THEOREM, ax_pipe)
            self.assertIn(FAULT1_COUNTEREXAMPLE_THEOREM, ax_pipe)
            pipe_audit = audit_axiom_map(ax_pipe)
            self.assertTrue(pipe_audit["strictly_standard_only"], pipe_audit["violations"])

            fault1 = verify_fault1_rejection(lean_bin, env, build_dir, ax_pipe)
            self.assertTrue(fault1["rejected"], f"Fault 1 was NOT rejected: {fault1}")
            self.assertFalse(fault1["import_error"], f"Fault 1 hit import error: {fault1}")
            self.assertTrue(fault1["counterexample_verified"])
            self.assertTrue(fault1["passed"])

        # Ensure zero .olean files leaked into lean_equiv/
        self.assertEqual(sorted(LEAN_DIR.rglob("*.olean")), oleans_before)


if __name__ == "__main__":
    unittest.main(verbosity=2)
