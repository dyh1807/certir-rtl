#!/usr/bin/env python3
"""End-to-end Mechanical Hardware IR v0.3 Lean 4 Verifier, Axiom Auditor & Fault 1 Gate.

Pipeline:
  1. Deterministically exports all v0.3 IR JSON modules (`ir_to_lean_mech.py`) into `--gen-dir`.
  2. Deterministically generates pure-`rfl` binding proofs (`gen_mech_bindings.py`) for
     N in {8, 16, 32, 64, 128} into `--gen-dir`.
  3. Performs fail-closed static source audit across all core v0.3, exported `Gen_*.lean`,
     and `Bind_rename_N*.lean` modules (zero `sorry`/`sorryAx`, zero `bv_decide`/`native_decide`,
     zero custom `axiom`, zero compiler-trust primitives).
  4. Compiles all `.olean` artifacts strictly inside a temporary build directory
     (never leaving `.olean` files inside `lean_equiv/`).
  5. Checks all core v0.3 Lean modules (`IRPrimitives`, `StatefulRenameBisim`,
     `HWRenameRefinement`), all generated `Gen_*.lean` modules, `SpeculativePipeRefinement`
     (bound directly to generated `Gen_stage1_ref_W16`, `Gen_stage2_spec_pipe_W16`, and
     `Gen_stage2_spec_pipe_W16_bug_flush_prio`), and all `Bind_rename_N*.lean` bindings.
  6. Runs full `#print axioms` audit across all 65 public theorems, failing closed if any
     theorem depends on anything outside `{propext, Classical.choice, Quot.sound}`.
  7. Runs a live Lean 4 kernel rejection probe for Fault 1 (cross-cycle `flush`-vs-`alloc`
     priority bug on `stage2_spec_pipe_W16_bug_flush_prio`) and confirms both kernel rejection
     and the formal 3-cycle phantom-commit counterexample theorem.
  8. Emits a structured JSON verification summary to `--json-out`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
for extra in (ROOT, HERE):
    if str(extra) not in sys.path:
        sys.path.insert(0, str(extra))

from gen_mech_bindings import DEFAULT_OUT_DIR as DEFAULT_GEN_DIR, SIZES, generate_bindings  # noqa: E402
from ir_to_lean_mech import DEFAULT_IR_DIR, export_ir_dir  # noqa: E402

DEFAULT_JSON_OUT = ROOT / "out" / "lean_v03_summary.json"
TIME_FORMAT = "MAX_RSS_KB=%M WALL=%e"

CORE_PARAMETRIC_MODULES = (
    "IRPrimitives.lean",
    "StatefulRenameBisim.lean",
    "HWRenameRefinement.lean",
)
PIPE_REFINEMENT_MODULE = "SpeculativePipeRefinement.lean"
ALL_CORE_V03_MODULES = CORE_PARAMETRIC_MODULES + (PIPE_REFINEMENT_MODULE,)

PIPE_GEN_STEMS = (
    "Gen_stage1_ref_W16",
    "Gen_stage2_spec_pipe_W16",
    "Gen_stage2_spec_pipe_W16_bug_flush_prio",
)

STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
FORBIDDEN_AXIOMS = frozenset({
    "sorry",
    "sorryAx",
    "bv_decide",
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
})

SORRY_RE = re.compile(r"\bsorry(?:Ax)?\b")
BV_DECIDE_RE = re.compile(r"\b(?:bv_decide|native_decide)\b")
TRUST_RE = re.compile(r"\b(?:Lean\.ofReduceBool|Lean\.trustCompiler)\b")
CUSTOM_AXIOM_RE = re.compile(r"^\s*(?:private\s+)?axiom\b", re.M)
PRINT_AXIOMS_DECL_RE = re.compile(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.']+)", re.M)
THEOREM_RE = re.compile(r"^\s*(?:private\s+)?theorem\s+([A-Za-z0-9_.']+)", re.M)

FAULT1_COUNTEREXAMPLE_THEOREM = (
    "SpeculativePipe.fault1_violates_flush_invariant_and_commits_phantom"
)
FAULT1_LOCAL_CHECK_THEOREM = "SpeculativePipe.fault1_local_comb_checks_pass"

FAULT1_REJECT_PROBE_LEAN = """import IRPrimitives
import SpeculativePipeRefinement
import Gen_stage2_spec_pipe_W16_bug_flush_prio

open IRPrimitives SpeculativePipe

/-- Candidate flush-clearing refinement obligation for Fault 1 (MUST BE REJECTED by Lean 4). -/
theorem fault1_candidate_flush_clears
    (s : Gen_stage2_spec_pipe_W16_bug_flush_prio.State)
    (inp : Gen_stage2_spec_pipe_W16_bug_flush_prio.Input)
    (hfl : inp.flush = 1#1) :
    (Gen_stage2_spec_pipe_W16_bug_flush_prio.step s inp).1.s1_valid = 0#1 := by
  rcases s with ⟨v1, d1, vk, dk, v2, d2⟩
  rcases inp with ⟨iv, id, or_, fl⟩
  subst hfl
  rcases bv1_cases v1 with rfl | rfl <;>
  rcases bv1_cases vk with rfl | rfl <;>
  rcases bv1_cases v2 with rfl | rfl <;>
  rcases bv1_cases iv with rfl | rfl <;>
  rcases bv1_cases or_ with rfl | rfl <;>
    (simp only [Gen_stage2_spec_pipe_W16_bug_flush_prio.step, opConst, opXor, opAdd,
      opAnd, opOr, opNot, opMux]; rfl)
"""


def resolve_lean() -> Path:
    env_bin = os.environ.get("LEAN")
    if env_bin:
        return Path(env_bin)
    found = shutil.which("lean")
    if found:
        return Path(found)
    return Path.home() / ".elan" / "bin" / "lean"


def _rel_display(path: Path) -> str:
    try:
        return str(path.resolve().relative_to(ROOT))
    except ValueError:
        return path.name


def count_theorems(text: str) -> tuple[int, int]:
    public = 0
    total = 0
    for line in text.splitlines():
        if THEOREM_RE.match(line):
            total += 1
            if not line.lstrip().startswith("private "):
                public += 1
    return public, total


def extract_expected_axiom_prints(text: str) -> list[str]:
    return [m.group(1) for m in PRINT_AXIOMS_DECL_RE.finditer(text)]


def parse_print_axioms(stdout: str) -> dict[str, list[str]]:
    """Parse all `#print axioms` blocks from Lean 4 stdout (handles multi-line lists)."""
    axioms: dict[str, list[str]] = {}
    lines = stdout.splitlines()
    i = 0
    while i < len(lines):
        line = lines[i].strip()
        m_none = re.match(r"^'([^']+)' does not depend on any axioms$", line)
        if m_none:
            axioms[m_none.group(1)] = []
            i += 1
            continue
        m_some = re.match(r"^'([^']+)' depends on axioms: \[(.*)$", line)
        if m_some:
            name = m_some.group(1)
            buf = m_some.group(2)
            while "]" not in buf and i + 1 < len(lines):
                i += 1
                buf += " " + lines[i].strip()
            inner = buf.split("]", 1)[0]
            axioms[name] = [x.strip() for x in inner.split(",") if x.strip()]
            i += 1
            continue
        i += 1
    return axioms


def audit_axiom_map(
    axioms: dict[str, list[str]],
    expected_theorems: list[str] | None = None,
) -> dict[str, Any]:
    """Fail-closed audit verifying every theorem depends strictly on standard Lean axioms."""
    violations: dict[str, list[str]] = {}
    for thm, ax_list in sorted(axioms.items()):
        extra = [a for a in ax_list if a not in STANDARD_AXIOMS or a in FORBIDDEN_AXIOMS]
        if extra:
            violations[thm] = extra

    missing: list[str] = []
    if expected_theorems is not None:
        for thm in expected_theorems:
            if thm not in axioms:
                missing.append(thm)

    expected_count = len(expected_theorems) if expected_theorems is not None else len(axioms)
    strictly_ok = (
        len(violations) == 0
        and len(missing) == 0
        and len(axioms) > 0
        and len(axioms) == expected_count
    )
    return {
        "total_theorems_audited": len(axioms),
        "expected_theorems": expected_count,
        "allowed_axioms": sorted(STANDARD_AXIOMS),
        "forbidden_axioms_checked": sorted(FORBIDDEN_AXIOMS),
        "missing_theorems": missing,
        "violations": violations,
        "strictly_standard_only": strictly_ok,
        "theorems": dict(sorted(axioms.items())),
    }


def static_audit_lean_files(paths: list[Path]) -> dict[str, Any]:
    """Static zero-sorry / zero-bv_decide / zero-custom-axiom audit over Lean 4 sources."""
    sorry_hits = 0
    bv_decide_hits = 0
    violations: list[str] = []
    for p in paths:
        rel = _rel_display(p)
        text = p.read_text(encoding="utf-8", errors="replace")
        for idx, line in enumerate(text.splitlines(), 1):
            if SORRY_RE.search(line):
                sorry_hits += 1
                violations.append(f"{rel}:{idx}: forbidden placeholder token (sorry/sorryAx)")
            if BV_DECIDE_RE.search(line):
                bv_decide_hits += 1
                violations.append(f"{rel}:{idx}: forbidden external decision tactic (bv_decide/native_decide)")
            if TRUST_RE.search(line):
                violations.append(f"{rel}:{idx}: forbidden compiler-trust axiom reference")
        for m in CUSTOM_AXIOM_RE.finditer(text):
            line_no = text.count("\n", 0, m.start()) + 1
            violations.append(f"{rel}:{line_no}: forbidden custom axiom declaration")
    return {
        "files_scanned": len(paths),
        "sorry_count": sorry_hits,
        "bv_decide_count": bv_decide_hits,
        "violations": violations,
        "passed": len(violations) == 0 and sorry_hits == 0 and bv_decide_hits == 0,
    }


def run_timed(
    cmd: list[str],
    *,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    timeout_s: float = 240.0,
) -> dict[str, Any]:
    time_bin = Path("/usr/bin/time")
    use_gnu_time = time_bin.is_file()
    tpath: Path | None = None
    run_cmd = list(cmd)
    if use_gnu_time:
        with tempfile.NamedTemporaryFile("r+", suffix=".time", delete=False) as tf:
            tpath = Path(tf.name)
        run_cmd = [str(time_bin), "-o", str(tpath), "-f", TIME_FORMAT, *cmd]

    t0 = time.perf_counter()
    timed_out = False
    try:
        proc = subprocess.run(
            run_cmd,
            cwd=cwd,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            errors="replace",
            timeout=timeout_s,
        )
        rc = proc.returncode
        out = proc.stdout
    except subprocess.TimeoutExpired as exc:
        timed_out = True
        rc = -1
        raw_out = exc.stdout or ""
        out = raw_out.decode("utf-8", errors="replace") if isinstance(raw_out, bytes) else raw_out
    wall_py = time.perf_counter() - t0

    rss_kb: int | None = None
    wall_gnu: float | None = None
    if tpath is not None:
        try:
            lines = tpath.read_text(encoding="utf-8", errors="replace").splitlines()
            for line in reversed(lines):
                m = re.fullmatch(r"MAX_RSS_KB=(\d+) WALL=(\d+(?:\.\d+)?)", line.strip())
                if m:
                    rss_kb = int(m.group(1))
                    wall_gnu = float(m.group(2))
                    break
        finally:
            tpath.unlink(missing_ok=True)

    return {
        "rc": rc,
        "timed_out": timed_out,
        "wall_s": round(wall_py, 4),
        "wall_gnu_s": wall_gnu,
        "peak_rss_kib": rss_kb,
        "peak_rss_mb": round(rss_kb / 1024.0, 2) if rss_kb is not None else None,
        "output": out,
    }


def check_lean_file(
    lean_bin: Path,
    src: Path,
    env: dict[str, str],
    build_dir: Path,
    *,
    emit_olean: bool,
    timeout_s: float = 240.0,
) -> tuple[dict[str, Any], dict[str, list[str]]]:
    src = src.resolve()
    build_dir = build_dir.resolve()
    data = src.read_bytes()
    text = data.decode("utf-8", errors="replace")
    pub_thms, tot_thms = count_theorems(text)
    expected_prints = extract_expected_axiom_prints(text)

    row: dict[str, Any] = {
        "module": src.stem,
        "file": _rel_display(src),
        "sha256": hashlib.sha256(data).hexdigest(),
        "public_theorems": pub_thms,
        "total_theorems": tot_thms,
        "expected_axiom_prints": len(expected_prints),
        "passed": False,
    }

    static = static_audit_lean_files([src])
    if not static["passed"]:
        row["error"] = "; ".join(static["violations"])
        return row, {}

    cmd = [str(lean_bin)]
    if emit_olean:
        cmd.extend(["-o", str(build_dir / f"{src.stem}.olean")])
    cmd.append(str(src.name))

    r = run_timed(cmd, cwd=src.parent, env=env, timeout_s=timeout_s)
    ax = parse_print_axioms(r["output"])
    stdout_sorry = bool(SORRY_RE.search(r["output"]))
    passed = r["rc"] == 0 and not r["timed_out"] and not stdout_sorry

    row.update(
        exit_code=r["rc"],
        timed_out=r["timed_out"],
        wall_s=r["wall_s"],
        peak_rss_kib=r["peak_rss_kib"],
        peak_rss_mb=r["peak_rss_mb"],
        theorems_audited=len(ax),
        passed=passed,
    )
    if not passed:
        row["error"] = (
            "Lean output mentioned sorry/sorryAx"
            if stdout_sorry
            else (r["output"].strip()[-800:] or f"lean exited with code {r['rc']}")
        )
    return row, ax


def verify_fault1_rejection(
    lean_bin: Path,
    env: dict[str, str],
    build_dir: Path,
    audited_axioms: dict[str, list[str]],
) -> dict[str, Any]:
    """Confirm Lean 4 kernel rejects the Fault 1 flush-vs-alloc priority bug."""
    probe = build_dir / "Fault1RejectProbe.lean"
    probe.write_text(FAULT1_REJECT_PROBE_LEAN, encoding="utf-8")
    r = run_timed([str(lean_bin), str(probe.name)], cwd=build_dir, env=env, timeout_s=60.0)
    out = r["output"].strip()
    import_error = any(
        marker in out.lower()
        for marker in (
            "unknown module prefix",
            "unknown package",
            "object file",
            "file not found in the search path",
            "failed to read",
            "no such file",
        )
    )
    rejected = (r["rc"] != 0) and (not r["timed_out"]) and (not import_error)
    counterexample_verified = (
        FAULT1_COUNTEREXAMPLE_THEOREM in audited_axioms
        and FAULT1_LOCAL_CHECK_THEOREM in audited_axioms
    )
    excerpt = "\n".join(out.splitlines()[:8])
    return {
        "module": "stage2_spec_pipe_W16_bug_flush_prio",
        "rejected": rejected,
        "import_error": import_error,
        "exit_code": r["rc"],
        "timed_out": r["timed_out"],
        "wall_s": r["wall_s"],
        "peak_rss_mb": r["peak_rss_mb"],
        "error_excerpt": excerpt,
        "formal_counterexample_theorem": FAULT1_COUNTEREXAMPLE_THEOREM,
        "local_comb_theorem": FAULT1_LOCAL_CHECK_THEOREM,
        "counterexample_verified": counterexample_verified,
        "passed": rejected and counterexample_verified,
    }


def _save_json(path: Path, payload: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(
        "w", dir=path.parent, encoding="utf-8", delete=False
    ) as stream:
        json.dump(payload, stream, indent=2)
        stream.write("\n")
        tmp_name = stream.name
    os.replace(tmp_name, path)


def run_mech_proofs(
    ir_dir: Path = DEFAULT_IR_DIR,
    gen_dir: Path = DEFAULT_GEN_DIR,
    json_out: Path | None = DEFAULT_JSON_OUT,
    sizes: tuple[int, ...] = SIZES,
) -> dict[str, Any]:
    t_total = time.perf_counter()
    ir_dir = ir_dir.resolve()
    gen_dir = gen_dir.resolve()
    if json_out is not None:
        json_out = json_out.resolve()
    lean_bin = resolve_lean()
    lean_version = subprocess.check_output(
        [str(lean_bin), "--version"], cwd=HERE, text=True
    ).strip()

    # 1. Clean stale generated v0.3 Lean files and regenerate deterministically
    gen_dir.mkdir(parents=True, exist_ok=True)
    for stale in list(gen_dir.glob("Gen_*.lean")) + list(gen_dir.glob("Bind_rename_N*.lean")):
        stale.unlink()

    t_gen = time.perf_counter()
    gen_paths = export_ir_dir(ir_dir, gen_dir)
    bind_paths = generate_bindings(gen_dir, sizes=sizes)
    gen_wall_s = round(time.perf_counter() - t_gen, 4)

    core_param_paths = [HERE / name for name in CORE_PARAMETRIC_MODULES]
    pipe_core_path = HERE / PIPE_REFINEMENT_MODULE
    all_lean_files = core_param_paths + [pipe_core_path] + sorted(gen_paths) + sorted(bind_paths)

    # 2. Static source audit across every v0.3 core, generated, and binding Lean file
    static_audit = static_audit_lean_files(all_lean_files)

    # Expected `#print axioms` declarations across core + binding modules
    expected_axiom_theorems: list[str] = []
    for p in core_param_paths + [pipe_core_path] + sorted(bind_paths):
        expected_axiom_theorems.extend(
            extract_expected_axiom_prints(p.read_text(encoding="utf-8"))
        )

    # Determine which Gen_*.lean modules are imported downstream (require .olean in temp dir)
    needed_gen_oleans = set(PIPE_GEN_STEMS)
    for n in sizes:
        needed_gen_oleans.add(f"Gen_fifo_freelist_rename_N{n}")
        needed_gen_oleans.add(f"Gen_ff4_freelist_rename_N{n}")

    core_rows: list[dict[str, Any]] = []
    gen_rows: list[dict[str, Any]] = []
    bind_rows: list[dict[str, Any]] = []
    all_axioms: dict[str, list[str]] = {}
    peak_rss_mb = 0.0

    def _track_rss(row: dict[str, Any]) -> None:
        nonlocal peak_rss_mb
        if row.get("peak_rss_mb") is not None:
            peak_rss_mb = max(peak_rss_mb, float(row["peak_rss_mb"]))

    # 3. Compile & check strictly inside a temporary build directory (zero .olean in lean_equiv/)
    with tempfile.TemporaryDirectory(prefix="certir_lean_v03_") as tmp:
        build_dir = Path(tmp)
        env = dict(os.environ, LC_ALL="C")
        env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(build_dir), env.get("LEAN_PATH")]))

        # Phase A: Core parametric v0.3 modules
        for path in core_param_paths:
            row, ax = check_lean_file(lean_bin, path, env, build_dir, emit_olean=True)
            core_rows.append(row)
            all_axioms.update(ax)
            _track_rss(row)
            status = "PASS" if row["passed"] else "FAIL"
            print(
                f"  [CORE-V03] {status} {row['module']:28s} "
                f"wall={row.get('wall_s', 0):6.3f}s rss={row.get('peak_rss_mb')}MB "
                f"axioms={row.get('theorems_audited', 0)}",
                flush=True,
            )
            if not row["passed"]:
                print(f"    ERROR: {row.get('error', '')}", flush=True)

        # Phase B: All mechanically exported Gen_*.lean modules
        for path in sorted(gen_paths):
            need_olean = path.stem in needed_gen_oleans
            row, ax = check_lean_file(lean_bin, path, env, build_dir, emit_olean=need_olean)
            gen_rows.append(row)
            all_axioms.update(ax)
            _track_rss(row)
            status = "PASS" if row["passed"] else "FAIL"
            print(
                f"  [GEN-V03]  {status} {row['module']:38s} "
                f"wall={row.get('wall_s', 0):6.3f}s rss={row.get('peak_rss_mb')}MB",
                flush=True,
            )
            if not row["passed"]:
                print(f"    ERROR: {row.get('error', '')}", flush=True)

        # Phase C: SpeculativePipeRefinement.lean (bound directly to generated W16 IR modules)
        row_pipe, ax_pipe = check_lean_file(
            lean_bin, pipe_core_path, env, build_dir, emit_olean=True
        )
        core_rows.append(row_pipe)
        all_axioms.update(ax_pipe)
        _track_rss(row_pipe)
        status = "PASS" if row_pipe["passed"] else "FAIL"
        print(
            f"  [CORE-V03] {status} {row_pipe['module']:28s} "
            f"wall={row_pipe.get('wall_s', 0):6.3f}s rss={row_pipe.get('peak_rss_mb')}MB "
            f"axioms={row_pipe.get('theorems_audited', 0)}",
            flush=True,
        )
        if not row_pipe["passed"]:
            print(f"    ERROR: {row_pipe.get('error', '')}", flush=True)

        # Phase D: Mechanical pure-rfl Bind_rename_N*.lean bindings
        for path in bind_paths:
            row, ax = check_lean_file(lean_bin, path, env, build_dir, emit_olean=False)
            bind_rows.append(row)
            all_axioms.update(ax)
            _track_rss(row)
            status = "PASS" if row["passed"] else "FAIL"
            print(
                f"  [BIND-V03] {status} {row['module']:28s} "
                f"wall={row.get('wall_s', 0):6.3f}s rss={row.get('peak_rss_mb')}MB "
                f"axioms={row.get('theorems_audited', 0)}",
                flush=True,
            )
            if not row["passed"]:
                print(f"    ERROR: {row.get('error', '')}", flush=True)

        # Phase E: Fault 1 cross-cycle flush-vs-alloc Lean 4 rejection probe
        fault1 = verify_fault1_rejection(lean_bin, env, build_dir, all_axioms)
        _track_rss(fault1)
        print(
            f"  [FAULT-1]  {'PASS' if fault1['passed'] else 'FAIL'} "
            f"rejected={fault1['rejected']} counterexample={fault1['counterexample_verified']} "
            f"wall={fault1['wall_s']:.3f}s",
            flush=True,
        )

    # 4. Complete axiom audit (65/65 theorems on default suite)
    axiom_audit = audit_axiom_map(all_axioms, expected_theorems=expected_axiom_theorems)

    core_passed = sum(1 for r in core_rows if r["passed"])
    gen_passed = sum(1 for r in gen_rows if r["passed"])
    bind_passed = sum(1 for r in bind_rows if r["passed"])

    all_passed = (
        static_audit["passed"]
        and core_passed == len(core_rows)
        and gen_passed == len(gen_rows)
        and len(gen_rows) > 0
        and bind_passed == len(bind_rows)
        and len(bind_rows) == len(sizes)
        and axiom_audit["strictly_standard_only"]
        and fault1["passed"]
    )

    total_wall_s = round(time.perf_counter() - t_total, 4)
    report: dict[str, Any] = {
        "schema_version": "certir_lean_v03_v1",
        "passed": all_passed,
        "lean_version": lean_version,
        "ir_dir": _rel_display(ir_dir),
        "gen_dir": _rel_display(gen_dir),
        "generation_wall_s": gen_wall_s,
        "total_wall_s": total_wall_s,
        "peak_rss_mb": round(peak_rss_mb, 2) if peak_rss_mb > 0 else None,
        "summary": {
            "core_modules_passed": core_passed,
            "core_modules_total": len(core_rows),
            "generated_modules_passed": gen_passed,
            "generated_modules_total": len(gen_rows),
            "binding_modules_passed": bind_passed,
            "binding_modules_total": len(bind_rows),
            "public_theorems_audited": axiom_audit["total_theorems_audited"],
            "public_theorems_expected": axiom_audit["expected_theorems"],
            "sorry_count": static_audit["sorry_count"],
            "bv_decide_count": static_audit["bv_decide_count"],
            "axiom_violations": len(axiom_audit["violations"]),
            "strictly_standard_axioms_only": axiom_audit["strictly_standard_only"],
            "fault1_rejected": fault1["rejected"],
            "fault1_counterexample_verified": fault1["counterexample_verified"],
        },
        "static_audit": static_audit,
        "core_modules": core_rows,
        "generated_modules": gen_rows,
        "binding_modules": bind_rows,
        "axiom_audit": axiom_audit,
        "fault1": fault1,
    }

    if json_out is not None:
        _save_json(json_out, report)

    print(
        f"[LEAN-V03] {'PASS' if all_passed else 'FAIL'}: "
        f"core={core_passed}/{len(core_rows)}, "
        f"gen={gen_passed}/{len(gen_rows)}, "
        f"bind={bind_passed}/{len(bind_rows)}, "
        f"axioms={axiom_audit['total_theorems_audited']}/{axiom_audit['expected_theorems']} "
        f"(violations={len(axiom_audit['violations'])}, sorry={static_audit['sorry_count']}, "
        f"bv_decide={static_audit['bv_decide_count']}), "
        f"fault1_rejected={fault1['rejected']}, wall={total_wall_s:.2f}s",
        flush=True,
    )
    return report


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ir-dir", type=Path, default=DEFAULT_IR_DIR)
    parser.add_argument("--gen-dir", type=Path, default=DEFAULT_GEN_DIR)
    parser.add_argument("--json-out", type=Path, default=DEFAULT_JSON_OUT)
    args = parser.parse_args()

    report = run_mech_proofs(
        ir_dir=args.ir_dir,
        gen_dir=args.gen_dir,
        json_out=args.json_out,
    )
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
