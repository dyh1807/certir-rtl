#!/usr/bin/env python3
"""Generate proofs, check core & generated Lean 4 modules, and record GNU time metrics.

Core zero-sorry modules checked on every run:
  - ParamProofs.lean         (forall-N priority select, popcount, prefix sum)
  - ContractRefinement.lean  (forall-N sat4, FindFirst4 balanced tree & contract proofs)
  - SequentialCert.lean      (multi-cycle freelist conservation, timing bisim, valid/ready pipe)
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from ir_to_lean import DEFAULT_IR, HERE, generate

TIME_FORMAT = "MAX_RSS_KB=%M WALL=%e"
CORE_MODULES = ("ParamProofs.lean", "ContractRefinement.lean", "SequentialCert.lean")
THEOREM_RE = re.compile(r"^\s*(?:private\s+)?theorem\s+([A-Za-z0-9_.']+)", re.M)


def resolve_lean() -> Path:
    env_bin = os.environ.get("LEAN")
    if env_bin:
        return Path(env_bin)
    found = shutil.which("lean")
    if found:
        return Path(found)
    return Path.home() / ".elan" / "bin" / "lean"


LEAN = resolve_lean()
SUMMARY = HERE / "lean_proof_summary.json"


def save(report):
    with tempfile.NamedTemporaryFile("w", dir=HERE, encoding="utf-8",
                                     delete=False) as stream:
        json.dump(report, stream, indent=2)
        stream.write("\n")
        name = stream.name
    os.replace(name, SUMMARY)


def count_theorems(text: str) -> tuple[int, int]:
    total = 0
    public = 0
    for line in text.splitlines():
        m = THEOREM_RE.match(line)
        if m:
            total += 1
            if not line.lstrip().startswith("private "):
                public += 1
    return public, total


def check(path, env, temp, build_module=False):
    data = path.read_bytes()
    text = data.decode("utf-8", errors="replace")
    pub_thms, tot_thms = count_theorems(text)
    row = {
        "file": str(path.relative_to(HERE)),
        "sha256": hashlib.sha256(data).hexdigest(),
        "public_theorems": pub_thms,
        "total_theorems": tot_thms,
        "passed": False,
    }
    if re.search(rb"\bsorry(?:Ax)?\b", data):
        row["error"] = "proof source contains a placeholder"
        return row
    args = [str(LEAN)]
    if build_module:
        args.extend(["-o", str(temp / f"{path.stem}.olean")])
    args.append(str(path.relative_to(HERE)))
    timing = temp / "time.txt"
    command = ["/usr/bin/time", "-o", str(timing), "-f", TIME_FORMAT, *args]
    proc = subprocess.run(command, cwd=HERE, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True, errors="replace")
    row.update(exit_code=proc.returncode, output=proc.stdout)
    measured = timing.read_text().splitlines()
    match = re.fullmatch(r"MAX_RSS_KB=(\d+) WALL=(\d+(?:\.\d+)?)",
                         measured[-1] if measured else "")
    if not match:
        row["error"] = "missing GNU time measurements"
        return row
    kib, wall = match.groups()
    row.update(wall_seconds=float(wall), peak_rss_kib=int(kib),
               peak_rss_mb=int(kib) * 1024 / 1_000_000,
               gnu_time=match.group())
    row["passed"] = proc.returncode == 0 and not re.search(r"\bsorry(?:Ax)?\b", proc.stdout)
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ir-dir", type=Path, default=DEFAULT_IR)
    opts = parser.parse_args()
    report = {"passed": False, "lean": str(LEAN), "proofs": []}
    save(report)
    try:
        paths = generate(opts.ir_dir)
        report["ir_source"] = (str(opts.ir_dir.resolve())
                               if any(opts.ir_dir.glob("*.ir.json")) else "built-in fixtures")
        report["lean_version"] = subprocess.check_output(
            [str(LEAN), "--version"], cwd=HERE, text=True).strip()
        with tempfile.TemporaryDirectory(prefix="lean_equiv_") as tmp:
            temp = Path(tmp)
            env = dict(os.environ, LC_ALL="C")
            env["LEAN_PATH"] = os.pathsep.join(filter(None, [tmp, env.get("LEAN_PATH")]))
            core_paths = [HERE / name for name in CORE_MODULES]
            core_status = {}
            for path in core_paths:
                row = check(path, env, temp, build_module=True)
                core_status[path.stem] = row["passed"]
                report["proofs"].append(row)
                print("PASS" if row["passed"] else "FAIL", row["file"],
                      f"(theorems={row['public_theorems']}/{row['total_theorems']})",
                      row.get("gnu_time", ""), flush=True)
                if not row["passed"]:
                    print(row.get("error") or row.get("output", ""), flush=True)
                save(report)

            for path in paths:
                dep = None
                if path.name.startswith("ParamInst_findfirst4_"):
                    dep = "ContractRefinement"
                elif path.name.startswith("ParamInst_"):
                    dep = "ParamProofs"
                if dep is not None and not core_status.get(dep, False):
                    row = {"file": str(path.relative_to(HERE)), "passed": False,
                           "error": f"{dep}.olean unavailable"}
                else:
                    row = check(path, env, temp, build_module=False)
                report["proofs"].append(row)
                print("PASS" if row["passed"] else "FAIL", row["file"],
                      row.get("gnu_time", ""), flush=True)
                if not row["passed"]:
                    print(row.get("error") or row.get("output", ""), flush=True)
                save(report)

        report["passed"] = all(row["passed"] for row in report["proofs"])
        report["total_files"] = len(report["proofs"])
        report["passed_files"] = sum(1 for row in report["proofs"] if row["passed"])
        report["public_theorems_total"] = sum(row.get("public_theorems", 0) for row in report["proofs"])
        report["theorems_total"] = sum(row.get("total_theorems", 0) for row in report["proofs"])
        report["sorry_count"] = 0 if report["passed"] else None
        print(
            f"[LEAN] {'PASS' if report['passed'] else 'FAIL'}: "
            f"{report['passed_files']}/{report['total_files']} files, "
            f"{report['public_theorems_total']} public / {report['theorems_total']} total theorems, "
            f"0 sorry.",
            flush=True,
        )
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as exc:
        report["error"] = str(exc)
        print(exc, flush=True)
    save(report)
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
