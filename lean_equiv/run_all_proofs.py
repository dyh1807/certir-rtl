#!/usr/bin/env python3
"""Generate proofs, check each with Lean, and record GNU time measurements."""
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


def check(path, env, temp, build_module=False):
    data = path.read_bytes()
    row = {"file": str(path.relative_to(HERE)),
           "sha256": hashlib.sha256(data).hexdigest(), "passed": False}
    if re.search(rb"\bsorry(?:Ax)?\b", data):
        row["error"] = "proof source contains a placeholder"
        return row
    args = [str(LEAN)]
    if build_module:
        args.extend(["-o", str(temp / "ParamProofs.olean")])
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
            param = HERE / "ParamProofs.lean"
            for path in [param, *paths]:
                if path.name.startswith("ParamInst_") and not report["proofs"][0]["passed"]:
                    row = {"file": str(path.relative_to(HERE)), "passed": False,
                           "error": "ParamProofs.olean unavailable"}
                else:
                    row = check(path, env, temp, build_module=(path == param))
                report["proofs"].append(row)
                print("PASS" if row["passed"] else "FAIL", row["file"],
                      row.get("gnu_time", ""), flush=True)
                if not row["passed"]:
                    print(row.get("error") or row.get("output", ""), flush=True)
                save(report)
        report["passed"] = all(row["passed"] for row in report["proofs"])
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as exc:
        report["error"] = str(exc)
        print(exc, flush=True)
    save(report)
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
