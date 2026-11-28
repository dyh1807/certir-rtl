#!/usr/bin/env python3
"""Formal combinational Translation Validation (TV) gate using Yosys (+ bundled ABC).

Proves bit-exact combinational equivalence between naive, opt (tree), and
find_first4_tree (ff4) generated SystemVerilog across N in {8, 16, 32, 64}.

Engine strategy (100% compatible with Ubuntu 24.04 Yosys 0.33 and Yosys 0.53):
  1. Primary: Yosys native `equiv_make; equiv_simple; equiv_status -assert`
     (with `flatten; delete t:$scopeinfo` and hidden internal wires so only
     top-level ports are paired). Covers all N <= 32, iq_priority_select N=64,
     and freelist_alloc4 N=64 naive===ff4 in sub-second to ~4s time.
  2. High-N arithmetic fallback (`N >= 64` 64-entry prefix-adder comparisons):
     Yosys lowers both designs to canonical AIGER (`write_aiger -symbols`),
     strictly verifies 1:1 input/output symbol-table alignment, and runs Yosys's
     bundled `yosys-abc -c "cec"` (fraig + SAT equivalence checking).
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import asdict, dataclass
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_SV_DIR = ROOT / "out" / "sv"
SIZES = (8, 16, 32, 64)


def resolve_yosys() -> Path:
    env_bin = os.environ.get("YOSYS")
    if env_bin:
        return Path(env_bin)
    found = shutil.which("yosys")
    if found:
        return Path(found)
    local = Path.home() / ".local" / "bin" / "yosys"
    return local if local.exists() else Path("yosys")


def resolve_yosys_abc(yosys_bin: Path) -> Path | None:
    env_bin = os.environ.get("YOSYS_ABC")
    if env_bin:
        return Path(env_bin)
    sibling = yosys_bin.parent / "yosys-abc"
    if sibling.is_file():
        return sibling
    found = shutil.which("yosys-abc")
    return Path(found) if found else None


@dataclass(frozen=True)
class TVResult:
    label: str
    gold_sv: str
    gate_sv: str
    method: str
    passed: bool
    wall_s: float
    detail: str = ""


def _quote(path: Path) -> str:
    text = str(path.resolve())
    if any(ch in text for ch in ('"', "\\", "\n", "\r", ";", "\x00")):
        raise ValueError(f"unsupported character in path: {text!r}")
    return f'"{text}"'


def _read_aiger_symbols(aig_path: Path) -> tuple[list[str], list[str]]:
    """Extract ordered (inputs, outputs) symbol names from a binary AIGER 1.9 file."""
    data = aig_path.read_bytes()
    pos = data.index(b"\n")
    parts = data[:pos].decode("ascii").split()
    if len(parts) < 6 or parts[0] != "aig":
        raise ValueError(f"not a binary AIGER file: {aig_path}")
    _m, num_i, num_l, num_o, num_a = (int(x) for x in parts[1:6])
    pos += 1
    # Skip latch + output literal lines (L + O lines).
    for _ in range(num_l + num_o):
        pos = data.index(b"\n", pos) + 1
    # Skip binary delta-encoded AND gates (2 unsigned LEB128 varints per gate).
    n_data = len(data)
    for _ in range(2 * num_a):
        while pos < n_data and (data[pos] & 0x80):
            pos += 1
        pos += 1

    inputs: list[tuple[int, str]] = []
    outputs: list[tuple[int, str]] = []
    for raw in data[pos:].splitlines():
        if not raw or raw == b"c":
            break
        line = raw.decode("ascii")
        if line.startswith(("i", "o")) and " " in line:
            tag, name = line.split(" ", 1)
            idx = int(tag[1:])
            if tag[0] == "i":
                inputs.append((idx, name))
            else:
                outputs.append((idx, name))
    inputs.sort()
    outputs.sort()
    if len(inputs) != num_i or len(outputs) != num_o:
        raise ValueError(
            f"incomplete AIGER symbols in {aig_path}: got {len(inputs)}/{len(outputs)}, expected {num_i}/{num_o}"
        )
    return [name for _, name in inputs], [name for _, name in outputs]


def check_equiv_simple(
    yosys_bin: Path,
    gold_sv: Path,
    gold_top: str,
    gate_sv: Path,
    gate_top: str,
    *,
    timeout_s: float = 30.0,
) -> tuple[bool, float, str]:
    """Run Yosys `equiv_make; equiv_simple; equiv_status -assert`."""
    script = "\n".join((
        f"read_verilog -sv {_quote(gold_sv)}",
        f"hierarchy -check -top {gold_top}",
        "proc",
        "flatten",
        "delete t:$scopeinfo",
        "setattr -unset keep w:*",
        "opt",
        "techmap",
        "opt",
        "rename -hide w:* i:* %d o:* %d",
        f"rename {gold_top} gold",
        "design -stash gold",
        f"read_verilog -sv {_quote(gate_sv)}",
        f"hierarchy -check -top {gate_top}",
        "proc",
        "flatten",
        "delete t:$scopeinfo",
        "setattr -unset keep w:*",
        "opt",
        "techmap",
        "opt",
        "rename -hide w:* i:* %d o:* %d",
        f"rename {gate_top} gate",
        "design -stash gate",
        "design -copy-from gold -as gold gold",
        "design -copy-from gate -as gate gate",
        "equiv_make gold gate equiv",
        "hierarchy -top equiv",
        "opt -fast",
        "equiv_simple",
        "equiv_status -assert",
        "",
    ))
    with tempfile.TemporaryDirectory(prefix="certir-tv-eq-") as td:
        ys_path = Path(td) / "tv.ys"
        ys_path.write_text(script, encoding="utf-8")
        t0 = time.perf_counter()
        try:
            proc = subprocess.run(
                [str(yosys_bin), "-Q", "-T", "-s", str(ys_path)],
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                errors="replace",
                timeout=timeout_s,
            )
        except subprocess.TimeoutExpired:
            wall = time.perf_counter() - t0
            return False, wall, f"TIMEOUT after {timeout_s:.1f}s"
        wall = time.perf_counter() - t0
    if proc.returncode == 0:
        return True, wall, "equiv_status -assert PASS"
    tail = "\n".join(proc.stdout.strip().splitlines()[-8:])
    return False, wall, tail


def check_abc_cec(
    yosys_bin: Path,
    abc_bin: Path,
    gold_sv: Path,
    gold_top: str,
    gate_sv: Path,
    gate_top: str,
    *,
    timeout_s: float = 90.0,
) -> tuple[bool, float, str]:
    """Lower both SVs to canonical AIGER and run Yosys-bundled ABC `cec`."""
    t0 = time.perf_counter()
    with tempfile.TemporaryDirectory(prefix="certir-tv-cec-") as td:
        work = Path(td)
        for tag, sv_path, top in (("gold", gold_sv, gold_top), ("gate", gate_sv, gate_top)):
            aig_out = work / f"{tag}.aig"
            script = "\n".join((
                f"read_verilog -sv {_quote(sv_path)}",
                f"hierarchy -check -top {top}",
                "proc",
                "flatten",
                "delete t:$scopeinfo",
                "setattr -unset keep w:*",
                "opt",
                "techmap",
                "opt",
                "aigmap",
                "opt_clean",
                f"write_aiger -symbols {_quote(aig_out)}",
                "",
            ))
            ys_path = work / f"{tag}.ys"
            ys_path.write_text(script, encoding="utf-8")
            p = subprocess.run(
                [str(yosys_bin), "-Q", "-T", "-s", str(ys_path)],
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                errors="replace",
                timeout=timeout_s,
            )
            if p.returncode != 0:
                wall = time.perf_counter() - t0
                return False, wall, f"yosys aiger export failed ({tag}): {p.stdout[-300:]}"

        gold_syms = _read_aiger_symbols(work / "gold.aig")
        gate_syms = _read_aiger_symbols(work / "gate.aig")
        if gold_syms != gate_syms or not gold_syms[0] or not gold_syms[1]:
            wall = time.perf_counter() - t0
            return False, wall, f"AIGER port symbol mismatch: gold={len(gold_syms[0])}/{len(gold_syms[1])} vs gate={len(gate_syms[0])}/{len(gate_syms[1])}"

        proc = subprocess.run(
            [str(abc_bin), "-c", f"cec {work / 'gold.aig'} {work / 'gate.aig'}"],
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            errors="replace",
            timeout=timeout_s,
        )
        wall = time.perf_counter() - t0
        ok = proc.returncode == 0 and "Networks are equivalent." in proc.stdout
        summary = "Networks are equivalent." if ok else proc.stdout.strip()[-300:]
        return ok, wall, summary


def verify_pair(
    yosys_bin: Path,
    abc_bin: Path | None,
    label: str,
    gold_sv: Path,
    gold_top: str,
    gate_sv: Path,
    gate_top: str,
    *,
    prefer_cec: bool = False,
) -> TVResult:
    try:
        rel_g = str(gold_sv.resolve().relative_to(ROOT))
        rel_t = str(gate_sv.resolve().relative_to(ROOT))
    except ValueError:
        rel_g, rel_t = str(gold_sv), str(gate_sv)

    if prefer_cec and abc_bin is not None:
        ok, wall, detail = check_abc_cec(yosys_bin, abc_bin, gold_sv, gold_top, gate_sv, gate_top)
        return TVResult(label, rel_g, rel_t, "yosys+abc_cec", ok, round(wall, 3), detail)

    ok, wall, detail = check_equiv_simple(yosys_bin, gold_sv, gold_top, gate_sv, gate_top)
    if not ok and detail.startswith("TIMEOUT") and abc_bin is not None:
        ok2, wall2, detail2 = check_abc_cec(yosys_bin, abc_bin, gold_sv, gold_top, gate_sv, gate_top)
        return TVResult(label, rel_g, rel_t, "yosys+abc_cec", ok2, round(wall + wall2, 3), detail2)
    return TVResult(label, rel_g, rel_t, "yosys_equiv_simple", ok, round(wall, 3), detail)


def build_default_pairs(sv_dir: Path) -> list[tuple[str, Path, str, Path, str, bool]]:
    """Build standard v0.1 + v0.2 equivalence check matrix across N in {8, 16, 32, 64}."""
    pairs: list[tuple[str, Path, str, Path, str, bool]] = []
    for n in SIZES:
        # 1. iq_priority_select: naive === opt (equiv_simple for all N=8..64)
        pairs.append((
            f"iq_priority_select N={n} naive===opt",
            sv_dir / f"iq_priority_select_N{n}_naive.sv",
            f"iq_priority_select_N{n}_naive",
            sv_dir / f"iq_priority_select_N{n}_opt.sv",
            f"iq_priority_select_N{n}_opt",
            False,
        ))
        # 2. rename_freelist_prefix: naive === opt and naive === ff4
        pairs.append((
            f"rename_freelist_prefix N={n} naive===opt",
            sv_dir / f"rename_freelist_prefix_N{n}_naive.sv",
            f"rename_freelist_prefix_N{n}_naive",
            sv_dir / f"rename_freelist_prefix_N{n}_opt.sv",
            f"rename_freelist_prefix_N{n}_opt",
            n >= 32,
        ))
        ff4_sv = sv_dir / f"rename_freelist_prefix_N{n}_ff4.sv"
        if ff4_sv.is_file():
            pairs.append((
                f"rename_freelist_prefix N={n} naive===ff4",
                sv_dir / f"rename_freelist_prefix_N{n}_naive.sv",
                f"rename_freelist_prefix_N{n}_naive",
                ff4_sv,
                f"rename_freelist_prefix_N{n}_ff4",
                n >= 32,
            ))
        # 3. Python Core IR freelist_alloc4: naive === opt and naive === ff4
        fa_naive = sv_dir / f"freelist_alloc4_N{n}_naive.sv"
        fa_opt = sv_dir / f"freelist_alloc4_N{n}_opt.sv"
        fa_ff4 = sv_dir / f"freelist_alloc4_N{n}_ff4.sv"
        if fa_naive.is_file() and fa_opt.is_file():
            pairs.append((
                f"freelist_alloc4 N={n} naive===opt",
                fa_naive,
                f"freelist_alloc4_N{n}_naive",
                fa_opt,
                f"freelist_alloc4_N{n}_opt",
                n >= 32,
            ))
        if fa_naive.is_file() and fa_ff4.is_file():
            pairs.append((
                f"freelist_alloc4 N={n} naive===ff4",
                fa_naive,
                f"freelist_alloc4_N{n}_naive",
                fa_ff4,
                f"freelist_alloc4_N{n}_ff4",
                n >= 32,
            ))
    return pairs


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sv-dir", type=Path, default=DEFAULT_SV_DIR)
    parser.add_argument("--gold", type=Path, help="single-pair mode: gold SV path")
    parser.add_argument("--gold-top", help="single-pair mode: gold top module")
    parser.add_argument("--gate", type=Path, help="single-pair mode: gate SV path")
    parser.add_argument("--gate-top", help="single-pair mode: gate top module")
    parser.add_argument("--jobs", type=int, default=min(4, os.cpu_count() or 1))
    parser.add_argument("--json-out", type=Path, help="optional JSON summary output path")
    args = parser.parse_args()

    yosys_bin = resolve_yosys()
    abc_bin = resolve_yosys_abc(yosys_bin)

    if args.gold or args.gate:
        if not (args.gold and args.gate):
            parser.error("--gold and --gate must be provided together")
        g_top = args.gold_top or args.gold.stem
        t_top = args.gate_top or args.gate.stem
        res = verify_pair(yosys_bin, abc_bin, f"{g_top}==={t_top}", args.gold, g_top, args.gate, t_top)
        status = "PASS" if res.passed else "FAIL"
        print(f"[TV] {status} {res.label} ({res.method}, {res.wall_s:.2f}s) {res.detail}")
        return 0 if res.passed else 1

    pairs = build_default_pairs(args.sv_dir)
    if not pairs:
        print(f"[TV] ERROR: no SV pairs found in {args.sv_dir}", file=sys.stderr)
        return 1

    t0 = time.perf_counter()
    results_by_idx: dict[int, TVResult] = {}
    with ThreadPoolExecutor(max_workers=max(1, args.jobs)) as pool:
        futs = {
            pool.submit(verify_pair, yosys_bin, abc_bin, label, g_sv, g_top, t_sv, t_top, prefer_cec=use_cec): idx
            for idx, (label, g_sv, g_top, t_sv, t_top, use_cec) in enumerate(pairs)
        }
        for fut in as_completed(futs):
            idx = futs[fut]
            results_by_idx[idx] = fut.result()

    results = [results_by_idx[i] for i in range(len(pairs))]
    wall_total = time.perf_counter() - t0
    passed = sum(1 for r in results if r.passed)
    for r in results:
        tag = "PASS" if r.passed else "FAIL"
        print(f"  [{tag}] {r.label:42s} ({r.method:18s}, {r.wall_s:5.2f}s)")
        if not r.passed:
            print(f"         detail: {r.detail}", file=sys.stderr)

    summary = {
        "yosys": str(yosys_bin),
        "yosys_abc": str(abc_bin) if abc_bin else None,
        "total_pairs": len(results),
        "passed_pairs": passed,
        "wall_s": round(wall_total, 3),
        "passed": passed == len(results),
        "results": [asdict(r) for r in results],
    }
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    if passed != len(results):
        print(f"[TV] FAILED: {passed}/{len(results)} pairs passed in {wall_total:.2f}s.", file=sys.stderr)
        return 1
    print(f"[TV] PASS: {passed}/{len(results)} formal equivalence checks proved in {wall_total:.2f}s.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
