#!/usr/bin/env python3
"""Measure mapped PPA for the C-to-RTL pilot with Yosys and ABC."""

import argparse
import json
import math
import os
from pathlib import Path
import re
import shutil
from statistics import mean
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns


EVAL_DIR = Path(__file__).resolve().parent
ROOT = EVAL_DIR.parent
SV_DIR = ROOT / "out" / "sv"
IR_DIR = ROOT / "out" / "ir"


def resolve_yosys() -> Path:
    env_bin = os.environ.get("YOSYS")
    if env_bin:
        return Path(env_bin)
    found = shutil.which("yosys")
    if found:
        return Path(found)
    local = Path.home() / ".local" / "bin" / "yosys"
    return local if local.exists() else Path("yosys")


YOSYS = resolve_yosys()
LIBERTY = EVAL_DIR / "cmos4_12nm_proxy.lib"
BENCHMARKS = ("iq_priority_select", "rename_freelist_prefix", "ooo_mini_ctrl")
V02_BENCHMARKS = ("freelist_alloc4",)
ALL_BENCHMARKS = BENCHMARKS + V02_BENCHMARKS
SIZES = (8, 16, 32, 64)
VARIANTS = {"naive": "naive_linear", "opt": "opt_tree"}
ALL_VARIANTS = {"naive": "naive_linear", "opt": "opt_tree", "ff4": "opt_findfirst4"}
SUPPORTED_IR_VERSIONS = {"0.1", "0.2"}

# Use Yosys's standard Liberty mapping sequence and explicitly request STA.
# ABC's &nf receives the target in ps, as it does with the standard {D} script.
ABC_SCRIPT = """\
strash
&get -n
&dch -f
&nf -D 500
&put
stime -p
"""

NUMBER = r"[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?"
DELAY_RE = re.compile(rf"^\s*ABC:.*?\bDelay\s*=\s*({NUMBER})\s*ps\b", re.M)
AREA_RE = re.compile(rf"^\s*Chip area for module\b[^:\n]*:\s*({NUMBER})", re.M)
DEPTH_RE = re.compile(r"^\s*Longest topological path in .*?\(length=(\d+)\)", re.M)
EXTRACT_RE = re.compile(r"\bExtracted (\d+) gates\b")
ANSI_RE = re.compile(r"\x1b\[[0-?]*[ -/]*[@-~]")
TOP_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_$]*\Z")
STEM_RE = re.compile(
    r"(" + "|".join(ALL_BENCHMARKS) + r")_N(8|16|32|64)_(naive|opt|ff4)\Z"
)


def relative_path(path):
    try:
        return str(path.relative_to(ROOT))
    except ValueError:
        return str(path)


def read_object(path):
    data = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(data, dict):
        raise ValueError("expected a JSON object")
    return data


def numeric(value):
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        return None
    try:
        return float(value) if math.isfinite(value) and value >= 0 else None
    except OverflowError:
        return None


def read_diagnostics(sv, benchmark, n, variant):
    ir_path = IR_DIR / f"{sv.stem}.ir.json"
    data = None
    if ir_path.is_file():
        data = read_object(ir_path)
    elif benchmark is not None:
        # Some producers use the canonical IR variant names in their filenames.
        matches = []
        for candidate in sorted(IR_DIR.glob("*.ir.json")):
            try:
                ir = read_object(candidate)
            except (OSError, ValueError):
                continue
            params = ir.get("params")
            if (
                ir.get("ir_version") in SUPPORTED_IR_VERSIONS
                and ir.get("module") == benchmark
                and isinstance(params, dict)
                and params.get("N") == n
                and ir.get("variant") == ALL_VARIANTS[variant]
            ):
                matches.append((candidate, ir))
        if len(matches) > 1:
            raise ValueError(f"multiple IR files match {sv.stem}")
        if matches:
            ir_path, data = matches[0]

    if data is None:
        return {}
    if data.get("ir_version") not in SUPPORTED_IR_VERSIONS:
        raise ValueError(f"{relative_path(ir_path)} has an unsupported IR version")
    if benchmark is not None:
        params = data.get("params")
        if (
            not isinstance(params, dict)
            or params.get("N") != n
            or data.get("variant") != ALL_VARIANTS[variant]
        ):
            raise ValueError(f"{relative_path(ir_path)} has conflicting N or variant")

    realizability = data.get("realizability", {})
    if not isinstance(realizability, dict):
        raise ValueError(f"{relative_path(ir_path)} has invalid realizability data")
    diagnostics = realizability.get("diagnostics", [])
    if not isinstance(diagnostics, list) or any(
        not isinstance(item, dict) for item in diagnostics
    ):
        raise ValueError(f"{relative_path(ir_path)} has an invalid diagnostics list")

    estimates = [
        (delay, item)
        for item in diagnostics
        if (delay := numeric(item.get("delay_est_ns"))) is not None
    ]
    delay, diagnostic = max(estimates, key=lambda entry: entry[0], default=(None, {}))
    timing_sources = (realizability, data, diagnostic)
    wall_s = next(
        (seconds for source in timing_sources
         if (seconds := numeric(source.get("ir_diag_wall_s"))) is not None),
        None,
    )
    return {
        "ir": relative_path(ir_path),
        "delay_est_ns": delay,
        "ir_diag_wall_s": wall_s,
    }


def sv_argument(path):
    # Yosys accepts double-quoted filenames. Reject characters that could
    # change the meaning of the command in a .ys script.
    name = str(path)
    if any(char in name for char in ('"', "\\", "\r", "\n", ";", "\x00")):
        raise ValueError(f"unsupported character in SV path {name!r}")
    return f'"{name}"'


def run_yosys(sv, top):
    hierarchy = f"hierarchy -check -top {top}" if top else "hierarchy -check -auto-top"
    sv_files = [sv]
    m_ctrl = re.fullmatch(r"ooo_mini_ctrl_N(\d+)_(naive|opt)", sv.stem)
    if m_ctrl:
        sz, var = m_ctrl.groups()
        sv_files = [
            sv.parent / f"iq_priority_select_N{sz}_{var}.sv",
            sv.parent / f"rename_freelist_prefix_N{sz}_{var}.sv",
            sv,
        ]
    read_cmds = tuple(f"read_verilog -sv {sv_argument(p)}" for p in sv_files)
    script = "\n".join(
        read_cmds + (
            hierarchy,
            "proc",
            "flatten",
            # Strip $scopeinfo cells emitted by newer Yosys (0.42+) while staying
            # compatible with Ubuntu 24.04 apt Yosys 0.33 (which lacks -noscopeinfo).
            "delete t:$scopeinfo",
            "opt",
            "techmap",
            "opt",
            # Generic gates retain Yosys's flip-flop types for ltp -noff.
            "ltp -noff",
            "dfflibmap -liberty proxy.lib",
            "abc -liberty proxy.lib -D 500 -script map.abc",
            "stat -liberty proxy.lib",
            "read_liberty -lib -ignore_miss_func proxy.lib",
            "check -assert -mapped",
            "write_json mapped.json",
            "",
        )
    )
    with TemporaryDirectory(prefix="c2ir-ppa-") as directory:
        work = Path(directory)
        (work / "proxy.lib").symlink_to(LIBERTY)
        (work / "map.abc").write_text(ABC_SCRIPT, encoding="utf-8")
        (work / "run.ys").write_text(script, encoding="utf-8")

        start_ns = perf_counter_ns()
        run = subprocess.run(
            [str(YOSYS), "-Q", "-T", "-s", "run.ys"],
            cwd=work,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        wall_s = (perf_counter_ns() - start_ns) / 1_000_000_000
        log = ANSI_RE.sub("", run.stdout)
        if run.returncode != 0:
            tail = "\n".join(log.strip().splitlines()[-20:])
            raise ValueError(f"Yosys exited with status {run.returncode}\n{tail}")
        netlist = read_object(work / "mapped.json")

    modules = netlist["modules"]
    top_names = [
        name for name, module in modules.items()
        if module.get("attributes", {}).get("top", "").endswith("1")
    ]
    if len(top_names) != 1 or (top is not None and top_names[0] != top):
        raise ValueError(f"unexpected top modules in mapped netlist: {top_names}")
    mapped_top = top_names[0]
    cells = len(modules[mapped_top]["cells"])

    areas = AREA_RE.findall(log)
    depths = DEPTH_RE.findall(log)
    delays = [float(value) for value in DELAY_RE.findall(log)]
    extracted = [int(value) for value in EXTRACT_RE.findall(log)]
    if re.search(r"Area for cell type .*? is unknown", log, re.IGNORECASE):
        raise ValueError("Yosys stat reported a cell with unknown Liberty area")
    if len(areas) != 1 and (areas or cells):
        raise ValueError(f"expected one mapped area from Yosys stat, found {len(areas)}")
    if len(depths) != 1:
        raise ValueError(f"expected one depth from Yosys ltp, found {len(depths)}")
    if not delays and (not extracted or any(extracted)):
        tail = "\n".join(line for line in log.splitlines() if "ABC" in line)[-2500:]
        raise ValueError(f"ABC did not report a delay in ps\n{tail}")
    if delays and numeric(max(delays)) is None:
        raise ValueError("ABC reported an invalid delay")
    delay_ps = max(delays, default=None)
    area_um2 = float(areas[0]) if areas else 0.0
    if numeric(area_um2) is None:
        raise ValueError("Yosys reported an invalid Liberty area")

    return {
        "top": mapped_top,
        "delay_ps": delay_ps,
        "delay_ns": delay_ps / 1000 if delay_ps is not None else None,
        "ltp_depth": int(depths[0]),
        "cells": cells,
        "area_um2": area_um2,
        "yosys_wall_s": wall_s,
    }


def evaluate(sv, top=None):
    match = STEM_RE.fullmatch(sv.stem)
    benchmark, size, variant = match.groups() if match else (None, None, None)
    n = int(size) if size is not None else None
    row = {
        "sv": relative_path(sv),
        "benchmark": benchmark,
        "n": n,
        "variant": variant,
        "ir": None,
        "delay_est_ns": None,
        "ir_diag_wall_s": None,
        "ir_vs_yosys_speedup": None,
    }
    try:
        row.update(read_diagnostics(sv, benchmark, n, variant))
    except (OSError, ValueError) as exc:
        row["ir_warning"] = str(exc)

    try:
        row.update(run_yosys(sv, top))
    except (OSError, ValueError, KeyError) as exc:
        row["error"] = str(exc)
        return row

    ir_wall_s = row["ir_diag_wall_s"]
    if ir_wall_s is not None and ir_wall_s > 0:
        row["ir_vs_yosys_speedup"] = numeric(row["yosys_wall_s"] / ir_wall_s)
    return row


def ranks(values):
    order = sorted(range(len(values)), key=values.__getitem__)
    result = [0.0] * len(values)
    start = 0
    while start < len(order):
        end = start + 1
        while end < len(order) and values[order[start]] == values[order[end]]:
            end += 1
        average_rank = (start + 1 + end) / 2
        for index in order[start:end]:
            result[index] = average_rank
        start = end
    return result


def spearman(estimates, mapped):
    if len(estimates) < 2:
        return None
    center = (len(estimates) + 1) / 2
    x = [value - center for value in ranks(estimates)]
    y = [value - center for value in ranks(mapped)]
    denominator = math.sqrt(math.fsum(a * a for a in x) * math.fsum(b * b for b in y))
    if denominator == 0:
        return None
    rho = math.fsum(a * b for a, b in zip(x, y)) / denominator
    return max(-1.0, min(1.0, rho))


def summarize(rows, missing):
    successful = [row for row in rows if "error" not in row]
    delay_pairs = [
        (row["delay_est_ns"], row["delay_ns"])
        for row in successful
        if row["delay_est_ns"] is not None and row["delay_ns"] is not None
    ]
    estimates = [estimate for estimate, _ in delay_pairs]
    mapped = [delay for _, delay in delay_pairs]
    timed = [row for row in successful if row["ir_vs_yosys_speedup"] is not None]
    delays = {
        (row["benchmark"], row["n"], row["variant"]): row["delay_ns"]
        for row in successful
        if row["benchmark"] is not None and row["delay_ns"] is not None
    }

    reductions = []
    for benchmark in ALL_BENCHMARKS:
        for n in SIZES:
            naive = delays.get((benchmark, n, "naive"))
            opt = delays.get((benchmark, n, "opt"))
            if naive is None or opt is None:
                continue
            reduction = naive - opt
            reductions.append({
                "benchmark": benchmark,
                "n": n,
                "naive_delay_ns": naive,
                "opt_delay_ns": opt,
                "reduction_ns": reduction,
                "reduction_pct": 100 * reduction / naive if naive > 0 else None,
            })

    areas_map = {
        (row["benchmark"], row["n"], row["variant"]): row["area_um2"]
        for row in successful
        if row["benchmark"] is not None and row["area_um2"] is not None
    }
    ff4_comparisons = []
    for benchmark in ("rename_freelist_prefix", "freelist_alloc4"):
        for n in SIZES:
            naive_d = delays.get((benchmark, n, "naive"))
            opt_d = delays.get((benchmark, n, "opt"))
            ff4_d = delays.get((benchmark, n, "ff4"))
            if opt_d is None or ff4_d is None:
                continue
            opt_a = areas_map.get((benchmark, n, "opt"))
            ff4_a = areas_map.get((benchmark, n, "ff4"))
            ff4_comparisons.append({
                "benchmark": benchmark,
                "n": n,
                "naive_delay_ns": naive_d,
                "prefix_tree_delay_ns": opt_d,
                "findfirst4_delay_ns": ff4_d,
                "vs_prefix_delay_pct": 100 * (opt_d - ff4_d) / opt_d if opt_d > 0 else None,
                "prefix_tree_area_um2": opt_a,
                "findfirst4_area_um2": ff4_a,
                "vs_prefix_area_pct": (
                    100 * (opt_a - ff4_a) / opt_a
                    if opt_a is not None and ff4_a is not None and opt_a > 0
                    else None
                ),
            })

    return {
        "yosys": str(YOSYS),
        "liberty": relative_path(LIBERTY),
        "target_delay_ps": 500,
        "ltp_basis": "Techmapped generic combinational gates before Liberty mapping",
        "metrics": {
            "delay_pairs": len(delay_pairs),
            "rho": spearman(estimates, mapped),
            "mae_ns": mean(abs(a - b) for a, b in delay_pairs) if delay_pairs else None,
            "wall_time_pairs": len(timed),
            "ir_vs_yosys_speedup": (
                numeric(
                    math.fsum(row["yosys_wall_s"] for row in timed)
                    / math.fsum(row["ir_diag_wall_s"] for row in timed)
                )
                if timed else None
            ),
        },
        "results": rows,
        "delay_reductions": reductions,
        "findfirst4_comparisons": ff4_comparisons,
        "missing_sv": missing,
    }


def format_metric(value, digits=3):
    return "—" if value is None else f"{value:.{digits}f}"


def markdown_text(value):
    return str(value).replace("\\", "\\\\").replace("|", "\\|").replace("`", "\\`")


def render_report(summary):
    metrics = summary["metrics"]
    lines = [
        "# 12 nm proxy PPA",
        "",
        "ABC used a 500 ps mapping target. The largest reported `stime` delay "
        "covers mapped combinational paths, with flip-flops as cut points.",
        "`ltp` counts generic gate levels before Liberty mapping. Yosys wall time "
        "includes ABC and uses the elapsed time of each Yosys invocation.",
        "",
        f"Across **{metrics['delay_pairs']}** matched estimates, "
        f"Spearman ρ is **{format_metric(metrics['rho'])}** and MAE is "
        f"**{format_metric(metrics['mae_ns'], 4)} ns**. "
        f"The ratio of total Yosys time to total IR diagnostic time is "
        f"**{format_metric(metrics['ir_vs_yosys_speedup'], 2)}×** "
        f"over **{metrics['wall_time_pairs']}** timed pairs.",
        "",
        "| SV | Delay (ps) | LTP | Cells | Area (µm²) | Yosys (s) | IR est. (ns) | IR (s) | Speedup (×) |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for row in summary["results"]:
        sv = markdown_text(row["sv"])
        if "error" in row:
            lines.append(f"| {sv} (failed) | — | — | — | — | — | — | — | — |")
            continue
        lines.append(
            f"| {sv} | {format_metric(row['delay_ps'], 2)} | {row['ltp_depth']} "
            f"| {row['cells']} | {format_metric(row['area_um2'], 4)} "
            f"| {format_metric(row['yosys_wall_s'], 6)} "
            f"| {format_metric(row['delay_est_ns'], 4)} "
            f"| {format_metric(row['ir_diag_wall_s'], 6)} "
            f"| {format_metric(row['ir_vs_yosys_speedup'], 2)} |"
        )

    if summary["delay_reductions"]:
        lines.extend((
            "",
            "## Naive vs. optimized delay",
            "",
            "| Benchmark | N | Naive (ns) | Opt (ns) | Reduction (ns) | Reduction (%) |",
            "|---|---:|---:|---:|---:|---:|",
        ))
        for row in summary["delay_reductions"]:
            lines.append(
                f"| {row['benchmark']} | {row['n']} "
                f"| {format_metric(row['naive_delay_ns'], 4)} "
                f"| {format_metric(row['opt_delay_ns'], 4)} "
                f"| {format_metric(row['reduction_ns'], 4)} "
                f"| {format_metric(row['reduction_pct'], 2)} |"
            )

    if summary.get("findfirst4_comparisons"):
        lines.extend((
            "",
            "## FindFirst4 (pure-boolean) vs. Prefix-Sum Tree",
            "",
            "| Benchmark | N | Naive (ns) | Prefix-Sum Tree (ns) | FindFirst4 (ns) | Delay vs Prefix (%) | Prefix Area (µm²) | FindFirst4 Area (µm²) | Area vs Prefix (%) |",
            "|---|---:|---:|---:|---:|---:|---:|---:|---:|",
        ))
        for row in summary["findfirst4_comparisons"]:
            lines.append(
                f"| {row['benchmark']} | {row['n']} "
                f"| {format_metric(row['naive_delay_ns'], 4)} "
                f"| {format_metric(row['prefix_tree_delay_ns'], 4)} "
                f"| {format_metric(row['findfirst4_delay_ns'], 4)} "
                f"| {format_metric(row['vs_prefix_delay_pct'], 2)} "
                f"| {format_metric(row['prefix_tree_area_um2'], 2)} "
                f"| {format_metric(row['findfirst4_area_um2'], 2)} "
                f"| {format_metric(row['vs_prefix_area_pct'], 2)} |"
            )

    notes = []
    for row in summary["results"]:
        for key in ("error", "ir_warning"):
            if key in row:
                message = row[key].splitlines()
                detail = message[0]
                if len(message) > 1:
                    detail += f" — {message[-1]}"
                notes.append(f"- {markdown_text(row['sv'])} — {markdown_text(detail)}")
    if summary["missing_sv"]:
        notes.append(
            f"- {len(summary['missing_sv'])} expected SV files were absent. "
            "Their paths are in [ppa_eval_summary.json](ppa_eval_summary.json)."
        )
    if notes:
        lines.extend(("", "## Run notes", "", *notes))
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sv", type=Path, help="evaluate a single SystemVerilog file")
    parser.add_argument("--top", help="top module for --sv")
    args = parser.parse_args()
    if (args.sv is None) != (args.top is None):
        parser.error("--sv and --top must be supplied together")
    if args.top is not None and not TOP_RE.fullmatch(args.top):
        parser.error("--top must be a simple SystemVerilog identifier")
    if args.sv is not None and not args.sv.is_file():
        parser.error(f"SV file not found: {args.sv}")

    for dependency in (YOSYS, LIBERTY):
        if not dependency.is_file():
            parser.exit(1, f"Required file not found: {dependency}\n")

    if args.sv is not None:
        inputs = [args.sv.resolve()]
        missing = []
    else:
        expected = [
            SV_DIR / f"{benchmark}_N{n}_{variant}.sv"
            for benchmark in BENCHMARKS
            for n in SIZES
            for variant in VARIANTS
        ]
        optional_v02 = [
            SV_DIR / f"rename_freelist_prefix_N{n}_ff4.sv"
            for n in SIZES
        ] + [
            SV_DIR / f"freelist_alloc4_N{n}_{variant}.sv"
            for n in SIZES
            for variant in ("naive", "opt", "ff4")
        ]
        inputs = [path for path in expected if path.is_file()]
        inputs += [path for path in optional_v02 if path.is_file()]
        missing = [relative_path(path) for path in expected if path not in inputs]

    rows = []
    for sv in inputs:
        row = evaluate(sv, args.top)
        rows.append(row)
        if "error" in row:
            print(f"{row['sv']}: {row['error']}", file=sys.stderr)
        else:
            print(
                f"{row['sv']}: delay={format_metric(row['delay_ps'], 2)} ps, "
                f"cells={row['cells']}, area={row['area_um2']:.4f} um^2",
                flush=True,
            )
        if "ir_warning" in row:
            print(f"{row['sv']}: IR: {row['ir_warning']}", file=sys.stderr)

    summary = summarize(rows, missing)
    (EVAL_DIR / "ppa_eval_summary.json").write_text(
        json.dumps(summary, indent=2, allow_nan=False) + "\n", encoding="utf-8"
    )
    (EVAL_DIR / "ppa_report.md").write_text(render_report(summary), encoding="utf-8")
    if not rows:
        print(f"No benchmark SV files found under {SV_DIR}", file=sys.stderr)
        return 1
    return int(any("error" in row for row in rows))


if __name__ == "__main__":
    sys.exit(main())
