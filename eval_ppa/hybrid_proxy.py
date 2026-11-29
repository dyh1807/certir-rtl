#!/usr/bin/env python3
"""Zero-tuning Y2_DP_Hybrid_ZeroTune PPA proxy & CAKE diagnostic screen.

Combines three deterministic, 100% local stages with zero fitted parameters:
  1. Frozen RTLIL structural DP_OP analyzer (`analyze_rtlil_dp_op`):
     Extracts word-level RTLIL from SystemVerilog via Yosys, identifies maximal
     contiguous fusible `$add`/`$sub` clusters (no intermediate bit-slicing
     truncations or non-adder barriers), and computes the textbook FO4-ratio
     Wallace/CSA compression factor:
         dp_csa_ratio = ir_dp_fused_delay / ir_unfused_delay   (<= 1.0)
  2. Local open-source standard-cell gate mapping (`run_yosys_gate_map`):
     Maps RTL to `eval_ppa/cmos4_12nm_proxy.lib` (or any user-supplied `--lib`
     NLDM Liberty file) via Yosys + ABC (`map -D <target_delay_ps>` + sizing +
     `stime`), obtaining `raw_comb_delay_ps`, `abc_comb_area_um2`,
     `chip_area_um2`, and `total_cells`.
  3. Zero-tuning hybrid timing proxy + `<50 ms` IR lint feedback:
         Y2_DP_Hybrid_ZeroTune = raw_comb_delay_ps * min(1.0, dp_csa_ratio)
     Optionally integrates `c2ir/ir_lint.py` synthesis-contract diagnostics into
     a single model-agnostic CAKE DSE JSON feedback payload.

Portability:
  - Discovers `yosys` and `yosys-abc` via `YOSYS`/`YOSYS_ABC` env vars or `PATH`.
  - Compatible with both Ubuntu 24.04 Yosys 0.33 and Yosys 0.53 (avoids Yosys
    0.42+ flags such as `-noscopeinfo`, using `flatten; delete t:$scopeinfo`).
"""

from __future__ import annotations

import argparse
from collections import defaultdict, deque
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import time
from typing import Any, Sequence

EVAL_DIR = Path(__file__).resolve().parent
ROOT = EVAL_DIR.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from c2ir.ir_lint import lint_ir_report  # noqa: E402
from ir_core import read_ir_json  # noqa: E402

DEFAULT_LIBERTY = EVAL_DIR / "cmos4_12nm_proxy.lib"
PROXY_MODEL = "Y2_DP_Hybrid_ZeroTune"
HYBRID_SCHEMA_VERSION = "cake.hybrid_proxy.v1"
RANKING_SCHEMA_VERSION = "cake.hybrid_proxy_ranking.v1"

NUMBER_RE = r"[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?"
DELAY_RE = re.compile(rf"\bDelay\s*=\s*({NUMBER_RE})\s*ps\b")
ABC_AREA_RE = re.compile(rf"\bArea\s*=\s*({NUMBER_RE})")
CHIP_AREA_RE = re.compile(rf"^\s*Chip area for module\b[^:\n]*:\s*({NUMBER_RE})", re.M)
CELLS_RE = re.compile(r"^\s*Number of cells:\s*(\d+)", re.M)
EXTRACT_RE = re.compile(r"\bExtracted (\d+) gates\b")
ANSI_RE = re.compile(r"\x1b\[[0-?]*[ -/]*[@-~]")
TOP_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_$]*\Z")

SEQ_CELL_PREFIXES = (
    "$dff",
    "$sdff",
    "$adff",
    "$aldff",
    "$dffe",
    "$sdffe",
    "$adffe",
    "$aldffe",
    "$dlatch",
    "$adlatch",
    "$sr",
)


def resolve_yosys() -> Path:
    env_bin = os.environ.get("YOSYS")
    if env_bin:
        return Path(env_bin)
    found = shutil.which("yosys")
    if found:
        return Path(found)
    local = Path.home() / ".local" / "bin" / "yosys"
    return local if local.exists() else Path("yosys")


def resolve_yosys_abc(yosys_bin: Path | None = None) -> Path | None:
    env_bin = os.environ.get("YOSYS_ABC")
    if env_bin:
        return Path(env_bin)
    ybin = yosys_bin or resolve_yosys()
    sibling = ybin.parent / "yosys-abc"
    if sibling.is_file():
        return sibling
    found = shutil.which("yosys-abc")
    return Path(found) if found else None


def _rel_display(path: Path) -> str:
    try:
        return str(path.resolve().relative_to(ROOT))
    except ValueError:
        return str(path)


def _quote(path: Path) -> str:
    text = str(path.resolve())
    if any(ch in text for ch in ('"', "\\", "\n", "\r", ";", "\x00")):
        raise ValueError(f"unsupported character in path: {text!r}")
    return f'"{text}"'


def _validate_top(top: str | None) -> str | None:
    if top is not None and not TOP_RE.fullmatch(top):
        raise ValueError(f"invalid SystemVerilog top identifier: {top!r}")
    return top


def _ceil_log2(x: int) -> int:
    return 0 if x <= 1 else int(math.ceil(math.log2(x)))


def _csa_stages(k: int) -> int:
    if k <= 2:
        return 0
    return int(math.ceil(math.log(k) / math.log(1.5)))


def _is_seq_cell(ctype: str) -> bool:
    return ctype.startswith(SEQ_CELL_PREFIXES)


def _cell_delay_and_area(ctype: str, cell: dict[str, Any]) -> tuple[float, float]:
    """Frozen zero-tuning textbook FO4-ratio delay and gate-equivalent area model."""
    conns = cell.get("connections", {})
    w_y = len(conns.get("Y", []))
    w_a = len(conns.get("A", []))
    w_b = len(conns.get("B", []))
    w_s = len(conns.get("S", []))
    w_max = max(w_y, w_a, w_b, 1)

    if ctype in ("$and", "$or", "$not", "$logic_not"):
        return 1.0, float(max(w_y, 1))
    if ctype in ("$xor", "$xnor"):
        return 1.5, float(2 * max(w_y, 1))
    if ctype in ("$logic_and", "$logic_or"):
        return 1.0 + float(_ceil_log2(max(w_a, w_b, 1))), float(max(w_a + w_b, 2))
    if ctype in ("$reduce_or", "$reduce_and", "$reduce_bool"):
        return float(max(1, _ceil_log2(max(w_a, 2)))), float(max(w_a, 1))
    if ctype in ("$reduce_xor", "$reduce_xnor"):
        return 1.5 * float(max(1, _ceil_log2(max(w_a, 2)))), float(2 * max(w_a, 1))
    if ctype == "$mux":
        return 1.5, float(2 * max(w_y, 1))
    if ctype == "$pmux":
        n_sel = max(w_s, 2)
        return 1.5 + float(_ceil_log2(n_sel)), float(2 * max(w_y, 1) * n_sel)
    if ctype in ("$eq", "$ne", "$eqx", "$nex"):
        w = max(w_a, w_b, 2)
        return 1.0 + float(_ceil_log2(w)), float(2 * w)
    if ctype in ("$lt", "$le", "$gt", "$ge"):
        w = max(w_a, w_b, 2)
        return 2.0 + float(_ceil_log2(w)), float(3 * w)
    if ctype in ("$shl", "$shr", "$sshl", "$sshr", "$shift", "$shiftx"):
        b_bits = conns.get("B", [])
        if all(isinstance(bit, str) for bit in b_bits):
            return 0.0, 0.0
        return (
            1.5 * float(max(1, _ceil_log2(max(w_a, w_y, 2)))),
            float(2 * max(w_y, 1) * max(w_b, 1)),
        )
    if ctype in ("$add", "$sub"):
        w = max(w_y, w_a, w_b, 2)
        return 2.0 + float(_ceil_log2(w)), float(5 * w)
    if ctype == "$pos":
        return 0.0, 0.0
    return 1.5, float(2 * w_max)


def analyze_rtlil_json(data: dict[str, Any], *, top: str | None = None) -> dict[str, Any]:
    """Analyze a Yosys RTLIL JSON netlist for unfused vs DP_OP CSA-fused critical delay."""
    modules = data.get("modules", {})
    if not modules:
        raise ValueError("RTLIL JSON contains no modules")
    if top is not None and top in modules:
        mod_name = top
    else:
        top_candidates = [
            name for name, m in modules.items()
            if str(m.get("attributes", {}).get("top", "")).endswith("1")
        ]
        mod_name = top_candidates[0] if len(top_candidates) == 1 else next(iter(modules))

    mod = modules[mod_name]
    all_cells: dict[str, dict[str, Any]] = mod.get("cells", {})
    ports: dict[str, dict[str, Any]] = mod.get("ports", {})

    bit_prod: dict[int, str] = {}
    bit_cons: dict[int, set[str]] = defaultdict(set)
    po_bits: set[int] = set()

    for pinfo in ports.values():
        direction = pinfo.get("direction")
        if direction == "input":
            for b in pinfo.get("bits", ()):
                if isinstance(b, int):
                    bit_prod[b] = "__PI__"
        elif direction == "output":
            for b in pinfo.get("bits", ()):
                if isinstance(b, int):
                    po_bits.add(b)

    comb_cells: dict[str, dict[str, Any]] = {}
    ff_count = 0
    cell_type_counts: dict[str, int] = defaultdict(int)
    for cname, cinfo in all_cells.items():
        ctype = cinfo["type"]
        cell_type_counts[ctype] += 1
        if _is_seq_cell(ctype):
            # Flip-flops act as static timing cut-points (Q launches, D captures).
            ff_count += 1
            pdirs = cinfo.get("port_directions", {})
            for pn, bits in cinfo.get("connections", {}).items():
                d = pdirs.get(pn, "input")
                for b in bits:
                    if isinstance(b, int):
                        if d == "output":
                            bit_prod[b] = "__PI__"
                        else:
                            po_bits.add(b)
        else:
            comb_cells[cname] = cinfo

    cell_in_bits: dict[str, set[int]] = {}
    for cname, cinfo in comb_cells.items():
        pdirs = cinfo.get("port_directions", {})
        inb: set[int] = set()
        for pn, bits in cinfo.get("connections", {}).items():
            d = pdirs.get(pn, "input")
            for b in bits:
                if isinstance(b, int):
                    if d == "output":
                        bit_prod[b] = cname
                    else:
                        bit_cons[b].add(cname)
                        inb.add(b)
        cell_in_bits[cname] = inb

    preds: dict[str, set[str]] = {c: set() for c in comb_cells}
    succs: dict[str, set[str]] = {c: set() for c in comb_cells}
    for cname, inb in cell_in_bits.items():
        for b in inb:
            pr = bit_prod.get(b)
            if pr and pr != "__PI__" and pr != cname and pr in comb_cells:
                preds[cname].add(pr)
                succs[pr].add(cname)

    indeg = {c: len(preds[c]) for c in comb_cells}
    q = deque([c for c, d in indeg.items() if d == 0])
    topo: list[str] = []
    while q:
        u = q.popleft()
        topo.append(u)
        for v in succs[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)

    c_delay: dict[str, float] = {}
    c_area: dict[str, float] = {}
    for c in comb_cells:
        c_delay[c], c_area[c] = _cell_delay_and_area(comb_cells[c]["type"], comb_cells[c])

    arr_unfused: dict[str, float] = {}
    for c in topo:
        arr_unfused[c] = max((arr_unfused[p] for p in preds[c]), default=0.0) + c_delay[c]
    crit_unfused = max(arr_unfused.values(), default=0.0)
    total_area_proxy = sum(c_area.values())

    add_cells = {c for c in comb_cells if comb_cells[c]["type"] in ("$add", "$sub")}
    add_chain_depth: dict[str, int] = {}
    for c in topo:
        if c in add_cells:
            add_chain_depth[c] = 1 + max((add_chain_depth[p] for p in preds[c] if p in add_cells), default=0)
        else:
            add_chain_depth[c] = 0
    max_add_chain_depth = max(add_chain_depth.values(), default=0)

    # Identify maximal DP_OP-fusible $add/$sub clusters (no intermediate bit-slicing
    # truncations and either pure reduction fanout or uniform-width chain).
    fusible_adj: dict[str, set[str]] = defaultdict(set)
    for u in add_cells:
        u_y = [b for b in comb_cells[u]["connections"].get("Y", []) if isinstance(b, int)]
        u_w = len(comb_cells[u]["connections"].get("Y", []))
        non_add_consumers = {
            cons for b in u_y for cons in bit_cons.get(b, ()) if cons not in add_cells
        }
        u_feeds_po = any(b in po_bits for b in u_y)
        u_y_set = set(u_y)
        for v in succs[u]:
            if v not in add_cells:
                continue
            v_a = {b for b in comb_cells[v]["connections"].get("A", []) if isinstance(b, int)}
            v_b = {b for b in comb_cells[v]["connections"].get("B", []) if isinstance(b, int)}
            v_w = len(comb_cells[v]["connections"].get("Y", []))
            if not (u_y_set.issubset(v_a) or u_y_set.issubset(v_b)):
                continue
            if (len(non_add_consumers) == 0 and not u_feeds_po) or (u_w == v_w):
                fusible_adj[u].add(v)
                fusible_adj[v].add(u)

    visited: set[str] = set()
    clusters: list[dict[str, Any]] = []
    node_to_cluster: dict[str, int] = {}
    for u in sorted(add_cells):
        if u in visited:
            continue
        comp: set[str] = set()
        dq = deque([u])
        visited.add(u)
        while dq:
            cur = dq.popleft()
            comp.add(cur)
            for nb in fusible_adj[cur]:
                if nb not in visited:
                    visited.add(nb)
                    dq.append(nb)

        leaf_addends = 0
        ext_preds: set[str] = set()
        max_w = 1
        for c in comp:
            max_w = max(max_w, len(comb_cells[c]["connections"].get("Y", [])))
            for pn in ("A", "B"):
                pbits = [b for b in comb_cells[c]["connections"].get(pn, []) if isinstance(b, int)]
                if not pbits:
                    continue
                prods = {bit_prod.get(b) for b in pbits if bit_prod.get(b) is not None}
                if not (prods & comp):
                    leaf_addends += 1
                    for pr in prods:
                        if pr != "__PI__" and pr not in comp:
                            ext_preds.add(pr)
        cid = len(clusters)
        is_fused_csa = len(comp) >= 2 and leaf_addends >= 3
        stages = _csa_stages(leaf_addends)
        clusters.append({
            "cluster_id": cid,
            "num_add_cells": len(comp),
            "leaf_addends": leaf_addends,
            "max_width": max_w,
            "csa_stages": stages,
            "fused_delay": round(2.5 * stages + (2.0 + _ceil_log2(max(max_w, 2))), 3),
            "is_fused_csa": is_fused_csa,
            "members": comp,
            "ext_preds": ext_preds,
        })
        if is_fused_csa:
            for c in comp:
                node_to_cluster[c] = cid

    arr_fused: dict[str, float] = {}
    cluster_done: dict[int, float] = {}
    for c in topo:
        if c in node_to_cluster:
            cid = node_to_cluster[c]
            if cid not in cluster_done:
                cl = clusters[cid]
                in_arr = max((arr_fused.get(p, 0.0) for p in cl["ext_preds"]), default=0.0)
                cluster_done[cid] = in_arr + cl["fused_delay"]
            arr_fused[c] = cluster_done[cid]
        else:
            arr_fused[c] = max((arr_fused[p] for p in preds[c]), default=0.0) + c_delay[c]

    crit_fused = max(arr_fused.values(), default=0.0)
    ratio = (crit_fused / crit_unfused) if crit_unfused > 0 else 1.0
    fused_summary = [
        {k: v for k, v in cl.items() if k not in ("members", "ext_preds")}
        for cl in clusters
        if cl["is_fused_csa"]
    ]

    return {
        "top": mod_name,
        "num_rtlil_cells": len(all_cells),
        "num_comb_cells": len(comb_cells),
        "num_ff_cells": ff_count,
        "num_add_cells": len(add_cells),
        "max_add_chain_depth": max_add_chain_depth,
        "num_fusible_csa_clusters": len(fused_summary),
        "fusible_csa_clusters": fused_summary,
        "ir_unfused_delay": round(crit_unfused, 3),
        "ir_dp_fused_delay": round(crit_fused, 3),
        "dp_csa_ratio": round(ratio, 4),
        "ir_area_proxy": round(total_area_proxy, 2),
    }


def analyze_rtlil_dp_op(
    sv_paths: Sequence[Path],
    top: str | None = None,
    *,
    yosys_bin: Path | None = None,
    timeout_s: float = 120.0,
) -> dict[str, Any]:
    """Elaborate SystemVerilog to word-level RTLIL via Yosys and run frozen DP_OP analysis."""
    _validate_top(top)
    ybin = yosys_bin or resolve_yosys()
    if not sv_paths:
        raise ValueError("at least one SystemVerilog file is required")
    for p in sv_paths:
        if not p.is_file():
            raise FileNotFoundError(f"SV file not found: {p}")

    t0 = time.perf_counter()
    hierarchy = f"hierarchy -check -top {top}" if top else "hierarchy -check -auto-top"
    with TemporaryDirectory(prefix="certir-rtlil-") as td:
        work = Path(td)
        jpath = work / "rtlil.json"
        lines = [f"read_verilog -sv {_quote(p)}" for p in sv_paths] + [
            hierarchy,
            "proc",
            "flatten",
            "delete t:$scopeinfo",
            "opt_expr",
            "opt_clean",
            "opt_muxtree",
            "opt_clean",
            f"write_json {_quote(jpath)}",
            "",
        ]
        ys = work / "rtlil.ys"
        ys.write_text("\n".join(lines), encoding="utf-8")
        proc = subprocess.run(
            [str(ybin), "-Q", "-T", "-s", str(ys)],
            cwd=work,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            errors="replace",
            timeout=timeout_s,
            check=False,
        )
        log = ANSI_RE.sub("", proc.stdout)
        if proc.returncode != 0 or not jpath.is_file():
            tail = "\n".join(log.strip().splitlines()[-20:])
            raise RuntimeError(f"Yosys RTLIL export failed (rc={proc.returncode}):\n{tail}")
        data = json.loads(jpath.read_text(encoding="utf-8"))

    diag = analyze_rtlil_json(data, top=top)
    diag["runtime_s"] = round(time.perf_counter() - t0, 4)
    return diag


def run_yosys_gate_map(
    sv_paths: Sequence[Path],
    top: str | None = None,
    *,
    liberty: Path | None = None,
    target_delay_ps: int = 1,
    yosys_bin: Path | None = None,
    abc_bin: Path | None = None,
    timeout_s: float = 180.0,
) -> dict[str, Any]:
    """Map SystemVerilog onto a Liberty library via Yosys + ABC (`map -D <target_delay_ps>`)."""
    _validate_top(top)
    if target_delay_ps <= 0:
        raise ValueError(f"target_delay_ps must be positive, got {target_delay_ps}")
    ybin = yosys_bin or resolve_yosys()
    abin = abc_bin if abc_bin is not None else resolve_yosys_abc(ybin)
    lib_path = (liberty or DEFAULT_LIBERTY).resolve()
    if not lib_path.is_file():
        raise FileNotFoundError(f"Liberty file not found: {lib_path}")
    for p in sv_paths:
        if not p.is_file():
            raise FileNotFoundError(f"SV file not found: {p}")

    hierarchy = f"hierarchy -check -top {top}" if top else "hierarchy -check -auto-top"
    abc_script = "\n".join((
        "strash",
        "dch",
        f"map -D {target_delay_ps}",
        "topo",
        "buffer",
        f"upsize -D {target_delay_ps}",
        f"dnsize -D {target_delay_ps}",
        "stime",
        "",
    ))
    abc_cmd = (
        f"abc -exe {_quote(abin)} -liberty proxy.lib -script map.abc"
        if abin is not None and abin.is_file()
        else "abc -liberty proxy.lib -script map.abc"
    )

    t0 = time.perf_counter()
    with TemporaryDirectory(prefix="certir-y2map-") as td:
        work = Path(td)
        (work / "proxy.lib").symlink_to(lib_path)
        (work / "map.abc").write_text(abc_script, encoding="utf-8")
        lines = [f"read_verilog -sv {_quote(p)}" for p in sv_paths] + [
            hierarchy,
            "proc",
            "flatten",
            "delete t:$scopeinfo",
            "opt_expr",
            "opt_clean",
            "check",
            "opt -nodffe -nosdff",
            "fsm",
            "opt",
            "wreduce",
            "peepopt",
            "opt_clean",
            "alumacc",
            "share",
            "opt",
            "memory -nomap",
            "opt_clean",
            "opt -fast -full",
            "memory_map",
            "opt -full",
            "techmap",
            "opt -fast",
            "extract_fa -v",
            "opt -fast",
            "techmap",
            "opt -fast",
            "dfflibmap -liberty proxy.lib",
            abc_cmd,
            "opt_clean -purge",
            "stat -liberty proxy.lib",
            "",
        ]
        ys = work / "map.ys"
        ys.write_text("\n".join(lines), encoding="utf-8")
        proc = subprocess.run(
            [str(ybin), "-Q", "-T", "-s", str(ys)],
            cwd=work,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            errors="replace",
            timeout=timeout_s,
            check=False,
        )
        wall_s = round(time.perf_counter() - t0, 4)
        log = ANSI_RE.sub("", proc.stdout)
        if proc.returncode != 0:
            tail = "\n".join(log.strip().splitlines()[-25:])
            raise RuntimeError(f"Yosys+ABC gate mapping failed (rc={proc.returncode}):\n{tail}")

    delays = [float(v) for v in DELAY_RE.findall(log)]
    abc_areas = [float(v) for v in ABC_AREA_RE.findall(log)]
    chip_areas = [float(v) for v in CHIP_AREA_RE.findall(log)]
    cell_counts = [int(v) for v in CELLS_RE.findall(log)]
    extracted = [int(v) for v in EXTRACT_RE.findall(log)]

    total_cells = cell_counts[-1] if cell_counts else 0
    if delays:
        raw_delay_ps: float | None = round(max(delays), 2)
    elif total_cells == 0 or (extracted and all(x == 0 for x in extracted)):
        raw_delay_ps = 0.0
    else:
        tail = "\n".join(line for line in log.splitlines() if "ABC" in line)[-1500:]
        raise RuntimeError(f"ABC did not report a combinational delay in ps:\n{tail}")

    abc_area = round(abc_areas[-1], 4) if abc_areas else (0.0 if total_cells == 0 else None)
    chip_area = round(chip_areas[-1], 4) if chip_areas else (0.0 if total_cells == 0 else abc_area)
    return {
        "raw_comb_delay_ps": raw_delay_ps,
        "abc_comb_area_um2": abc_area,
        "chip_area_um2": chip_area,
        "total_cells": total_cells,
        "runtime_s": wall_s,
    }


def compute_y2_dp_hybrid(raw_comb_delay_ps: float | None, dp_csa_ratio: float) -> float | None:
    """Frozen zero-tuning hybrid proxy: `raw_comb_delay_ps * min(1.0, dp_csa_ratio)`."""
    if raw_comb_delay_ps is None:
        return None
    return round(raw_comb_delay_ps * min(1.0, float(dp_csa_ratio)), 2)


def evaluate_candidate(
    sv_path: Path | str,
    top: str | None = None,
    *,
    extra_sv: Sequence[Path | str] = (),
    ir_path: Path | str | None = None,
    ir_dict: dict[str, Any] | None = None,
    liberty: Path | str | None = None,
    candidate_id: str | None = None,
    target_delay_ps: int = 1,
    yosys_bin: Path | None = None,
    abc_bin: Path | None = None,
    timeout_s: float = 180.0,
) -> dict[str, Any]:
    """Run Y2_DP_Hybrid_ZeroTune + optional <50 ms IR lint on one RTL candidate."""
    sv_list = [Path(sv_path), *(Path(p) for p in extra_sv)]
    lib_path = Path(liberty) if liberty is not None else DEFAULT_LIBERTY

    t0 = time.perf_counter()
    rtlil_diag = analyze_rtlil_dp_op(
        sv_list, top=top, yosys_bin=yosys_bin, timeout_s=timeout_s
    )
    resolved_top = top or rtlil_diag["top"]
    map_res = run_yosys_gate_map(
        sv_list,
        top=resolved_top,
        liberty=lib_path,
        target_delay_ps=target_delay_ps,
        yosys_bin=yosys_bin,
        abc_bin=abc_bin,
        timeout_s=timeout_s,
    )

    dp_ratio = float(rtlil_diag["dp_csa_ratio"])
    raw_delay = map_res["raw_comb_delay_ps"]
    hybrid_delay = compute_y2_dp_hybrid(raw_delay, dp_ratio)

    ir_report: dict[str, Any] | None = None
    ir_display: str | None = None
    if ir_dict is not None:
        ir_display = _rel_display(Path(ir_path)) if ir_path is not None else "<memory>"
        ir_report = lint_ir_report(ir_dict, source_label=ir_display)
    elif ir_path is not None:
        ip = Path(ir_path)
        ir_display = _rel_display(ip)
        ir_report = lint_ir_report(read_ir_json(ip), source_label=ir_display)

    total_wall_s = round(time.perf_counter() - t0, 4)
    blocking_rules: list[str] = []
    advisory_or_info_rules: list[str] = []
    hints: list[str] = []

    if ir_report is not None:
        for finding in ir_report["findings"]:
            if finding["severity"] in {"error", "warning"}:
                blocking_rules.append(finding["rule"])
            else:
                advisory_or_info_rules.append(finding["rule"])
            hints.append(f"[{finding['rule']}] {finding['suggestion']}")

    dp_adjusted = dp_ratio < 1.0
    if dp_adjusted:
        hints.append(
            f"[DP_OP_FUSION_ADJUSTED] dp_csa_ratio={dp_ratio:.4f} across "
            f"{rtlil_diag['num_fusible_csa_clusters']} fusible CSA cluster(s): "
            f"raw open-source delay {raw_delay} ps adjusted to {hybrid_delay} ps."
        )

    cid = candidate_id or resolved_top or sv_list[0].stem
    primary_area = (
        map_res["abc_comb_area_um2"]
        if map_res["abc_comb_area_um2"] is not None
        else map_res["chip_area_um2"]
    )

    return {
        "schema_version": HYBRID_SCHEMA_VERSION,
        "proxy_model": PROXY_MODEL,
        "candidate_id": cid,
        "top": resolved_top,
        "sv": [_rel_display(p) for p in sv_list],
        "ir": ir_display,
        "liberty": _rel_display(lib_path),
        "target_delay_ps": target_delay_ps,
        "ppa": {
            "raw_comb_delay_ps": raw_delay,
            "dp_csa_ratio": dp_ratio,
            "y2_dp_hybrid_delay_ps": hybrid_delay,
            "abc_comb_area_um2": map_res["abc_comb_area_um2"],
            "chip_area_um2": map_res["chip_area_um2"],
            "total_cells": map_res["total_cells"],
            "yosys_map_wall_s": map_res["runtime_s"],
            "rtlil_diag_wall_s": rtlil_diag["runtime_s"],
            "total_wall_s": total_wall_s,
        },
        "rtlil_dp_op": {k: v for k, v in rtlil_diag.items() if k != "runtime_s"},
        "ir_lint": ir_report,
        "dse_feedback": {
            "primary_delay_metric": "y2_dp_hybrid_delay_ps",
            "primary_delay_ps": hybrid_delay,
            "primary_area_um2": primary_area,
            "dp_fusion_adjusted": dp_adjusted,
            "lint_clean_no_errors": ir_report["clean_no_errors"] if ir_report is not None else None,
            "blocking_rules": blocking_rules,
            "advisory_or_info_rules": advisory_or_info_rules,
            "actionable_hints": hints,
        },
    }


def rank_candidates(
    candidates: Sequence[dict[str, Any]],
    *,
    liberty: Path | str | None = None,
    target_delay_ps: int = 1,
    yosys_bin: Path | None = None,
    abc_bin: Path | None = None,
    timeout_s: float = 180.0,
) -> dict[str, Any]:
    """Evaluate (if needed) and rank a batch of candidates by `Y2_DP_Hybrid_ZeroTune`."""
    evaluated: list[dict[str, Any]] = []
    for item in candidates:
        if item.get("schema_version") == HYBRID_SCHEMA_VERSION and "ppa" in item:
            evaluated.append(dict(item))
            continue
        sv_val = item["sv"]
        if isinstance(sv_val, (list, tuple)):
            sv_primary = sv_val[0]
            extra = list(sv_val[1:]) + list(item.get("extra_sv", ()))
        else:
            sv_primary = sv_val
            extra = list(item.get("extra_sv", ()))
        res = evaluate_candidate(
            sv_primary,
            top=item.get("top"),
            extra_sv=extra,
            ir_path=item.get("ir"),
            ir_dict=item.get("ir_dict"),
            liberty=item.get("liberty", liberty),
            candidate_id=item.get("candidate_id") or item.get("id"),
            target_delay_ps=item.get("target_delay_ps", target_delay_ps),
            yosys_bin=yosys_bin,
            abc_bin=abc_bin,
            timeout_s=timeout_s,
        )
        evaluated.append(res)

    def _hybrid_key(rec: dict[str, Any]) -> tuple[float, float, str]:
        ppa = rec["ppa"]
        d = ppa["y2_dp_hybrid_delay_ps"]
        a = ppa["abc_comb_area_um2"] if ppa["abc_comb_area_um2"] is not None else ppa["chip_area_um2"]
        return (
            float(d) if d is not None else float("inf"),
            float(a) if a is not None else float("inf"),
            rec["candidate_id"],
        )

    def _raw_key(rec: dict[str, Any]) -> tuple[float, float, str]:
        ppa = rec["ppa"]
        d = ppa["raw_comb_delay_ps"]
        a = ppa["abc_comb_area_um2"] if ppa["abc_comb_area_um2"] is not None else ppa["chip_area_um2"]
        return (
            float(d) if d is not None else float("inf"),
            float(a) if a is not None else float("inf"),
            rec["candidate_id"],
        )

    raw_order = sorted(evaluated, key=_raw_key)
    raw_rank_by_id = {rec["candidate_id"]: idx + 1 for idx, rec in enumerate(raw_order)}

    hybrid_order = sorted(evaluated, key=_hybrid_key)
    ranked: list[dict[str, Any]] = []
    for idx, rec in enumerate(hybrid_order, 1):
        entry = dict(rec)
        entry["rank"] = idx
        entry["raw_rank"] = raw_rank_by_id[rec["candidate_id"]]
        ranked.append(entry)

    top1_hybrid = ranked[0]["candidate_id"] if ranked else None
    top1_raw = raw_order[0]["candidate_id"] if raw_order else None

    return {
        "schema_version": RANKING_SCHEMA_VERSION,
        "proxy_model": PROXY_MODEL,
        "candidate_count": len(ranked),
        "top1_candidate": top1_hybrid,
        "raw_top1_candidate": top1_raw,
        "rank_inversion_corrected": bool(
            top1_hybrid is not None and top1_raw is not None and top1_hybrid != top1_raw
        ),
        "ranked_candidates": ranked,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sv", type=Path, help="Primary SystemVerilog file to evaluate.")
    parser.add_argument(
        "--extra-sv",
        type=Path,
        nargs="*",
        default=[],
        help="Optional additional SystemVerilog files (submodules / wrappers).",
    )
    parser.add_argument("--top", help="Top module name (optional; defaults to Yosys -auto-top).")
    parser.add_argument("--ir", type=Path, help="Optional Hardware IR JSON for <50 ms CAKE lint feedback.")
    parser.add_argument(
        "--lib",
        type=Path,
        default=DEFAULT_LIBERTY,
        help="Standard-cell Liberty (.lib) file (default: eval_ppa/cmos4_12nm_proxy.lib).",
    )
    parser.add_argument(
        "--target-delay-ps",
        type=int,
        default=1,
        help="ABC mapping delay target in ps (default: 1 for mindelay Y2 flow).",
    )
    parser.add_argument("--candidate-id", help="Optional candidate identifier label.")
    parser.add_argument(
        "--rank-manifest",
        type=Path,
        help="Optional JSON manifest (list of {id, sv, top, ir?}) to rank multiple candidates.",
    )
    parser.add_argument("--json-out", type=Path, help="Optional path to write structured CAKE JSON output.")
    args = parser.parse_args()

    if args.rank_manifest is not None and args.sv is not None:
        parser.error("--sv and --rank-manifest are mutually exclusive")
    if args.rank_manifest is None and args.sv is None:
        parser.error("either --sv or --rank-manifest is required")

    if args.rank_manifest is not None:
        manifest = json.loads(args.rank_manifest.read_text(encoding="utf-8"))
        items = manifest["candidates"] if isinstance(manifest, dict) else manifest
        payload = rank_candidates(
            items,
            liberty=args.lib,
            target_delay_ps=args.target_delay_ps,
        )
        for rec in payload["ranked_candidates"]:
            ppa = rec["ppa"]
            print(
                f"  #{rec['rank']} (raw #{rec['raw_rank']}) {rec['candidate_id']:28s} | "
                f"hybrid={ppa['y2_dp_hybrid_delay_ps']} ps | raw={ppa['raw_comb_delay_ps']} ps | "
                f"dp_ratio={ppa['dp_csa_ratio']:.4f} | area={ppa['abc_comb_area_um2']} | "
                f"cells={ppa['total_cells']}"
            )
        print(
            f"[HYBRID_PROXY] Ranked {payload['candidate_count']} candidates; "
            f"top1={payload['top1_candidate']} (raw_top1={payload['raw_top1_candidate']}, "
            f"inversion_corrected={payload['rank_inversion_corrected']})."
        )
    else:
        payload = evaluate_candidate(
            args.sv,
            top=args.top,
            extra_sv=args.extra_sv,
            ir_path=args.ir,
            liberty=args.lib,
            candidate_id=args.candidate_id,
            target_delay_ps=args.target_delay_ps,
        )
        ppa = payload["ppa"]
        lint_tag = (
            f"lint_errors={payload['ir_lint']['counts']['error']}"
            if payload["ir_lint"] is not None
            else "lint=skipped"
        )
        print(
            f"[HYBRID_PROXY] {payload['candidate_id']}: "
            f"Y2_DP_Hybrid={ppa['y2_dp_hybrid_delay_ps']} ps "
            f"(raw={ppa['raw_comb_delay_ps']} ps, dp_csa_ratio={ppa['dp_csa_ratio']:.4f}, "
            f"clusters={payload['rtlil_dp_op']['num_fusible_csa_clusters']}), "
            f"area={ppa['abc_comb_area_um2']}, cells={ppa['total_cells']}, "
            f"{lint_tag}, wall={ppa['total_wall_s']:.3f}s"
        )

    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(
            json.dumps(payload, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8",
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
