#!/usr/bin/env python3
"""One-step sequential Translation Validation (TV) gate for Hardware IR v0.3 via Yosys + ABC.

For ANY stateful or combinational IR JSON and emitted SystemVerilog module:
  1. Independently compiles the IR JSON into a canonical specification Verilog kernel
     `RefSV(IR)` (zero lowering code shared with `c2ir/ir_to_sv_seq.py`; macro ops such as
     `find_first4_tree`, `balanced_select_tree`, `onehot_select_tree`, `popcount_tree`,
     and `prefix_sum_tree` use simple linear specifications in `RefSV(IR)`).
  2. Extracts the ACTUAL one-step combinational transition kernel `(cur_state, rst, inputs)
     -> (next_state, outputs, ff_clocks)` directly from the emitted SystemVerilog netlist
     using Yosys `proc -noopt; flatten; delete t:$scopeinfo; expose -evert-dff -sep __ t:$dff`
     and asserts:
       - ZERO latches (`select -assert-none t:$*dlatch*`)
       - ZERO remaining flip-flops after eversion (`select -assert-none t:$*dff* t:$*sdff* t:$*adff* t:$*dlatch*`)
       - Exact 1:1 port & everted state-register symbol alignment.
  3. Formally proves via Yosys (`equiv_make; equiv_simple; equiv_status -assert`) or
     canonical AIGER + bundled `yosys-abc` (`cec`) that `SV_step ==_comb RefSV(IR)` across
     all `(cur_state, rst, inputs)` — covering reset constants (`rst=1`), next-state
     transitions (`rst=0`), outputs, and flip-flop clocks.
  4. On failure, runs an explicit diagnostic split (`rst=1` vs `rst=0`) to classify
     `RESET_VALUE_MISMATCH` vs `NEXT_STATE_OR_OUTPUT_MISMATCH`.

Engine strategy (100% compatible with Ubuntu 24.04 Yosys 0.33 and Yosys 0.53):
  - Discovers `yosys` and `yosys-abc` via env vars (`YOSYS`, `YOSYS_ABC`) or `PATH` lookup.
  - Uses `flatten` + `delete t:$scopeinfo` (never Yosys 0.42+ `-noscopeinfo`).
  - Automatically routes large designs (`N >= 32`) or `equiv_simple` timeouts to `yosys-abc cec`.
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
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from ir_core.seq import (  # noqa: E402
    ONEHOT_OPS,
    PREFIX_OPS,
    SELECT_OPS,
    expand_words,
    get_comb_nodes,
    ir_sha256_file,
    is_stateful_ir,
    read_seq_ir_json,
    validate_seq_ir,
)

DEFAULT_IR_DIR = ROOT / "out" / "ir_v03"
DEFAULT_SV_DIR = ROOT / "out" / "sv_v03"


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


def _vec(w: int) -> str:
    return "" if w == 1 else f"[{w - 1}:0] "


def _lit(w: int, v: int) -> str:
    return f"{w}'d{v}"


def _reg_sv_name(name: str, index: int | None = None) -> str:
    return f"{name}_q" if index is None else f"{name}_{index}_q"


def emit_independent_ref_step_sv(ir: dict[str, Any], top_name: str = "ref_step") -> str:
    """Independent minimal canonical specification emitter `RefSV(IR)` for one-step TV.

    Intentionally shares NO lowering code with `c2ir/ir_to_sv_seq.py`:
      - Uses linear priority/scan specifications for `find_first4_tree`,
        `balanced_select_tree`, `onehot_select_tree`, `popcount_tree`, and `prefix_sum_tree`.
      - Emits canonical `always_ff @(posedge clk)` with `if (rst)` loading exact `reset_map`
        and `else` loading `next_state_map`, which is everted by the exact same Yosys
        `proc -noopt; flatten; delete t:$scopeinfo; expose -evert-dff -sep __ t:$dff; opt_clean`
        pass as the emitted SV.
    """
    validate_seq_ir(ir)
    stateful = is_stateful_ir(ir)
    inputs = {p["name"]: p for p in ir["inputs"]}
    nodes = get_comb_nodes(ir)
    widths = {n["id"]: n["width"] for n in nodes}
    reg_entries = list(expand_words(ir.get("state_regs", [])))

    decls: list[str] = []
    if stateful:
        decls.append("input wire clk")
        decls.append("input wire rst")
    for p in ir["inputs"]:
        pw = p["width"] * p.get("array_len", 1)
        decls.append(f"input wire {_vec(pw)}{p['name']}")
    for p in ir["outputs"]:
        pw = p["width"] * p.get("array_len", 1)
        decls.append(f"output wire {_vec(pw)}{p['name']}")

    reg_decls: list[str] = []
    for _, w, item, idx in reg_entries:
        rn = _reg_sv_name(item["name"], idx)
        reg_decls.append(f"    reg {_vec(w)}{rn};")

    body: list[str] = []
    macro_cache: dict[Any, Any] = {}
    tmp_id = 0

    def new_tmp(w: int, expr: str) -> str:
        nonlocal tmp_id
        tmp_id += 1
        nm = f"ref_t_{tmp_id}"
        body.append(f"    wire {_vec(w)}{nm} = {expr};")
        return nm

    bin_ops = {
        "bit_and": "&",
        "bit_or": "|",
        "bit_xor": "^",
        "add": "+",
        "sub": "-",
        "lt": "<",
        "eq": "==",
        "shl": "<<",
        "shr": ">>",
    }

    for node in nodes:
        nid, op, w = node["id"], node["op"], node["width"]
        args = node["inputs"]
        attrs = node.get("attrs", {})
        if op == "const":
            expr = _lit(w, attrs["value"])
        elif op == "input":
            p = inputs[attrs["port"]]
            idx = attrs.get("index")
            if idx is None:
                expr = p["name"]
            elif p["width"] == 1:
                expr = p["name"] if p["array_len"] == 1 else f"{p['name']}[{idx}]"
            else:
                expr = f"{p['name']}[{idx * p['width']} +: {p['width']}]"
        elif op == "state_read":
            expr = _reg_sv_name(attrs["reg"], attrs.get("index"))
        elif op in bin_ops:
            expr = f"({args[0]} {bin_ops[op]} {args[1]})"
        elif op == "bit_not":
            expr = f"(~{args[0]})"
        elif op == "mux":
            expr = f"({args[0]} ? {args[1]} : {args[2]})"
        elif op == "zext":
            sw = widths[args[0]]
            expr = args[0] if sw == w else f"{{{w - sw}'d0, {args[0]}}}"
        elif op == "trunc":
            lo = attrs.get("lo", 0)
            expr = f"{args[0]}[{lo}]" if w == 1 else f"{args[0]}[{lo + w - 1}:{lo}]"
        elif op in ONEHOT_OPS:
            # Independent canonical spec: bitwise OR of masked entries (linear fold).
            entries = attrs["entries"]
            fl, da = args[:entries], args[entries:]
            acc = _lit(w, 0)
            for f, d in zip(fl, da):
                acc = new_tmp(w, f"({acc} | ({f} ? {d} : {_lit(w, 0)}))")
            expr = acc
        elif op in SELECT_OPS:
            key = ("sel", tuple(args))
            if key not in macro_cache:
                iw = len(args).bit_length() - 1
                v = "1'b0"
                ix = _lit(iw, 0)
                for i in reversed(range(len(args))):
                    ix = new_tmp(iw, f"({args[i]} ? {_lit(iw, i)} : {ix})")
                    v = new_tmp(1, f"({args[i]} | {v})")
                macro_cache[key] = {"valid": v, "index": ix}
            expr = macro_cache[key][attrs["result"]]
        elif op in PREFIX_OPS:
            key = ("pfx", w, tuple(args))
            if key not in macro_cache:
                acc = _lit(w, 0)
                out_list = []
                for b in args:
                    acc = new_tmp(w, f"({acc} + {{{w - 1}'d0, {b}}})")
                    out_list.append(acc)
                macro_cache[key] = out_list
            expr = macro_cache[key][attrs["index"]]
        elif op == "popcount_tree":
            # Independent canonical spec: linear sum of bits.
            acc = _lit(w, 0)
            for b in args:
                acc = new_tmp(w, f"({acc} + {{{w - 1}'d0, {b}}})")
            expr = acc
        elif op == "find_first4_tree":
            # Independent canonical spec: 4-slot running-rank linear scan
            # (NO binary-merge tree — cross-checks the hardware tree lowering).
            key = ("ff4_spec", tuple(args))
            if key not in macro_cache:
                n = len(args)
                iw = n.bit_length() - 1
                v0 = v1 = v2 = v3 = "1'b0"
                i0 = i1 = i2 = i3 = _lit(iw, 0)
                for j, b in enumerate(args):
                    cj = _lit(iw, j)
                    hit0 = new_tmp(1, f"({b} & (~{v0}))")
                    hit1 = new_tmp(1, f"({b} & {v0} & (~{v1}))")
                    hit2 = new_tmp(1, f"({b} & {v1} & (~{v2}))")
                    hit3 = new_tmp(1, f"({b} & {v2} & (~{v3}))")
                    i0 = new_tmp(iw, f"({hit0} ? {cj} : {i0})")
                    i1 = new_tmp(iw, f"({hit1} ? {cj} : {i1})")
                    i2 = new_tmp(iw, f"({hit2} ? {cj} : {i2})")
                    i3 = new_tmp(iw, f"({hit3} ? {cj} : {i3})")
                    v3 = new_tmp(1, f"({v3} | {hit3})")
                    v2 = new_tmp(1, f"({v2} | {hit2})")
                    v1 = new_tmp(1, f"({v1} | {hit1})")
                    v0 = new_tmp(1, f"({v0} | {hit0})")
                macro_cache[key] = {"valid": [v0, v1, v2, v3], "index": [i0, i1, i2, i3]}
            expr = macro_cache[key][attrs["result"]][attrs["slot"]]
        else:
            raise ValueError(f"unsupported op in RefSV: {op!r}")
        body.append(f"    wire {_vec(w)}{nid} = {expr};")

    ff_lines: list[str] = []
    if stateful:
        reset_map = ir["reset_map"]
        next_map = ir["next_state_map"]
        ff_lines.append("    always_ff @(posedge clk) begin")
        ff_lines.append("        if (rst) begin")
        for key, w, item, idx in reg_entries:
            rn = _reg_sv_name(item["name"], idx)
            ff_lines.append(f"            {rn} <= {_lit(w, reset_map[key])};")
        ff_lines.append("        end else begin")
        for key, w, item, idx in reg_entries:
            rn = _reg_sv_name(item["name"], idx)
            ff_lines.append(f"            {rn} <= {next_map[key]};")
        ff_lines.append("        end")
        ff_lines.append("    end")

    assigns: list[str] = []
    out_map = ir["output_map"]
    for p in ir["outputs"]:
        if "array_len" in p and p["array_len"] is not None:
            if p["name"] in out_map and isinstance(out_map[p["name"]], list):
                drivers = out_map[p["name"]]
            else:
                drivers = [out_map[f"{p['name']}[{i}]"] for i in range(p["array_len"])]
            for i, drv in enumerate(drivers):
                ref = (
                    p["name"]
                    if (p["width"] == 1 and p["array_len"] == 1)
                    else (
                        f"{p['name']}[{i}]"
                        if p["width"] == 1
                        else f"{p['name']}[{i * p['width']} +: {p['width']}]"
                    )
                )
                assigns.append(f"    assign {ref} = {drv};")
        else:
            assigns.append(f"    assign {p['name']} = {out_map[p['name']]};")

    sections = [
        f"// Independent canonical reference RefSV({ir['module']}).",
        f"module {top_name} (\n    " + ",\n    ".join(decls) + "\n);",
    ]
    if reg_decls:
        sections.append("\n".join(reg_decls))
    sections.append("\n".join(body))
    if ff_lines:
        sections.append("\n".join(ff_lines))
    sections.append("\n".join(assigns))
    sections.append("endmodule\n")
    return "\n\n".join(sections)


def _read_aiger_symbols(aig_path: Path) -> tuple[list[str], list[str]]:
    """Extract ordered (inputs, outputs) symbol names from a combinational binary AIGER 1.9 file."""
    data = aig_path.read_bytes()
    pos = data.index(b"\n")
    parts = data[:pos].decode("ascii").split()
    if len(parts) < 6 or parts[0] != "aig":
        raise ValueError(f"not a binary AIGER file: {aig_path}")
    _m, num_i, num_l, num_o, num_a = (int(x) for x in parts[1:6])
    if num_l != 0:
        raise ValueError(f"expected combinational AIGER (L=0), got L={num_l}")
    pos += 1
    for _ in range(num_l + num_o):
        pos = data.index(b"\n", pos) + 1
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
            f"incomplete AIGER symbols: got {len(inputs)}/{len(outputs)}, expected {num_i}/{num_o}"
        )
    return [n for _, n in inputs], [n for _, n in outputs]


@dataclass(frozen=True)
class StepTVResult:
    module: str
    ir_path: str
    sv_path: str
    ir_sha256: str
    sv_sha256: str
    stateful: bool
    state_reg_words: int
    method: str
    passed: bool
    reset_and_step_checked: bool
    wall_s: float
    detail: str
    failure_kind: str | None = None


def _evert_prep_lines(sv_path: Path, top: str, stateful: bool) -> list[str]:
    """Yosys 0.33 & 0.53 compatible netlist prep + DFF eversion script."""
    lines = [
        f"read_verilog -sv {_quote(sv_path)}",
        f"hierarchy -check -top {top}",
        "proc -noopt",
        "flatten",
        "delete t:$scopeinfo",
        "setattr -unset keep w:*",
        "select -assert-none t:$*dlatch*",
    ]
    if stateful:
        lines.append("expose -evert-dff -sep __ t:$dff")
        lines.append("opt_clean")
    lines.extend([
        "select -assert-none t:$*dff* t:$*sdff* t:$*adff* t:$*dlatch*",
        "opt",
        "techmap",
        "opt",
    ])
    return lines


def _diagnose_reset_vs_step(
    yosys_bin: Path,
    abc_bin: Path | None,
    ref_sv: Path,
    gate_sv: Path,
    gate_top: str,
    stateful: bool,
) -> str:
    """When combined one-step TV fails on a stateful module, isolate reset vs transition fault."""
    if not stateful or abc_bin is None:
        return "step_or_output_mismatch"
    with tempfile.TemporaryDirectory(prefix="certir-step-diag-") as td:
        work = Path(td)
        res_flags: dict[str, bool] = {}
        for phase, rst_val in (("reset", "1'b1"), ("transition", "1'b0")):
            for tag, svp, top in (
                ("gold", ref_sv, "ref_step"),
                ("gate", gate_sv, gate_top),
            ):
                aig = work / f"{phase}_{tag}.aig"
                prep = _evert_prep_lines(svp, top, stateful)
                script = "\n".join(prep + [
                    "setundef -zero",
                    f"connect -set rst {rst_val}",
                    "opt",
                    "aigmap",
                    "opt_clean",
                    f"write_aiger -symbols {_quote(aig)}",
                    "",
                ])
                ys = work / f"{phase}_{tag}.ys"
                ys.write_text(script, encoding="utf-8")
                try:
                    p = subprocess.run(
                        [str(yosys_bin), "-Q", "-T", "-s", str(ys)],
                        stdout=subprocess.PIPE,
                        stderr=subprocess.STDOUT,
                        text=True,
                        errors="replace",
                        timeout=60.0,
                    )
                except subprocess.TimeoutExpired:
                    res_flags[phase] = False
                    break
                if p.returncode != 0:
                    res_flags[phase] = False
                    break
            else:
                try:
                    gs = _read_aiger_symbols(work / f"{phase}_gold.aig")
                    ts = _read_aiger_symbols(work / f"{phase}_gate.aig")
                    if gs != ts:
                        res_flags[phase] = False
                    else:
                        p = subprocess.run(
                            [str(abc_bin), "-c", f"cec {work / f'{phase}_gold.aig'} {work / f'{phase}_gate.aig'}"],
                            stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT,
                            text=True,
                            errors="replace",
                            timeout=60.0,
                        )
                        res_flags[phase] = (p.returncode == 0 and "Networks are equivalent" in p.stdout)
                except Exception:
                    res_flags[phase] = False
        if not res_flags.get("reset", True) and res_flags.get("transition", True):
            return "RESET_VALUE_MISMATCH"
        if res_flags.get("reset", True) and not res_flags.get("transition", True):
            return "NEXT_STATE_OR_OUTPUT_MISMATCH"
        return "RESET_AND_TRANSITION_MISMATCH"


def _run_abc_cec_step(
    yosys_bin: Path,
    abc_bin: Path,
    work: Path,
    ir: dict[str, Any],
    ir_path: Path,
    sv_path: Path,
    ref_sv: Path,
    gate_top: str,
    ir_sha: str,
    sv_sha: str,
    stateful: bool,
    reg_count: int,
    t0: float,
    timeout_s: float,
) -> StepTVResult:
    """Lower both RefSV(IR) and gate SV to canonical AIGER and run `yosys-abc cec`."""
    method = "yosys_evert+abc_cec" if stateful else "yosys+abc_cec"
    rel_ir = _rel_display(ir_path)
    rel_sv = _rel_display(sv_path)

    for tag, svp, top in (
        ("gold", ref_sv, "ref_step"),
        ("gate", sv_path, gate_top),
    ):
        aig = work / f"{tag}.aig"
        prep = _evert_prep_lines(svp, top, stateful)
        script = "\n".join(prep + [
            "aigmap",
            "opt_clean",
            f"write_aiger -symbols {_quote(aig)}",
            "",
        ])
        ys = work / f"{tag}.ys"
        ys.write_text(script, encoding="utf-8")
        try:
            p = subprocess.run(
                [str(yosys_bin), "-Q", "-T", "-s", str(ys)],
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                errors="replace",
                timeout=timeout_s,
            )
        except subprocess.TimeoutExpired:
            wall = time.perf_counter() - t0
            return StepTVResult(
                ir["module"], rel_ir, rel_sv, ir_sha, sv_sha,
                stateful, reg_count, method, False, False, round(wall, 4),
                f"yosys AIGER export TIMEOUT ({tag}) after {timeout_s:.1f}s",
                failure_kind="TIMEOUT",
            )
        if p.returncode != 0:
            wall = time.perf_counter() - t0
            return StepTVResult(
                ir["module"], rel_ir, rel_sv, ir_sha, sv_sha,
                stateful, reg_count, method, False, False, round(wall, 4),
                f"yosys extraction failed ({tag}): {p.stdout.strip()[-300:]}",
                failure_kind="EXTRACTION_OR_FLOP_ASSERT_FAILED",
            )

    try:
        g_syms = _read_aiger_symbols(work / "gold.aig")
        t_syms = _read_aiger_symbols(work / "gate.aig")
    except ValueError as exc:
        wall = time.perf_counter() - t0
        return StepTVResult(
            ir["module"], rel_ir, rel_sv, ir_sha, sv_sha,
            stateful, reg_count, method, False, False, round(wall, 4),
            f"AIGER symbol parse error: {exc}",
            failure_kind="AIGER_SYMBOL_ERROR",
        )

    if g_syms != t_syms or not g_syms[0] or not g_syms[1]:
        wall = time.perf_counter() - t0
        missing_in = sorted(set(g_syms[0]) - set(t_syms[0]))[:5]
        extra_in = sorted(set(t_syms[0]) - set(g_syms[0]))[:5]
        missing_out = sorted(set(g_syms[1]) - set(t_syms[1]))[:5]
        extra_out = sorted(set(t_syms[1]) - set(g_syms[1]))[:5]
        return StepTVResult(
            ir["module"], rel_ir, rel_sv, ir_sha, sv_sha,
            stateful, reg_count, method, False, False, round(wall, 4),
            f"port/flop symbol mismatch: missing_in={missing_in} extra_in={extra_in} "
            f"missing_out={missing_out} extra_out={extra_out}",
            failure_kind="PORT_OR_STATE_MISMATCH",
        )

    try:
        p_abc = subprocess.run(
            [str(abc_bin), "-c", f"cec {work / 'gold.aig'} {work / 'gate.aig'}"],
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            errors="replace",
            timeout=timeout_s,
        )
    except subprocess.TimeoutExpired:
        wall = time.perf_counter() - t0
        return StepTVResult(
            ir["module"], rel_ir, rel_sv, ir_sha, sv_sha,
            stateful, reg_count, method, False, False, round(wall, 4),
            f"yosys-abc cec TIMEOUT after {timeout_s:.1f}s",
            failure_kind="TIMEOUT",
        )
    wall = time.perf_counter() - t0
    ok = p_abc.returncode == 0 and "Networks are equivalent" in p_abc.stdout
    if ok:
        return StepTVResult(
            ir["module"], rel_ir, rel_sv, ir_sha, sv_sha,
            stateful, reg_count, method, True, True, round(wall, 4),
            "Networks are equivalent (reset + transition + output + clock).",
        )
    fkind = _diagnose_reset_vs_step(yosys_bin, abc_bin, ref_sv, sv_path, gate_top, stateful)
    return StepTVResult(
        ir["module"], rel_ir, rel_sv, ir_sha, sv_sha,
        stateful, reg_count, method, False, True, round(wall, 4),
        p_abc.stdout.strip()[-300:],
        failure_kind=fkind,
    )


def verify_sv_step(
    ir_path: Path,
    sv_path: Path,
    *,
    top_name: str | None = None,
    prefer_cec: bool | None = None,
    timeout_s: float = 180.0,
) -> StepTVResult:
    """Verify `SV_step ==_comb RefSV(IR)` including reset values, clocks, and zero hidden flops."""
    yosys_bin = resolve_yosys()
    abc_bin = resolve_yosys_abc(yosys_bin)

    ir = read_seq_ir_json(ir_path)
    stateful = is_stateful_ir(ir)
    reg_words = list(expand_words(ir.get("state_regs", [])))
    gate_top = top_name or ir["module"]
    ir_sha = ir_sha256_file(ir_path)
    sv_sha = ir_sha256_file(sv_path)
    rel_ir = _rel_display(ir_path)
    rel_sv = _rel_display(sv_path)

    if prefer_cec is None:
        # Use ABC cec automatically for larger designs (N >= 32) where FRAIG+SAT is much faster.
        prefer_cec = (ir.get("params", {}).get("N", 0) >= 32) and (abc_bin is not None)

    t0 = time.perf_counter()
    with tempfile.TemporaryDirectory(prefix="certir-step-tv-") as td:
        work = Path(td)
        ref_sv = work / "ref_step.sv"
        ref_sv.write_text(emit_independent_ref_step_sv(ir, "ref_step"), encoding="utf-8")

        if prefer_cec and abc_bin is not None:
            return _run_abc_cec_step(
                yosys_bin, abc_bin, work, ir, ir_path, sv_path, ref_sv,
                gate_top, ir_sha, sv_sha, stateful, len(reg_words), t0, timeout_s,
            )

        # Primary Yosys native equiv_make + equiv_simple + equiv_status -assert
        method = "yosys_evert+equiv_simple" if stateful else "yosys_equiv_simple"
        gold_lines = _evert_prep_lines(ref_sv, "ref_step", stateful) + [
            "rename -hide w:* i:* %d o:* %d",
            "rename ref_step gold",
            "design -stash gold",
        ]
        gate_lines = _evert_prep_lines(sv_path, gate_top, stateful) + [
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
        ]
        ys = work / "tv.ys"
        ys.write_text("\n".join(gold_lines + gate_lines), encoding="utf-8")
        equiv_timeout = min(30.0, timeout_s)
        try:
            p = subprocess.run(
                [str(yosys_bin), "-Q", "-T", "-s", str(ys)],
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                errors="replace",
                timeout=equiv_timeout,
            )
        except subprocess.TimeoutExpired:
            # Mirror c2ir/verify_tv.py fallback for Yosys 0.33 SAT timeouts.
            if abc_bin is not None:
                return _run_abc_cec_step(
                    yosys_bin, abc_bin, work, ir, ir_path, sv_path, ref_sv,
                    gate_top, ir_sha, sv_sha, stateful, len(reg_words), t0, timeout_s,
                )
            wall = time.perf_counter() - t0
            return StepTVResult(
                ir["module"], rel_ir, rel_sv, ir_sha, sv_sha,
                stateful, len(reg_words), method, False, False, round(wall, 4),
                f"TIMEOUT after {equiv_timeout:.1f}s",
                failure_kind="TIMEOUT",
            )
        wall = time.perf_counter() - t0
        if p.returncode == 0:
            return StepTVResult(
                ir["module"], rel_ir, rel_sv, ir_sha, sv_sha,
                stateful, len(reg_words), method, True, True, round(wall, 4),
                "equiv_status -assert PASS (reset + transition + output + clock).",
            )
        fkind = _diagnose_reset_vs_step(yosys_bin, abc_bin, ref_sv, sv_path, gate_top, stateful)
        tail = "\n".join(p.stdout.strip().splitlines()[-8:])
        return StepTVResult(
            ir["module"], rel_ir, rel_sv, ir_sha, sv_sha,
            stateful, len(reg_words), method, False, True, round(wall, 4),
            tail,
            failure_kind=fkind,
        )


def verify_transitive_pair(
    ir_before: Path,
    sv_before: Path,
    ir_after: Path,
    sv_after: Path,
    *,
    top_before: str | None = None,
    top_after: str | None = None,
    timeout_s: float = 180.0,
) -> dict[str, Any]:
    """Close both Layer-B legs of `SV_before <= SV_after` across different state encodings/latencies."""
    r_before = verify_sv_step(ir_before, sv_before, top_name=top_before, timeout_s=timeout_s)
    r_after = verify_sv_step(ir_after, sv_after, top_name=top_after, timeout_s=timeout_s)
    return {
        "passed": r_before.passed and r_after.passed,
        "before": asdict(r_before),
        "after": asdict(r_after),
        "total_wall_s": round(r_before.wall_s + r_after.wall_s, 4),
    }


def _write_json(path: Path, payload: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ir-dir", type=Path, default=DEFAULT_IR_DIR)
    parser.add_argument("--sv-dir", type=Path, default=DEFAULT_SV_DIR)
    parser.add_argument("--ir", type=Path, help="single IR JSON file")
    parser.add_argument("--sv", type=Path, help="single SV file")
    parser.add_argument("--top", help="optional top module name override")
    parser.add_argument("--ir-before", type=Path, help="transitive pair: before IR JSON")
    parser.add_argument("--sv-before", type=Path, help="transitive pair: before SV file")
    parser.add_argument("--ir-after", type=Path, help="transitive pair: after IR JSON")
    parser.add_argument("--sv-after", type=Path, help="transitive pair: after SV file")
    parser.add_argument("--all", action="store_true", help="verify all IR/SV pairs in --ir-dir/--sv-dir")
    parser.add_argument("--jobs", type=int, default=min(4, os.cpu_count() or 1))
    parser.add_argument("--timeout", type=float, default=180.0)
    parser.add_argument("--json-out", type=Path, help="optional JSON summary output path")
    args = parser.parse_args()

    yosys_bin = resolve_yosys()
    abc_bin = resolve_yosys_abc(yosys_bin)

    if args.ir or args.sv:
        if not (args.ir and args.sv):
            parser.error("--ir and --sv must be provided together")
        res = verify_sv_step(args.ir, args.sv, top_name=args.top, timeout_s=args.timeout)
        tag = "PASS" if res.passed else "FAIL"
        print(f"[STEP-TV] {tag} {res.module} ({res.method}, {res.wall_s:.3f}s) {res.detail}")
        if args.json_out:
            _write_json(args.json_out, asdict(res))
        return 0 if res.passed else 1

    if args.ir_before or args.sv_before or args.ir_after or args.sv_after:
        if not (args.ir_before and args.sv_before and args.ir_after and args.sv_after):
            parser.error("--ir-before, --sv-before, --ir-after, --sv-after must all be provided together")
        pair_res = verify_transitive_pair(
            args.ir_before, args.sv_before, args.ir_after, args.sv_after, timeout_s=args.timeout,
        )
        tag = "PASS" if pair_res["passed"] else "FAIL"
        print(f"[STEP-TV-PAIR] {tag} ({pair_res['total_wall_s']:.3f}s)")
        for leg in ("before", "after"):
            r = pair_res[leg]
            print(f"  [{leg:6s}] {'PASS' if r['passed'] else 'FAIL'} {r['module']} ({r['method']}, {r['wall_s']:.3f}s)")
        if args.json_out:
            _write_json(args.json_out, pair_res)
        return 0 if pair_res["passed"] else 1

    ir_files = sorted(args.ir_dir.glob("*.ir.json"))
    if not ir_files:
        print(f"[STEP-TV] ERROR: no *.ir.json files found in {args.ir_dir}", file=sys.stderr)
        return 1

    pairs: list[tuple[Path, Path]] = []
    missing_sv: list[str] = []
    for ir_path in ir_files:
        stem = ir_path.name.removesuffix(".ir.json")
        sv_path = args.sv_dir / f"{stem}.sv"
        if not sv_path.is_file():
            missing_sv.append(str(sv_path))
        else:
            pairs.append((ir_path, sv_path))
    if missing_sv:
        print(
            f"[STEP-TV] ERROR: missing {len(missing_sv)} SV file(s) in {args.sv_dir}: "
            + ", ".join(missing_sv[:5]),
            file=sys.stderr,
        )
        return 1

    t0 = time.perf_counter()
    # Schedule largest IR files first so long N=128 CEC checks overlap maximally.
    order = sorted(range(len(pairs)), key=lambda i: pairs[i][0].stat().st_size, reverse=True)
    results_by_idx: dict[int, StepTVResult] = {}
    with ThreadPoolExecutor(max_workers=max(1, args.jobs)) as pool:
        futs = {
            pool.submit(verify_sv_step, pairs[idx][0], pairs[idx][1], timeout_s=args.timeout): idx
            for idx in order
        }
        for fut in as_completed(futs):
            idx = futs[fut]
            results_by_idx[idx] = fut.result()

    results = [results_by_idx[i] for i in range(len(pairs))]
    wall_total = time.perf_counter() - t0
    for r in results:
        print(
            f"  [{'PASS' if r.passed else 'FAIL'}] {r.module:42s} "
            f"stateful={str(r.stateful):5s} regs={r.state_reg_words:4d} "
            f"({r.method:24s}, {r.wall_s:6.3f}s)"
        )
        if not r.passed:
            print(f"         failure={r.failure_kind} detail={r.detail}", file=sys.stderr)

    passed = sum(1 for r in results if r.passed)
    summary = {
        "yosys": str(yosys_bin),
        "yosys_abc": str(abc_bin) if abc_bin else None,
        "passed": passed == len(results),
        "passed_count": passed,
        "total_count": len(results),
        "wall_s": round(wall_total, 3),
        "results": [asdict(r) for r in results],
    }
    if args.json_out:
        _write_json(args.json_out, summary)
    if passed != len(results):
        print(f"[STEP-TV] FAILED: {passed}/{len(results)} passed in {wall_total:.2f}s.", file=sys.stderr)
        return 1
    print(f"[STEP-TV] PASS: {passed}/{len(results)} proved in {wall_total:.2f}s.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
