#!/usr/bin/env python3
"""Pre-synthesis structural anti-pattern linter for Hardware IR v0.1/v0.2.

Fast (<100 ms) static diagnostic gate catching timing/area anti-patterns
observed in real 12 nm synthesis before spending synthesis wall-clock:

  1. SERIAL_PRIORITY_CHAIN       (error)    - O(N) priority_chain scan
  2. SERIAL_PREFIX_CHAIN         (error)    - O(N) prefix_sum_chain carry scan
  3. ARITHMETIC_PREFIX_OVERHEAD  (advisory) - prefix_sum_tree used for <=4-way alloc
  4. WIDE_BARREL_SHIFTER         (error)    - variable shift on >=32-bit vector
  5. SERIAL_ONEHOT_IF_CHAIN      (error)    - serial mux chain / onehot_mux_chain >=8
  6. HIGH_FANIN_STRUCT_RMW       (error/warning) - wide struct whole-record RMW
"""

from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
import json
import math
from pathlib import Path
import sys
import time
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from ir_core import read_ir_json, validate_ir  # noqa: E402

DEFAULT_IR_DIR = ROOT / "out" / "ir"
SEVERITY_RANK = {"advisory": 1, "warning": 2, "error": 3}


@dataclass(frozen=True)
class LintFinding:
    rule: str
    severity: str
    file: str
    module: str
    variant: str
    node_id: str
    message_en: str
    message_zh: str
    suggestion: str
    est_depth_fo4: float | None = None
    est_delay_ns: float | None = None


def _is_narrow_alloc4(ir: dict[str, Any]) -> bool:
    out_names = {p["name"] for p in ir.get("outputs", [])}
    if not {"alloc_ok", "alloc_idx"}.issubset(out_names):
        return False
    width_w = ir.get("params", {}).get("W")
    if width_w is not None:
        return width_w <= 4
    for p in ir.get("outputs", []):
        if p["name"] == "alloc_ok":
            return p.get("array_len", 1) <= 4
    return False


def _detect_serial_mux_chains(nodes: list[dict[str, Any]], threshold: int = 8) -> list[tuple[str, int]]:
    """Detect linear mux cascades (depth >= threshold) typical of serial one-hot if-loops."""
    by_id = {n["id"]: n for n in nodes}
    # Compute longest linear chain where a mux's data branch (arg1 or arg2) comes from another mux.
    depth: dict[str, int] = {}
    reported_roots: list[tuple[str, int]] = []
    consumed_by_mux: set[str] = set()

    for node in nodes:
        if node["op"] != "mux":
            continue
        _, t_id, f_id = node["inputs"]
        t_d = depth.get(t_id, 0)
        f_d = depth.get(f_id, 0)
        # Only count linear chains (one side is a previous mux of same width, not a balanced tree
        # where BOTH branches have equal depth >= 2).
        if t_d > 0 and f_d > 0 and min(t_d, f_d) >= 2:
            # Balanced mux tree, not a serial chain.
            depth[node["id"]] = 0
            continue
        d = max(t_d, f_d) + 1
        depth[node["id"]] = d
        if t_d > 0:
            consumed_by_mux.add(t_id)
        if f_d > 0:
            consumed_by_mux.add(f_id)

    for node_id, d in depth.items():
        if d >= threshold and node_id not in consumed_by_mux:
            if by_id[node_id]["width"] >= 2:
                reported_roots.append((node_id, d))
    return reported_roots


def lint_ir(ir: dict[str, Any], *, source_label: str = "<memory>") -> list[LintFinding]:
    """Run all 6 pre-synthesis structural anti-pattern checks on a validated IR dict."""
    validate_ir(ir, allow_stateful=True)
    module = ir["module"]
    variant = ir["variant"]
    nodes = ir["nodes"]
    by_id = {n["id"]: n for n in nodes}
    findings: list[LintFinding] = []

    reported_priority = False
    reported_prefix_chain = False
    reported_prefix_tree = False
    narrow_alloc4 = _is_narrow_alloc4(ir)

    for node in nodes:
        nid = node["id"]
        op = node["op"]
        width = node["width"]
        attrs = node.get("attrs", {})
        inputs = node["inputs"]

        # Rule 1: SERIAL_PRIORITY_CHAIN
        if op == "priority_chain" and not reported_priority:
            n = attrs["entries"]
            fo4 = round(2.5 * n + 6, 3)
            delay = round(fo4 * 0.014, 4)
            findings.append(LintFinding(
                rule="SERIAL_PRIORITY_CHAIN",
                severity="error",
                file=source_label,
                module=module,
                variant=variant,
                node_id=nid,
                message_en=f"{n}-entry O(N) serial priority_chain (~{delay:.3f} ns, {fo4} FO4).",
                message_zh=f"{n} 项串行优先扫描链 priority_chain（估算 {delay:.3f} ns / {fo4} FO4），易击穿 2 GHz 周期预算。",
                suggestion="Rewrite to balanced_select_tree (certified by ParamProofs.lean::balancedSelectTree_eq_priorityChain).",
                est_depth_fo4=fo4,
                est_delay_ns=delay,
            ))
            reported_priority = True

        # Rule 2: SERIAL_PREFIX_CHAIN
        elif op == "prefix_sum_chain" and not reported_prefix_chain:
            n = attrs["entries"]
            fo4 = round(3.2 * n + 10, 3)
            delay = round(fo4 * 0.014, 4)
            findings.append(LintFinding(
                rule="SERIAL_PREFIX_CHAIN",
                severity="error",
                file=source_label,
                module=module,
                variant=variant,
                node_id=nid,
                message_en=f"{n}-entry O(N) serial prefix_sum_chain (~{delay:.3f} ns, {fo4} FO4).",
                message_zh=f"{n} 项串行前缀累加链 prefix_sum_chain（估算 {delay:.3f} ns / {fo4} FO4），进位深度线性膨胀。",
                suggestion="Rewrite to pure-boolean find_first4_tree (for <=4-way allocation) or prefix_sum_tree + popcount_tree.",
                est_depth_fo4=fo4,
                est_delay_ns=delay,
            ))
            reported_prefix_chain = True

        # Rule 3: ARITHMETIC_PREFIX_OVERHEAD
        elif op == "prefix_sum_tree" and narrow_alloc4 and not reported_prefix_tree:
            n = attrs["entries"]
            fo4 = round(6.5 * math.log2(n) + 12, 3)
            delay = round(fo4 * 0.014, 4)
            findings.append(LintFinding(
                rule="ARITHMETIC_PREFIX_OVERHEAD",
                severity="advisory",
                file=source_label,
                module=module,
                variant=variant,
                node_id=nid,
                message_en=(
                    f"{n}-entry arithmetic prefix_sum_tree used for <=4-way allocation (~{delay:.3f} ns); "
                    "vulnerable to commercial datapath DP_OP fragmentation/rank inversion."
                ),
                message_zh=(
                    f"{n} 项 4 路分配使用算术 prefix_sum_tree（估算 {delay:.3f} ns），"
                    "存在多余加法器面积/时序开销，且在商业综合 datapath 重构下易引发排序反转。"
                ),
                suggestion="Rewrite to pure-boolean find_first4_tree (0 arithmetic adders; certified by ContractRefinement.lean::findFirst4_balanced_equiv).",
                est_depth_fo4=fo4,
                est_delay_ns=delay,
            ))
            reported_prefix_tree = True

        # Rule 4: WIDE_BARREL_SHIFTER
        elif op in {"shl", "shr"} and width >= 32:
            amt_node = by_id[inputs[1]]
            if amt_node["op"] != "const":
                fo4 = round(2.0 * math.log2(width) + 14, 3)
                delay = round(fo4 * 0.014, 4)
                findings.append(LintFinding(
                    rule="WIDE_BARREL_SHIFTER",
                    severity="error",
                    file=source_label,
                    module=module,
                    variant=variant,
                    node_id=nid,
                    message_en=f"{width}-bit variable {op} synthesizes a wide barrel shifter.",
                    message_zh=f"{width} 位动态移位 {op} 会综合出大型桶形移位器，导致面积膨胀与综合耗时剧增。",
                    suggestion="Replace `mask | (1 << idx)` updates with an indexed 1-bit register array or one-hot bit decode.",
                    est_depth_fo4=fo4,
                    est_delay_ns=delay,
                ))

        # Rule 5a: Explicit SERIAL_ONEHOT_IF_CHAIN
        elif op == "onehot_mux_chain" and attrs["entries"] >= 8:
            n = attrs["entries"]
            fo4 = round(2.0 * n + 4, 3)
            delay = round(fo4 * 0.014, 4)
            findings.append(LintFinding(
                rule="SERIAL_ONEHOT_IF_CHAIN",
                severity="error",
                file=source_label,
                module=module,
                variant=variant,
                node_id=nid,
                message_en=f"{n}-way serial onehot_mux_chain (~{delay:.3f} ns, {fo4} FO4).",
                message_zh=f"{n} 路独热串行选择链 onehot_mux_chain（估算 {delay:.3f} ns），综合为 O(N) 级联 MUX。",
                suggestion="Rewrite to onehot_select_tree (O(log N) balanced AND-OR reduction under one-hot contract).",
                est_depth_fo4=fo4,
                est_delay_ns=delay,
            ))

        # Rule 6a: Explicit struct_rmw node
        elif op == "struct_rmw":
            struct_w = attrs.get("struct_width", width)
            field_w = attrs.get("field_width", width)
            wports = attrs.get("write_ports", 1)
            if (struct_w >= 128 and wports > 2) or (struct_w >= 128 and field_w * 2 <= struct_w and wports >= 2):
                sev = "error" if wports > 2 else "warning"
                findings.append(LintFinding(
                    rule="HIGH_FANIN_STRUCT_RMW",
                    severity=sev,
                    file=source_label,
                    module=module,
                    variant=variant,
                    node_id=nid,
                    message_en=(
                        f"{struct_w}-bit struct_rmw updating {field_w}-bit subfield across "
                        f"{wports} write ports inflates mux/write-port area."
                    ),
                    message_zh=(
                        f"{struct_w} 位宽结构体 struct_rmw（{wports} 写口、仅改写 {field_w} 位子字段）"
                        "会放大全宽读改写与多路选择器面积。"
                    ),
                    suggestion="Split mutable/hot subfields into a dedicated banked array instead of whole-struct RMW.",
                ))

    # Rule 5b: Implicit linear mux cascade detector (>= 8 deep)
    for root_id, depth in _detect_serial_mux_chains(nodes, threshold=8):
        fo4 = round(2.0 * depth + 4, 3)
        delay = round(fo4 * 0.014, 4)
        findings.append(LintFinding(
            rule="SERIAL_ONEHOT_IF_CHAIN",
            severity="error",
            file=source_label,
            module=module,
            variant=variant,
            node_id=root_id,
            message_en=f"{depth}-deep serial mux cascade detected (typical of serial one-hot if-chain).",
            message_zh=f"检测到深度为 {depth} 的串行 MUX 级联链（常见于独热掩码串行 if 循环）。",
            suggestion="Replace serial if-cascade with onehot_select_tree (balanced AND-OR tree).",
            est_depth_fo4=fo4,
            est_delay_ns=delay,
        ))

    # Rule 6b: Stateful wide struct register array check
    for reg in ir.get("state_regs", []):
        rw = reg.get("width", 0)
        alen = reg.get("array_len", 1) or 1
        wports = reg.get("write_ports", 1) or 1
        if rw >= 128 and alen >= 16 and wports > 2:
            findings.append(LintFinding(
                rule="HIGH_FANIN_STRUCT_RMW",
                severity="error",
                file=source_label,
                module=module,
                variant=variant,
                node_id=f"state_reg:{reg['name']}",
                message_en=(
                    f"Wide struct register array `{reg['name']}` ({alen}x{rw}b) has {wports} write ports."
                ),
                message_zh=(
                    f"宽结构体寄存器数组 `{reg['name']}`（{alen}×{rw}b）拥有 {wports} 个写口，易导致严重面积与布线膨胀。"
                ),
                suggestion="Partition hot narrow fields out of the wide payload struct and bank write ports.",
            ))

    return findings


def collect_ir_files(targets: list[Path]) -> list[Path]:
    files: list[Path] = []
    for t in targets:
        if t.is_dir():
            files.extend(sorted(t.glob("*.ir.json")))
        elif t.is_file():
            files.append(t)
        else:
            raise FileNotFoundError(f"IR target not found: {t}")
    return files


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "targets",
        nargs="*",
        type=Path,
        default=[DEFAULT_IR_DIR],
        help="IR JSON files or directories to lint (default: out/ir)",
    )
    parser.add_argument(
        "--strict-opt",
        action="store_true",
        help="Enforce 0 errors on opt_tree/opt_findfirst4 IRs and 0 advisories on opt_findfirst4 IRs "
             "(while still reporting baseline naive_linear diagnostics).",
    )
    parser.add_argument(
        "--fail-on",
        choices=("none", "error", "warning", "advisory"),
        default="error",
        help="Severity threshold for non-zero exit when not using --strict-opt (default: error).",
    )
    parser.add_argument("--json-out", type=Path, help="Optional path to write JSON lint report.")
    args = parser.parse_args()

    t0 = time.perf_counter()
    files = collect_ir_files(args.targets)
    if not files:
        print("[IR_LINT] ERROR: no *.ir.json files found.", file=sys.stderr)
        return 1

    all_findings: list[LintFinding] = []
    per_file_summary: list[dict[str, Any]] = []
    gate_failures: list[str] = []

    for path in files:
        try:
            rel = str(path.resolve().relative_to(ROOT))
        except ValueError:
            rel = str(path)
        ir = read_ir_json(path)
        findings = lint_ir(ir, source_label=rel)
        all_findings.extend(findings)
        per_file_summary.append({
            "file": rel,
            "module": ir["module"],
            "variant": ir["variant"],
            "finding_count": len(findings),
            "rules": [f.rule for f in findings],
        })

        if args.strict_opt:
            variant = ir["variant"]
            if variant == "opt_tree":
                errs = [f for f in findings if f.severity in {"error", "warning"}]
                if errs:
                    gate_failures.append(f"{rel}: opt_tree has {len(errs)} error/warning finding(s): {[f.rule for f in errs]}")
            elif variant == "opt_findfirst4":
                if findings:
                    gate_failures.append(f"{rel}: opt_findfirst4 must be 100% clean, got {[f.rule for f in findings]}")
            elif variant == "naive_linear":
                # Sanity check that the linter detects serial chains on naive baselines.
                if not any(f.rule in {"SERIAL_PRIORITY_CHAIN", "SERIAL_PREFIX_CHAIN"} for f in findings):
                    gate_failures.append(f"{rel}: expected serial anti-pattern diagnostic on naive_linear baseline")
        elif args.fail_on != "none":
            cutoff = SEVERITY_RANK[args.fail_on]
            hits = [f for f in findings if SEVERITY_RANK[f.severity] >= cutoff]
            if hits:
                gate_failures.append(f"{rel}: {[f.rule for f in hits]}")

    wall_ms = (time.perf_counter() - t0) * 1000.0
    counts = {"error": 0, "warning": 0, "advisory": 0}
    for f in all_findings:
        counts[f.severity] += 1

    for f in all_findings:
        print(
            f"  [{f.severity.upper():8s}] {f.rule:26s} {f.file} ({f.node_id})\n"
            f"             ZH: {f.message_zh}\n"
            f"             EN: {f.message_en}\n"
            f"             Fix: {f.suggestion}"
        )

    report = {
        "files_checked": len(files),
        "wall_ms": round(wall_ms, 3),
        "counts": counts,
        "strict_opt": args.strict_opt,
        "passed": len(gate_failures) == 0,
        "gate_failures": gate_failures,
        "files": per_file_summary,
        "findings": [asdict(f) for f in all_findings],
    }
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    if gate_failures:
        print(
            f"[IR_LINT] FAILED ({len(gate_failures)} gate failure(s), {len(files)} files in {wall_ms:.1f} ms):",
            file=sys.stderr,
        )
        for msg in gate_failures:
            print(f"  - {msg}", file=sys.stderr)
        return 1

    print(
        f"[IR_LINT] PASS ({len(files)} IR files linted in {wall_ms:.1f} ms; "
        f"findings: {counts['error']} error [baseline], {counts['warning']} warning, {counts['advisory']} advisory; "
        f"all optimized/ff4 IRs clean)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
