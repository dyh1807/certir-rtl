#!/usr/bin/env python3
"""Pre-synthesis structural & synthesis-contract linter for Hardware IR v0.1/v0.2/v0.3.

Fast (<50 ms) static diagnostic gate covering 11 rules across combinational
(`nodes`) and stateful (`comb_nodes`) Hardware IR:

  Baseline Structural Anti-Pattern Rules (6):
    1. SERIAL_PRIORITY_CHAIN       (error)         - O(N) priority_chain scan
    2. SERIAL_PREFIX_CHAIN         (error)         - O(N) prefix_sum_chain carry scan
    3. ARITHMETIC_PREFIX_OVERHEAD  (advisory)      - prefix_sum_tree used for <=4-way alloc
    4. WIDE_BARREL_SHIFTER         (error)         - variable shift on >=32-bit vector
    5. SERIAL_ONEHOT_IF_CHAIN      (error)         - serial mux chain / onehot_mux_chain >=8
    6. HIGH_FANIN_STRUCT_RMW       (error/warning) - wide struct whole-record RMW

  CAKE Synthesis-Contract Rules (5):
    7. DP_OP_FUSIBLE_CLUSTER       (info)          - contiguous word-level adders (>=8)
                                                     eligible for DP_OP-style CSA fusion
    8. DP_OP_SLICING_BREAK         (error)         - intermediate slice/trunc breaks (>=4)
                                                     between adders shattering CSA fusion
    9. DP_OP_CSA_FRAGMENTATION     (error)         - explicit gate-level FA/HA or dense
                                                     1-bit XOR/AND CSA blinding datapath fusion
   10. SELECT_OP_BALANCABLE        (info)          - flat 1-bit-select priority scan foldable
                                                     into an AOI/OAI selector tree
   11. SERIAL_COMPARE_CHAIN        (error)         - linear O(N) magnitude compare-and-mux
                                                     chain (depth >=8) unbalancable by synthesis
"""

from __future__ import annotations

import argparse
from collections import defaultdict, deque
from dataclasses import asdict, dataclass
import json
import math
from pathlib import Path
import re
import sys
import time
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from ir_core import (  # noqa: E402
    BINARY_WORD_OPS,
    IRValidationError,
    MACRO_OPS,
    ONEHOT_OPS,
    PREFIX_OPS,
    SELECT_OPS,
    SHIFT_OPS,
    get_comb_nodes,
    is_stateful_ir,
    read_ir_json,
    validate_ir,
    validate_seq_ir,
)

DEFAULT_IR_DIR = ROOT / "out" / "ir"
SEVERITY_RANK = {"info": 0, "advisory": 1, "warning": 2, "error": 3}

LINT_REPORT_SCHEMA = "cake.ir_lint.v1"
LINT_BATCH_SCHEMA = "cake.ir_lint_batch.v1"

SYNTH_CONTRACT_RULES = (
    "DP_OP_FUSIBLE_CLUSTER",
    "DP_OP_SLICING_BREAK",
    "DP_OP_CSA_FRAGMENTATION",
    "SELECT_OP_BALANCABLE",
    "SERIAL_COMPARE_CHAIN",
)
ALL_RULES = (
    "SERIAL_PRIORITY_CHAIN",
    "SERIAL_PREFIX_CHAIN",
    "ARITHMETIC_PREFIX_OVERHEAD",
    "WIDE_BARREL_SHIFTER",
    "SERIAL_ONEHOT_IF_CHAIN",
    "HIGH_FANIN_STRUCT_RMW",
    *SYNTH_CONTRACT_RULES,
)

EXTRA_SYNTH_OPS = frozenset({
    "slice",
    "concat",
    "fa_sum",
    "fa_carry",
    "ha_sum",
    "ha_carry",
    "le",
    "gt",
    "ge",
    "ne",
    "priority_chain_data",
})
MAG_CMP_OPS = frozenset({"lt", "le", "gt", "ge"})
ALL_CMP_OPS = frozenset({"eq", "ne", "lt", "le", "gt", "ge"})
FA_HA_OPS = frozenset({"fa_sum", "fa_carry", "ha_sum", "ha_carry"})
WIDTH_WRAPPER_OPS = frozenset({"concat", "zext"})
SLICE_OPS = frozenset({"slice", "trunc"})
IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")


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


def _req(cond: bool, msg: str) -> None:
    if not cond:
        raise IRValidationError(msg)


def _validate_extended_ir(ir: dict[str, Any]) -> None:
    """Validate IR documents that include extended synthesis-contract DSE ops."""
    _req(isinstance(ir, dict), "IR root must be a JSON object")
    ir_ver = ir.get("ir_version", "0.3")
    _req(ir_ver in {"0.1", "0.2", "0.3"}, f"unsupported IR version: {ir_ver!r}")
    _req(
        isinstance(ir.get("module"), str) and bool(IDENT_RE.fullmatch(ir["module"])),
        f"invalid module name: {ir.get('module')!r}",
    )
    _req(
        isinstance(ir.get("inputs"), list) and isinstance(ir.get("outputs"), list),
        "inputs and outputs must be lists",
    )

    ports: dict[str, dict[str, Any]] = {}
    for item in ir["inputs"] + ir["outputs"]:
        _req(isinstance(item, dict), "port entry must be an object")
        name = item.get("name")
        _req(isinstance(name, str) and bool(IDENT_RE.fullmatch(name)), f"invalid port {name!r}")
        _req(name not in ports, f"duplicate port {name!r}")
        _req(type(item.get("width")) is int and item["width"] > 0, f"bad width for {name}")
        if "array_len" in item and item["array_len"] is not None:
            _req(type(item["array_len"]) is int and item["array_len"] > 0, f"bad array_len for {name}")
        ports[name] = item

    reg_defs: dict[str, dict[str, Any]] = {}
    for reg in ir.get("state_regs", []):
        _req(isinstance(reg, dict), "state_reg must be an object")
        rname = reg.get("name")
        _req(isinstance(rname, str) and bool(IDENT_RE.fullmatch(rname)), f"invalid state_reg {rname!r}")
        _req(type(reg.get("width")) is int and reg["width"] > 0, f"bad width for state_reg {rname!r}")
        reg_defs[rname] = reg

    _req("comb_nodes" in ir or "nodes" in ir, "IR must define comb_nodes or nodes")
    nodes = get_comb_nodes(ir)
    _req(isinstance(nodes, list), "comb_nodes/nodes must be a list")

    input_ports = {p["name"]: p for p in ir["inputs"]}
    widths: dict[str, int] = {}
    for node in nodes:
        _req(isinstance(node, dict), "node entry must be an object")
        for key in ("id", "op", "width", "inputs"):
            _req(key in node, f"malformed node entry missing {key!r}")
        nid, op, width = node["id"], node["op"], node["width"]
        _req(isinstance(nid, str) and bool(IDENT_RE.fullmatch(nid)), f"invalid node id {nid!r}")
        _req(nid not in widths and nid not in ports and nid not in reg_defs, f"duplicate name {nid!r}")
        _req(type(width) is int and width > 0, f"invalid width at {nid}")
        _req(isinstance(node["inputs"], list), f"inputs must be a list at {nid}")
        _req(
            all(dep in widths for dep in node["inputs"]),
            f"{nid} has unknown, cyclic, or out-of-order dependency",
        )
        args = [widths[dep] for dep in node["inputs"]]
        attrs = node.get("attrs", {})
        _req(isinstance(attrs, dict), f"attrs must be an object at {nid}")
        ctx = f"invalid operands/attrs for {nid} ({op})"

        if op == "const":
            val = attrs.get("value")
            _req(not args and type(val) is int and 0 <= val < (1 << width), ctx)
        elif op == "input":
            src = input_ports.get(attrs.get("port"))
            _req(src is not None and not args and src["width"] == width, ctx)
        elif op == "state_read":
            rsrc = reg_defs.get(attrs.get("reg"))
            _req(rsrc is not None and not args and rsrc["width"] == width, ctx)
        elif op in BINARY_WORD_OPS:
            _req(args == [width, width], ctx)
        elif op in SHIFT_OPS:
            _req(len(args) == 2 and args[0] == width and args[1] >= 1, ctx)
        elif op == "bit_not":
            _req(args == [width], ctx)
        elif op in ALL_CMP_OPS:
            _req(width == 1 and len(args) == 2 and args[0] == args[1], ctx)
        elif op == "mux":
            _req(args == [1, width, width], ctx)
        elif op == "zext":
            _req(len(args) == 1 and args[0] <= width, ctx)
        elif op == "trunc":
            lo = attrs.get("lo", 0)
            _req(len(args) == 1 and type(lo) is int and lo >= 0 and lo + width <= args[0], ctx)
        elif op == "slice":
            hi = attrs.get("hi")
            lo = attrs.get("lo", 0)
            if hi is not None:
                _req(
                    len(args) == 1 and type(hi) is int and type(lo) is int
                    and 0 <= lo <= hi < args[0] and width == hi - lo + 1,
                    ctx,
                )
            else:
                _req(len(args) == 1 and type(lo) is int and lo >= 0 and lo + width <= args[0], ctx)
        elif op == "concat":
            _req(len(args) >= 1 and sum(args) == width, ctx)
        elif op in {"fa_sum", "fa_carry"}:
            _req(width == 1 and args == [1, 1, 1], ctx)
        elif op in {"ha_sum", "ha_carry"}:
            _req(width == 1 and args == [1, 1], ctx)
        elif op == "priority_chain_data":
            entries = attrs.get("entries")
            _req(type(entries) is int and entries >= 2, ctx)
            _req(len(args) == 2 * entries, ctx)
            _req(all(a == 1 for a in args[:entries]), ctx)
            _req(all(a == width for a in args[entries:]), ctx)
        elif op == "struct_rmw":
            _req(len(args) == 2 and args[0] == width, ctx)
        elif op in ONEHOT_OPS:
            entries = attrs.get("entries")
            _req(type(entries) is int and entries >= 2 and len(args) == 2 * entries, ctx)
        elif op in MACRO_OPS:
            entries = attrs.get("entries")
            _req(type(entries) is int and entries >= 2 and len(args) == entries, ctx)
        else:
            raise IRValidationError(f"unsupported IR operation {op!r}")
        widths[nid] = width

    raw_out = ir.get("output_map")
    _req(isinstance(raw_out, dict), "output_map must be an object")
    for item in ir["outputs"]:
        pname = item["name"]
        pw = item["width"]
        if "array_len" in item and item["array_len"] is not None:
            alen = item["array_len"]
            if pname in raw_out and isinstance(raw_out[pname], list):
                _req(len(raw_out[pname]) == alen, f"wrong output_map len for {pname}")
                for nid in raw_out[pname]:
                    _req(widths.get(nid) == pw, f"invalid driver width for output {pname}")
            else:
                for i in range(alen):
                    key = f"{pname}[{i}]"
                    _req(key in raw_out and widths.get(raw_out[key]) == pw, f"invalid driver for {key}")
        else:
            _req(pname in raw_out and widths.get(raw_out[pname]) == pw, f"invalid driver for {pname}")


def validate_lintable_ir(ir: dict[str, Any]) -> None:
    """Validate v0.1/v0.2 combinational IR, v0.3 stateful IR, or extended synthesis-contract IR."""
    _req(isinstance(ir, dict), "IR root must be a JSON object")
    _req("comb_nodes" in ir or "nodes" in ir, "IR must define comb_nodes or nodes")
    nodes = get_comb_nodes(ir)
    _req(isinstance(nodes, list), "comb_nodes/nodes must be a list")

    has_extra_ops = any(
        isinstance(n, dict) and n.get("op") in EXTRA_SYNTH_OPS
        for n in nodes
    )
    if has_extra_ops:
        _validate_extended_ir(ir)
    elif (
        ir.get("ir_version") == "0.3"
        or "comb_nodes" in ir
        or (is_stateful_ir(ir) and ("reset_map" in ir or "next_state_map" in ir))
    ):
        validate_seq_ir(ir)
    else:
        validate_ir(ir, allow_stateful=True)


def _is_narrow_alloc4(ir: dict[str, Any]) -> bool:
    out_names = {p["name"] for p in ir.get("outputs", [])}
    if not {"alloc_ok", "alloc_idx"}.issubset(out_names):
        return False
    width_w = ir.get("params", {}).get("W")
    if width_w is not None:
        return width_w <= 4
    for p in ir.get("outputs", []):
        if p["name"] == "alloc_ok":
            return (p.get("array_len") or 1) <= 4
    return False


def _analyze_mux_and_compare_chains(
    nodes: list[dict[str, Any]],
) -> tuple[dict[str, int], dict[str, int], list[tuple[str, int]]]:
    """Compute linear mux depth, compare-mux depth, and non-compare serial mux chain roots."""
    by_id = {n["id"]: n for n in nodes}
    cmp_in_cone: dict[str, bool] = {}
    mux_linear_depth: dict[str, int] = {}
    cmp_mux_depth: dict[str, int] = {}
    consumed_by_mux: set[str] = set()

    for node in nodes:
        nid = node["id"]
        op = node["op"]
        inputs = node["inputs"]
        if op in MAG_CMP_OPS:
            cmp_in_cone[nid] = True
        else:
            cmp_in_cone[nid] = any(cmp_in_cone.get(d, False) for d in inputs)

        if op == "mux":
            sel, t_id, f_id = inputs
            t_d = mux_linear_depth.get(t_id, 0)
            f_d = mux_linear_depth.get(f_id, 0)
            # Balanced mux tree: BOTH data branches have depth >= 2.
            if t_d >= 2 and f_d >= 2:
                mux_linear_depth[nid] = 0
                cmp_mux_depth[nid] = 0
                continue
            mux_linear_depth[nid] = max(t_d, f_d) + 1
            if t_d > 0:
                consumed_by_mux.add(t_id)
            if f_d > 0:
                consumed_by_mux.add(f_id)

            base_c = max(
                cmp_mux_depth.get(t_id, 0),
                cmp_mux_depth.get(f_id, 0),
                cmp_mux_depth.get(sel, 0),
            )
            cmp_mux_depth[nid] = (base_c + 1) if cmp_in_cone.get(sel, False) else base_c
        elif op in {"bit_or", "bit_and", "bit_xor", "bit_not"} or op in ALL_CMP_OPS:
            cmp_mux_depth[nid] = max((cmp_mux_depth.get(d, 0) for d in inputs), default=0)

    serial_mux_roots: list[tuple[str, int]] = []
    for nid, depth in mux_linear_depth.items():
        if (
            depth >= 8
            and nid not in consumed_by_mux
            and by_id[nid]["width"] >= 2
            and cmp_mux_depth.get(nid, 0) < 8
        ):
            serial_mux_roots.append((nid, depth))
    return mux_linear_depth, cmp_mux_depth, serial_mux_roots


def _reaches_add_via_wrappers(
    start_id: str,
    add_ids: set[str],
    by_id: dict[str, dict[str, Any]],
    consumers: dict[str, list[str]],
) -> set[str]:
    """Find all add/sub nodes reachable from `start_id` directly or through concat/zext."""
    reached: set[str] = set()
    visited: set[str] = set()
    q: deque[str] = deque(consumers.get(start_id, ()))
    while q:
        cur = q.popleft()
        if cur in visited:
            continue
        visited.add(cur)
        if cur in add_ids:
            reached.add(cur)
        elif by_id[cur]["op"] in WIDTH_WRAPPER_OPS:
            for nxt in consumers.get(cur, ()):
                if nxt not in visited:
                    q.append(nxt)
    return reached


def _analyze_datapath_clusters(
    nodes: list[dict[str, Any]],
    by_id: dict[str, dict[str, Any]],
    consumers: dict[str, list[str]],
) -> tuple[int, str | None, list[str], int]:
    """Analyze add/sub graphs for bit-slicing breaks and fusible DP_OP CSA clusters.

    Returns:
      (slice_breaks, first_slice_break_add_id, largest_fusible_cluster_ids, max_cluster_chain_depth)
    """
    node_order = {n["id"]: idx for idx, n in enumerate(nodes)}
    add_ids = {n["id"] for n in nodes if n["op"] in {"add", "sub"}}
    if not add_ids:
        return 0, None, [], 0

    # 1. Detect intermediate width-narrowing slice/trunc breaks between adders.
    slice_breaks = 0
    first_break_add: str | None = None
    for aid in sorted(add_ids, key=lambda x: node_order[x]):
        src_w = by_id[aid]["width"]
        for c in consumers.get(aid, ()):
            cnode = by_id[c]
            if cnode["op"] in SLICE_OPS and cnode["width"] < src_w:
                if _reaches_add_via_wrappers(c, add_ids, by_id, consumers):
                    slice_breaks += 1
                    if first_break_add is None:
                        first_break_add = aid

    # 2. Build contiguous add/sub adjacency across direct edges or concat/zext wrappers.
    adj: dict[str, set[str]] = defaultdict(set)
    dir_preds: dict[str, set[str]] = defaultdict(set)
    for u in add_ids:
        targets = _reaches_add_via_wrappers(u, add_ids, by_id, consumers)
        for v in targets:
            if v != u:
                adj[u].add(v)
                adj[v].add(u)
                dir_preds[v].add(u)

    visited: set[str] = set()
    best_comp: list[str] = []
    for u in sorted(add_ids, key=lambda x: node_order[x]):
        if u in visited:
            continue
        comp: list[str] = []
        dq: deque[str] = deque([u])
        visited.add(u)
        while dq:
            cur = dq.popleft()
            comp.append(cur)
            for nb in adj.get(cur, ()):
                if nb not in visited:
                    visited.add(nb)
                    dq.append(nb)
        comp.sort(key=lambda x: node_order[x])
        if len(comp) > len(best_comp):
            best_comp = comp

    comp_set = set(best_comp)
    add_depth: dict[str, int] = {}
    for nid in best_comp:
        pds = [add_depth[p] for p in dir_preds.get(nid, ()) if p in comp_set]
        add_depth[nid] = 1 + max(pds, default=0)
    max_chain_depth = max(add_depth.values(), default=0)
    return slice_breaks, first_break_add, best_comp, max_chain_depth


def _has_manual_csa_to_cpa(
    nodes: list[dict[str, Any]],
    by_id: dict[str, dict[str, Any]],
    consumers: dict[str, list[str]],
    bit_xor_1b: list[dict[str, Any]],
    bit_and_1b: list[dict[str, Any]],
    add_ids: set[str],
) -> bool:
    """Return True when dense 1-bit XOR/AND logic feeds a concat->add or bit-pack->add CPA."""
    # Classic pattern: concat feeding add/sub.
    for n in nodes:
        if n["op"] == "concat":
            for c in consumers.get(n["id"], ()):
                if c in add_ids:
                    return True
    if not add_ids:
        return False

    # General pattern (e.g., v0.3 SeqIR without concat): 1-bit XOR/AND bits packed via
    # zext/shl/bit_or/concat feeding a final CPA add/sub.
    pack_ops = {"concat", "zext", "shl", "bit_or", "bit_xor", "bit_and"}
    seeds = [n["id"] for n in bit_xor_1b] + [n["id"] for n in bit_and_1b]
    visited: set[str] = set(seeds)
    q: deque[str] = deque(seeds)
    while q:
        cur = q.popleft()
        for nxt in consumers.get(cur, ()):
            if nxt in add_ids:
                return True
            if nxt not in visited and by_id[nxt]["op"] in pack_ops:
                visited.add(nxt)
                q.append(nxt)
    return False


def lint_ir(ir: dict[str, Any], *, source_label: str = "<memory>") -> list[LintFinding]:
    """Run all 11 pre-synthesis structural & synthesis-contract checks on a validated IR dict."""
    validate_lintable_ir(ir)
    module = ir["module"]
    variant = ir.get("variant", "unknown")
    nodes = get_comb_nodes(ir)
    by_id = {n["id"]: n for n in nodes}
    consumers: dict[str, list[str]] = defaultdict(list)
    for node in nodes:
        for dep in node["inputs"]:
            consumers[dep].append(node["id"])

    findings: list[LintFinding] = []

    reported_priority = False
    reported_select_op = False
    reported_prefix_chain = False
    reported_prefix_tree = False
    narrow_alloc4 = _is_narrow_alloc4(ir)

    _, cmp_mux_depth, serial_mux_roots = _analyze_mux_and_compare_chains(nodes)

    for node in nodes:
        nid = node["id"]
        op = node["op"]
        width = node["width"]
        attrs = node.get("attrs", {})
        inputs = node["inputs"]

        # Rule 1: SERIAL_PRIORITY_CHAIN & Rule 10: SELECT_OP_BALANCABLE
        if op in {"priority_chain", "priority_chain_data"}:
            n = attrs["entries"]
            if op == "priority_chain" and not reported_priority:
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

            if not reported_select_op and all(cmp_mux_depth.get(d, 0) < 8 for d in inputs):
                fo4_sel = round(3.5 * math.log2(max(n, 2)) + 6.0, 3)
                delay_sel = round(fo4_sel * 0.014, 4)
                findings.append(LintFinding(
                    rule="SELECT_OP_BALANCABLE",
                    severity="info",
                    file=source_label,
                    module=module,
                    variant=variant,
                    node_id=nid,
                    message_en=(
                        f"{n}-entry flat 1-bit-select {op} (no multi-bit compare in scan): "
                        "commercial datapath/selector balancing can fold this into an AOI/OAI tree "
                        f"(~{delay_sel:.3f} ns, {fo4_sel} FO4), whereas open-source gate mappers "
                        "model it linearly."
                    ),
                    message_zh=(
                        f"{n} 项平坦 1-bit 选择优先扫描 {op}（扫描链中无多位数值比较）："
                        f"商业综合选择器平衡可将其折叠为 AOI/OAI 树（估算 {delay_sel:.3f} ns / {fo4_sel} FO4），"
                        "而开源门级映射器按线性链估算，可能低估其商业综合速度。"
                    ),
                    suggestion=(
                        "Evaluate alongside balanced_select_tree / onehot_select_tree during DSE; "
                        "do not discard solely from unfused open-source linear delay."
                    ),
                    est_depth_fo4=fo4_sel,
                    est_delay_ns=delay_sel,
                ))
                reported_select_op = True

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
                    "vulnerable to commercial datapath DP_OP-style fragmentation/rank inversion."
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
        elif op in SHIFT_OPS and width >= 32:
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

    # Rule 11: SERIAL_COMPARE_CHAIN (O(N) magnitude compare-and-mux cascade depth >= 8)
    max_cmp_chain = max(cmp_mux_depth.values(), default=0)
    if max_cmp_chain >= 8:
        worst_cmp_id = max(cmp_mux_depth, key=lambda k: cmp_mux_depth[k])
        fo4 = round(4.5 * max_cmp_chain + 8.0, 3)
        delay = round(fo4 * 0.014, 4)
        findings.append(LintFinding(
            rule="SERIAL_COMPARE_CHAIN",
            severity="error",
            file=source_label,
            module=module,
            variant=variant,
            node_id=worst_cmp_id,
            message_en=(
                f"Detected {max_cmp_chain}-deep O(N) serial compare-and-mux chain (~{delay:.3f} ns, {fo4} FO4): "
                "commercial datapath synthesis cannot auto-balance multi-bit magnitude compare cascades."
            ),
            message_zh=(
                f"检测到深度为 {max_cmp_chain} 的 O(N) 串行数值比较-选择链（估算 {delay:.3f} ns / {fo4} FO4）："
                "商业综合无法自动平衡多位数值比较级联，延迟随 N 线性增长。"
            ),
            suggestion="Rewrite serial scan into an O(log N) balanced binary compare reduce tree or MSB-first tournament.",
            est_depth_fo4=fo4,
            est_delay_ns=delay,
        ))

    # Rule 5b: Implicit non-compare linear mux cascade detector (depth >= 8)
    for root_id, depth in serial_mux_roots:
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

    # Rules 7, 8, 9: Synthesis-contract DP_OP CSA fusion vs fragmentation / slicing breaks
    fa_ha_nodes = [n for n in nodes if n["op"] in FA_HA_OPS]
    bit_xor_1b = [n for n in nodes if n["op"] == "bit_xor" and n["width"] == 1]
    bit_and_1b = [n for n in nodes if n["op"] == "bit_and" and n["width"] == 1]
    add_nodes = [n for n in nodes if n["op"] in {"add", "sub"}]
    add_ids = {n["id"] for n in add_nodes}

    # Rule 9: DP_OP_CSA_FRAGMENTATION
    if len(fa_ha_nodes) >= 8:
        findings.append(LintFinding(
            rule="DP_OP_CSA_FRAGMENTATION",
            severity="error",
            file=source_label,
            module=module,
            variant=variant,
            node_id=fa_ha_nodes[0]["id"],
            message_en=(
                f"Detected {len(fa_ha_nodes)} explicit gate-level FA/HA (fa_sum/fa_carry/ha_sum/ha_carry) nodes: "
                "manual gate-level CSA compression blinds commercial datapath DP_OP-style CSA fusion "
                "and can trick unfused open-source gate mappers into rank inversion."
            ),
            message_zh=(
                f"检测到 {len(fa_ha_nodes)} 个显式门级全加器/半加器（fa_sum/fa_carry/ha_sum/ha_carry）节点："
                "手工门级 CSA 压缩会屏蔽商业综合 DP_OP 级联融合，并诱发开源门级映射器排序反转。"
            ),
            suggestion="Replace manual gate-level CSA with contiguous word-level '+' additions and score via Y2_DP_Hybrid_ZeroTune.",
        ))
    elif (
        len(bit_xor_1b) >= 32
        and len(bit_and_1b) >= 32
        and len(add_nodes) <= 4
        and _has_manual_csa_to_cpa(nodes, by_id, consumers, bit_xor_1b, bit_and_1b, add_ids)
    ):
        findings.append(LintFinding(
            rule="DP_OP_CSA_FRAGMENTATION",
            severity="error",
            file=source_label,
            module=module,
            variant=variant,
            node_id=bit_xor_1b[0]["id"],
            message_en=(
                f"Detected manual gate-level 1-bit XOR/AND CSA compression ({len(bit_xor_1b)} 1-bit XORs, "
                f"{len(bit_and_1b)} 1-bit ANDs feeding final adder): this blinds commercial datapath "
                "DP_OP-style CSA fusion and misleads unfused open-source gate mapping."
            ),
            message_zh=(
                f"检测到手工 1-bit XOR/AND 门级 CSA 压缩（{len(bit_xor_1b)} 个 1-bit XOR、"
                f"{len(bit_and_1b)} 个 1-bit AND 馈入末级加法器）：会屏蔽商业综合 DP_OP 融合并导致开源映射误判。"
            ),
            suggestion="Replace manual 1-bit XOR/AND CSA with contiguous word-level '+' additions and score via Y2_DP_Hybrid_ZeroTune.",
        ))

    # Rule 8: DP_OP_SLICING_BREAK & Rule 7: DP_OP_FUSIBLE_CLUSTER
    slice_breaks, first_break_add, best_add_cluster, max_add_chain = _analyze_datapath_clusters(
        nodes, by_id, consumers
    )
    if slice_breaks >= 4 and first_break_add is not None:
        findings.append(LintFinding(
            rule="DP_OP_SLICING_BREAK",
            severity="error",
            file=source_label,
            module=module,
            variant=variant,
            node_id=first_break_add,
            message_en=(
                f"Detected {slice_breaks} intermediate bit-slice/truncation breaks between adders: "
                "intermediate slicing shatters commercial datapath DP_OP-style CSA fusion into fragmented carry chains."
            ),
            message_zh=(
                f"检测到 {slice_breaks} 处加法器间的位切片/截断断点："
                "中间位切片会打断商业综合的 DP_OP 级联 CSA 融合，退化为碎片化进位链。"
            ),
            suggestion="Keep contiguous uniform-width or zero-extended word-level '+' reductions without intermediate bit-slices.",
        ))
    elif len(best_add_cluster) >= 8 and slice_breaks < 4:
        findings.append(LintFinding(
            rule="DP_OP_FUSIBLE_CLUSTER",
            severity="info",
            file=source_label,
            module=module,
            variant=variant,
            node_id=best_add_cluster[0],
            message_en=(
                f"Detected {len(best_add_cluster)} contiguous word-level adders (chain_depth={max_add_chain}, "
                f"{slice_breaks} slicing breaks): commercial datapath synthesis can fuse this cluster into a "
                "single global DP_OP-style Wallace/CSA tree. Open-source gate mappers do not fuse DP_OP clusters; "
                "rank with Y2_DP_Hybrid_ZeroTune (eval_ppa/hybrid_proxy.py)."
            ),
            message_zh=(
                f"检测到 {len(best_add_cluster)} 个连续字级加法器聚类（链深={max_add_chain}，位切片断点={slice_breaks}）："
                "商业综合可将其融合为全局 DP_OP Wallace/CSA 压缩树；开源门级映射器不做跨加法器融合，"
                "请使用 Y2_DP_Hybrid_ZeroTune（eval_ppa/hybrid_proxy.py）评估排序。"
            ),
            suggestion="Preserve clean word-level '+' reductions with zero (* keep *) attributes and score via Y2_DP_Hybrid_ZeroTune.",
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


def lint_ir_report(ir: dict[str, Any], *, source_label: str = "<memory>") -> dict[str, Any]:
    """Run `lint_ir` and return a model-agnostic CAKE JSON diagnostic feedback object."""
    t0 = time.perf_counter()
    findings = lint_ir(ir, source_label=source_label)
    wall_ms = round((time.perf_counter() - t0) * 1000.0, 3)

    counts = {"error": 0, "warning": 0, "advisory": 0, "info": 0}
    for f in findings:
        counts[f.severity] += 1
    rules_hit = {f.rule for f in findings}
    nodes = get_comb_nodes(ir)

    return {
        "schema_version": LINT_REPORT_SCHEMA,
        "file": source_label,
        "ir_version": ir.get("ir_version", "unknown"),
        "module": ir["module"],
        "variant": ir.get("variant", "unknown"),
        "stateful": is_stateful_ir(ir),
        "node_count": len(nodes),
        "state_reg_count": len(ir.get("state_regs", [])),
        "wall_ms": wall_ms,
        "counts": counts,
        "clean_no_errors": counts["error"] == 0,
        "synthesis_contract": {
            "has_dp_op_fusible_cluster": "DP_OP_FUSIBLE_CLUSTER" in rules_hit,
            "has_dp_op_slicing_break": "DP_OP_SLICING_BREAK" in rules_hit,
            "has_dp_op_csa_fragmentation": "DP_OP_CSA_FRAGMENTATION" in rules_hit,
            "has_select_op_balancable": "SELECT_OP_BALANCABLE" in rules_hit,
            "has_serial_compare_chain": "SERIAL_COMPARE_CHAIN" in rules_hit,
        },
        "findings": [asdict(f) for f in findings],
    }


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
        help=(
            "Enforce 0 error/warning on optimized and stateful v0.3 IRs and 0 error/warning/advisory "
            "on opt_findfirst4 IRs (info diagnostics are reported without failing; baseline naive_linear "
            "variants are checked for expected serial anti-patterns)."
        ),
    )
    parser.add_argument(
        "--fail-on",
        choices=("none", "error", "warning", "advisory", "info"),
        default="error",
        help="Severity threshold for non-zero exit when not using --strict-opt (default: error).",
    )
    parser.add_argument("--json-out", type=Path, help="Optional path to write CAKE JSON lint report.")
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

        file_counts = {"error": 0, "warning": 0, "advisory": 0, "info": 0}
        for f in findings:
            file_counts[f.severity] += 1
        rules_hit = {f.rule for f in findings}

        per_file_summary.append({
            "file": rel,
            "ir_version": ir.get("ir_version", "unknown"),
            "module": ir["module"],
            "variant": ir.get("variant", "unknown"),
            "stateful": is_stateful_ir(ir),
            "node_count": len(get_comb_nodes(ir)),
            "finding_count": len(findings),
            "counts": file_counts,
            "rules": [f.rule for f in findings],
            "synthesis_contract": {
                "has_dp_op_fusible_cluster": "DP_OP_FUSIBLE_CLUSTER" in rules_hit,
                "has_dp_op_slicing_break": "DP_OP_SLICING_BREAK" in rules_hit,
                "has_dp_op_csa_fragmentation": "DP_OP_CSA_FRAGMENTATION" in rules_hit,
                "has_select_op_balancable": "SELECT_OP_BALANCABLE" in rules_hit,
                "has_serial_compare_chain": "SERIAL_COMPARE_CHAIN" in rules_hit,
            },
        })

        if args.strict_opt:
            variant = ir.get("variant", "")
            if variant == "opt_findfirst4":
                non_info = [f for f in findings if SEVERITY_RANK[f.severity] >= SEVERITY_RANK["advisory"]]
                if non_info:
                    gate_failures.append(
                        f"{rel}: opt_findfirst4 must have 0 error/warning/advisory findings, "
                        f"got {[f.rule for f in non_info]}"
                    )
            elif variant == "naive_linear":
                # Sanity check that the linter detects serial anti-patterns on naive baselines.
                serial_rules = {
                    "SERIAL_PRIORITY_CHAIN",
                    "SERIAL_PREFIX_CHAIN",
                    "SERIAL_COMPARE_CHAIN",
                    "SERIAL_ONEHOT_IF_CHAIN",
                }
                if not any(f.rule in serial_rules for f in findings):
                    gate_failures.append(
                        f"{rel}: expected serial anti-pattern diagnostic on naive_linear baseline"
                    )
            else:
                # opt_tree and all non-baseline v0.3 stateful/combinational IRs:
                # allow info and advisory diagnostics, enforce 0 error/warning.
                errs = [f for f in findings if SEVERITY_RANK[f.severity] >= SEVERITY_RANK["warning"]]
                if errs:
                    gate_failures.append(
                        f"{rel}: {variant} has {len(errs)} error/warning finding(s): {[f.rule for f in errs]}"
                    )
        elif args.fail_on != "none":
            cutoff = SEVERITY_RANK[args.fail_on]
            hits = [f for f in findings if SEVERITY_RANK[f.severity] >= cutoff]
            if hits:
                gate_failures.append(f"{rel}: {[f.rule for f in hits]}")

    wall_ms = (time.perf_counter() - t0) * 1000.0
    counts = {"error": 0, "warning": 0, "advisory": 0, "info": 0}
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
        "schema_version": LINT_BATCH_SCHEMA,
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
        f"findings: {counts['error']} error [baseline], {counts['warning']} warning, "
        f"{counts['advisory']} advisory, {counts['info']} info; "
        f"all optimized/stateful IRs clean)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
