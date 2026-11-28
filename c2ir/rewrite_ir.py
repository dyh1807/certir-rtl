#!/usr/bin/env python3
"""Rewrite v0.1/v0.2 serial selector and prefix networks to certified parallel trees.

Supports:
  - rewrite(): priority_chain -> balanced_select_tree,
               prefix_sum_chain -> prefix_sum_tree + popcount_tree
  - rewrite_to_findfirst4(): 4-way freelist prefix_sum_chain -> pure-boolean
               find_first4_tree (0 arithmetic adders for allocation; optional
               popcount_tree only when free_count is requested)
"""

import argparse
from copy import deepcopy
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from ir_core import IRBuilder  # noqa: E402
from parse_c_to_ir import DEFAULT_IR, VARIANTS, realizability, require, validate, write_json  # noqa: E402


def rewrite(source):
    validate(source)
    require(source["variant"] == VARIANTS["naive"], "rewrite expects naive_linear IR")
    ir = deepcopy(source)
    ir["variant"] = VARIANTS["opt"]
    nodes = ir["nodes"]

    # Only a full-range prefix used as free_count can be replaced by the
    # independent count reduction. Every inclusive prefix tap stays intact.
    by_id = {node["id"]: node for node in nodes}
    count = by_id.get(ir["output_map"].get("free_count"))
    if count is not None and count["op"] == "prefix_sum_chain":
        attrs = count["attrs"]
        if attrs["index"] == attrs["entries"] - 1:
            node_id = f"n{len(nodes)}"
            occupied = set(by_id) | {port["name"] for port in ir["inputs"] + ir["outputs"]}
            counter = len(nodes)
            while node_id in occupied:
                counter += 1
                node_id = f"n{counter}"
            nodes.append({
                "id": node_id,
                "op": "popcount_tree",
                "width": count["width"],
                "inputs": list(count["inputs"]),
                "attrs": {key: value for key, value in attrs.items() if key != "index"},
            })
            ir["output_map"]["free_count"] = node_id

    for node in nodes:
        if node["op"] == "priority_chain":
            node["op"] = "balanced_select_tree"
        elif node["op"] == "prefix_sum_chain":
            node["op"] = "prefix_sum_tree"

    # The full-length prefix might have served only as free_count in an
    # input IR. Drop unused nodes so the emitted network has no dead nets.
    live = set(ir["output_map"].values())
    for node in reversed(nodes):
        if node["id"] in live:
            live.update(node["inputs"])
    ir["nodes"] = [node for node in nodes if node["id"] in live]
    ir["realizability"] = realizability(ir)
    return ir


def can_rewrite_findfirst4(source) -> bool:
    """Return True if IR matches the certified 4-way freelist allocation contract."""
    if source.get("variant") not in {VARIANTS["naive"], VARIANTS["opt"]}:
        return False
    in_map = {p["name"]: p for p in source.get("inputs", [])}
    out_map = {p["name"]: p for p in source.get("outputs", [])}
    if "free_mask" not in in_map or "req_valid" not in in_map:
        return False
    if "alloc_ok" not in out_map or "alloc_idx" not in out_map:
        return False
    fm = in_map["free_mask"]
    rv = in_map["req_valid"]
    n = fm.get("array_len", 0)
    if fm["width"] != 1 or n < 4 or (n & (n - 1)) != 0:
        return False
    if rv["width"] != 1 or rv.get("array_len") != 4:
        return False
    allowed_outs = {"alloc_ok", "alloc_idx", "free_count", "next_mask"}
    if not set(out_map).issubset(allowed_outs):
        return False
    return any(node["op"] in {"prefix_sum_chain", "prefix_sum_tree"} for node in source.get("nodes", []))


def rewrite_to_findfirst4(source):
    """Rewrite a 4-way prefix-sum freelist allocator to pure-boolean find_first4_tree.

    Certified for all N by lean_equiv/ContractRefinement.lean::findFirst4_balanced_equiv.
    """
    validate(source)
    require(can_rewrite_findfirst4(source), "IR does not match the 4-way freelist find_first4_tree contract")

    in_map = {p["name"]: p for p in source["inputs"]}
    out_map = {p["name"]: p for p in source["outputs"]}
    n = in_map["free_mask"]["array_len"]
    idx_w = n.bit_length() - 1
    count_w = idx_w + 1

    params = dict(source["params"])
    params.setdefault("N", n)
    params.setdefault("IDX_W", idx_w)
    params.setdefault("W", 4)
    b = IRBuilder(
        source["module"],
        variant="opt_findfirst4",
        params=params,
        ir_version="0.2",
    )
    free_mask = b.input("free_mask", 1, n)
    req_valid = b.input("req_valid", 1, 4)
    assert isinstance(free_mask, list) and isinstance(req_valid, list)

    # Preserve the exact output port order of the source IR.
    for out_port in source["outputs"]:
        b.output(out_port["name"], out_port["width"], out_port.get("array_len"))

    top4 = b.find_first4_tree(free_mask)
    v0, v1, v2, v3 = top4.valid
    i0, i1, i2, i3 = top4.index
    r0, r1, r2, r3 = req_valid
    zero_i = b.const(idx_w, 0)

    # Pure-boolean request-rank steering (0 arithmetic adders).
    ok0 = r0 & v0
    idx0 = b.mux(ok0, i0, zero_i)

    v_l1 = b.mux(r0, v1, v0)
    i_l1 = b.mux(r0, i1, i0)
    ok1 = r1 & v_l1
    idx1 = b.mux(ok1, i_l1, zero_i)

    r2_is2 = r0 & r1
    r2_is1 = r0 ^ r1
    v_l2 = b.mux(r2_is2, v2, b.mux(r2_is1, v1, v0))
    i_l2 = b.mux(r2_is2, i2, b.mux(r2_is1, i1, i0))
    ok2 = r2 & v_l2
    idx2 = b.mux(ok2, i_l2, zero_i)

    r3_is3 = r2_is2 & r2
    r3_is2 = (r2_is2 & (~r2)) | (r2_is1 & r2)
    r3_ge1 = r2_is1 | r2
    v_l3 = b.mux(r3_is3, v3, b.mux(r3_is2, v2, b.mux(r3_ge1, v1, v0)))
    i_l3 = b.mux(r3_is3, i3, b.mux(r3_is2, i2, b.mux(r3_ge1, i1, i0)))
    ok3 = r3 & v_l3
    idx3 = b.mux(ok3, i_l3, zero_i)

    b.bind_output("alloc_ok", [ok0, ok1, ok2, ok3])
    b.bind_output("alloc_idx", [idx0, idx1, idx2, idx3])

    if "free_count" in out_map:
        require(out_map["free_count"]["width"] == count_w, "unexpected free_count width")
        b.bind_output("free_count", b.popcount_tree(free_mask))

    if "next_mask" in out_map:
        next_mask = []
        for i in range(n):
            c_i = b.const(idx_w, i)
            consumed = ((ok0 & idx0.eq(c_i)) | (ok1 & idx1.eq(c_i))) | (
                (ok2 & idx2.eq(c_i)) | (ok3 & idx3.eq(c_i))
            )
            next_mask.append(free_mask[i] & (~consumed))
        b.bind_output("next_mask", next_mask)

    return b.build()


def structural_ir(ir):
    """Ignore timing and source locations when comparing optimization paths."""
    normalized = deepcopy(ir)
    normalized.pop("realizability", None)
    for node in normalized["nodes"]:
        node["attrs"].pop("source_line", None)
    return normalized


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ir-dir", type=Path, default=DEFAULT_IR)
    parser.add_argument("--no-ff4", action="store_true",
                        help="skip emitting *_ff4.ir.json FindFirst4 rewrites")
    args = parser.parse_args()

    paths = sorted(args.ir_dir.glob("*_naive.ir.json"))
    if not paths:
        parser.error(f"no naive IR files in {args.ir_dir}")
    for path in paths:
        source = json.loads(path.read_text(encoding="utf-8"))
        optimized = rewrite(source)
        stem = path.name.removesuffix("_naive.ir.json")
        write_json(path.with_name(f"{stem}_ir_opt.ir.json"), optimized)
        if not args.no_ff4 and can_rewrite_findfirst4(source):
            ff4_ir = rewrite_to_findfirst4(source)
            write_json(path.with_name(f"{stem}_ff4.ir.json"), ff4_ir)


if __name__ == "__main__":
    main()
