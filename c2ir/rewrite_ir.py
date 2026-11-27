#!/usr/bin/env python3
"""Rewrite v0.1 serial selector and prefix networks to parallel networks."""

import argparse
from copy import deepcopy
import json
from pathlib import Path

from parse_c_to_ir import DEFAULT_IR, PREFIX_OPS, VARIANTS, realizability, require, validate, write_json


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
    args = parser.parse_args()

    paths = sorted(args.ir_dir.glob("*_naive.ir.json"))
    if not paths:
        parser.error(f"no naive IR files in {args.ir_dir}")
    for path in paths:
        source = json.loads(path.read_text(encoding="utf-8"))
        optimized = rewrite(source)
        stem = path.name.removesuffix("_naive.ir.json")
        write_json(path.with_name(f"{stem}_ir_opt.ir.json"), optimized)


if __name__ == "__main__":
    main()
