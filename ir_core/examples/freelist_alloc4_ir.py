#!/usr/bin/env python3
"""Python Core IR v0.2 example: 4-way freelist allocator (Grant4 contract).

Demonstrates constructing typed Hardware IR JSON directly in Python—completely
decoupled from Clang AST—for three bit-exact implementations matching
lean_equiv/ContractRefinement.lean (inputs: free_mask[N], req_valid[4];
outputs: alloc_ok[4], alloc_idx[4], next_mask[N]):

  1. naive (prefix_sum_chain)   : O(N) serial adder scan (triggers SERIAL_PREFIX_CHAIN)
  2. opt   (prefix_sum_tree)    : O(log N) parallel arithmetic prefix sum
                                  (triggers ARITHMETIC_PREFIX_OVERHEAD advisory)
  3. ff4   (find_first4_tree)   : Pure-boolean Top4 merge tree, 0 arithmetic adders,
                                  0 lint warnings, certified forall N by Lean 4!
"""

from __future__ import annotations

import argparse
from pathlib import Path
import sys
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from ir_core import IRBuilder, Signal, write_ir_json  # noqa: E402

SIZES = (8, 16, 32, 64)


def _wire_prefix_allocator(b: IRBuilder, n: int, *, use_tree: bool) -> dict[str, Any]:
    """Build exact 4-way allocator using inclusive prefix sum (chain or tree)."""
    idx_w = n.bit_length() - 1
    count_w = idx_w + 1
    free_mask = b.input("free_mask", 1, n)
    req_valid = b.input("req_valid", 1, 4)
    assert isinstance(free_mask, list) and isinstance(req_valid, list)

    b.output("alloc_ok", 1, 4)
    b.output("alloc_idx", idx_w, 4)
    b.output("next_mask", 1, n)

    prefix = b.prefix_sum_tree(free_mask) if use_tree else b.prefix_sum_chain(free_mask)
    zero_c = b.const(count_w, 0)
    one_c = b.const(count_w, 1)
    zero_i = b.const(idx_w, 0)

    rank = zero_c
    alloc_ok: list[Signal] = []
    alloc_idx: list[Signal] = []
    for k in range(4):
        inc = b.mux(req_valid[k], one_c, zero_c)
        rank = rank + inc
        matches = []
        indices = []
        for i in range(n):
            hit = req_valid[k] & (free_mask[i] & prefix[i].eq(rank))
            matches.append(hit)
            indices.append(b.mux(hit, b.const(idx_w, i), zero_i))
        alloc_ok.append(b.reduce_or(matches))
        alloc_idx.append(b.reduce_or(indices))

    # Total requested slots == final inclusive request rank.
    # Entry i is cleared iff it is free and its 1-based inclusive prefix <= total_req.
    # Since prefix[i] >= 1 when free_mask[i] == 1, (prefix[i] - 1) < total_req
    # is identical to !(total_req < prefix[i]).
    total_req = rank
    next_mask = [
        free_mask[i] & total_req.lt(prefix[i])
        for i in range(n)
    ]

    b.bind_output("alloc_ok", alloc_ok)
    b.bind_output("alloc_idx", alloc_idx)
    b.bind_output("next_mask", next_mask)
    return b.build()


def build_freelist_alloc4_naive(n: int) -> dict[str, Any]:
    idx_w = n.bit_length() - 1
    b = IRBuilder(
        "freelist_alloc4",
        variant="naive_linear",
        params={"N": n, "IDX_W": idx_w, "W": 4, "COUNT_W": idx_w + 1},
    )
    return _wire_prefix_allocator(b, n, use_tree=False)


def build_freelist_alloc4_prefix_tree(n: int) -> dict[str, Any]:
    idx_w = n.bit_length() - 1
    b = IRBuilder(
        "freelist_alloc4",
        variant="opt_tree",
        params={"N": n, "IDX_W": idx_w, "W": 4, "COUNT_W": idx_w + 1},
    )
    return _wire_prefix_allocator(b, n, use_tree=True)


def build_freelist_alloc4_findfirst4(n: int) -> dict[str, Any]:
    """Pure-boolean FindFirst4 4-way allocator (ZERO arithmetic adders!)."""
    idx_w = n.bit_length() - 1
    b = IRBuilder(
        "freelist_alloc4",
        variant="opt_findfirst4",
        params={"N": n, "IDX_W": idx_w, "W": 4},
    )
    free_mask = b.input("free_mask", 1, n)
    req_valid = b.input("req_valid", 1, 4)
    assert isinstance(free_mask, list) and isinstance(req_valid, list)

    b.output("alloc_ok", 1, 4)
    b.output("alloc_idx", idx_w, 4)
    b.output("next_mask", 1, n)

    top4 = b.find_first4_tree(free_mask)
    v0, v1, v2, v3 = top4.valid
    i0, i1, i2, i3 = top4.index
    r0, r1, r2, r3 = req_valid
    zero_i = b.const(idx_w, 0)

    # Pure-boolean request-rank steering (no adders).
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

    alloc_ok = [ok0, ok1, ok2, ok3]
    alloc_idx = [idx0, idx1, idx2, idx3]

    # Pure-boolean mask clearing matching ContractRefinement.lean::isConsumed.
    next_mask: list[Signal] = []
    for i in range(n):
        c_i = b.const(idx_w, i)
        hit0 = ok0 & idx0.eq(c_i)
        hit1 = ok1 & idx1.eq(c_i)
        hit2 = ok2 & idx2.eq(c_i)
        hit3 = ok3 & idx3.eq(c_i)
        consumed = (hit0 | hit1) | (hit2 | hit3)
        next_mask.append(free_mask[i] & (~consumed))

    b.bind_output("alloc_ok", alloc_ok)
    b.bind_output("alloc_idx", alloc_idx)
    b.bind_output("next_mask", next_mask)
    return b.build()


def emit_all(ir_dir: Path, sv_dir: Path | None = None, sizes: tuple[int, ...] = SIZES) -> list[Path]:
    """Generate IR JSON (and optionally SV) for freelist_alloc4 across sizes."""
    ir_dir.mkdir(parents=True, exist_ok=True)
    emitted: list[Path] = []
    emitter_cls = None
    if sv_dir is not None:
        sv_dir.mkdir(parents=True, exist_ok=True)
        c2ir_dir = ROOT / "c2ir"
        if str(c2ir_dir) not in sys.path:
            sys.path.insert(0, str(c2ir_dir))
        from ir_to_sv import Emitter  # noqa: E402
        emitter_cls = Emitter

    builders = (
        ("naive", build_freelist_alloc4_naive),
        ("opt", build_freelist_alloc4_prefix_tree),
        ("ff4", build_freelist_alloc4_findfirst4),
    )
    for n in sizes:
        for suffix, fn in builders:
            ir = fn(n)
            stem = f"freelist_alloc4_N{n}_{suffix}"
            ir_path = ir_dir / f"{stem}.ir.json"
            write_ir_json(ir_path, ir)
            emitted.append(ir_path)
            if sv_dir is not None and emitter_cls is not None:
                sv_path = sv_dir / f"{stem}.sv"
                sv_path.write_text(emitter_cls(ir, stem).emit(), encoding="utf-8")
    return emitted


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ir-dir", type=Path, default=ROOT / "out" / "ir")
    parser.add_argument("--sv-dir", type=Path, default=ROOT / "out" / "sv")
    parser.add_argument("--no-sv", action="store_true", help="only emit IR JSON")
    parser.add_argument("--sizes", type=int, nargs="+", default=list(SIZES))
    args = parser.parse_args()

    sv_dir = None if args.no_sv else args.sv_dir
    paths = emit_all(args.ir_dir, sv_dir=sv_dir, sizes=tuple(args.sizes))
    for p in paths:
        ir = __import__("json").loads(p.read_text(encoding="utf-8"))
        adders = sum(1 for node in ir["nodes"] if node["op"] in {"add", "prefix_sum_chain", "prefix_sum_tree"})
        print(f"[IR_CORE] emitted {p.name}: nodes={len(ir['nodes'])}, arith_nodes={adders}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
