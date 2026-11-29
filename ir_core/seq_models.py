#!/usr/bin/env python3
"""Deterministic generator for Stateful & Combinational Hardware IR v0.3 JSON models.

Generates 33 validated Hardware IR v0.3 JSON artifacts under `out/ir_v03` (default):
  1. Speculative-flush elastic pipeline family (W=16, 3 modules):
     - stage1_ref_W16.ir.json                 (combinational 1-stage control+datapath reference)
     - stage2_spec_pipe_W16.ir.json           (2-stage reg-in/reg-out skid-buffered pipeline + same-cycle flush)
     - stage2_spec_pipe_W16_bug_flush_prio.ir.json (Fault 1 cross-cycle flush-vs-alloc priority bug)
  2. Stateful 4-wide Rename + Freelist pair across N in {8, 16, 32, 64, 128} (ARCH=4, 10 modules):
     - fifo_freelist_rename_N{N}.ir.json      (circular ring-buffer FIFO freelist + rename + checkpoint + flush)
     - ff4_freelist_rename_N{N}.ir.json       (bitvector FindFirst4 tree freelist + rename + checkpoint + flush)
  3. Combinational scaling benchmarks across N in {8, 16, 32, 64, 128} (20 modules):
     - iq_priority_select_N{N}_{naive,opt}.ir.json
     - freelist_alloc4_N{N}_{naive,ff4}.ir.json
"""

from __future__ import annotations

import argparse
from pathlib import Path
import sys
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from ir_core.seq import SeqIRBuilder, SeqSignal, write_seq_ir_json  # noqa: E402

DEFAULT_IR_DIR = ROOT / "out" / "ir_v03"
SIZES = (8, 16, 32, 64, 128)
ARCH_REGS = 4
PIPE_W = 16
PIPE_C1 = 0x5A5A
PIPE_C2 = 1


def _mux4(
    b: SeqIRBuilder,
    rank2: SeqSignal,
    vals: tuple[SeqSignal, SeqSignal, SeqSignal, SeqSignal],
) -> SeqSignal:
    """Select vals[rank2] for 2-bit rank2 in {0, 1, 2, 3}."""
    r0 = rank2.eq(b.const(2, 0))
    r1 = rank2.eq(b.const(2, 1))
    r2 = rank2.eq(b.const(2, 2))
    return b.mux(r0, vals[0], b.mux(r1, vals[1], b.mux(r2, vals[2], vals[3])))


def _compute_req_ranks(b: SeqIRBuilder, req_valid: list[SeqSignal]) -> list[SeqSignal]:
    """Compute exact 2-bit exclusive request ranks r0..r3 in {0, 1, 2, 3}."""
    r0 = b.const(2, 0)
    r1 = req_valid[0].zext(2)
    r2 = r1 + req_valid[1].zext(2)
    r3 = r2 + req_valid[2].zext(2)
    return [r0, r1, r2, r3]


def build_stage1_ref(width: int = PIPE_W) -> dict[str, Any]:
    """Combinational 1-stage control+datapath reference with same-cycle flush."""
    mask = (1 << width) - 1
    c1_val = PIPE_C1 & mask
    c2_val = PIPE_C2 & mask

    b = SeqIRBuilder(
        f"stage1_ref_W{width}",
        variant="stage1_ref",
        params={"DATA_W": width, "C1": c1_val, "C2": c2_val},
    )
    in_valid = b.input("in_valid", 1)
    in_data = b.input("in_data", width)
    out_ready = b.input("out_ready", 1)
    flush = b.input("flush", 1)
    assert isinstance(in_valid, SeqSignal) and isinstance(in_data, SeqSignal)
    assert isinstance(out_ready, SeqSignal) and isinstance(flush, SeqSignal)

    b.output("in_ready", 1)
    b.output("out_valid", 1)
    b.output("out_data", width)

    not_flush = ~flush
    in_ready = not_flush & out_ready
    out_valid = not_flush & in_valid
    stage1_val = in_data ^ b.const(width, c1_val)
    out_data = stage1_val + b.const(width, c2_val)

    b.bind_output("in_ready", in_ready)
    b.bind_output("out_valid", out_valid)
    b.bind_output("out_data", out_data)
    return b.build()


def build_stage2_spec_pipe(
    width: int = PIPE_W,
    *,
    bug_flush_priority: bool = False,
) -> dict[str, Any]:
    """2-stage valid/ready skid-buffered pipeline with same-cycle speculative flush.

    Splits f(x) = f2(f1(x)) across two registered stages (s1 + skid sk -> s2):
      - Stage 1 (+ skid sk) computes f1(x) = x ^ C1; in_ready = ~flush & ~sk_valid
      - Stage 2 computes f2(y) = y + C2; out_valid = ~flush & s2_valid, out_data = s2_data
      - flush has strictly highest priority (unless bug_flush_priority=True for Fault 1).
    """
    mask = (1 << width) - 1
    c1_val = PIPE_C1 & mask
    c2_val = PIPE_C2 & mask
    mod_name = f"stage2_spec_pipe_W{width}_bug_flush_prio" if bug_flush_priority else f"stage2_spec_pipe_W{width}"
    variant = "stage2_spec_pipe_bug_flush_prio" if bug_flush_priority else "stage2_spec_pipe"

    b = SeqIRBuilder(
        mod_name,
        variant=variant,
        params={"DATA_W": width, "C1": c1_val, "C2": c2_val},
    )
    in_valid = b.input("in_valid", 1)
    in_data = b.input("in_data", width)
    out_ready = b.input("out_ready", 1)
    flush = b.input("flush", 1)
    assert isinstance(in_valid, SeqSignal) and isinstance(in_data, SeqSignal)
    assert isinstance(out_ready, SeqSignal) and isinstance(flush, SeqSignal)

    b.output("in_ready", 1)
    b.output("out_valid", 1)
    b.output("out_data", width)

    s1_valid = b.state_reg("s1_valid", 1, reset_value=0)
    s1_data = b.state_reg("s1_data", width, reset_value=0)
    sk_valid = b.state_reg("sk_valid", 1, reset_value=0)
    sk_data = b.state_reg("sk_data", width, reset_value=0)
    s2_valid = b.state_reg("s2_valid", 1, reset_value=0)
    s2_data = b.state_reg("s2_data", width, reset_value=0)
    assert isinstance(s1_valid, SeqSignal) and isinstance(s1_data, SeqSignal)
    assert isinstance(sk_valid, SeqSignal) and isinstance(sk_data, SeqSignal)
    assert isinstance(s2_valid, SeqSignal) and isinstance(s2_data, SeqSignal)

    c0_1 = b.const(1, 0)
    c1_1 = b.const(1, 1)
    c0_w = b.const(width, 0)

    not_flush = ~flush
    in_ready = not_flush & (~sk_valid)
    out_valid = not_flush & s2_valid
    out_data = s2_data

    s2_ready = (~s2_valid) | out_ready
    s1_free = (~s1_valid) | s2_ready
    f1_in = in_data ^ b.const(width, c1_val)
    f2_s1 = s1_data + b.const(width, c2_val)

    # Normal (non-flush) transitions
    s2_valid_norm = b.mux(s2_ready, s1_valid, s2_valid)
    s2_data_norm = b.mux(s2_ready, f2_s1, s2_data)

    # Stage 1 + skid when sk_valid == 1
    s1_valid_sk = c1_1
    s1_data_sk = b.mux(s2_ready, sk_data, s1_data)
    sk_valid_sk = ~s2_ready
    sk_data_sk = sk_data

    # Stage 1 + skid when sk_valid == 0
    s1_valid_nosk = b.mux(s1_free, in_valid, c1_1)
    s1_data_nosk = b.mux(s1_free, f1_in, s1_data)
    sk_valid_nosk = b.mux(s1_free, c0_1, in_valid)
    sk_data_nosk = b.mux(s1_free, sk_data, f1_in)

    s1_valid_norm = b.mux(sk_valid, s1_valid_sk, s1_valid_nosk)
    s1_data_norm = b.mux(sk_valid, s1_data_sk, s1_data_nosk)
    sk_valid_norm = b.mux(sk_valid, sk_valid_sk, sk_valid_nosk)
    sk_data_norm = b.mux(sk_valid, sk_data_sk, sk_data_nosk)

    # Flush priority
    s2_valid_next = b.mux(flush, c0_1, s2_valid_norm)
    s2_data_next = b.mux(flush, c0_w, s2_data_norm)
    sk_valid_next = b.mux(flush, c0_1, sk_valid_norm)
    sk_data_next = b.mux(flush, c0_w, sk_data_norm)

    if not bug_flush_priority:
        s1_valid_next = b.mux(flush, c0_1, s1_valid_norm)
        s1_data_next = b.mux(flush, c0_w, s1_data_norm)
    else:
        # Fault 1: Cross-cycle flush-vs-alloc priority inversion.
        # Same-cycle outputs (in_ready=0, out_valid=0) appear safe on flush=1,
        # and s2/sk clear cleanly, while in_valid & ~sk_valid overrides flush on s1.
        alloc_bypass = in_valid & (~sk_valid)
        s1_valid_fl = b.mux(flush, c0_1, s1_valid_norm)
        s1_data_fl = b.mux(flush, c0_w, s1_data_norm)
        s1_valid_next = b.mux(alloc_bypass, c1_1, s1_valid_fl)
        s1_data_next = b.mux(alloc_bypass, f1_in, s1_data_fl)

    b.bind_next_state("s1_valid", s1_valid_next)
    b.bind_next_state("s1_data", s1_data_next)
    b.bind_next_state("sk_valid", sk_valid_next)
    b.bind_next_state("sk_data", sk_data_next)
    b.bind_next_state("s2_valid", s2_valid_next)
    b.bind_next_state("s2_data", s2_data_next)

    b.bind_output("in_ready", in_ready)
    b.bind_output("out_valid", out_valid)
    b.bind_output("out_data", out_data)
    return b.build()


def _build_rename_update(
    b: SeqIRBuilder,
    *,
    idx_w: int,
    rat: list[SeqSignal],
    ckpt_rat: list[SeqSignal],
    arch_rat: list[SeqSignal],
    alloc_ok: list[SeqSignal],
    alloc_phys: list[SeqSignal],
    req_rd: list[SeqSignal],
    commit_valid: SeqSignal,
    commit_rd: SeqSignal,
    commit_new_phys: SeqSignal,
    do_flush_arch: SeqSignal,
    do_flush_ckpt: SeqSignal,
    do_take_ckpt: SeqSignal,
    ckpt_valid: SeqSignal,
) -> tuple[list[SeqSignal], list[SeqSignal], list[SeqSignal]]:
    """Shared next-state rename map logic for both FIFO and FF4 freelist+rename modules."""
    del idx_w
    arch_rat_next: list[SeqSignal] = []
    rat_next: list[SeqSignal] = []
    ckpt_rat_next: list[SeqSignal] = []

    for a in range(ARCH_REGS):
        a_const = b.const(2, a)
        c_hit = commit_valid & commit_rd.eq(a_const)
        a_nxt = b.mux(c_hit, commit_new_phys, arch_rat[a])
        arch_rat_next.append(a_nxt)

        # Apply 4-wide speculative rename updates in program order (lane 0 -> lane 3).
        cur = rat[a]
        for k in range(4):
            w_hit = alloc_ok[k] & req_rd[k].eq(a_const)
            cur = b.mux(w_hit, alloc_phys[k], cur)
        rat_after_alloc = cur

        ck_hold = b.mux(ckpt_valid, ckpt_rat[a], a_nxt)
        ck_nxt = b.mux(do_flush_arch, a_nxt, b.mux(do_take_ckpt, rat_after_alloc, ck_hold))
        ckpt_rat_next.append(ck_nxt)

        r_nxt = b.mux(do_flush_arch, a_nxt, b.mux(do_flush_ckpt, ckpt_rat[a], rat_after_alloc))
        rat_next.append(r_nxt)

    return rat_next, ckpt_rat_next, arch_rat_next


def build_ff4_freelist_rename(n: int) -> dict[str, Any]:
    """Stateful Bitvector FindFirst4 Freelist + 4-wide Rename + Checkpoint + Flush."""
    assert n >= 8 and (n & (n - 1)) == 0
    idx_w = n.bit_length() - 1
    cnt_w = idx_w + 1

    b = SeqIRBuilder(
        f"ff4_freelist_rename_N{n}",
        variant="ff4_freelist",
        params={"N": n, "IDX_W": idx_w, "CNT_W": cnt_w, "ARCH": ARCH_REGS},
    )
    req_valid = b.input("req_valid", 1, array_len=4)
    req_rd = b.input("req_rd", 2, array_len=4)
    commit_valid = b.input("commit_valid", 1)
    commit_rd = b.input("commit_rd", 2)
    commit_new_phys = b.input("commit_new_phys", idx_w)
    commit_old_phys = b.input("commit_old_phys", idx_w)
    take_ckpt = b.input("take_ckpt", 1)
    resolve_ckpt = b.input("resolve_ckpt", 1)
    flush_ckpt = b.input("flush_ckpt", 1)
    flush_arch = b.input("flush_arch", 1)
    assert isinstance(req_valid, list) and isinstance(req_rd, list)
    assert isinstance(commit_valid, SeqSignal) and isinstance(commit_rd, SeqSignal)
    assert isinstance(commit_new_phys, SeqSignal) and isinstance(commit_old_phys, SeqSignal)
    assert isinstance(take_ckpt, SeqSignal) and isinstance(resolve_ckpt, SeqSignal)
    assert isinstance(flush_ckpt, SeqSignal) and isinstance(flush_arch, SeqSignal)

    b.output("free_count", cnt_w)
    b.output("alloc_ok", 1, array_len=4)
    b.output("alloc_phys", idx_w, array_len=4)
    b.output("rat_out", idx_w, array_len=4)
    b.output("arch_rat_out", idx_w, array_len=4)

    init_mask = [0 if i < ARCH_REGS else 1 for i in range(n)]
    init_rat = list(range(ARCH_REGS))

    free_mask = b.state_reg("free_mask", 1, array_len=n, reset_value=init_mask)
    ckpt_mask = b.state_reg("ckpt_mask", 1, array_len=n, reset_value=init_mask)
    arch_mask = b.state_reg("arch_mask", 1, array_len=n, reset_value=init_mask)
    ckpt_valid = b.state_reg("ckpt_valid", 1, reset_value=0)
    rat = b.state_reg("rat", idx_w, array_len=ARCH_REGS, reset_value=init_rat)
    ckpt_rat = b.state_reg("ckpt_rat", idx_w, array_len=ARCH_REGS, reset_value=init_rat)
    arch_rat = b.state_reg("arch_rat", idx_w, array_len=ARCH_REGS, reset_value=init_rat)
    assert isinstance(free_mask, list) and isinstance(ckpt_mask, list) and isinstance(arch_mask, list)
    assert isinstance(ckpt_valid, SeqSignal)
    assert isinstance(rat, list) and isinstance(ckpt_rat, list) and isinstance(arch_rat, list)

    c0_1 = b.const(1, 0)
    c1_1 = b.const(1, 1)
    c0_idx = b.const(idx_w, 0)

    do_flush_arch = flush_arch
    do_flush_ckpt = (~flush_arch) & flush_ckpt & ckpt_valid
    do_alloc = (~flush_arch) & (~do_flush_ckpt)
    do_take_ckpt = do_alloc & take_ckpt
    do_resolve = do_alloc & (~take_ckpt) & resolve_ckpt

    # Core O(log N) pure-boolean FindFirst4 tree + popcount
    top4 = b.find_first4_tree(free_mask)
    free_count = b.popcount_tree(free_mask)

    ranks = _compute_req_ranks(b, req_valid)
    alloc_ok: list[SeqSignal] = []
    alloc_phys: list[SeqSignal] = []
    for k in range(4):
        tv = _mux4(b, ranks[k], top4.valid)
        ti = _mux4(b, ranks[k], top4.index)
        ok_k = do_alloc & req_valid[k] & tv
        phys_k = b.mux(ok_k, ti, c0_idx)
        alloc_ok.append(ok_k)
        alloc_phys.append(phys_k)

    # Next masks
    free_mask_next: list[SeqSignal] = []
    ckpt_mask_next: list[SeqSignal] = []
    arch_mask_next: list[SeqSignal] = []
    for i in range(n):
        ci = b.const(idx_w, i)
        h0 = alloc_ok[0] & alloc_phys[0].eq(ci)
        h1 = alloc_ok[1] & alloc_phys[1].eq(ci)
        h2 = alloc_ok[2] & alloc_phys[2].eq(ci)
        h3 = alloc_ok[3] & alloc_phys[3].eq(ci)
        alloc_hit = (h0 | h1) | (h2 | h3)
        free_hit = commit_valid & commit_old_phys.eq(ci)
        cnew_hit = commit_valid & commit_new_phys.eq(ci)

        am_nxt = (arch_mask[i] & (~cnew_hit)) | free_hit
        fm_after = (free_mask[i] & (~alloc_hit)) | free_hit
        ck_with_free = ckpt_mask[i] | free_hit
        ck_hold = b.mux(ckpt_valid, ck_with_free, am_nxt)
        ck_nxt = b.mux(do_flush_arch, am_nxt, b.mux(do_take_ckpt, fm_after, ck_hold))
        fm_nxt = b.mux(do_flush_arch, am_nxt, b.mux(do_flush_ckpt, ck_with_free, fm_after))

        arch_mask_next.append(am_nxt)
        ckpt_mask_next.append(ck_nxt)
        free_mask_next.append(fm_nxt)

    ckpt_valid_next = b.mux(
        do_flush_arch,
        c0_1,
        b.mux(
            do_flush_ckpt,
            c0_1,
            b.mux(do_take_ckpt, c1_1, b.mux(do_resolve, c0_1, ckpt_valid)),
        ),
    )

    rat_next, ckpt_rat_next, arch_rat_next = _build_rename_update(
        b,
        idx_w=idx_w,
        rat=rat,
        ckpt_rat=ckpt_rat,
        arch_rat=arch_rat,
        alloc_ok=alloc_ok,
        alloc_phys=alloc_phys,
        req_rd=req_rd,
        commit_valid=commit_valid,
        commit_rd=commit_rd,
        commit_new_phys=commit_new_phys,
        do_flush_arch=do_flush_arch,
        do_flush_ckpt=do_flush_ckpt,
        do_take_ckpt=do_take_ckpt,
        ckpt_valid=ckpt_valid,
    )

    b.bind_next_state("free_mask", free_mask_next)
    b.bind_next_state("ckpt_mask", ckpt_mask_next)
    b.bind_next_state("arch_mask", arch_mask_next)
    b.bind_next_state("ckpt_valid", ckpt_valid_next)
    b.bind_next_state("rat", rat_next)
    b.bind_next_state("ckpt_rat", ckpt_rat_next)
    b.bind_next_state("arch_rat", arch_rat_next)

    b.bind_output("free_count", free_count)
    b.bind_output("alloc_ok", alloc_ok)
    b.bind_output("alloc_phys", alloc_phys)
    b.bind_output("rat_out", rat)
    b.bind_output("arch_rat_out", arch_rat)
    return b.build()


def build_fifo_freelist_rename(n: int) -> dict[str, Any]:
    """Stateful Circular FIFO Freelist + 4-wide Rename + Checkpoint + Flush."""
    assert n >= 8 and (n & (n - 1)) == 0
    idx_w = n.bit_length() - 1
    cnt_w = idx_w + 1
    pool = n - ARCH_REGS

    b = SeqIRBuilder(
        f"fifo_freelist_rename_N{n}",
        variant="fifo_freelist",
        params={"N": n, "IDX_W": idx_w, "CNT_W": cnt_w, "ARCH": ARCH_REGS},
    )
    req_valid = b.input("req_valid", 1, array_len=4)
    req_rd = b.input("req_rd", 2, array_len=4)
    commit_valid = b.input("commit_valid", 1)
    commit_rd = b.input("commit_rd", 2)
    commit_new_phys = b.input("commit_new_phys", idx_w)
    commit_old_phys = b.input("commit_old_phys", idx_w)
    take_ckpt = b.input("take_ckpt", 1)
    resolve_ckpt = b.input("resolve_ckpt", 1)
    flush_ckpt = b.input("flush_ckpt", 1)
    flush_arch = b.input("flush_arch", 1)
    assert isinstance(req_valid, list) and isinstance(req_rd, list)
    assert isinstance(commit_valid, SeqSignal) and isinstance(commit_rd, SeqSignal)
    assert isinstance(commit_new_phys, SeqSignal) and isinstance(commit_old_phys, SeqSignal)
    assert isinstance(take_ckpt, SeqSignal) and isinstance(resolve_ckpt, SeqSignal)
    assert isinstance(flush_ckpt, SeqSignal) and isinstance(flush_arch, SeqSignal)

    b.output("free_count", cnt_w)
    b.output("alloc_ok", 1, array_len=4)
    b.output("alloc_phys", idx_w, array_len=4)
    b.output("rat_out", idx_w, array_len=4)
    b.output("arch_rat_out", idx_w, array_len=4)

    init_fifo = [i + ARCH_REGS if i < pool else 0 for i in range(n)]
    init_rat = list(range(ARCH_REGS))

    fifo_mem = b.state_reg("fifo_mem", idx_w, array_len=n, reset_value=init_fifo)
    head = b.state_reg("head", idx_w, reset_value=0)
    tail = b.state_reg("tail", idx_w, reset_value=pool)
    ckpt_head = b.state_reg("ckpt_head", idx_w, reset_value=0)
    arch_head = b.state_reg("arch_head", idx_w, reset_value=0)
    free_cnt = b.state_reg("free_cnt", cnt_w, reset_value=pool)
    ckpt_cnt = b.state_reg("ckpt_cnt", cnt_w, reset_value=pool)
    ckpt_valid = b.state_reg("ckpt_valid", 1, reset_value=0)
    rat = b.state_reg("rat", idx_w, array_len=ARCH_REGS, reset_value=init_rat)
    ckpt_rat = b.state_reg("ckpt_rat", idx_w, array_len=ARCH_REGS, reset_value=init_rat)
    arch_rat = b.state_reg("arch_rat", idx_w, array_len=ARCH_REGS, reset_value=init_rat)
    assert isinstance(fifo_mem, list)
    assert isinstance(head, SeqSignal) and isinstance(tail, SeqSignal)
    assert isinstance(ckpt_head, SeqSignal) and isinstance(arch_head, SeqSignal)
    assert isinstance(free_cnt, SeqSignal) and isinstance(ckpt_cnt, SeqSignal)
    assert isinstance(ckpt_valid, SeqSignal)
    assert isinstance(rat, list) and isinstance(ckpt_rat, list) and isinstance(arch_rat, list)

    c0_1 = b.const(1, 0)
    c1_1 = b.const(1, 1)
    c0_idx = b.const(idx_w, 0)
    c1_idx = b.const(idx_w, 1)
    c_pool = b.const(cnt_w, pool)

    do_flush_arch = flush_arch
    do_flush_ckpt = (~flush_arch) & flush_ckpt & ckpt_valid
    do_alloc = (~flush_arch) & (~do_flush_ckpt)
    do_take_ckpt = do_alloc & take_ckpt
    do_resolve = do_alloc & (~take_ckpt) & resolve_ckpt

    # Read 4 consecutive head slots from circular ring buffer (mod N via idx_w-bit wrap).
    slot_phys_list: list[SeqSignal] = []
    for s in range(4):
        ptr_s = head + b.const(idx_w, s)
        oh_s = [ptr_s.eq(b.const(idx_w, i)) for i in range(n)]
        slot_phys_list.append(b.onehot_select_tree(oh_s, fifo_mem))
    slot_phys = (slot_phys_list[0], slot_phys_list[1], slot_phys_list[2], slot_phys_list[3])

    ranks = _compute_req_ranks(b, req_valid)
    alloc_ok: list[SeqSignal] = []
    alloc_phys: list[SeqSignal] = []
    for k in range(4):
        rank_cnt = ranks[k].zext(cnt_w)
        has_entry = rank_cnt.lt(free_cnt)
        ok_k = do_alloc & req_valid[k] & has_entry
        ti = _mux4(b, ranks[k], slot_phys)
        phys_k = b.mux(ok_k, ti, c0_idx)
        alloc_ok.append(ok_k)
        alloc_phys.append(phys_k)

    granted = (
        (alloc_ok[0].zext(cnt_w) + alloc_ok[1].zext(cnt_w))
        + (alloc_ok[2].zext(cnt_w) + alloc_ok[3].zext(cnt_w))
    )
    granted_idx = granted.trunc(idx_w, lo=0)
    commit_inc = commit_valid.zext(cnt_w)

    # Ring buffer writes and pointer updates
    tail_next = b.mux(commit_valid, tail + c1_idx, tail)
    arch_head_next = b.mux(commit_valid, arch_head + c1_idx, arch_head)
    fifo_mem_next = [
        b.mux(commit_valid & tail.eq(b.const(idx_w, i)), commit_old_phys, fifo_mem[i])
        for i in range(n)
    ]

    head_after_alloc = head + granted_idx
    cnt_after_alloc = (free_cnt - granted) + commit_inc

    ck_head_hold = b.mux(ckpt_valid, ckpt_head, arch_head_next)
    ckpt_head_next = b.mux(do_flush_arch, arch_head_next, b.mux(do_take_ckpt, head_after_alloc, ck_head_hold))

    ck_cnt_with_free = ckpt_cnt + commit_inc
    ck_cnt_hold = b.mux(ckpt_valid, ck_cnt_with_free, c_pool)
    ckpt_cnt_next = b.mux(do_flush_arch, c_pool, b.mux(do_take_ckpt, cnt_after_alloc, ck_cnt_hold))

    head_next = b.mux(do_flush_arch, arch_head_next, b.mux(do_flush_ckpt, ckpt_head, head_after_alloc))
    free_cnt_next = b.mux(do_flush_arch, c_pool, b.mux(do_flush_ckpt, ck_cnt_with_free, cnt_after_alloc))

    ckpt_valid_next = b.mux(
        do_flush_arch,
        c0_1,
        b.mux(
            do_flush_ckpt,
            c0_1,
            b.mux(do_take_ckpt, c1_1, b.mux(do_resolve, c0_1, ckpt_valid)),
        ),
    )

    rat_next, ckpt_rat_next, arch_rat_next = _build_rename_update(
        b,
        idx_w=idx_w,
        rat=rat,
        ckpt_rat=ckpt_rat,
        arch_rat=arch_rat,
        alloc_ok=alloc_ok,
        alloc_phys=alloc_phys,
        req_rd=req_rd,
        commit_valid=commit_valid,
        commit_rd=commit_rd,
        commit_new_phys=commit_new_phys,
        do_flush_arch=do_flush_arch,
        do_flush_ckpt=do_flush_ckpt,
        do_take_ckpt=do_take_ckpt,
        ckpt_valid=ckpt_valid,
    )

    b.bind_next_state("fifo_mem", fifo_mem_next)
    b.bind_next_state("head", head_next)
    b.bind_next_state("tail", tail_next)
    b.bind_next_state("ckpt_head", ckpt_head_next)
    b.bind_next_state("arch_head", arch_head_next)
    b.bind_next_state("free_cnt", free_cnt_next)
    b.bind_next_state("ckpt_cnt", ckpt_cnt_next)
    b.bind_next_state("ckpt_valid", ckpt_valid_next)
    b.bind_next_state("rat", rat_next)
    b.bind_next_state("ckpt_rat", ckpt_rat_next)
    b.bind_next_state("arch_rat", arch_rat_next)

    b.bind_output("free_count", free_cnt)
    b.bind_output("alloc_ok", alloc_ok)
    b.bind_output("alloc_phys", alloc_phys)
    b.bind_output("rat_out", rat)
    b.bind_output("arch_rat_out", arch_rat)
    return b.build()


def build_comb_iq_select(n: int, *, opt: bool) -> dict[str, Any]:
    """Combinational IQ priority select (naive_linear vs opt_tree) for N=8..128."""
    idx_w = n.bit_length() - 1
    variant = "opt_tree" if opt else "naive_linear"
    suffix = "opt" if opt else "naive"
    b = SeqIRBuilder(
        f"iq_priority_select_N{n}_{suffix}",
        variant=variant,
        params={"N": n, "IDX_W": idx_w},
    )
    valid = b.input("valid", 1, array_len=n)
    ready = b.input("ready", 1, array_len=n)
    assert isinstance(valid, list) and isinstance(ready, list)
    b.output("grant_valid", 1)
    b.output("grant_idx", idx_w)

    elig = [v & r for v, r in zip(valid, ready)]
    gv, gi = b.balanced_select_tree(elig) if opt else b.priority_chain(elig)
    b.bind_output("grant_valid", gv)
    b.bind_output("grant_idx", gi)
    return b.build()


def build_comb_freelist_alloc4(n: int, *, ff4: bool) -> dict[str, Any]:
    """Combinational 4-way freelist allocator (naive prefix_sum_chain vs find_first4_tree)."""
    idx_w = n.bit_length() - 1
    cnt_w = idx_w + 1
    variant = "opt_findfirst4" if ff4 else "naive_linear"
    suffix = "ff4" if ff4 else "naive"
    b = SeqIRBuilder(
        f"freelist_alloc4_N{n}_{suffix}",
        variant=variant,
        params={"N": n, "IDX_W": idx_w, "CNT_W": cnt_w},
    )
    free_mask = b.input("free_mask", 1, array_len=n)
    req_valid = b.input("req_valid", 1, array_len=4)
    assert isinstance(free_mask, list) and isinstance(req_valid, list)
    b.output("free_count", cnt_w)
    b.output("alloc_ok", 1, array_len=4)
    b.output("alloc_idx", idx_w, array_len=4)

    ranks = _compute_req_ranks(b, req_valid)
    c0_idx = b.const(idx_w, 0)
    if ff4:
        top4 = b.find_first4_tree(free_mask)
        free_count = b.popcount_tree(free_mask)
        alloc_ok: list[SeqSignal] = []
        alloc_idx: list[SeqSignal] = []
        for k in range(4):
            tv = _mux4(b, ranks[k], top4.valid)
            ti = _mux4(b, ranks[k], top4.index)
            ok_k = req_valid[k] & tv
            alloc_ok.append(ok_k)
            alloc_idx.append(b.mux(ok_k, ti, c0_idx))
    else:
        inc_pfx = b.prefix_sum_chain(free_mask)
        free_count = inc_pfx[-1]
        alloc_ok = []
        alloc_idx = []
        for k in range(4):
            target = ranks[k].zext(cnt_w) + b.const(cnt_w, 1)
            hits = [free_mask[i] & inc_pfx[i].eq(target) for i in range(n)]
            hv, hi = b.priority_chain(hits)
            ok_k = req_valid[k] & hv
            alloc_ok.append(ok_k)
            alloc_idx.append(b.mux(ok_k, hi, c0_idx))

    b.bind_output("free_count", free_count)
    b.bind_output("alloc_ok", alloc_ok)
    b.bind_output("alloc_idx", alloc_idx)
    return b.build()


def generate_all(ir_dir: Path = DEFAULT_IR_DIR) -> list[Path]:
    """Generate all 33 validated Hardware IR v0.3 JSON files into `ir_dir`."""
    ir_dir.mkdir(parents=True, exist_ok=True)
    written: list[Path] = []

    def emit(doc: dict[str, Any]) -> None:
        p = ir_dir / f"{doc['module']}.ir.json"
        write_seq_ir_json(p, doc)
        written.append(p)

    # 1. Speculative-flush elastic pipeline pair (plus Fault 1 variant)
    emit(build_stage1_ref(PIPE_W))
    emit(build_stage2_spec_pipe(PIPE_W, bug_flush_priority=False))
    emit(build_stage2_spec_pipe(PIPE_W, bug_flush_priority=True))

    # 2. Stateful FIFO vs FF4 freelist+rename pair across N = 8..128
    for n in SIZES:
        emit(build_fifo_freelist_rename(n))
        emit(build_ff4_freelist_rename(n))

    # 3. Combinational pairs across N = 8..128
    for n in SIZES:
        emit(build_comb_iq_select(n, opt=False))
        emit(build_comb_iq_select(n, opt=True))
        emit(build_comb_freelist_alloc4(n, ff4=False))
        emit(build_comb_freelist_alloc4(n, ff4=True))

    return written


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ir-dir", type=Path, default=DEFAULT_IR_DIR)
    args = parser.parse_args()
    paths = generate_all(args.ir_dir)
    print(f"[IR-v0.3] Generated {len(paths)} validated IR v0.3 JSON files in {args.ir_dir}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
