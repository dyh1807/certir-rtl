#!/usr/bin/env python3
"""Unit and integration tests for PR #3: synthesis-contract lint & zero-tuning hybrid PPA proxy.

Covers:
  - Unified Hardware IR v0.1/v0.2 (`nodes`) and v0.3 stateful IR (`comb_nodes`) linting,
    including real stateful & combinational models from `ir_core.seq_models`
  - All 5 CAKE synthesis-contract rules firing (<50 ms) on anti-pattern fixtures and
    staying quiet on clean rewrites:
      1. DP_OP_FUSIBLE_CLUSTER   (info)
      2. DP_OP_SLICING_BREAK     (error)
      3. DP_OP_CSA_FRAGMENTATION (error)
      4. SELECT_OP_BALANCABLE    (info)
      5. SERIAL_COMPARE_CHAIN    (error)
  - End-to-end `eval_ppa/hybrid_proxy.py` (`Y2_DP_Hybrid_ZeroTune`) on a functionally
    equivalent `popcount_thresh` serial-add vs manual gate-level CSA pair using
    `eval_ppa/cmos4_12nm_proxy.lib`, verifying `dp_csa_ratio < 1.0` on the fusible
    word-level cluster and rank-inversion correction over raw open-source gate mapping
  - Model-agnostic CAKE JSON feedback schemas & backward compatibility with v0.2 lint
"""

from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
for extra in (ROOT, ROOT / "c2ir", ROOT / "eval_ppa"):
    if str(extra) not in sys.path:
        sys.path.insert(0, str(extra))

from c2ir.ir_lint import (  # noqa: E402
    LINT_BATCH_SCHEMA,
    LINT_REPORT_SCHEMA,
    SEVERITY_RANK,
    SYNTH_CONTRACT_RULES,
    lint_ir,
    lint_ir_report,
)
from c2ir.ir_to_sv_seq import SeqSVEmitter  # noqa: E402
from c2ir.verify_tv import check_equiv_simple, resolve_yosys  # noqa: E402
from eval_ppa.hybrid_proxy import (  # noqa: E402
    HYBRID_SCHEMA_VERSION,
    PROXY_MODEL,
    RANKING_SCHEMA_VERSION,
    compute_y2_dp_hybrid,
    evaluate_candidate,
    rank_candidates,
)
from ir_core import SeqIRBuilder, SeqSignal, write_seq_ir_json  # noqa: E402
from ir_core.seq_models import (  # noqa: E402
    build_comb_freelist_alloc4,
    build_comb_iq_select,
    build_ff4_freelist_rename,
    build_fifo_freelist_rename,
    build_stage1_ref,
    build_stage2_spec_pipe,
)


def _gen_popcount_serial_sv(n: int, mod: str) -> str:
    w = n.bit_length()
    return f"""module {mod} (
  input  logic [{n - 1}:0] mask,
  input  logic [{w - 1}:0] thresh,
  output logic [{w - 1}:0] cnt,
  output logic             ge_thresh
);
  logic [{w - 1}:0] acc;
  always_comb begin
    acc = {w}'d0;
    for (int i = 0; i < {n}; i++) begin
      acc = acc + {{{w - 1}'d0, mask[i]}};
    end
    cnt       = acc;
    ge_thresh = (acc >= thresh);
  end
endmodule
"""


def _gen_popcount_manual_csa_sv(n: int, mod: str) -> str:
    """Generate a bit-exact manual 3:2 FA carry-save tree + final CPA for popcount_thresh."""
    w = n.bit_length()
    cols: list[list[str]] = [[] for _ in range(w)]
    cols[0] = [f"mask[{i}]" for i in range(n)]
    decls: list[str] = []
    assigns: list[str] = []
    fa_id = 0
    while any(len(col) > 2 for col in cols):
        nxt = [list(col) for col in cols]
        for b in range(w):
            cur = list(cols[b])
            rem: list[str] = []
            i = 0
            while i + 2 < len(cur):
                a, x, y = cur[i], cur[i + 1], cur[i + 2]
                s = f"fa_s_{fa_id}"
                c = f"fa_c_{fa_id}"
                fa_id += 1
                decls.append(f"  logic {s}, {c};")
                assigns.append(f"  assign {s} = {a} ^ {x} ^ {y};")
                assigns.append(f"  assign {c} = ({a} & {x}) | ({a} & {y}) | ({x} & {y});")
                rem.append(s)
                if b + 1 < w:
                    nxt[b + 1].append(c)
                i += 3
            while i < len(cur):
                rem.append(cur[i])
                i += 1
            nxt[b] = rem + nxt[b][len(cols[b]):]
        cols = nxt
    vec_a_bits = [cols[b][0] if len(cols[b]) >= 1 else "1'b0" for b in reversed(range(w))]
    vec_b_bits = [cols[b][1] if len(cols[b]) >= 2 else "1'b0" for b in reversed(range(w))]
    return "\n".join([
        f"module {mod} (",
        f"  input  logic [{n - 1}:0] mask,",
        f"  input  logic [{w - 1}:0] thresh,",
        f"  output logic [{w - 1}:0] cnt,",
        "  output logic             ge_thresh",
        ");",
        *decls,
        f"  logic [{w - 1}:0] vec_a;",
        f"  logic [{w - 1}:0] vec_b;",
        *assigns,
        f"  assign vec_a = {{{', '.join(vec_a_bits)}}};",
        f"  assign vec_b = {{{', '.join(vec_b_bits)}}};",
        "  assign cnt = vec_a + vec_b;",
        "  assign ge_thresh = (cnt >= thresh);",
        "endmodule",
        "",
    ])


def _build_word_popcount_ir(n: int = 16) -> dict:
    """Construct a contiguous word-level adder reduction IR (fires DP_OP_FUSIBLE_CLUSTER)."""
    w = n.bit_length()
    b = SeqIRBuilder(f"popcount_word_N{n}", variant="opt_word_add", params={"N": n, "W": w})
    bits = b.input("mask", 1, array_len=n)
    assert isinstance(bits, list)
    b.output("cnt", w)
    acc = bits[0].zext(w)
    for i in range(1, n):
        acc = acc + bits[i].zext(w)
    b.bind_output("cnt", acc)
    return b.build()


def _build_manual_csa_ir(num_fas: int = 12) -> dict:
    """Construct an extended synthesis-contract IR with explicit fa_sum/fa_carry nodes."""
    nodes = [
        {"id": "n_a", "op": "input", "width": 1, "inputs": [], "attrs": {"port": "a"}},
        {"id": "n_b", "op": "input", "width": 1, "inputs": [], "attrs": {"port": "b"}},
        {"id": "n_c", "op": "input", "width": 1, "inputs": [], "attrs": {"port": "c"}},
    ]
    prev_s, prev_c = "n_a", "n_b"
    for i in range(num_fas):
        sid = f"fs{i}"
        cid = f"fc{i}"
        nodes.append({"id": sid, "op": "fa_sum", "width": 1, "inputs": [prev_s, prev_c, "n_c"], "attrs": {}})
        nodes.append({"id": cid, "op": "fa_carry", "width": 1, "inputs": [prev_s, prev_c, "n_c"], "attrs": {}})
        prev_s, prev_c = sid, cid
    return {
        "ir_version": "0.3",
        "module": "manual_csa_fa_fixture",
        "variant": "manual_csa",
        "inputs": [
            {"name": "a", "width": 1},
            {"name": "b", "width": 1},
            {"name": "c", "width": 1},
        ],
        "outputs": [{"name": "s_out", "width": 1}, {"name": "c_out", "width": 1}],
        "state_regs": [],
        "comb_nodes": nodes,
        "output_map": {"s_out": prev_s, "c_out": prev_c},
    }


def _build_manual_xor_and_csa_ir(num_stages: int = 36) -> dict:
    """Construct an extended IR with >=32 1-bit bit_xor + bit_and feeding concat -> final add."""
    nodes = [
        {"id": "n_x0", "op": "input", "width": 1, "inputs": [], "attrs": {"port": "x0"}},
        {"id": "n_x1", "op": "input", "width": 1, "inputs": [], "attrs": {"port": "x1"}},
        {"id": "c0", "op": "const", "width": 6, "inputs": [], "attrs": {"value": 0}},
    ]
    cur_s, cur_c = "n_x0", "n_x1"
    for i in range(num_stages):
        xid = f"bx{i}"
        aid = f"ba{i}"
        nodes.append({"id": xid, "op": "bit_xor", "width": 1, "inputs": [cur_s, cur_c], "attrs": {}})
        nodes.append({"id": aid, "op": "bit_and", "width": 1, "inputs": [cur_s, cur_c], "attrs": {}})
        cur_s, cur_c = xid, aid
    nodes.append({"id": "va", "op": "concat", "width": 7, "inputs": ["c0", cur_s], "attrs": {}})
    nodes.append({"id": "vb", "op": "concat", "width": 7, "inputs": ["c0", cur_c], "attrs": {}})
    nodes.append({"id": "cpa", "op": "add", "width": 7, "inputs": ["va", "vb"], "attrs": {}})
    return {
        "ir_version": "0.3",
        "module": "manual_csa_xor_and_fixture",
        "variant": "manual_csa",
        "inputs": [{"name": "x0", "width": 1}, {"name": "x1", "width": 1}],
        "outputs": [{"name": "cnt", "width": 7}],
        "state_regs": [],
        "comb_nodes": nodes,
        "output_map": {"cnt": "cpa"},
    }


def _build_slicing_break_ir_slice_op(n: int = 10) -> dict:
    """Construct an extended IR with intermediate `slice` truncations between adders."""
    nodes = [
        {"id": "n_x", "op": "input", "width": 8, "inputs": [], "attrs": {"port": "x"}},
        {"id": "z1", "op": "const", "width": 1, "inputs": [], "attrs": {"value": 0}},
    ]
    cur = "n_x"
    for i in range(n):
        aid = f"add{i}"
        sid = f"slc{i}"
        cid = f"cat{i}"
        nodes.append({"id": aid, "op": "add", "width": 8, "inputs": [cur, "n_x"], "attrs": {}})
        nodes.append({"id": sid, "op": "slice", "width": 7, "inputs": [aid], "attrs": {"hi": 6, "lo": 0}})
        nodes.append({"id": cid, "op": "concat", "width": 8, "inputs": ["z1", sid], "attrs": {}})
        cur = cid
    return {
        "ir_version": "0.3",
        "module": "slicing_break_fixture",
        "variant": "sliced_add",
        "inputs": [{"name": "x", "width": 8}],
        "outputs": [{"name": "y", "width": 8}],
        "state_regs": [],
        "comb_nodes": nodes,
        "output_map": {"y": cur},
    }


def _build_serial_age_compare_ir(n: int = 12, *, balanced: bool = False) -> dict:
    """Construct an O(N) serial compare-and-mux chain vs O(log N) balanced compare tree."""
    idx_w = (n - 1).bit_length()
    variant = "opt_tree" if balanced else "naive_linear"
    b = SeqIRBuilder(
        f"age_select_{'tree' if balanced else 'serial'}_N{n}",
        variant=variant,
        params={"N": n, "IDX_W": idx_w},
    )
    valid = b.input("valid", 1, array_len=n)
    ages = b.input("age", 8, array_len=n)
    assert isinstance(valid, list) and isinstance(ages, list)
    b.output("grant_valid", 1)
    b.output("grant_idx", idx_w)

    def combine(
        va: SeqSignal, aa: SeqSignal, ia: SeqSignal,
        vb: SeqSignal, ab: SeqSignal, ib: SeqSignal,
    ) -> tuple[SeqSignal, SeqSignal, SeqSignal]:
        take_b = vb & ((~va) | ab.lt(aa))
        return va | vb, b.mux(take_b, ab, aa), b.mux(take_b, ib, ia)

    items = [(valid[i], ages[i], b.const(idx_w, i)) for i in range(n)]
    if not balanced:
        cur_v, cur_a, cur_i = items[0]
        for nxt_v, nxt_a, nxt_i in items[1:]:
            cur_v, cur_a, cur_i = combine(cur_v, cur_a, cur_i, nxt_v, nxt_a, nxt_i)
    else:
        level = items
        while len(level) > 1:
            nxt_level = []
            for i in range(0, len(level), 2):
                if i + 1 < len(level):
                    nxt_level.append(combine(*level[i], *level[i + 1]))
                else:
                    nxt_level.append(level[i])
            level = nxt_level
        cur_v, cur_a, cur_i = level[0]

    b.bind_output("grant_valid", cur_v)
    b.bind_output("grant_idx", cur_i)
    return b.build()


class TestStatefulV03Linting(unittest.TestCase):
    def test_real_v03_stateful_and_comb_models(self) -> None:
        clean_models = [
            build_stage1_ref(16),
            build_stage2_spec_pipe(16),
            build_ff4_freelist_rename(8),
            build_ff4_freelist_rename(16),
            build_fifo_freelist_rename(8),
            build_fifo_freelist_rename(16),
            build_comb_iq_select(16, opt=True),
            build_comb_freelist_alloc4(16, ff4=True),
        ]
        for doc in clean_models:
            report = lint_ir_report(doc)
            self.assertEqual(report["schema_version"], LINT_REPORT_SCHEMA)
            self.assertEqual(report["ir_version"], "0.3")
            self.assertTrue(report["clean_no_errors"], f"{doc['module']} had errors: {report['findings']}")
            self.assertEqual(report["counts"]["warning"], 0)
            self.assertLess(report["wall_ms"], 50.0)

        ff4_rep = lint_ir_report(build_ff4_freelist_rename(8))
        self.assertTrue(ff4_rep["stateful"])
        self.assertGreater(ff4_rep["state_reg_count"], 0)
        self.assertEqual(ff4_rep["findings"], [])

        # Naive v0.3 combinational models report serial anti-patterns + SELECT_OP_BALANCABLE info.
        iq_naive = lint_ir_report(build_comb_iq_select(16, opt=False))
        iq_rules = {f["rule"] for f in iq_naive["findings"]}
        self.assertIn("SERIAL_PRIORITY_CHAIN", iq_rules)
        self.assertIn("SELECT_OP_BALANCABLE", iq_rules)
        self.assertTrue(iq_naive["synthesis_contract"]["has_select_op_balancable"])

        fl_naive = lint_ir_report(build_comb_freelist_alloc4(16, ff4=False))
        fl_rules = {f["rule"] for f in fl_naive["findings"]}
        self.assertIn("SERIAL_PREFIX_CHAIN", fl_rules)
        self.assertIn("SERIAL_PRIORITY_CHAIN", fl_rules)
        self.assertIn("SELECT_OP_BALANCABLE", fl_rules)

    def test_stateful_v03_comb_nodes_catches_injected_antipattern(self) -> None:
        b = SeqIRBuilder("stateful_shifter_bad", variant="opt_stateful")
        sh = b.input("shamt", 6)
        assert isinstance(sh, SeqSignal)
        b.output("out_mask", 64)
        reg = b.state_reg("mask_q", 64, reset_value=0)
        assert isinstance(reg, SeqSignal)
        nxt = reg | (b.const(64, 1) << sh)
        b.bind_next_state("mask_q", nxt)
        b.bind_output("out_mask", reg)
        doc = b.build()

        report = lint_ir_report(doc)
        self.assertTrue(report["stateful"])
        self.assertFalse(report["clean_no_errors"])
        self.assertEqual({f["rule"] for f in report["findings"]}, {"WIDE_BARREL_SHIFTER"})

    def test_cli_strict_opt_on_v03_directory_and_info_handling(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            d = Path(td)
            for doc in (
                build_stage2_spec_pipe(16),
                build_ff4_freelist_rename(8),
                build_fifo_freelist_rename(8),
                build_comb_iq_select(16, opt=False),
                build_comb_iq_select(16, opt=True),
                build_comb_freelist_alloc4(16, ff4=True),
                _build_word_popcount_ir(16),
            ):
                write_seq_ir_json(d / f"{doc['module']}.ir.json", doc)

            json_out = d / "lint_batch.json"
            proc = subprocess.run(
                [
                    sys.executable,
                    str(ROOT / "c2ir" / "ir_lint.py"),
                    "--strict-opt",
                    str(d),
                    "--json-out",
                    str(json_out),
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            batch = json.loads(json_out.read_text(encoding="utf-8"))
            self.assertEqual(batch["schema_version"], LINT_BATCH_SCHEMA)
            self.assertTrue(batch["passed"])
            self.assertEqual(batch["files_checked"], 7)
            # Info findings (DP_OP_FUSIBLE_CLUSTER + SELECT_OP_BALANCABLE) reported cleanly without failing!
            self.assertGreaterEqual(batch["counts"]["info"], 2)


class TestSynthesisContractRules(unittest.TestCase):
    def test_dp_op_fusible_cluster_fires_and_small_sum_quiet(self) -> None:
        fusible = _build_word_popcount_ir(16)
        rep = lint_ir_report(fusible)
        self.assertLess(rep["wall_ms"], 50.0)
        self.assertTrue(rep["clean_no_errors"])
        self.assertEqual({f["rule"] for f in rep["findings"]}, {"DP_OP_FUSIBLE_CLUSTER"})
        self.assertEqual(rep["findings"][0]["severity"], "info")
        self.assertTrue(rep["synthesis_contract"]["has_dp_op_fusible_cluster"])

        small = _build_word_popcount_ir(4)
        rep_small = lint_ir_report(small)
        self.assertEqual(rep_small["findings"], [])
        self.assertFalse(rep_small["synthesis_contract"]["has_dp_op_fusible_cluster"])

    def test_dp_op_slicing_break_slice_and_trunc_and_clean_rewrite(self) -> None:
        # 1. Extended `slice` op fixture
        rep_slice = lint_ir_report(_build_slicing_break_ir_slice_op(10))
        self.assertLess(rep_slice["wall_ms"], 50.0)
        self.assertFalse(rep_slice["clean_no_errors"])
        rules = {f["rule"] for f in rep_slice["findings"]}
        self.assertIn("DP_OP_SLICING_BREAK", rules)
        self.assertNotIn("DP_OP_FUSIBLE_CLUSTER", rules)
        self.assertTrue(rep_slice["synthesis_contract"]["has_dp_op_slicing_break"])

        # 2. Standard v0.3 `trunc` op fixture via SeqIRBuilder
        b = SeqIRBuilder("trunc_break_v03", variant="sliced_add")
        x = b.input("x", 8)
        assert isinstance(x, SeqSignal)
        b.output("y", 8)
        cur = x
        for _ in range(10):
            cur = (cur + x).trunc(7, lo=0).zext(8)
        b.bind_output("y", cur)
        rep_trunc = lint_ir_report(b.build())
        self.assertIn("DP_OP_SLICING_BREAK", {f["rule"] for f in rep_trunc["findings"]})

        # 3. Clean contiguous rewrite (no intermediate slices/truncs) -> 0 errors, info fusible cluster!
        rep_clean = lint_ir_report(_build_word_popcount_ir(16))
        self.assertTrue(rep_clean["clean_no_errors"])
        self.assertFalse(rep_clean["synthesis_contract"]["has_dp_op_slicing_break"])

    def test_dp_op_csa_fragmentation_both_forms_and_clean_rewrite(self) -> None:
        # 1. Explicit fa_sum / fa_carry nodes
        rep_fa = lint_ir_report(_build_manual_csa_ir(12))
        self.assertLess(rep_fa["wall_ms"], 50.0)
        self.assertFalse(rep_fa["clean_no_errors"])
        self.assertIn("DP_OP_CSA_FRAGMENTATION", {f["rule"] for f in rep_fa["findings"]})
        self.assertTrue(rep_fa["synthesis_contract"]["has_dp_op_csa_fragmentation"])

        # 2. Dense 1-bit bit_xor + bit_and feeding concat -> add
        rep_xor = lint_ir_report(_build_manual_xor_and_csa_ir(36))
        self.assertLess(rep_xor["wall_ms"], 50.0)
        self.assertFalse(rep_xor["clean_no_errors"])
        self.assertIn("DP_OP_CSA_FRAGMENTATION", {f["rule"] for f in rep_xor["findings"]})

        # 3. Clean word-level rewrite stays quiet for DP_OP_CSA_FRAGMENTATION
        rep_clean = lint_ir_report(_build_word_popcount_ir(16))
        self.assertFalse(rep_clean["synthesis_contract"]["has_dp_op_csa_fragmentation"])
        self.assertTrue(rep_clean["clean_no_errors"])

    def test_select_op_balancable_fires_and_tree_rewrite_quiet(self) -> None:
        # 1. Standard priority_chain
        rep_prio = lint_ir_report(build_comb_iq_select(16, opt=False))
        self.assertLess(rep_prio["wall_ms"], 50.0)
        sel_findings = [f for f in rep_prio["findings"] if f["rule"] == "SELECT_OP_BALANCABLE"]
        self.assertEqual(len(sel_findings), 1)
        self.assertEqual(sel_findings[0]["severity"], "info")

        # 2. Extended priority_chain_data (pure info, 0 errors)
        entries = 8
        nodes = [
            {"id": f"v{i}", "op": "input", "width": 1, "inputs": [], "attrs": {"port": "v", "index": i}}
            for i in range(entries)
        ] + [
            {"id": f"d{i}", "op": "input", "width": 8, "inputs": [], "attrs": {"port": "d", "index": i}}
            for i in range(entries)
        ] + [
            {
                "id": "sel",
                "op": "priority_chain_data",
                "width": 8,
                "inputs": [f"v{i}" for i in range(entries)] + [f"d{i}" for i in range(entries)],
                "attrs": {"entries": entries},
            }
        ]
        ir_pd = {
            "ir_version": "0.3",
            "module": "prio_data_fixture",
            "variant": "prio_data",
            "inputs": [
                {"name": "v", "width": 1, "array_len": entries},
                {"name": "d", "width": 8, "array_len": entries},
            ],
            "outputs": [{"name": "out", "width": 8}],
            "state_regs": [],
            "comb_nodes": nodes,
            "output_map": {"out": "sel"},
        }
        rep_pd = lint_ir_report(ir_pd)
        self.assertTrue(rep_pd["clean_no_errors"])
        self.assertEqual({f["rule"] for f in rep_pd["findings"]}, {"SELECT_OP_BALANCABLE"})

        # 3. Clean balanced_select_tree rewrite stays 100% quiet
        rep_clean = lint_ir_report(build_comb_iq_select(16, opt=True))
        self.assertEqual(rep_clean["findings"], [])

    def test_serial_compare_chain_fires_and_balanced_tree_quiet(self) -> None:
        rep_bad = lint_ir_report(_build_serial_age_compare_ir(12, balanced=False))
        self.assertLess(rep_bad["wall_ms"], 50.0)
        self.assertFalse(rep_bad["clean_no_errors"])
        rules = {f["rule"] for f in rep_bad["findings"]}
        self.assertIn("SERIAL_COMPARE_CHAIN", rules)
        self.assertNotIn("SERIAL_ONEHOT_IF_CHAIN", rules)
        self.assertTrue(rep_bad["synthesis_contract"]["has_serial_compare_chain"])

        rep_good = lint_ir_report(_build_serial_age_compare_ir(16, balanced=True))
        self.assertLess(rep_good["wall_ms"], 50.0)
        self.assertEqual(rep_good["findings"], [])
        self.assertFalse(rep_good["synthesis_contract"]["has_serial_compare_chain"])


class TestHybridProxyEndToEnd(unittest.TestCase):
    def test_popcount_thresh_rank_inversion_corrected(self) -> None:
        """End-to-end Y2_DP_Hybrid_ZeroTune test on popcount_thresh serial vs manual CSA."""
        with tempfile.TemporaryDirectory() as td:
            work = Path(td)
            sv_serial = work / "popcount32_serial.sv"
            sv_csa = work / "popcount32_csa.sv"
            sv_serial.write_text(_gen_popcount_serial_sv(32, "popcount32_serial"), encoding="utf-8")
            sv_csa.write_text(_gen_popcount_manual_csa_sv(32, "popcount32_csa"), encoding="utf-8")

            # Sanity-check that the two SV candidates are bit-exact functionally equivalent.
            ok_eq, _, detail = check_equiv_simple(
                resolve_yosys(), sv_serial, "popcount32_serial", sv_csa, "popcount32_csa"
            )
            self.assertTrue(ok_eq, f"test fixture SV pair must be equivalent: {detail}")

            ir_serial = work / "popcount32_serial.ir.json"
            ir_csa = work / "popcount32_csa.ir.json"
            ir_serial.write_text(json.dumps(_build_word_popcount_ir(32), indent=2), encoding="utf-8")
            ir_csa.write_text(json.dumps(_build_manual_csa_ir(12), indent=2), encoding="utf-8")

            ranking = rank_candidates([
                {
                    "id": "popcount32_serial",
                    "sv": sv_serial,
                    "top": "popcount32_serial",
                    "ir": ir_serial,
                },
                {
                    "id": "popcount32_csa",
                    "sv": sv_csa,
                    "top": "popcount32_csa",
                    "ir": ir_csa,
                },
            ])

            self.assertEqual(ranking["schema_version"], RANKING_SCHEMA_VERSION)
            self.assertEqual(ranking["proxy_model"], PROXY_MODEL)
            self.assertEqual(ranking["candidate_count"], 2)

            by_id = {c["candidate_id"]: c for c in ranking["ranked_candidates"]}
            serial_rec = by_id["popcount32_serial"]
            csa_rec = by_id["popcount32_csa"]

            # Verify fusible word-level cluster has dp_csa_ratio < 1.0, manual CSA has 1.0.
            self.assertGreaterEqual(serial_rec["rtlil_dp_op"]["num_fusible_csa_clusters"], 1)
            self.assertLess(serial_rec["ppa"]["dp_csa_ratio"], 1.0)
            self.assertTrue(serial_rec["dse_feedback"]["dp_fusion_adjusted"])
            self.assertTrue(serial_rec["ir_lint"]["synthesis_contract"]["has_dp_op_fusible_cluster"])
            self.assertTrue(serial_rec["ir_lint"]["clean_no_errors"])

            self.assertEqual(csa_rec["rtlil_dp_op"]["num_fusible_csa_clusters"], 0)
            self.assertEqual(csa_rec["ppa"]["dp_csa_ratio"], 1.0)
            self.assertFalse(csa_rec["dse_feedback"]["dp_fusion_adjusted"])
            self.assertTrue(csa_rec["ir_lint"]["synthesis_contract"]["has_dp_op_csa_fragmentation"])
            self.assertFalse(csa_rec["ir_lint"]["clean_no_errors"])

            # Verify raw open-source mapper exhibits inversion, and Y2_DP_Hybrid_ZeroTune corrects it.
            self.assertLess(
                csa_rec["ppa"]["raw_comb_delay_ps"],
                serial_rec["ppa"]["raw_comb_delay_ps"],
            )
            self.assertEqual(ranking["raw_top1_candidate"], "popcount32_csa")
            self.assertLess(
                serial_rec["ppa"]["y2_dp_hybrid_delay_ps"],
                csa_rec["ppa"]["y2_dp_hybrid_delay_ps"],
            )
            self.assertEqual(ranking["top1_candidate"], "popcount32_serial")
            self.assertTrue(ranking["rank_inversion_corrected"])
            self.assertEqual(serial_rec["rank"], 1)
            self.assertEqual(csa_rec["rank"], 2)

            # Verify CLI single-candidate invocation and JSON schema.
            out_json = work / "hybrid_out.json"
            proc = subprocess.run(
                [
                    sys.executable,
                    str(ROOT / "eval_ppa" / "hybrid_proxy.py"),
                    "--sv",
                    str(sv_serial),
                    "--top",
                    "popcount32_serial",
                    "--ir",
                    str(ir_serial),
                    "--json-out",
                    str(out_json),
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            cli_payload = json.loads(out_json.read_text(encoding="utf-8"))
            self.assertEqual(cli_payload["schema_version"], HYBRID_SCHEMA_VERSION)
            self.assertEqual(cli_payload["proxy_model"], PROXY_MODEL)
            self.assertEqual(
                cli_payload["ppa"]["y2_dp_hybrid_delay_ps"],
                compute_y2_dp_hybrid(
                    cli_payload["ppa"]["raw_comb_delay_ps"],
                    cli_payload["ppa"]["dp_csa_ratio"],
                ),
            )
            self.assertIn("actionable_hints", cli_payload["dse_feedback"])

    def test_stateful_v03_sv_and_ir_hybrid_proxy(self) -> None:
        """Verify hybrid_proxy.py handles stateful v0.3 flip-flop cut-points cleanly."""
        doc = build_stage2_spec_pipe(16)
        sv_text = SeqSVEmitter(doc).emit()
        with tempfile.TemporaryDirectory() as td:
            work = Path(td)
            sv_path = work / "stage2_spec_pipe_W16.sv"
            ir_path = work / "stage2_spec_pipe_W16.ir.json"
            sv_path.write_text(sv_text, encoding="utf-8")
            write_seq_ir_json(ir_path, doc)

            res = evaluate_candidate(sv_path, top="stage2_spec_pipe_W16", ir_path=ir_path)
            self.assertEqual(res["schema_version"], HYBRID_SCHEMA_VERSION)
            self.assertGreater(res["rtlil_dp_op"]["num_ff_cells"], 0)
            self.assertGreater(res["ppa"]["raw_comb_delay_ps"], 0.0)
            self.assertEqual(res["ppa"]["dp_csa_ratio"], 1.0)
            self.assertEqual(res["ppa"]["y2_dp_hybrid_delay_ps"], res["ppa"]["raw_comb_delay_ps"])
            self.assertTrue(res["ir_lint"]["stateful"])
            self.assertTrue(res["ir_lint"]["clean_no_errors"])


class TestCakeSchemaAndSeverityContract(unittest.TestCase):
    def test_severity_rank_and_rule_catalog(self) -> None:
        self.assertEqual(SEVERITY_RANK, {"info": 0, "advisory": 1, "warning": 2, "error": 3})
        self.assertEqual(
            set(SYNTH_CONTRACT_RULES),
            {
                "DP_OP_FUSIBLE_CLUSTER",
                "DP_OP_SLICING_BREAK",
                "DP_OP_CSA_FRAGMENTATION",
                "SELECT_OP_BALANCABLE",
                "SERIAL_COMPARE_CHAIN",
            },
        )
        # Zero-tuning hybrid formula must never inflate delay when dp_csa_ratio > 1.0.
        self.assertEqual(compute_y2_dp_hybrid(200.0, 1.25), 200.0)
        self.assertEqual(compute_y2_dp_hybrid(200.0, 0.25), 50.0)
        self.assertIsNone(compute_y2_dp_hybrid(None, 0.5))


if __name__ == "__main__":
    unittest.main(verbosity=2)
