#!/usr/bin/env python3
"""Compile combinational v0.1 benchmark DAGs to universally quantified Lean circuits.

The schema leaves macro attrs unspecified. This reader uses ordered operands.
A select takes an eligibility vector or (valid, ready). A prefix takes a mask
and optionally req_valid. Its result is selected by attrs.result or by the
directly connected output port. Internal prefix vectors use result="prefix".
attrs.lane projects one result lane. Slots have fixed ranks 0 through 3.
alloc_idx reports the ranked set bit (zero when absent). A fused allocator
can explicitly zero inactive indices with attrs.gate_idx=true.

Array input nodes denote vectors, or a single element with attrs.index.
Port and node references also support name[i]. Output arrays may be wired
to a vector node or a list of scalar references in increasing lane order.
Unsupported or ambiguous encodings fail with a diagnostic.
"""
import argparse
import hashlib
import json
import re
from dataclasses import dataclass
from pathlib import Path

HERE = Path(__file__).resolve().parent
DEFAULT_IR = HERE.parent / "out" / "ir"
SIZES = (8, 16, 32, 64)
IQ = "iq_priority_select"
FL = "rename_freelist_prefix"
MODULES = (IQ, FL)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def ports(spec):
    return [dict(name=name, width=w, **({"array_len": n} if n else {}))
            for name, w, n in spec]


def interface(mod, n):
    iw = n.bit_length() - 1
    if mod == IQ:
        return ([("valid", 1, n), ("ready", 1, n)],
                [("grant_valid", 1, None), ("grant_idx", iw, None)])
    return ([("free_mask", 1, n), ("req_valid", 1, 4)],
            [("free_count", iw + 1, None), ("alloc_ok", 1, 4),
             ("alloc_idx", iw, 4)])


def fixture(mod, n, opt):
    ins, outs = interface(mod, n)
    nodes = [dict(id="arg_" + p, op="input", width=w, inputs=[], attrs={"name": p})
             for p, w, _ in ins]
    mapping = {}
    for p, w, _ in outs:
        args = ["arg_" + name for name, _, _ in ins]
        if mod == IQ:
            op = "balanced_select_tree" if opt else "priority_chain"
        else:
            op = "prefix_sum_tree" if opt else "prefix_sum_chain"
            if p == "free_count":
                args = args[:1]
                if opt:
                    op = "popcount_tree"
        ident = "result_" + p
        nodes.append(dict(id=ident, op=op, width=w, inputs=args,
                          attrs={"result": p, "entries": n}))
        mapping[p] = ident
    return dict(ir_version="0.1", module=mod,
                variant="opt_tree" if opt else "naive_linear",
                params={"N": n, "IDX_W": n.bit_length() - 1},
                inputs=ports(ins), outputs=ports(outs), nodes=nodes,
                output_map=mapping, state_regs=[], sram_ports=[],
                realizability=dict(bounded_arrays=True, comb_loop_free=True,
                                   port_conflict_free=True, diagnostics=[]))


@dataclass(frozen=True)
class Word:
    term: str
    width: int


def literal(value, width):
    require(type(value) is int and 0 <= value < 1 << width,
            f"constant {value!r} does not fit {width} bits")
    return Word(f"({value} : BitVec {width})", width)


class Circuit:
    def __init__(self, doc, mod, n, opt):
        self.doc = doc
        self.n = n
        self.iw = n.bit_length() - 1
        self.cw = self.iw + 1
        self.ins, self.outs = interface(mod, n)
        require((doc["ir_version"] in ("0.1", "0.2")) and
                (doc["module"], doc["params"]["N"]) == (mod, n) and
                doc["variant"] in ({"opt_tree", "opt_findfirst4"} if opt else {"naive_linear"}),
                "wrong version, module, size or variant")
        require(doc["state_regs"] == [] and doc["sram_ports"] == [],
                "expected a combinational benchmark")
        for key, expected in (("inputs", self.ins), ("outputs", self.outs)):
            actual = [(p["name"], p["width"], p.get("array_len")) for p in doc[key]]
            require(sorted(actual) == sorted(expected), f"unexpected {key}: {actual}")
        norm_out = {}
        raw_out = doc["output_map"]
        for p, _, count in self.outs:
            if p in raw_out:
                norm_out[p] = raw_out[p]
            elif count is not None and all(f"{p}[{i}]" in raw_out for i in range(count)):
                norm_out[p] = [raw_out[f"{p}[{i}]"] for i in range(count)]
        require(set(norm_out) == {p for p, _, _ in self.outs},
                "output_map does not cover the interface")
        self.output_map = norm_out
        self.nodes = {v["id"]: v for v in doc["nodes"]}
        require(len(self.nodes) == len(doc["nodes"]), "duplicate node id")
        self.lines = []
        self.common = {}
        self.memo = {}
        self.active = set()
        self.args = {}
        for name, w, length in self.ins:
            self.args[name] = tuple(self.emit(
                f"BitVec.extractLsb' {i * w} {w} {name}", w)
                for i in range(length))

    def emit(self, term, width):
        key = (term, width)
        if key not in self.common:
            name = f"w{len(self.lines)}"
            self.lines.append(f"  let {name} : BitVec {width} := {term}")
            self.common[key] = Word(name, width)
        return self.common[key]

    def binary(self, op, x, y):
        require(isinstance(x, Word) and isinstance(y, Word) and x.width == y.width,
                f"{op} requires equal-width scalar operands")
        if op in ("==", "<"):
            return self.emit(f"if {x.term} {op} {y.term} then 1 else 0", 1)
        return self.emit(f"{x.term} {op} {y.term}", x.width)

    def mux(self, c, x, y):
        require(all(isinstance(v, Word) for v in (c, x, y)) and
                c.width == 1 and x.width == y.width, "invalid mux operands")
        return self.emit(f"if {c.term} = 1 then {x.term} else {y.term}", x.width)

    def winner(self, flags, tree):
        def walk(lo, hi):
            if hi - lo == 1:
                return flags[lo], self.mux(flags[lo], literal(lo, self.iw),
                                           literal(0, self.iw))
            mid = (lo + hi) // 2 if tree else lo + 1
            lv, li = walk(lo, mid)
            rv, ri = walk(mid, hi)
            return self.binary("|||", lv, rv), self.mux(lv, li, ri)
        return walk(0, self.n)

    def scan(self, mask, tree):
        zero = literal(0, self.cw)
        vals = [self.mux(b, literal(1, self.cw), zero) for b in mask]
        if not tree:
            base, prefix = zero, []
            for v in vals:
                prefix.append(base)
                base = self.binary("+", base, v)
            return base, prefix

        sums = {}

        def up(lo, hi):
            if hi - lo == 1:
                total = vals[lo]
            else:
                mid = (lo + hi) // 2
                total = self.binary("+", up(lo, mid), up(mid, hi))
            sums[lo, hi] = total
            return total

        def down(lo, hi, base):
            if hi - lo == 1:
                return [base]
            mid = (lo + hi) // 2
            right = self.binary("+", base, sums[lo, mid])
            return down(lo, mid, base) + down(mid, hi, right)

        total = up(0, self.n)
        return total, down(0, self.n, zero)

    @staticmethod
    def bits(values, length):
        require(len(values) == length and all(isinstance(x, Word) and x.width == 1
                                              for x in values),
                f"expected {length} one-bit lanes")
        return tuple(values)

    def find_first4(self, mask):
        """Pure-boolean balanced binary-merge Top4 tree in Lean BitVec."""
        z1 = literal(0, 1)
        zi = literal(0, self.iw)

        def merge4(left, right):
            (lv0, lv1, lv2, lv3), (li0, li1, li2, li3) = left
            (rv0, rv1, rv2, rv3), (ri0, ri1, ri2, ri3) = right
            v0 = self.binary("|||", lv0, rv0)
            v1 = self.binary("|||", self.binary("|||", lv1, self.binary("&&&", lv0, rv0)), rv1)
            v2 = self.binary(
                "|||",
                self.binary("|||", lv2, self.binary("&&&", lv1, rv0)),
                self.binary("|||", self.binary("&&&", lv0, rv1), rv2),
            )
            v3 = self.binary(
                "|||",
                self.binary("|||", lv3, self.binary("&&&", lv2, rv0)),
                self.binary(
                    "|||",
                    self.binary("&&&", lv1, rv1),
                    self.binary("|||", self.binary("&&&", lv0, rv2), rv3),
                ),
            )
            i0 = self.mux(lv0, li0, ri0)
            i1 = self.mux(lv1, li1, self.mux(lv0, ri0, ri1))
            i2 = self.mux(lv2, li2, self.mux(lv1, ri0, self.mux(lv0, ri1, ri2)))
            i3 = self.mux(lv3, li3, self.mux(lv2, ri0, self.mux(lv1, ri1, self.mux(lv0, ri2, ri3))))
            return (v0, v1, v2, v3), (i0, i1, i2, i3)

        def walk(lo, hi):
            if hi - lo == 1:
                return (mask[lo], z1, z1, z1), (literal(lo, self.iw), zi, zi, zi)
            mid = (lo + hi) // 2
            return merge4(walk(lo, mid), walk(mid, hi))

        return walk(0, self.n)

    def macro(self, op, args, attrs, field, width):
        require(attrs.get("entries", self.n) == self.n, "wrong macro entry count")
        tree = op.endswith("_tree")
        flat = tuple(x for arg in args for x in (arg if isinstance(arg, tuple) else (arg,)))
        if op == "find_first4_tree":
            valids, indices = self.find_first4(self.bits(flat, self.n))
            slot = attrs["slot"]
            res = attrs["result"]
            require(res in ("valid", "index") and type(slot) is int and 0 <= slot < 4,
                    "invalid find_first4_tree attrs")
            return valids[slot] if res == "valid" else indices[slot]
        if op in ("priority_chain", "balanced_select_tree"):
            if len(flat) == 2 * self.n:
                a = self.bits(flat[:self.n], self.n)
                b = self.bits(flat[self.n:], self.n)
                flat = tuple(self.binary("&&&", x, y) for x, y in zip(a, b))
            valid, idx = self.winner(self.bits(flat, self.n), tree)
            alias = {"valid": "grant_valid", "index": "grant_idx"}
            field = alias.get(field, field) or ("grant_valid" if width == 1 else "grant_idx")
            require(field in ("grant_valid", "grant_idx"), "unknown selection result")
            return valid if field == "grant_valid" else idx

        require(len(flat) in (self.n, self.n + 4), "invalid prefix operands")
        mask = self.bits(flat[:self.n], self.n)
        total, prefix = self.scan(mask, tree)
        if op == "popcount_tree":
            require(len(flat) == self.n and field in (None, "free_count"),
                    "invalid popcount projection")
            return total
        if "index" in attrs and len(flat) == self.n:
            idx_i = attrs["index"]
            zero = literal(0, self.cw)
            inc_i = self.binary("+", prefix[idx_i], self.mux(mask[idx_i], literal(1, self.cw), zero))
            return inc_i
        if field == "free_count":
            require(len(flat) == self.n, "unexpected free_count operand")
            return total
        if field in (None, "prefix"):
            require(len(flat) == self.n, "unexpected prefix operand")
            return tuple(prefix)
        require(field in ("alloc_idx", "alloc_ok"), f"unknown prefix result {field}")
        requests = self.bits(flat[self.n:], 4)
        gated = attrs.get("gate_idx", False)
        require(type(gated) is bool, "gate_idx must be boolean")
        out = []
        for k, req in enumerate(requests):
            hits = [self.binary("&&&", bit, self.binary("==", p, literal(k, self.cw)))
                    for bit, p in zip(mask, prefix)]
            ok, idx = self.winner(hits, tree)
            if field == "alloc_ok":
                out.append(self.binary("&&&", req, ok))
            else:
                out.append(self.mux(req, idx, literal(0, self.iw)) if gated else idx)
        return tuple(out)

    @staticmethod
    def project(value, index):
        require(isinstance(value, tuple) and type(index) is int and 0 <= index < len(value),
                f"invalid vector projection {index!r}")
        return value[index]

    def ref(self, ref, hint=None):
        require(isinstance(ref, str), "expected a node or port name")
        m = re.fullmatch(r"(.+)\[(\d+)\]", ref)
        if m:
            return self.project(self.ref(m[1], hint), int(m[2]))
        if ref not in self.nodes:
            require(ref in self.args, f"unknown reference {ref}")
            return self.args[ref]
        key = ref, hint
        if key in self.memo:
            return self.memo[key]
        require(ref not in self.active, f"cycle at {ref}")
        self.active.add(ref)
        node = self.nodes[ref]
        op, w = node["op"], node["width"]
        require(type(w) is int and w > 0, f"invalid width at {ref}")
        attrs = node.get("attrs", {})
        refs = node["inputs"]
        require(isinstance(refs, list), f"invalid inputs at {ref}")
        if op == "input":
            name = attrs.get("name", attrs.get("port", ref))
            require(not refs and name in self.args, f"unbound input {name}")
            val = self.args[name]
            if "index" in attrs:
                val = self.project(val, attrs["index"])
        elif op == "const":
            require(not refs, "const has operands")
            v = attrs["value"]
            val = literal(int(v) if isinstance(v, bool) else v, w)
        else:
            args = [self.ref(r) for r in refs]
            ops = {"bit_and": "&&&", "bit_or": "|||", "bit_xor": "^^^",
                   "add": "+", "sub": "-", "eq": "==", "lt": "<"}
            if op in ops:
                require(len(args) == 2, f"{op} takes two operands")
                val = self.binary(ops[op], *args)
            elif op == "bit_not":
                require(len(args) == 1 and isinstance(args[0], Word), "invalid bit_not")
                val = self.emit("~~~" + args[0].term, args[0].width)
            elif op == "mux":
                require(len(args) == 3, "mux takes select, true, false")
                val = self.mux(*args)
            else:
                require(op in ("priority_chain", "balanced_select_tree", "prefix_sum_chain",
                               "prefix_sum_tree", "popcount_tree", "find_first4_tree"),
                        f"unknown op {op}")
                val = self.macro(op, args, attrs, attrs.get("result", hint), w)
                if "lane" in attrs:
                    val = self.project(val, attrs["lane"])
        lanes = val if isinstance(val, tuple) else (val,)
        require(all(x.width == w for x in lanes), f"width mismatch at {ref}")
        self.active.remove(ref)
        self.memo[key] = val
        return val

    def definition(self, name):
        words = []
        for field, w, count in self.outs:
            wire = self.output_map[field]
            if isinstance(wire, list):
                v = tuple(self.ref(r, field) for r in wire)
            else:
                v = self.ref(wire, field)
            if count is None:
                require(isinstance(v, Word), f"{field} must be scalar")
                lanes = (v,)
            else:
                require(isinstance(v, tuple) and len(v) == count, f"wrong shape for {field}")
                lanes = tuple(reversed(v))
            require(all(isinstance(x, Word) and x.width == w for x in lanes),
                    f"wrong width for {field}")
            words.extend(lanes)
        params = binders(self.ins)
        size = sum(x.width for x in words)
        return "\n".join([f"def {name} {params} : BitVec {size} :=", *self.lines,
                          "  " + " ++ ".join(x.term for x in words)])


def binders(ins):
    return " ".join(f"({name} : BitVec {width * length})" for name, width, length in ins)


def fixed(mod, n, docs):
    ins, _ = interface(mod, n)
    args = " ".join(name for name, _, _ in ins)
    sections = ["import Std.Tactic.BVDecide", "set_option maxHeartbeats 0\n"
                "set_option maxRecDepth 100000"]
    for opt, (doc, origin) in enumerate(docs):
        sections.append("-- Input " + origin + "\n" +
                        Circuit(doc, mod, n, bool(opt)).definition(
                            "opt_out" if opt else "naive_out"))
    proof = "  simp only [naive_out, opt_out] <;> bv_decide"
    if mod == FL:
        # Prove reassociation once on arbitrary words. Normalize shared prefix
        # sums before bit-blasting the priority encoders and packed outputs.
        w = n.bit_length()
        sections.append(f"""private theorem sum_assoc (a b c : BitVec {w}) :
    a + (b + c) = (a + b) + c := by bv_decide

private theorem sum_zero (a : BitVec {w}) : 0 + a = a := by bv_decide

private theorem zero_right (a : BitVec {w}) : a + 0 = a := by bv_decide""")
        proof = ("  simp only [naive_out, opt_out, sum_assoc, sum_zero, zero_right] "
                 "<;> bv_decide")
    sections.append(f"theorem equivalence {binders(ins)} :\n"
                    f"    naive_out {args} = opt_out {args} := by\n{proof}")
    return "\n\n".join(sections) + "\n"


def instance(mod, n):
    sig = f"(xs : List Bool) (_size : xs.length = {n})"
    if mod == IQ:
        body = f"""theorem priority_N{n} {sig} :
    balancedSelectTree xs = priorityChain xs :=
  balancedSelectTree_eq_priorityChain xs"""
    else:
        body = f"""theorem count_N{n} {sig} :
    popcountTree xs = popcountChain xs :=
  popcountTree_eq_popcountChain xs

theorem prefix_N{n} {sig} :
    prefixSumTree xs = prefixSumChain xs :=
  prefixSumTree_eq_prefixSumChain xs

theorem alloc_N{n} {sig} (slot : Fin 4) :
    allocKth xs (prefixSumTree xs) slot.val =
      allocKth xs (prefixSumChain xs) slot.val :=
  renameAlloc_tree_eq_chain xs slot.val"""
    return "import ParamProofs\n\n" + body + "\n"


def instance_findfirst4(n):
    return f"""import ContractRefinement

theorem findfirst4_equiv_N{n} (mask : List Bool) (_size : mask.length = {n}) (req : Req4) :
    findFirst4Alloc4FromTop4 mask (evalTree (buildTree 0 mask)) req = exactAlloc4 mask req :=
  findFirst4_balanced_equiv mask req

theorem sat4_equiv_N{n} (mask : List Bool) (_size : mask.length = {n}) (req : Req4) :
    sat4Alloc4 mask req = exactAlloc4 mask req :=
  sat4_prefix_equiv mask req

theorem findfirst4_conservation_N{n} (mask : List Bool) (_size : mask.length = {n}) (req : Req4) :
    popcount (exactAlloc4 mask req).nextMask + okCount (exactAlloc4 mask req) = popcount mask :=
  alloc4_popcount_conservation mask req
"""


def generate(ir_dir=DEFAULT_IR, dest=HERE / "generated"):
    use_files = any(ir_dir.glob("*.ir.json"))
    outputs = {}
    for mod in MODULES:
        for n in SIZES:
            docs = []
            for opt, suffix in enumerate(("naive", "opt")):
                path = ir_dir / f"{mod}_N{n}_{suffix}.ir.json"
                if use_files:
                    raw = path.read_bytes()
                    doc = json.loads(raw)
                    origin = path.name + " sha256=" + hashlib.sha256(raw).hexdigest()
                else:
                    doc = fixture(mod, n, bool(opt))
                    origin = f"built-in fixture {path.name}"
                docs.append((doc, origin))
            try:
                outputs[f"Equiv_{mod}_N{n}.lean"] = fixed(mod, n, docs)
            except (ValueError, TypeError, KeyError) as exc:
                raise ValueError(f"{mod} N={n}: {exc}") from exc
            outputs[f"ParamInst_{mod}_N{n}.lean"] = instance(mod, n)
    for n in SIZES:
        outputs[f"ParamInst_findfirst4_N{n}.lean"] = instance_findfirst4(n)
    dest.mkdir(parents=True, exist_ok=True)
    for name, source in outputs.items():
        (dest / name).write_text(source, encoding="utf-8")
    return [dest / name for name in outputs]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ir-dir", type=Path, default=DEFAULT_IR)
    parser.add_argument("--dest", type=Path, default=HERE / "generated")
    opts = parser.parse_args()
    for output in generate(opts.ir_dir, opts.dest):
        print(output)
