"""Stateful & Combinational Hardware IR v0.3 builder, validator, and utilities.

Extends certir-rtl ir_core v0.2 with first-class sequential state representation:
  - state_regs:     declared registers (scalar or bounded array) with widths & reset values
  - reset_map:      explicit reset value for every expanded register element
  - comb_nodes:     topologically ordered combinational SSA DAG (supporting `state_read`)
  - next_state_map: next-state SSA driver for every expanded register element
  - output_map:     output SSA driver for every expanded output port element
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
from typing import Any, Iterable, Sequence

from .builder import IRValidationError

SEQ_IR_VERSION = "0.3"
IR_VERSION = SEQ_IR_VERSION
SEQ_SUPPORTED_IR_VERSIONS = frozenset({"0.1", "0.2", "0.3"})
SUPPORTED_IR_VERSIONS = SEQ_SUPPORTED_IR_VERSIONS

SELECT_OPS = frozenset({"priority_chain", "balanced_select_tree"})
PREFIX_OPS = frozenset({"prefix_sum_chain", "prefix_sum_tree"})
ONEHOT_OPS = frozenset({"onehot_mux_chain", "onehot_select_tree"})
SHIFT_OPS = frozenset({"shl", "shr"})
MACRO_OPS = SELECT_OPS | PREFIX_OPS | ONEHOT_OPS | frozenset({"popcount_tree", "find_first4_tree"})
BINARY_WORD_OPS = frozenset({"bit_and", "bit_or", "bit_xor", "add", "sub"})

IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise IRValidationError(message)


def _is_pow2(value: int) -> bool:
    return type(value) is int and value > 0 and (value & (value - 1)) == 0


def expand_words(items: Sequence[dict[str, Any]]):
    """Yield (expanded_key, width, item, index_or_none) for scalar or array entries."""
    for item in items:
        name = item["name"]
        width = item["width"]
        if "array_len" in item and item["array_len"] is not None:
            for i in range(item["array_len"]):
                yield f"{name}[{i}]", width, item, i
        else:
            yield name, width, item, None


def get_comb_nodes(ir: dict[str, Any]) -> list[dict[str, Any]]:
    if "comb_nodes" in ir:
        return ir["comb_nodes"]
    return ir["nodes"]


def is_stateful_ir(ir: dict[str, Any]) -> bool:
    return len(ir.get("state_regs", [])) > 0


def ir_sha256_bytes(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def ir_sha256_file(path: Path) -> str:
    return ir_sha256_bytes(path.read_bytes())


def validate_seq_ir(ir: dict[str, Any]) -> None:
    """Validate a Hardware IR v0.1/v0.2/v0.3 document (combinational or stateful)."""
    _require(isinstance(ir, dict), "IR root must be a JSON object")
    _require(
        ir.get("ir_version") in SUPPORTED_IR_VERSIONS,
        f"unsupported IR version: {ir.get('ir_version')!r}",
    )
    _require(
        isinstance(ir.get("variant"), str) and bool(ir["variant"]),
        f"invalid IR variant: {ir.get('variant')!r}",
    )
    _require(
        isinstance(ir.get("module"), str) and bool(IDENT_RE.fullmatch(ir["module"])),
        f"invalid module name: {ir.get('module')!r}",
    )

    params = ir.get("params", {})
    _require(isinstance(params, dict), "params must be an object")
    for name, value in params.items():
        _require(type(value) is int and value > 0, f"invalid parameter {name}={value!r}")

    _require(
        isinstance(ir.get("inputs"), list) and isinstance(ir.get("outputs"), list),
        "inputs and outputs must be lists",
    )
    ports: dict[str, dict[str, Any]] = {}
    for item in ir["inputs"] + ir["outputs"]:
        _require(isinstance(item, dict), "port entry must be an object")
        name = item.get("name")
        _require(isinstance(name, str) and bool(IDENT_RE.fullmatch(name)), f"invalid port {name!r}")
        _require(name not in ports, f"duplicate port {name!r}")
        _require(type(item.get("width")) is int and item["width"] > 0, f"bad width for {name}")
        if "array_len" in item and item["array_len"] is not None:
            _require(
                type(item["array_len"]) is int and item["array_len"] > 0,
                f"bad array_len for {name}",
            )
        ports[name] = item

    state_regs = ir.get("state_regs", [])
    sram_ports = ir.get("sram_ports", [])
    _require(
        isinstance(state_regs, list) and isinstance(sram_ports, list),
        "state_regs and sram_ports must be lists",
    )

    reg_defs: dict[str, dict[str, Any]] = {}
    for reg in state_regs:
        _require(isinstance(reg, dict), "state_reg must be an object")
        rname = reg.get("name")
        _require(
            isinstance(rname, str) and bool(IDENT_RE.fullmatch(rname)),
            f"invalid state_reg name {rname!r}",
        )
        _require(
            rname not in ports and rname not in reg_defs,
            f"duplicate state_reg/port name {rname!r}",
        )
        _require(
            type(reg.get("width")) is int and reg["width"] > 0,
            f"invalid width for state_reg {rname!r}",
        )
        if "array_len" in reg and reg["array_len"] is not None:
            _require(
                type(reg["array_len"]) is int and reg["array_len"] > 0,
                f"invalid array_len for state_reg {rname!r}",
            )
        reg_defs[rname] = reg

    input_ports = {p["name"]: p for p in ir["inputs"]}
    _require("comb_nodes" in ir or "nodes" in ir, "IR must define comb_nodes or nodes")
    nodes = get_comb_nodes(ir)
    _require(isinstance(nodes, list), "comb_nodes/nodes must be a list")

    widths: dict[str, int] = {}
    for node in nodes:
        _require(isinstance(node, dict), "node entry must be an object")
        _require(
            "id" in node and "op" in node and "width" in node and "inputs" in node,
            f"malformed node entry: {node!r}",
        )
        node_id, op, width = node["id"], node["op"], node["width"]
        _require(
            isinstance(node_id, str) and bool(IDENT_RE.fullmatch(node_id)),
            f"invalid node id {node_id!r}",
        )
        _require(
            node_id not in widths and node_id not in ports and node_id not in reg_defs,
            f"duplicate name {node_id!r}",
        )
        _require(type(width) is int and width > 0, f"invalid width at {node_id}")
        _require(isinstance(node["inputs"], list), f"inputs must be a list at {node_id}")
        _require(
            all(dep in widths for dep in node["inputs"]),
            f"{node_id} has unknown, cyclic, or out-of-order dependency",
        )
        args = [widths[dep] for dep in node["inputs"]]
        attrs = node.get("attrs", {})
        _require(isinstance(attrs, dict), f"attrs must be an object at {node_id}")
        ctx = f"invalid operands/attrs for {node_id} ({op})"

        if op == "const":
            val = attrs.get("value")
            _require(not args and type(val) is int and 0 <= val < (1 << width), ctx)
        elif op == "input":
            src = input_ports.get(attrs.get("port"))
            _require(src is not None and not args and src["width"] == width, ctx)
            if "array_len" in src and src["array_len"] is not None:
                idx = attrs.get("index")
                _require(type(idx) is int and 0 <= idx < src["array_len"], ctx)
            else:
                _require("index" not in attrs, ctx)
        elif op == "state_read":
            rsrc = reg_defs.get(attrs.get("reg"))
            _require(rsrc is not None and not args and rsrc["width"] == width, ctx)
            if "array_len" in rsrc and rsrc["array_len"] is not None:
                idx = attrs.get("index")
                _require(type(idx) is int and 0 <= idx < rsrc["array_len"], ctx)
            else:
                _require("index" not in attrs, ctx)
        elif op in BINARY_WORD_OPS:
            _require(args == [width, width], ctx)
        elif op in SHIFT_OPS:
            _require(len(args) == 2 and args[0] == width and args[1] >= 1, ctx)
        elif op == "bit_not":
            _require(args == [width], ctx)
        elif op in {"lt", "eq"}:
            _require(width == 1 and len(args) == 2 and args[0] == args[1], ctx)
        elif op == "mux":
            _require(args == [1, width, width], ctx)
        elif op == "zext":
            _require(len(args) == 1 and args[0] <= width, ctx)
        elif op == "trunc":
            lo = attrs.get("lo", 0)
            _require(len(args) == 1 and type(lo) is int and lo >= 0 and lo + width <= args[0], ctx)
        elif op in ONEHOT_OPS:
            entries = attrs.get("entries")
            _require(type(entries) is int and entries >= 2, ctx)
            _require(len(args) == 2 * entries, ctx)
            _require(all(a == 1 for a in args[:entries]), ctx)
            _require(all(a == width for a in args[entries:]), ctx)
        elif op in MACRO_OPS:
            entries = attrs.get("entries")
            _require(_is_pow2(entries) and entries > 1, ctx)
            _require(len(args) == entries and all(a == 1 for a in args), ctx)
            if op in SELECT_OPS:
                res = attrs.get("result")
                _require(res in {"valid", "index"}, ctx)
                _require(width == (1 if res == "valid" else entries.bit_length() - 1), ctx)
            elif op == "find_first4_tree":
                _require(entries >= 4, ctx)
                res = attrs.get("result")
                slot = attrs.get("slot")
                _require(res in {"valid", "index"}, ctx)
                _require(type(slot) is int and 0 <= slot < 4, ctx)
                _require(width == (1 if res == "valid" else entries.bit_length() - 1), ctx)
            else:
                _require(width == entries.bit_length(), ctx)
                if op in PREFIX_OPS:
                    idx = attrs.get("index")
                    _require(type(idx) is int and 0 <= idx < entries, ctx)
        else:
            raise IRValidationError(f"unsupported IR operation {op!r}")
        widths[node_id] = width

    # Validate output_map
    out_words = {k: w for k, w, _, _ in expand_words(ir["outputs"])}
    raw_out = ir.get("output_map")
    _require(isinstance(raw_out, dict), "output_map must be an object")
    norm_out: dict[str, str] = {}
    for item in ir["outputs"]:
        pname = item["name"]
        if "array_len" in item and item["array_len"] is not None:
            if pname in raw_out and isinstance(raw_out[pname], list):
                vals = raw_out[pname]
                _require(len(vals) == item["array_len"], f"wrong array len for output {pname}")
                for i, nid in enumerate(vals):
                    norm_out[f"{pname}[{i}]"] = nid
            else:
                for i in range(item["array_len"]):
                    key = f"{pname}[{i}]"
                    _require(key in raw_out, f"missing output_map key {key}")
                    norm_out[key] = raw_out[key]
        else:
            _require(pname in raw_out, f"missing output_map key {pname}")
            norm_out[pname] = raw_out[pname]
    _require(set(out_words) == set(norm_out), "output_map must cover all outputs exactly once")
    for k, w in out_words.items():
        _require(widths.get(norm_out[k]) == w, f"invalid driver width for output {k}")

    # Validate reset_map and next_state_map when stateful
    reg_words = {k: w for k, w, _, _ in expand_words(state_regs)}
    reset_map = ir.get("reset_map", {})
    next_state_map = ir.get("next_state_map", {})
    if reg_words:
        _require(
            isinstance(reset_map, dict) and set(reset_map) == set(reg_words),
            "reset_map must provide an integer reset value for every state_reg word",
        )
        _require(
            isinstance(next_state_map, dict) and set(next_state_map) == set(reg_words),
            "next_state_map must drive every state_reg word",
        )
        for k, w in reg_words.items():
            rv = reset_map[k]
            _require(
                type(rv) is int and 0 <= rv < (1 << w),
                f"reset_map[{k}]={rv!r} out of range for {w} bits",
            )
            drv = next_state_map[k]
            _require(
                widths.get(drv) == w,
                f"next_state_map[{k}]={drv!r} has wrong width (expected {w})",
            )
    else:
        _require(
            not reset_map and not next_state_map,
            "stateless IR must have empty reset_map and next_state_map",
        )


validate_ir = validate_seq_ir


@dataclass(frozen=True)
class SeqSignal:
    """Typed handle to a combinational SSA node in SeqIRBuilder."""

    builder: "SeqIRBuilder"
    node_id: str
    width: int

    def _same(self, other: "SeqSignal") -> None:
        if not isinstance(other, SeqSignal) or other.builder is not self.builder:
            raise IRValidationError("operands must belong to the same SeqIRBuilder")

    def _bin(self, op: str, other: "SeqSignal") -> "SeqSignal":
        self._same(other)
        if self.width != other.width:
            raise IRValidationError(
                f"{op} width mismatch: {self.node_id}({self.width}b) vs {other.node_id}({other.width}b)"
            )
        return self.builder._add_node(op, self.width, (self.node_id, other.node_id))

    def __and__(self, other: "SeqSignal") -> "SeqSignal":
        return self._bin("bit_and", other)

    def __or__(self, other: "SeqSignal") -> "SeqSignal":
        return self._bin("bit_or", other)

    def __xor__(self, other: "SeqSignal") -> "SeqSignal":
        return self._bin("bit_xor", other)

    def __add__(self, other: "SeqSignal") -> "SeqSignal":
        return self._bin("add", other)

    def __sub__(self, other: "SeqSignal") -> "SeqSignal":
        return self._bin("sub", other)

    def __invert__(self) -> "SeqSignal":
        return self.builder._add_node("bit_not", self.width, (self.node_id,))

    def __lshift__(self, shift_amt: "SeqSignal") -> "SeqSignal":
        self._same(shift_amt)
        return self.builder._add_node("shl", self.width, (self.node_id, shift_amt.node_id))

    def __rshift__(self, shift_amt: "SeqSignal") -> "SeqSignal":
        self._same(shift_amt)
        return self.builder._add_node("shr", self.width, (self.node_id, shift_amt.node_id))

    def eq(self, other: "SeqSignal") -> "SeqSignal":
        self._same(other)
        if self.width != other.width:
            raise IRValidationError(f"eq width mismatch: {self.width} vs {other.width}")
        return self.builder._add_node("eq", 1, (self.node_id, other.node_id))

    def lt(self, other: "SeqSignal") -> "SeqSignal":
        self._same(other)
        if self.width != other.width:
            raise IRValidationError(f"lt width mismatch: {self.width} vs {other.width}")
        return self.builder._add_node("lt", 1, (self.node_id, other.node_id))

    def zext(self, target_width: int) -> "SeqSignal":
        _require(target_width >= self.width, f"zext target {target_width} < {self.width}")
        if target_width == self.width:
            return self
        return self.builder._add_node("zext", target_width, (self.node_id,))

    def trunc(self, width: int, lo: int = 0) -> "SeqSignal":
        _require(
            width > 0 and lo >= 0 and lo + width <= self.width,
            f"trunc({width}, lo={lo}) out of range for {self.width}b",
        )
        if lo == 0 and width == self.width:
            return self
        return self.builder._add_node("trunc", width, (self.node_id,), lo=lo)


Signal = SeqSignal


@dataclass(frozen=True)
class SeqTop4Signals:
    """Pure-boolean first-4 hit bundle emitted by SeqIRBuilder.find_first4_tree."""

    valid: tuple[SeqSignal, SeqSignal, SeqSignal, SeqSignal]
    index: tuple[SeqSignal, SeqSignal, SeqSignal, SeqSignal]


Top4Signals = SeqTop4Signals


class SeqIRBuilder:
    """Ergonomic Python builder for Stateful & Combinational Hardware IR v0.3."""

    def __init__(
        self,
        module: str,
        *,
        variant: str,
        params: dict[str, int] | None = None,
        ir_version: str = SEQ_IR_VERSION,
    ) -> None:
        _require(ir_version in SUPPORTED_IR_VERSIONS, f"unsupported ir_version {ir_version!r}")
        _require(isinstance(module, str) and bool(IDENT_RE.fullmatch(module)), f"invalid module {module!r}")
        _require(isinstance(variant, str) and bool(variant), f"invalid variant {variant!r}")
        self.module = module
        self.variant = variant
        self.ir_version = ir_version
        self.params: dict[str, int] = dict(params or {})
        self._inputs: list[dict[str, Any]] = []
        self._outputs: list[dict[str, Any]] = []
        self._state_regs: list[dict[str, Any]] = []
        self._comb_nodes: list[dict[str, Any]] = []
        self._reset_map: dict[str, int] = {}
        self._next_state_map: dict[str, str] = {}
        self._output_map: dict[str, str] = {}
        self._constants: dict[tuple[int, int], SeqSignal] = {}
        self._names: set[str] = set()

    def _add_node(self, op: str, width: int, inputs: Iterable[str] = (), **attrs: Any) -> SeqSignal:
        nid = f"n{len(self._comb_nodes)}"
        self._comb_nodes.append({
            "id": nid,
            "op": op,
            "width": width,
            "inputs": list(inputs),
            "attrs": attrs,
        })
        return SeqSignal(self, nid, width)

    def _register_name(self, name: str) -> None:
        _require(bool(IDENT_RE.fullmatch(name)), f"invalid identifier {name!r}")
        _require(name not in self._names, f"duplicate identifier {name!r}")
        self._names.add(name)

    def input(self, name: str, width: int, array_len: int | None = None) -> SeqSignal | list[SeqSignal]:
        self._register_name(name)
        entry: dict[str, Any] = {"name": name, "width": width}
        if array_len is not None:
            entry["array_len"] = array_len
        self._inputs.append(entry)
        if array_len is None:
            return self._add_node("input", width, port=name)
        return [self._add_node("input", width, port=name, index=i) for i in range(array_len)]

    def output(self, name: str, width: int, array_len: int | None = None) -> None:
        self._register_name(name)
        entry: dict[str, Any] = {"name": name, "width": width}
        if array_len is not None:
            entry["array_len"] = array_len
        self._outputs.append(entry)

    def state_reg(
        self,
        name: str,
        width: int,
        *,
        array_len: int | None = None,
        reset_value: int | Sequence[int] = 0,
    ) -> SeqSignal | list[SeqSignal]:
        self._register_name(name)
        entry: dict[str, Any] = {"name": name, "width": width}
        if array_len is None:
            _require(
                type(reset_value) is int and 0 <= reset_value < (1 << width),
                f"bad scalar reset_value for {name}",
            )
            entry["reset_value"] = reset_value
            self._state_regs.append(entry)
            self._reset_map[name] = reset_value
            return self._add_node("state_read", width, reg=name)
        entry["array_len"] = array_len
        if type(reset_value) is int:
            rvals = [reset_value] * array_len
        else:
            rvals = list(reset_value)
        _require(len(rvals) == array_len, f"reset_value len mismatch for {name}")
        for rv in rvals:
            _require(
                type(rv) is int and 0 <= rv < (1 << width),
                f"bad array reset_value {rv!r} for {name}",
            )
        entry["reset_value"] = rvals
        self._state_regs.append(entry)
        for i, rv in enumerate(rvals):
            self._reset_map[f"{name}[{i}]"] = rv
        return [self._add_node("state_read", width, reg=name, index=i) for i in range(array_len)]

    def const(self, width: int, value: int) -> SeqSignal:
        _require(type(width) is int and width > 0, f"invalid const width {width!r}")
        _require(
            type(value) is int and 0 <= value < (1 << width),
            f"const value {value} out of range for {width}b",
        )
        key = (width, value)
        if key not in self._constants:
            self._constants[key] = self._add_node("const", width, value=value)
        return self._constants[key]

    def mux(self, sel: SeqSignal, when_true: SeqSignal, when_false: SeqSignal) -> SeqSignal:
        _require(
            sel.builder is self and when_true.builder is self and when_false.builder is self,
            "mux operands must belong to this builder",
        )
        _require(sel.width == 1, f"mux select must be 1 bit, got {sel.width}")
        _require(
            when_true.width == when_false.width,
            f"mux branch width mismatch: {when_true.width} vs {when_false.width}",
        )
        return self._add_node("mux", when_true.width, (sel.node_id, when_true.node_id, when_false.node_id))

    def _check_bit_vec(self, bits: Sequence[SeqSignal], *, min_entries: int = 2) -> list[str]:
        n = len(bits)
        _require(
            _is_pow2(n) and n >= min_entries,
            f"expected power-of-two bit vector >= {min_entries}, got {n}",
        )
        for s in bits:
            _require(s.builder is self and s.width == 1, "expected 1-bit signals from this builder")
        return [s.node_id for s in bits]

    def priority_chain(self, bits: Sequence[SeqSignal]) -> tuple[SeqSignal, SeqSignal]:
        ids = self._check_bit_vec(bits)
        n = len(ids)
        iw = n.bit_length() - 1
        return (
            self._add_node("priority_chain", 1, ids, result="valid", entries=n),
            self._add_node("priority_chain", iw, ids, result="index", entries=n),
        )

    def balanced_select_tree(self, bits: Sequence[SeqSignal]) -> tuple[SeqSignal, SeqSignal]:
        ids = self._check_bit_vec(bits)
        n = len(ids)
        iw = n.bit_length() - 1
        return (
            self._add_node("balanced_select_tree", 1, ids, result="valid", entries=n),
            self._add_node("balanced_select_tree", iw, ids, result="index", entries=n),
        )

    def prefix_sum_chain(self, bits: Sequence[SeqSignal]) -> list[SeqSignal]:
        ids = self._check_bit_vec(bits)
        n = len(ids)
        cw = n.bit_length()
        return [self._add_node("prefix_sum_chain", cw, ids, index=i, entries=n) for i in range(n)]

    def prefix_sum_tree(self, bits: Sequence[SeqSignal]) -> list[SeqSignal]:
        ids = self._check_bit_vec(bits)
        n = len(ids)
        cw = n.bit_length()
        return [self._add_node("prefix_sum_tree", cw, ids, index=i, entries=n) for i in range(n)]

    def popcount_tree(self, bits: Sequence[SeqSignal]) -> SeqSignal:
        ids = self._check_bit_vec(bits)
        n = len(ids)
        return self._add_node("popcount_tree", n.bit_length(), ids, entries=n)

    def find_first4_tree(self, bits: Sequence[SeqSignal]) -> SeqTop4Signals:
        ids = self._check_bit_vec(bits, min_entries=4)
        n = len(ids)
        iw = n.bit_length() - 1
        valids = tuple(
            self._add_node("find_first4_tree", 1, ids, result="valid", slot=s, entries=n)
            for s in range(4)
        )
        indices = tuple(
            self._add_node("find_first4_tree", iw, ids, result="index", slot=s, entries=n)
            for s in range(4)
        )
        return SeqTop4Signals(valid=valids, index=indices)  # type: ignore[arg-type]

    def onehot_select_tree(self, flags: Sequence[SeqSignal], data: Sequence[SeqSignal]) -> SeqSignal:
        n = len(flags)
        _require(n >= 2 and len(data) == n, "onehot_select_tree length mismatch")
        w = data[0].width
        for f in flags:
            _require(f.builder is self and f.width == 1, "onehot flag must be 1b")
        for d in data:
            _require(d.builder is self and d.width == w, "onehot data width mismatch")
        return self._add_node(
            "onehot_select_tree",
            w,
            [f.node_id for f in flags] + [d.node_id for d in data],
            entries=n,
        )

    def bind_next_state(self, name: str, value: SeqSignal | Sequence[SeqSignal]) -> None:
        if isinstance(value, SeqSignal):
            _require(value.builder is self, "next_state signal must belong to this builder")
            self._next_state_map[name] = value.node_id
            return
        for i, sig in enumerate(value):
            _require(
                isinstance(sig, SeqSignal) and sig.builder is self,
                f"next_state {name}[{i}] must belong to this builder",
            )
            self._next_state_map[f"{name}[{i}]"] = sig.node_id

    def bind_output(self, name: str, value: SeqSignal | Sequence[SeqSignal]) -> None:
        if isinstance(value, SeqSignal):
            _require(value.builder is self, "output signal must belong to this builder")
            self._output_map[name] = value.node_id
            return
        for i, sig in enumerate(value):
            _require(
                isinstance(sig, SeqSignal) and sig.builder is self,
                f"output {name}[{i}] must belong to this builder",
            )
            self._output_map[f"{name}[{i}]"] = sig.node_id

    def build(self) -> dict[str, Any]:
        ir: dict[str, Any] = {
            "ir_version": self.ir_version,
            "module": self.module,
            "variant": self.variant,
            "params": dict(self.params),
            "inputs": list(self._inputs),
            "outputs": list(self._outputs),
            "state_regs": list(self._state_regs),
            "sram_ports": [],
            "reset_map": dict(self._reset_map),
            "comb_nodes": list(self._comb_nodes),
            "next_state_map": dict(self._next_state_map),
            "output_map": dict(self._output_map),
        }
        validate_seq_ir(ir)
        return ir


def write_seq_ir_json(path: Path, data: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2, allow_nan=False) + "\n", encoding="utf-8")


def read_seq_ir_json(path: Path) -> dict[str, Any]:
    data = json.loads(path.read_text(encoding="utf-8"))
    validate_seq_ir(data)
    return data


write_ir_json = write_seq_ir_json
read_ir_json = read_seq_ir_json
