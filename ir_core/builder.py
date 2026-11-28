"""Zero-dependency typed Hardware IR v0.2 builder, validator, and analyzer."""

from __future__ import annotations

from dataclasses import dataclass
import json
import math
from pathlib import Path
import re
from typing import Any, Iterable, Sequence

IR_VERSION = "0.2"
SUPPORTED_IR_VERSIONS = frozenset({"0.1", "0.2"})
VARIANTS = {
    "naive": "naive_linear",
    "opt": "opt_tree",
    "ff4": "opt_findfirst4",
}
VALID_VARIANT_VALUES = frozenset(VARIANTS.values())

SELECT_OPS = frozenset({"priority_chain", "balanced_select_tree"})
PREFIX_OPS = frozenset({"prefix_sum_chain", "prefix_sum_tree"})
ONEHOT_OPS = frozenset({"onehot_mux_chain", "onehot_select_tree"})
SHIFT_OPS = frozenset({"shl", "shr"})
MACRO_OPS = SELECT_OPS | PREFIX_OPS | ONEHOT_OPS | frozenset({"popcount_tree", "find_first4_tree"})
BINARY_WORD_OPS = frozenset({"bit_and", "bit_or", "bit_xor", "add", "sub"})

IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")


class IRValidationError(ValueError):
    """Raised when an IR document violates the Hardware IR v0.1/v0.2 contract."""


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise IRValidationError(message)


def _is_pow2(value: int) -> bool:
    return type(value) is int and value > 0 and (value & (value - 1)) == 0


def port_words(ports: Sequence[dict[str, Any]]):
    """Yield (expanded_port_key, bit_width) for every scalar or array element."""
    for item in ports:
        name = item["name"]
        if "array_len" in item:
            for i in range(item["array_len"]):
                yield f"{name}[{i}]", item["width"]
        else:
            yield name, item["width"]


def validate_ir(ir: dict[str, Any], *, allow_stateful: bool = False) -> None:
    """Validate a Hardware IR v0.1/v0.2 dictionary against docs/ir_spec.md."""
    _require(isinstance(ir, dict), "IR root must be a JSON object")
    _require(ir.get("ir_version") in SUPPORTED_IR_VERSIONS,
             f"unsupported IR version: {ir.get('ir_version')!r}")
    _require(ir.get("variant") in VALID_VARIANT_VALUES,
             f"unsupported IR variant: {ir.get('variant')!r}")
    _require(isinstance(ir.get("module"), str) and bool(IDENT_RE.fullmatch(ir["module"])),
             f"invalid module name: {ir.get('module')!r}")

    state_regs = ir.get("state_regs", [])
    sram_ports = ir.get("sram_ports", [])
    _require(isinstance(state_regs, list) and isinstance(sram_ports, list),
             "state_regs and sram_ports must be lists")
    if not allow_stateful:
        _require(not state_regs and not sram_ports, "kernel IR must be stateless")
    else:
        for reg in state_regs:
            _require(isinstance(reg, dict), "state_reg entry must be an object")
            _require(isinstance(reg.get("name"), str) and bool(IDENT_RE.fullmatch(reg["name"])),
                     f"invalid state_reg name: {reg.get('name')!r}")
            _require(type(reg.get("width")) is int and reg["width"] > 0,
                     f"invalid state_reg width: {reg!r}")
            if "array_len" in reg and reg["array_len"] is not None:
                _require(type(reg["array_len"]) is int and reg["array_len"] > 0,
                         f"invalid state_reg array_len: {reg!r}")
            if "write_ports" in reg and reg["write_ports"] is not None:
                _require(type(reg["write_ports"]) is int and reg["write_ports"] > 0,
                         f"invalid state_reg write_ports: {reg!r}")

    params = ir.get("params", {})
    _require(isinstance(params, dict), "params must be an object")
    for name, value in params.items():
        _require(type(value) is int and value > 0, f"invalid parameter {name}")

    ports: dict[str, dict[str, Any]] = {}
    for item in ir["inputs"] + ir["outputs"]:
        name = item["name"]
        _require(isinstance(name, str) and bool(IDENT_RE.fullmatch(name)), f"invalid port {name}")
        _require(name not in ports, f"duplicate port {name}")
        _require(type(item["width"]) is int and item["width"] > 0, f"bad width for {name}")
        if "array_len" in item:
            length = item["array_len"]
            _require(type(length) is int and length > 0, f"unbounded array {name}")
        ports[name] = item

    input_ports = {p["name"]: p for p in ir["inputs"]}
    widths: dict[str, int] = {}
    for node in ir["nodes"]:
        node_id, op, width = node["id"], node["op"], node["width"]
        _require(isinstance(node_id, str) and bool(IDENT_RE.fullmatch(node_id)),
                 f"invalid node id {node_id}")
        _require(node_id not in widths and node_id not in ports, f"duplicate name {node_id}")
        _require(type(width) is int and width > 0, f"invalid width at {node_id}")
        _require(all(dep in widths for dep in node["inputs"]),
                 f"{node_id} has an unknown, cyclic, or out-of-order dependency")
        args = [widths[dep] for dep in node["inputs"]]
        attrs = node.get("attrs", {})
        context = f"invalid operands or type for {node_id} ({op})"
        if op == "const":
            value = attrs.get("value")
            _require(not args and type(value) is int and 0 <= value < (1 << width), context)
        elif op == "input":
            source = input_ports.get(attrs.get("port"))
            _require(source is not None and not args and source["width"] == width, context)
            if "array_len" in source:
                index = attrs.get("index")
                _require(type(index) is int and 0 <= index < source["array_len"], context)
            else:
                _require("index" not in attrs, context)
        elif op in BINARY_WORD_OPS:
            _require(args == [width, width], context)
        elif op in SHIFT_OPS:
            _require(len(args) == 2 and args[0] == width and args[1] >= 1, context)
        elif op == "bit_not":
            _require(args == [width], context)
        elif op in {"lt", "eq"}:
            _require(width == 1 and len(args) == 2 and args[0] == args[1], context)
        elif op == "mux":
            _require(args == [1, width, width], context)
        elif op == "struct_rmw":
            struct_w = attrs.get("struct_width", width)
            field_w = attrs.get("field_width")
            field_off = attrs.get("field_offset", 0)
            wports = attrs.get("write_ports", 1)
            _require(
                type(struct_w) is int and struct_w == width
                and type(field_w) is int and 0 < field_w <= struct_w
                and type(field_off) is int and 0 <= field_off <= struct_w - field_w
                and type(wports) is int and wports >= 1
                and args == [struct_w, field_w],
                context,
            )
        elif op in ONEHOT_OPS:
            entries = attrs.get("entries")
            _require(type(entries) is int and entries >= 2, context)
            _require(len(args) == 2 * entries, context)
            _require(all(a == 1 for a in args[:entries]), context)
            _require(all(a == width for a in args[entries:]), context)
        elif op in MACRO_OPS:
            entries = attrs.get("entries")
            _require(_is_pow2(entries) and entries > 1, context)
            _require(len(args) == entries and all(arg == 1 for arg in args), context)
            if op in SELECT_OPS:
                result = attrs.get("result")
                _require(result in {"valid", "index"}, context)
                _require(width == (1 if result == "valid" else entries.bit_length() - 1), context)
            elif op == "find_first4_tree":
                _require(entries >= 4, context)
                result = attrs.get("result")
                slot = attrs.get("slot")
                _require(result in {"valid", "index"}, context)
                _require(type(slot) is int and 0 <= slot < 4, context)
                _require(width == (1 if result == "valid" else entries.bit_length() - 1), context)
            else:
                _require(width == entries.bit_length(), context)
                if op in PREFIX_OPS:
                    index = attrs.get("index")
                    _require(type(index) is int and 0 <= index < entries, context)
        else:
            raise IRValidationError(f"unsupported IR operation {op}")
        widths[node_id] = width

    outputs = dict(port_words(ir["outputs"]))
    raw_out = ir["output_map"]
    norm_out: dict[str, str] = {}
    for item in ir["outputs"]:
        pname = item["name"]
        if "array_len" in item:
            if pname in raw_out and isinstance(raw_out[pname], list):
                vals = raw_out[pname]
                _require(len(vals) == item["array_len"], f"wrong array length for output {pname}")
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
    _require(set(outputs) == set(norm_out), "output_map must drive each output word once")
    for name, width in outputs.items():
        node_id = norm_out[name]
        _require(widths.get(node_id) == width, f"invalid driver for {name}")


def analyze_realizability(ir: dict[str, Any], *, allow_stateful: bool = False) -> dict[str, Any]:
    """Validate IR and compute fast analytical FO4/delay realizability diagnostics."""
    validate_ir(ir, allow_stateful=allow_stateful)
    diagnostics = []
    for node in ir["nodes"]:
        op, attrs = node["op"], node.get("attrs", {})
        if op not in MACRO_OPS:
            continue
        n = attrs["entries"]
        log_n = math.log2(n)

        # Report one path per shared macro network.
        if op in SELECT_OPS and attrs["result"] != "index":
            continue
        if op in PREFIX_OPS and attrs["index"] != n - 1:
            continue
        if op == "find_first4_tree" and not (attrs["result"] == "index" and attrs["slot"] == 3):
            continue

        rewrite = None
        if op == "priority_chain":
            category, depth = "SERIAL_PRIORITY_CHAIN", 2.5 * n + 6
            rewrite = "balanced_select_tree"
        elif op == "balanced_select_tree":
            category, depth = "PARALLEL_PRIORITY_TREE", 4.5 * log_n + 6
        elif op == "prefix_sum_chain":
            category, depth = "SERIAL_PREFIX_CHAIN", 3.2 * n + 10
            rewrite = "find_first4_tree (for 4-way alloc) or prefix_sum_tree + popcount_tree"
        elif op == "prefix_sum_tree":
            category, depth = "PARALLEL_PREFIX_TREE", 6.5 * log_n + 12
        elif op == "find_first4_tree":
            category, depth = "PARALLEL_FINDFIRST4_TREE", 4.2 * log_n + 6
        elif op == "onehot_mux_chain":
            category, depth = "SERIAL_ONEHOT_IF_CHAIN", 2.0 * n + 4
            rewrite = "onehot_select_tree"
        elif op == "onehot_select_tree":
            category, depth = "PARALLEL_ONEHOT_TREE", 2.5 * log_n + 4
        else:
            category, depth = "PARALLEL_POPCOUNT_TREE", 3.2 * log_n + 6

        delay = depth * 0.014
        warning = rewrite is not None and delay > 0.50
        message = f"{n}-entry {op} estimates {delay:.3f} ns at 14 ps/FO4"
        if warning:
            message += f" and exceeds the 0.50 ns target. Rewrite to {rewrite}."
        else:
            message += "."
        diagnostics.append({
            "severity": "warning" if warning else "info",
            "node_id": node["id"],
            "class": category,
            "depth_est_fo4": round(depth, 6),
            "delay_est_ns": round(delay, 6),
            "message": message,
        })
    return {
        "bounded_arrays": True,
        "comb_loop_free": True,
        "port_conflict_free": True,
        "diagnostics": diagnostics,
    }


@dataclass(frozen=True)
class Signal:
    """Typed handle to an SSA node owned by an IRBuilder."""

    builder: "IRBuilder"
    node_id: str
    width: int

    def _same(self, other: "Signal") -> None:
        if not isinstance(other, Signal) or other.builder is not self.builder:
            raise IRValidationError("operands must belong to the same IRBuilder")

    def _bin(self, op: str, other: "Signal") -> "Signal":
        self._same(other)
        if self.width != other.width:
            raise IRValidationError(
                f"{op} width mismatch: {self.node_id}({self.width}b) vs {other.node_id}({other.width}b)"
            )
        return self.builder._add_node(op, self.width, (self.node_id, other.node_id))

    def __and__(self, other: "Signal") -> "Signal":
        return self._bin("bit_and", other)

    def __or__(self, other: "Signal") -> "Signal":
        return self._bin("bit_or", other)

    def __xor__(self, other: "Signal") -> "Signal":
        return self._bin("bit_xor", other)

    def __add__(self, other: "Signal") -> "Signal":
        return self._bin("add", other)

    def __sub__(self, other: "Signal") -> "Signal":
        return self._bin("sub", other)

    def __invert__(self) -> "Signal":
        return self.builder._add_node("bit_not", self.width, (self.node_id,))

    def __lshift__(self, shift_amt: "Signal") -> "Signal":
        self._same(shift_amt)
        return self.builder._add_node("shl", self.width, (self.node_id, shift_amt.node_id))

    def __rshift__(self, shift_amt: "Signal") -> "Signal":
        self._same(shift_amt)
        return self.builder._add_node("shr", self.width, (self.node_id, shift_amt.node_id))

    def eq(self, other: "Signal") -> "Signal":
        self._same(other)
        if self.width != other.width:
            raise IRValidationError(f"eq width mismatch: {self.width} vs {other.width}")
        return self.builder._add_node("eq", 1, (self.node_id, other.node_id))

    def lt(self, other: "Signal") -> "Signal":
        self._same(other)
        if self.width != other.width:
            raise IRValidationError(f"lt width mismatch: {self.width} vs {other.width}")
        return self.builder._add_node("lt", 1, (self.node_id, other.node_id))


@dataclass(frozen=True)
class Top4Signals:
    """Pure-boolean first-4 hit bundle emitted by IRBuilder.find_first4_tree."""

    valid: tuple[Signal, Signal, Signal, Signal]
    index: tuple[Signal, Signal, Signal, Signal]


class IRBuilder:
    """Ergonomic Python builder for typed Hardware IR v0.2 JSON documents."""

    def __init__(
        self,
        module: str,
        *,
        variant: str = "opt_findfirst4",
        params: dict[str, int] | None = None,
        ir_version: str = IR_VERSION,
    ) -> None:
        resolved_variant = VARIANTS.get(variant, variant)
        _require(resolved_variant in VALID_VARIANT_VALUES, f"unsupported variant {variant!r}")
        _require(ir_version in SUPPORTED_IR_VERSIONS, f"unsupported ir_version {ir_version!r}")
        self.module = module
        self.variant = resolved_variant
        self.ir_version = ir_version
        self.params: dict[str, int] = dict(params or {})
        self._inputs: list[dict[str, Any]] = []
        self._outputs: list[dict[str, Any]] = []
        self._state_regs: list[dict[str, Any]] = []
        self._sram_ports: list[dict[str, Any]] = []
        self._nodes: list[dict[str, Any]] = []
        self._output_map: dict[str, str] = {}
        self._constants: dict[tuple[int, int], Signal] = {}
        self._port_names: set[str] = set()

    def _add_node(self, op: str, width: int, inputs: Iterable[str] = (), **attrs: Any) -> Signal:
        node_id = f"n{len(self._nodes)}"
        self._nodes.append({
            "id": node_id,
            "op": op,
            "width": width,
            "inputs": list(inputs),
            "attrs": attrs,
        })
        return Signal(self, node_id, width)

    def _register_port(self, target: list[dict[str, Any]], name: str, width: int, array_len: int | None) -> None:
        _require(bool(IDENT_RE.fullmatch(name)), f"invalid port name {name!r}")
        _require(name not in self._port_names, f"duplicate port {name!r}")
        _require(type(width) is int and width > 0, f"invalid port width {width!r}")
        entry: dict[str, Any] = {"name": name, "width": width}
        if array_len is not None:
            _require(type(array_len) is int and array_len > 0, f"invalid array_len {array_len!r}")
            entry["array_len"] = array_len
        self._port_names.add(name)
        target.append(entry)

    def input(self, name: str, width: int, array_len: int | None = None) -> Signal | list[Signal]:
        self._register_port(self._inputs, name, width, array_len)
        if array_len is None:
            return self._add_node("input", width, port=name)
        return [self._add_node("input", width, port=name, index=i) for i in range(array_len)]

    def output(self, name: str, width: int, array_len: int | None = None) -> None:
        self._register_port(self._outputs, name, width, array_len)

    def state_reg(
        self,
        name: str,
        width: int,
        *,
        array_len: int | None = None,
        reset: bool = True,
        write_ports: int = 1,
    ) -> None:
        entry: dict[str, Any] = {
            "name": name,
            "width": width,
            "reset": reset,
            "write_ports": write_ports,
        }
        if array_len is not None:
            entry["array_len"] = array_len
        self._state_regs.append(entry)

    def const(self, width: int, value: int) -> Signal:
        _require(type(width) is int and width > 0, f"invalid const width {width!r}")
        _require(type(value) is int and 0 <= value < (1 << width),
                 f"const value {value} out of range for {width} bits")
        key = (width, value)
        if key not in self._constants:
            self._constants[key] = self._add_node("const", width, value=value)
        return self._constants[key]

    def mux(self, sel: Signal, when_true: Signal, when_false: Signal) -> Signal:
        _require(sel.builder is self and when_true.builder is self and when_false.builder is self,
                 "mux operands must belong to this builder")
        _require(sel.width == 1, f"mux select must be 1 bit, got {sel.width}")
        _require(when_true.width == when_false.width,
                 f"mux branch width mismatch: {when_true.width} vs {when_false.width}")
        return self._add_node("mux", when_true.width, (sel.node_id, when_true.node_id, when_false.node_id))

    def reduce_or(self, signals: Sequence[Signal]) -> Signal:
        _require(len(signals) > 0, "reduce_or requires at least one signal")
        level = list(signals)
        while len(level) > 1:
            nxt = []
            for i in range(0, len(level), 2):
                if i + 1 < len(level):
                    nxt.append(level[i] | level[i + 1])
                else:
                    nxt.append(level[i])
            level = nxt
        return level[0]

    def _check_bit_vec(self, bits: Sequence[Signal], *, min_entries: int = 2) -> list[str]:
        n = len(bits)
        _require(_is_pow2(n) and n >= min_entries,
                 f"expected power-of-two bit vector of length >= {min_entries}, got {n}")
        for sig in bits:
            _require(sig.builder is self and sig.width == 1, "expected 1-bit signals from this builder")
        return [sig.node_id for sig in bits]

    def priority_chain(self, bits: Sequence[Signal]) -> tuple[Signal, Signal]:
        ids = self._check_bit_vec(bits)
        n = len(ids)
        idx_w = n.bit_length() - 1
        valid = self._add_node("priority_chain", 1, ids, result="valid", entries=n, loop_bound=n)
        idx = self._add_node("priority_chain", idx_w, ids, result="index", entries=n, loop_bound=n)
        return valid, idx

    def balanced_select_tree(self, bits: Sequence[Signal]) -> tuple[Signal, Signal]:
        ids = self._check_bit_vec(bits)
        n = len(ids)
        idx_w = n.bit_length() - 1
        valid = self._add_node("balanced_select_tree", 1, ids, result="valid", entries=n, loop_bound=n)
        idx = self._add_node("balanced_select_tree", idx_w, ids, result="index", entries=n, loop_bound=n)
        return valid, idx

    def prefix_sum_chain(self, bits: Sequence[Signal]) -> list[Signal]:
        ids = self._check_bit_vec(bits)
        n = len(ids)
        count_w = n.bit_length()
        return [
            self._add_node("prefix_sum_chain", count_w, ids, index=i, entries=n, loop_bound=n)
            for i in range(n)
        ]

    def prefix_sum_tree(self, bits: Sequence[Signal]) -> list[Signal]:
        ids = self._check_bit_vec(bits)
        n = len(ids)
        count_w = n.bit_length()
        return [
            self._add_node("prefix_sum_tree", count_w, ids, index=i, entries=n, loop_bound=n)
            for i in range(n)
        ]

    def popcount_tree(self, bits: Sequence[Signal]) -> Signal:
        ids = self._check_bit_vec(bits)
        n = len(ids)
        return self._add_node("popcount_tree", n.bit_length(), ids, entries=n, loop_bound=n)

    def find_first4_tree(self, bits: Sequence[Signal]) -> Top4Signals:
        """Pure-boolean balanced Top4 tree (0 arithmetic adders)."""
        ids = self._check_bit_vec(bits, min_entries=4)
        n = len(ids)
        idx_w = n.bit_length() - 1
        valids = tuple(
            self._add_node("find_first4_tree", 1, ids, result="valid", slot=s, entries=n)
            for s in range(4)
        )
        indices = tuple(
            self._add_node("find_first4_tree", idx_w, ids, result="index", slot=s, entries=n)
            for s in range(4)
        )
        return Top4Signals(valid=valids, index=indices)  # type: ignore[arg-type]

    def onehot_mux_chain(self, oh_flags: Sequence[Signal], data: Sequence[Signal]) -> Signal:
        return self._onehot_op("onehot_mux_chain", oh_flags, data)

    def onehot_select_tree(self, oh_flags: Sequence[Signal], data: Sequence[Signal]) -> Signal:
        return self._onehot_op("onehot_select_tree", oh_flags, data)

    def _onehot_op(self, op: str, oh_flags: Sequence[Signal], data: Sequence[Signal]) -> Signal:
        n = len(oh_flags)
        _require(n >= 2 and len(data) == n, f"{op} requires equal-length flag/data sequences (len >= 2)")
        w = data[0].width
        for f in oh_flags:
            _require(f.builder is self and f.width == 1, f"{op} flags must be 1-bit signals")
        for d in data:
            _require(d.builder is self and d.width == w, f"{op} data words must have equal width")
        ids = [f.node_id for f in oh_flags] + [d.node_id for d in data]
        return self._add_node(op, w, ids, entries=n)

    def struct_rmw(
        self,
        old_struct: Signal,
        new_field: Signal,
        *,
        write_ports: int = 1,
        field_offset: int = 0,
    ) -> Signal:
        _require(old_struct.builder is self and new_field.builder is self,
                 "struct_rmw operands must belong to this builder")
        return self._add_node(
            "struct_rmw",
            old_struct.width,
            (old_struct.node_id, new_field.node_id),
            struct_width=old_struct.width,
            field_width=new_field.width,
            field_offset=field_offset,
            write_ports=write_ports,
        )

    def bind_output(self, name: str, value: Signal | Sequence[Signal]) -> None:
        if isinstance(value, Signal):
            _require(value.builder is self, "output signal must belong to this builder")
            self._output_map[name] = value.node_id
            return
        for i, sig in enumerate(value):
            _require(isinstance(sig, Signal) and sig.builder is self,
                     f"output {name}[{i}] must be a Signal from this builder")
            self._output_map[f"{name}[{i}]"] = sig.node_id

    def build(self, *, allow_stateful: bool = False) -> dict[str, Any]:
        ir: dict[str, Any] = {
            "ir_version": self.ir_version,
            "module": self.module,
            "variant": self.variant,
            "params": dict(self.params),
            "inputs": list(self._inputs),
            "outputs": list(self._outputs),
            "state_regs": list(self._state_regs),
            "sram_ports": list(self._sram_ports),
            "nodes": list(self._nodes),
            "output_map": dict(self._output_map),
        }
        ir["realizability"] = analyze_realizability(ir, allow_stateful=allow_stateful)
        return ir


def write_ir_json(path: Path, data: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2, allow_nan=False) + "\n", encoding="utf-8")


def read_ir_json(path: Path) -> dict[str, Any]:
    return json.loads(path.read_text(encoding="utf-8"))
