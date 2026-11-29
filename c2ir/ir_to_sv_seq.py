#!/usr/bin/env python3
"""Deterministic SystemVerilog emitter for Stateful & Combinational Hardware IR v0.3.

Supports:
  - Combinational IR (`state_regs == []`)
  - Stateful IR (`state_regs != []`): emits synchronous active-high `rst` flops
    loading exact `reset_map` constants and updating from `next_state_map`, with
    ZERO `(* keep *)` attributes so downstream synthesis/TV sees clean RTL.
  - Controlled fault-injection modes (`--inject-bug`) for Fault 2 TCB testing:
      * `lsb_flip`: flips 1 LSB of the first state register next-state driver
      * `reset_corrupt`: flips 1 bit in the first state register reset constant
      * `out_lsb_flip`: flips 1 LSB of the first output driver
"""

from __future__ import annotations

import argparse
from pathlib import Path
import sys
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from ir_core.seq import (  # noqa: E402
    ONEHOT_OPS,
    PREFIX_OPS,
    SELECT_OPS,
    expand_words,
    get_comb_nodes,
    is_stateful_ir,
    read_seq_ir_json,
    validate_seq_ir,
)

DEFAULT_IR_DIR = ROOT / "out" / "ir_v03"
DEFAULT_SV_DIR = ROOT / "out" / "sv_v03"

BINARY_SV_OPS = {
    "bit_and": "&",
    "bit_or": "|",
    "bit_xor": "^",
    "add": "+",
    "sub": "-",
    "lt": "<",
    "eq": "==",
    "shl": "<<",
    "shr": ">>",
}


def _vec(width: int) -> str:
    return "" if width == 1 else f"[{width - 1}:0] "


def _lit(width: int, value: int) -> str:
    return f"{width}'d{value}"


def _port_decl(direction: str, port: dict[str, Any]) -> str:
    width = port["width"] * port.get("array_len", 1)
    return f"{direction} wire {_vec(width)}{port['name']}"


def _port_ref(port: dict[str, Any], index: int | None = None) -> str:
    name, width = port["name"], port["width"]
    if index is None:
        return name
    if width == 1:
        return name if port["array_len"] == 1 else f"{name}[{index}]"
    return f"{name}[{index * width} +: {width}]"


def _reg_sv_name(name: str, index: int | None = None) -> str:
    return f"{name}_q" if index is None else f"{name}_{index}_q"


class SeqSVEmitter:
    """Deterministic Hardware IR v0.3 -> synthesizable SystemVerilog emitter."""

    def __init__(
        self,
        ir: dict[str, Any],
        module_name: str | None = None,
        *,
        inject_bug: str | None = None,
    ) -> None:
        validate_seq_ir(ir)
        self.ir = ir
        self.module_name = module_name or ir["module"]
        self.inject_bug = inject_bug
        self.inputs = {p["name"]: p for p in ir["inputs"]}
        self.nodes = get_comb_nodes(ir)
        self.node_widths = {n["id"]: n["width"] for n in self.nodes}
        self.nets: list[str] = []
        self.macros: dict[Any, Any] = {}
        self.used_names: set[str] = (
            {"clk", "rst"}
            | {p["name"] for p in ir["inputs"] + ir["outputs"]}
            | {n["id"] for n in self.nodes}
        )
        for _, _, item, idx in expand_words(ir.get("state_regs", [])):
            self.used_names.add(_reg_sv_name(item["name"], idx))

    def _wire(self, name: str, width: int, expr: str) -> str:
        self.nets.append(f"    wire {_vec(width)}{name} = {expr};")
        return name

    def _fresh_wire(self, base: str, width: int, expr: str) -> str:
        cand = base
        k = 0
        while cand in self.used_names:
            k += 1
            cand = f"{base}_{k}"
        self.used_names.add(cand)
        return self._wire(cand, width, expr)

    def _priority_chain(self, name: str, bits: list[str], iw: int) -> dict[str, str]:
        valid = "1'b0"
        index = _lit(iw, 0)
        for i in reversed(range(len(bits))):
            b = bits[i]
            index = self._fresh_wire(f"{name}_idx_{i}", iw, f"{b} ? {_lit(iw, i)} : {index}")
            valid = self._fresh_wire(f"{name}_v_{i}", 1, f"{b} | {valid}")
        return {"valid": valid, "index": index}

    def _select_tree(self, name: str, bits: list[str], iw: int) -> dict[str, str]:
        level = list(zip(bits, (_lit(iw, i) for i in range(len(bits)))))
        for stage in range(1, len(bits).bit_length()):
            nxt = []
            for i in range(0, len(level), 2):
                lv, li = level[i]
                rv, ri = level[i + 1]
                base = f"{name}_l{stage}_{i // 2}"
                v = self._fresh_wire(f"{base}_v", 1, f"{lv} | {rv}")
                idx = self._fresh_wire(f"{base}_i", iw, f"{lv} ? {li} : {ri}")
                nxt.append((v, idx))
            level = nxt
        v, idx = level[0]
        return {"valid": v, "index": f"{v} ? {idx} : {_lit(iw, 0)}"}

    def _prefix(self, name: str, bits: list[str], width: int, serial: bool) -> list[str]:
        ext = [f"{{{width - 1}'d0, {b}}}" for b in bits]
        if serial:
            words = [ext[0]]
            for i in range(1, len(bits)):
                words.append(self._fresh_wire(f"{name}_pfx_{i}", width, f"{words[-1]} + {ext[i]}"))
            return words
        words = ext
        for stage in range(len(bits).bit_length() - 1):
            stride = 1 << stage
            words = words[:stride] + [
                self._fresh_wire(f"{name}_pfx_l{stage + 1}_{i}", width, f"{words[i]} + {words[i - stride]}")
                for i in range(stride, len(words))
            ]
        return words

    def _popcount(self, name: str, bits: list[str], width: int) -> str:
        level = list(bits)
        w = 1
        while len(level) > 1:
            nw = w + 1
            nxt = []
            for i in range(0, len(level), 2):
                nxt.append(
                    self._fresh_wire(
                        f"{name}_pop_l{w}_{i // 2}",
                        nw,
                        f"{{1'b0, {level[i]}}} + {{1'b0, {level[i + 1]}}}",
                    )
                )
            level = nxt
            w = nw
        assert w == width
        return level[0]

    def _find_first4_tree(self, name: str, bits: list[str], iw: int) -> dict[str, list[str]]:
        n = len(bits)
        assert n >= 4 and (n & (n - 1)) == 0
        level1 = []
        for j in range(0, n, 2):
            a, b = bits[j], bits[j + 1]
            base = f"{name}_ff4_l1_{j // 2}"
            v0 = self._fresh_wire(f"{base}_v0", 1, f"{a} | {b}")
            v1 = self._fresh_wire(f"{base}_v1", 1, f"{a} & {b}")
            i0 = self._fresh_wire(f"{base}_i0", iw, f"{a} ? {_lit(iw, j)} : {_lit(iw, j + 1)}")
            i1 = _lit(iw, j + 1)
            level1.append((v0, v1, i0, i1))

        level = []
        for j in range(0, len(level1), 2):
            lv0, lv1, li0, li1 = level1[j]
            rv0, rv1, ri0, ri1 = level1[j + 1]
            base = f"{name}_ff4_l2_{j // 2}"
            v0 = self._fresh_wire(f"{base}_v0", 1, f"{lv0} | {rv0}")
            v1 = self._fresh_wire(f"{base}_v1", 1, f"{lv1} | ({lv0} & {rv0}) | {rv1}")
            v2 = self._fresh_wire(f"{base}_v2", 1, f"({lv1} & {rv0}) | ({lv0} & {rv1})")
            v3 = self._fresh_wire(f"{base}_v3", 1, f"{lv1} & {rv1}")
            i0 = self._fresh_wire(f"{base}_i0", iw, f"{lv0} ? {li0} : {ri0}")
            i1 = self._fresh_wire(f"{base}_i1", iw, f"{lv1} ? {li1} : ({lv0} ? {ri0} : {ri1})")
            i2 = self._fresh_wire(f"{base}_i2", iw, f"{lv1} ? {ri0} : {ri1}")
            i3 = ri1
            level.append(((v0, v1, v2, v3), (i0, i1, i2, i3)))

        stage = 3
        while len(level) > 1:
            nxt = []
            for j in range(0, len(level), 2):
                (lv0, lv1, lv2, lv3), (li0, li1, li2, li3) = level[j]
                (rv0, rv1, rv2, rv3), (ri0, ri1, ri2, ri3) = level[j + 1]
                base = f"{name}_ff4_l{stage}_{j // 2}"
                v0 = self._fresh_wire(f"{base}_v0", 1, f"{lv0} | {rv0}")
                v1 = self._fresh_wire(f"{base}_v1", 1, f"{lv1} | ({lv0} & {rv0}) | {rv1}")
                v2 = self._fresh_wire(f"{base}_v2", 1, f"{lv2} | ({lv1} & {rv0}) | ({lv0} & {rv1}) | {rv2}")
                v3 = self._fresh_wire(
                    f"{base}_v3",
                    1,
                    f"{lv3} | ({lv2} & {rv0}) | ({lv1} & {rv1}) | ({lv0} & {rv2}) | {rv3}",
                )
                i0 = self._fresh_wire(f"{base}_i0", iw, f"{lv0} ? {li0} : {ri0}")
                i1 = self._fresh_wire(f"{base}_i1", iw, f"{lv1} ? {li1} : ({lv0} ? {ri0} : {ri1})")
                i2 = self._fresh_wire(
                    f"{base}_i2",
                    iw,
                    f"{lv2} ? {li2} : ({lv1} ? {ri0} : ({lv0} ? {ri1} : {ri2}))",
                )
                i3 = self._fresh_wire(
                    f"{base}_i3",
                    iw,
                    f"{lv3} ? {li3} : ({lv2} ? {ri0} : ({lv1} ? {ri1} : ({lv0} ? {ri2} : {ri3})))",
                )
                nxt.append(((v0, v1, v2, v3), (i0, i1, i2, i3)))
            level = nxt
            stage += 1
        valids, indices = level[0]
        return {"valid": list(valids), "index": list(indices)}

    def _onehot_select(self, name: str, flags: list[str], data: list[str], width: int, *, tree: bool) -> str:
        if not tree:
            acc = _lit(width, 0)
            for i in reversed(range(len(flags))):
                acc = self._fresh_wire(f"{name}_ohc_{i}", width, f"{flags[i]} ? {data[i]} : {acc}")
            return acc
        masked = [
            self._fresh_wire(f"{name}_ohm_{i}", width, f"{{{width}{{{flags[i]}}}}} & {data[i]}")
            for i in range(len(flags))
        ]
        stage = 0
        while len(masked) > 1:
            nxt = []
            for i in range(0, len(masked), 2):
                if i + 1 < len(masked):
                    nxt.append(
                        self._fresh_wire(
                            f"{name}_ohl{stage}_{i // 2}",
                            width,
                            f"{masked[i]} | {masked[i + 1]}",
                        )
                    )
                else:
                    nxt.append(masked[i])
            masked = nxt
            stage += 1
        return masked[0]

    def _expr(self, node: dict[str, Any]) -> str:
        op, args, attrs = node["op"], node["inputs"], node.get("attrs", {})
        name, width = node["id"], node["width"]
        if op == "const":
            return _lit(width, attrs["value"])
        if op == "input":
            return _port_ref(self.inputs[attrs["port"]], attrs.get("index"))
        if op == "state_read":
            return _reg_sv_name(attrs["reg"], attrs.get("index"))
        if op in BINARY_SV_OPS:
            return f"{args[0]} {BINARY_SV_OPS[op]} {args[1]}"
        if op == "bit_not":
            return f"~{args[0]}"
        if op == "mux":
            return f"{args[0]} ? {args[1]} : {args[2]}"
        if op == "zext":
            src_w = self.node_widths[args[0]]
            if width == src_w:
                return args[0]
            return f"{{{width - src_w}'d0, {args[0]}}}"
        if op == "trunc":
            lo = attrs.get("lo", 0)
            if width == 1:
                return f"{args[0]}[{lo}]"
            return f"{args[0]}[{lo + width - 1}:{lo}]"
        if op in ONEHOT_OPS:
            entries = attrs["entries"]
            return self._onehot_select(
                name,
                args[:entries],
                args[entries:],
                width,
                tree=(op == "onehot_select_tree"),
            )
        if op in SELECT_OPS:
            key = (op, tuple(args))
            if key not in self.macros:
                fn = self._priority_chain if op == "priority_chain" else self._select_tree
                self.macros[key] = fn(name, args, len(args).bit_length() - 1)
            return self.macros[key][attrs["result"]]
        if op in PREFIX_OPS:
            key = (op, width, tuple(args))
            if key not in self.macros:
                self.macros[key] = self._prefix(name, args, width, op == "prefix_sum_chain")
            return self.macros[key][attrs["index"]]
        if op == "find_first4_tree":
            key = ("find_first4_tree", tuple(args))
            if key not in self.macros:
                self.macros[key] = self._find_first4_tree(name, args, len(args).bit_length() - 1)
            return self.macros[key][attrs["result"]][attrs["slot"]]
        if op == "popcount_tree":
            return self._popcount(name, args, width)
        raise ValueError(f"unsupported op {op!r}")

    def emit(self) -> str:
        stateful = is_stateful_ir(self.ir)
        decls: list[str] = []
        if stateful:
            decls.append("input wire clk")
            decls.append("input wire rst")
        decls += [_port_decl("input", p) for p in self.ir["inputs"]]
        decls += [_port_decl("output", p) for p in self.ir["outputs"]]

        reg_decls: list[str] = []
        reg_entries = list(expand_words(self.ir.get("state_regs", [])))
        for _, w, item, idx in reg_entries:
            rname = _reg_sv_name(item["name"], idx)
            reg_decls.append(f"    reg {_vec(w)}{rname};")

        for node in self.nodes:
            self._wire(node["id"], node["width"], self._expr(node))

        # Sequential always_ff block if stateful
        ff_lines: list[str] = []
        if stateful:
            reset_map = self.ir["reset_map"]
            next_map = self.ir["next_state_map"]
            ff_lines.append("    always_ff @(posedge clk) begin")
            ff_lines.append("        if (rst) begin")
            for idx_i, (key, w, item, idx) in enumerate(reg_entries):
                rname = _reg_sv_name(item["name"], idx)
                rval = reset_map[key]
                if self.inject_bug == "reset_corrupt" and idx_i == 0:
                    # Fault 2a: 1-bit reset corruption in emitted SV (IR stays untouched).
                    rval = rval ^ 1
                ff_lines.append(f"            {rname} <= {_lit(w, rval)};")
            ff_lines.append("        end else begin")
            for idx_i, (key, w, item, idx) in enumerate(reg_entries):
                rname = _reg_sv_name(item["name"], idx)
                drv = next_map[key]
                if self.inject_bug == "lsb_flip" and idx_i == 0:
                    # Fault 2b: subtle 1-bit LSB flip on first next-state driver.
                    drv = f"({drv} ^ {_lit(w, 1)})"
                ff_lines.append(f"            {rname} <= {drv};")
            ff_lines.append("        end")
            ff_lines.append("    end")

        assigns: list[str] = []
        out_map = self.ir["output_map"]
        first_out_bugged = False
        for item in self.ir["outputs"]:
            if "array_len" in item and item["array_len"] is not None:
                if item["name"] in out_map and isinstance(out_map[item["name"]], list):
                    drivers = out_map[item["name"]]
                else:
                    drivers = [out_map[f"{item['name']}[{i}]"] for i in range(item["array_len"])]
                for i, drv in enumerate(drivers):
                    if self.inject_bug == "out_lsb_flip" and not first_out_bugged:
                        drv = f"({drv} ^ {_lit(item['width'], 1)})"
                        first_out_bugged = True
                    assigns.append(f"    assign {_port_ref(item, i)} = {drv};")
            else:
                key = item["name"]
                drv = out_map[key]
                if self.inject_bug == "out_lsb_flip" and not first_out_bugged:
                    drv = f"({drv} ^ {_lit(item['width'], 1)})"
                    first_out_bugged = True
                assigns.append(f"    assign {key} = {drv};")

        bug_comment = f" [FAULT_INJECTED={self.inject_bug}]" if self.inject_bug else ""
        parts = [
            f"// Generated mechanically from Hardware IR v{self.ir['ir_version']} ({self.ir['module']}){bug_comment}.",
            f"module {self.module_name} (\n    " + ",\n    ".join(decls) + "\n);",
        ]
        if reg_decls:
            parts.append("\n".join(reg_decls))
        parts.append("\n".join(self.nets))
        if ff_lines:
            parts.append("\n".join(ff_lines))
        parts.append("\n".join(assigns))
        parts.append("endmodule\n")
        return "\n\n".join(parts)


def emit_sv_file(
    ir_path: Path,
    sv_path: Path,
    *,
    module_name: str | None = None,
    inject_bug: str | None = None,
) -> Path:
    ir = read_seq_ir_json(ir_path)
    sv_text = SeqSVEmitter(ir, module_name=module_name, inject_bug=inject_bug).emit()
    sv_path.parent.mkdir(parents=True, exist_ok=True)
    sv_path.write_text(sv_text, encoding="utf-8")
    return sv_path


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ir-dir", type=Path, default=DEFAULT_IR_DIR)
    parser.add_argument("--sv-dir", type=Path, default=DEFAULT_SV_DIR)
    parser.add_argument("--ir", type=Path, help="emit a single IR JSON file")
    parser.add_argument("--sv", type=Path, help="output SV path when using --ir")
    parser.add_argument("--top", help="module name override when using --ir")
    parser.add_argument("--inject-bug", choices=("lsb_flip", "reset_corrupt", "out_lsb_flip"))
    args = parser.parse_args()

    if args.ir:
        out = args.sv or (args.sv_dir / f"{args.ir.name.removesuffix('.ir.json')}.sv")
        emit_sv_file(args.ir, out, module_name=args.top, inject_bug=args.inject_bug)
        print(f"[SV-v0.3] Emitted {out}")
        return 0

    ir_files = sorted(args.ir_dir.glob("*.ir.json"))
    if not ir_files:
        print(f"[SV-v0.3] ERROR: no *.ir.json files found in {args.ir_dir}", file=sys.stderr)
        return 1

    args.sv_dir.mkdir(parents=True, exist_ok=True)
    for ir_path in ir_files:
        stem = ir_path.name.removesuffix(".ir.json")
        emit_sv_file(ir_path, args.sv_dir / f"{stem}.sv")
    print(f"[SV-v0.3] Emitted {len(ir_files)} SystemVerilog files into {args.sv_dir}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
