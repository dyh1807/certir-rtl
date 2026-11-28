#!/usr/bin/env python3
"""Emit packed-port SystemVerilog for v0.1/v0.2 Hardware IR and trace wrappers."""

import argparse
import json
from pathlib import Path

from parse_c_to_ir import (
    ALL_VARIANTS, DEFAULT_IR, MODULES, ONEHOT_OPS, PREFIX_OPS, ROOT, SELECT_OPS,
    SHIFT_OPS, SIZES, VARIANTS, require, validate,
)
from rewrite_ir import structural_ir

DEFAULT_SV = ROOT / "out" / "sv"
OPERATORS = {
    "bit_and": "&", "bit_or": "|", "bit_xor": "^", "add": "+", "sub": "-",
    "lt": "<", "eq": "==", "shl": "<<", "shr": ">>",
}


def vector(width):
    return "" if width == 1 else f"[{width - 1}:0] "


def literal(width, value):
    return f"{width}'d{value}"


def port_decl(direction, port):
    width = port["width"] * port.get("array_len", 1)
    return f"{direction} wire {vector(width)}{port['name']}"


def port_ref(port, index=None):
    name, width = port["name"], port["width"]
    if index is None:
        return name
    if width == 1:
        return name if port["array_len"] == 1 else f"{name}[{index}]"
    return f"{name}[{index * width} +: {width}]"


class Emitter:
    def __init__(self, ir, module_name):
        self.ir = ir
        self.module_name = module_name
        self.inputs = {item["name"]: item for item in ir["inputs"]}
        self.nets = []
        self.macros = {}
        self.used_names = (
            {item["name"] for item in ir["inputs"] + ir["outputs"]}
            | {node["id"] for node in ir["nodes"]}
        )

    def wire(self, name, width, expression, keep=False):
        attribute = "(* keep *) " if keep else ""
        self.nets.append(f"    {attribute}wire {vector(width)}{name} = {expression};")
        return name

    def _fresh_wire(self, name, width, expression, *, keep):
        unique = name
        suffix = 0
        while unique in self.used_names:
            suffix += 1
            unique = f"{name}_{suffix}"
        self.used_names.add(unique)
        return self.wire(unique, width, expression, keep=keep)

    def intermediate(self, name, width, expression):
        return self._fresh_wire(name, width, expression, keep=True)

    def temp_wire(self, name, width, expression):
        return self._fresh_wire(name, width, expression, keep=False)

    def priority_chain(self, name, bits, idx_width):
        valid = "1'b0"
        index = literal(idx_width, 0)
        for i in reversed(range(len(bits))):
            bit = bits[i]
            index = self.intermediate(
                f"{name}_idx_{i}", idx_width, f"{bit} ? {literal(idx_width, i)} : {index}",
            )
            valid = self.intermediate(f"{name}_v_{i}", 1, f"{bit} | {valid}")
        return {"valid": valid, "index": index}

    def select_tree(self, name, bits, idx_width):
        level = list(zip(bits, (literal(idx_width, i) for i in range(len(bits)))))
        for stage in range(1, len(bits).bit_length()):
            parents = []
            for i in range(0, len(level), 2):
                left_valid, left_index = level[i]
                right_valid, right_index = level[i + 1]
                base = f"{name}_l{stage}_{i // 2}"
                valid = self.intermediate(f"{base}_v", 1, f"{left_valid} | {right_valid}")
                index = self.intermediate(
                    f"{base}_idx", idx_width, f"{left_valid} ? {left_index} : {right_index}",
                )
                parents.append((valid, index))
            level = parents
        valid, index = level[0]
        return {"valid": valid, "index": f"{valid} ? {index} : {literal(idx_width, 0)}"}

    def prefix(self, name, bits, width, serial):
        extended = ["{" + f"{width - 1}'d0, {bit}" + "}" for bit in bits]
        if serial:
            words = [extended[0]]
            for i in range(1, len(bits)):
                words.append(self.intermediate(
                    f"{name}_pfx_{i}", width, f"{words[-1]} + {extended[i]}",
                ))
            return words

        words = extended
        for stage in range(len(bits).bit_length() - 1):
            stride = 1 << stage
            words = words[:stride] + [
                self.intermediate(
                    f"{name}_pfx_l{stage + 1}_{i}", width,
                    f"{words[i]} + {words[i - stride]}",
                )
                for i in range(stride, len(words))
            ]
        return words

    def popcount(self, name, bits, width):
        level = list(bits)
        word_width = 1
        while len(level) > 1:
            new_width = word_width + 1
            parents = []
            for i in range(0, len(level), 2):
                left = "{1'b0, " + level[i] + "}"
                right = "{1'b0, " + level[i + 1] + "}"
                parents.append(self.intermediate(
                    f"{name}_sum_l{word_width}_{i // 2}", new_width, f"{left} + {right}",
                ))
            level = parents
            word_width = new_width
        require(word_width == width, "popcount result width does not match its tree")
        return level[0]

    def find_first4_tree(self, name, bits, idx_width):
        """Pure-boolean balanced binary-merge Top4 tree (0 arithmetic adders).

        Exact hardware lowering of ContractRefinement.lean::evalTree (buildTree 0 mask):
          - Level 1 (pairs): max 2 hits -> (v0, v1, i0, i1=const)
          - Level 2 (quads): max 4 hits -> (v0..v3, i0..i3)
          - Level >= 3: thermometer-encoded boolean merge4(l, r)
        """
        n = len(bits)
        require(n >= 4 and (n & (n - 1)) == 0, "find_first4_tree requires power-of-two N >= 4")

        # Level 1: merge pairs of leaves (each pair has at most 2 set bits).
        level1 = []
        for j in range(0, n, 2):
            a, b = bits[j], bits[j + 1]
            base = f"{name}_ff4_l1_{j // 2}"
            v0 = self.temp_wire(f"{base}_v0", 1, f"{a} | {b}")
            v1 = self.temp_wire(f"{base}_v1", 1, f"{a} & {b}")
            i0 = self.temp_wire(f"{base}_i0", idx_width,
                                f"{a} ? {literal(idx_width, j)} : {literal(idx_width, j + 1)}")
            i1 = literal(idx_width, j + 1)
            level1.append((v0, v1, i0, i1))

        # Level 2: merge pairs of level-1 nodes (each quad has at most 4 set bits).
        level = []
        for j in range(0, len(level1), 2):
            lv0, lv1, li0, li1 = level1[j]
            rv0, rv1, ri0, ri1 = level1[j + 1]
            base = f"{name}_ff4_l2_{j // 2}"
            v0 = self.temp_wire(f"{base}_v0", 1, f"{lv0} | {rv0}")
            v1 = self.temp_wire(f"{base}_v1", 1, f"{lv1} | ({lv0} & {rv0}) | {rv1}")
            v2 = self.temp_wire(f"{base}_v2", 1, f"({lv1} & {rv0}) | ({lv0} & {rv1})")
            v3 = self.temp_wire(f"{base}_v3", 1, f"{lv1} & {rv1}")
            i0 = self.temp_wire(f"{base}_i0", idx_width, f"{lv0} ? {li0} : {ri0}")
            i1 = self.temp_wire(f"{base}_i1", idx_width,
                                f"{lv1} ? {li1} : ({lv0} ? {ri0} : {ri1})")
            i2 = self.temp_wire(f"{base}_i2", idx_width, f"{lv1} ? {ri0} : {ri1}")
            i3 = ri1
            level.append(((v0, v1, v2, v3), (i0, i1, i2, i3)))

        # Levels >= 3: general 4-slot thermometer merge4(l, r).
        stage = 3
        while len(level) > 1:
            parents = []
            for j in range(0, len(level), 2):
                (lv0, lv1, lv2, lv3), (li0, li1, li2, li3) = level[j]
                (rv0, rv1, rv2, rv3), (ri0, ri1, ri2, ri3) = level[j + 1]
                base = f"{name}_ff4_l{stage}_{j // 2}"
                v0 = self.temp_wire(f"{base}_v0", 1, f"{lv0} | {rv0}")
                v1 = self.temp_wire(f"{base}_v1", 1, f"{lv1} | ({lv0} & {rv0}) | {rv1}")
                v2 = self.temp_wire(
                    f"{base}_v2", 1,
                    f"{lv2} | ({lv1} & {rv0}) | ({lv0} & {rv1}) | {rv2}",
                )
                v3 = self.temp_wire(
                    f"{base}_v3", 1,
                    f"{lv3} | ({lv2} & {rv0}) | ({lv1} & {rv1}) | ({lv0} & {rv2}) | {rv3}",
                )
                i0 = self.temp_wire(f"{base}_i0", idx_width, f"{lv0} ? {li0} : {ri0}")
                i1 = self.temp_wire(
                    f"{base}_i1", idx_width,
                    f"{lv1} ? {li1} : ({lv0} ? {ri0} : {ri1})",
                )
                i2 = self.temp_wire(
                    f"{base}_i2", idx_width,
                    f"{lv2} ? {li2} : ({lv1} ? {ri0} : ({lv0} ? {ri1} : {ri2}))",
                )
                i3 = self.temp_wire(
                    f"{base}_i3", idx_width,
                    f"{lv3} ? {li3} : ({lv2} ? {ri0} : ({lv1} ? {ri1} : ({lv0} ? {ri2} : {ri3})))",
                )
                parents.append(((v0, v1, v2, v3), (i0, i1, i2, i3)))
            level = parents
            stage += 1

        valids, indices = level[0]
        return {"valid": list(valids), "index": list(indices)}

    def onehot_select(self, name, flags, data, width, *, tree):
        if not tree:
            acc = literal(width, 0)
            for i in reversed(range(len(flags))):
                acc = self.intermediate(
                    f"{name}_oh_chain_{i}", width, f"{flags[i]} ? {data[i]} : {acc}",
                )
            return acc
        masked = [
            self.temp_wire(f"{name}_oh_m_{i}", width, f"{{{width}{{{flags[i]}}}}} & {data[i]}")
            for i in range(len(flags))
        ]
        stage = 0
        while len(masked) > 1:
            nxt = []
            for i in range(0, len(masked), 2):
                if i + 1 < len(masked):
                    nxt.append(self.temp_wire(
                        f"{name}_oh_l{stage}_{i // 2}", width, f"{masked[i]} | {masked[i + 1]}",
                    ))
                else:
                    nxt.append(masked[i])
            masked = nxt
            stage += 1
        return masked[0]

    def expression(self, node):
        op, args, attrs = node["op"], node["inputs"], node["attrs"]
        name, width = node["id"], node["width"]
        if op == "const":
            return literal(width, attrs["value"])
        if op == "input":
            return port_ref(self.inputs[attrs["port"]], attrs.get("index"))
        if op in OPERATORS:
            return f"{args[0]} {OPERATORS[op]} {args[1]}"
        if op == "bit_not":
            return f"~{args[0]}"
        if op == "mux":
            return f"{args[0]} ? {args[1]} : {args[2]}"
        if op == "struct_rmw":
            struct_w = attrs.get("struct_width", width)
            field_w = attrs["field_width"]
            off = attrs.get("field_offset", 0)
            hi = off + field_w
            parts = []
            if hi < struct_w:
                parts.append(f"{args[0]}[{struct_w - 1}:{hi}]")
            parts.append(args[1])
            if off > 0:
                parts.append(f"{args[0]}[{off - 1}:0]")
            return "{" + ", ".join(parts) + "}"
        if op in ONEHOT_OPS:
            entries = attrs["entries"]
            return self.onehot_select(
                name, args[:entries], args[entries:], width, tree=(op == "onehot_select_tree"),
            )
        if op in SELECT_OPS:
            key = (op, tuple(args))
            if key not in self.macros:
                build = self.priority_chain if op == "priority_chain" else self.select_tree
                self.macros[key] = build(name, args, len(args).bit_length() - 1)
            return self.macros[key][attrs["result"]]
        if op in PREFIX_OPS:
            key = (op, width, tuple(args))
            if key not in self.macros:
                self.macros[key] = self.prefix(name, args, width, op == "prefix_sum_chain")
            return self.macros[key][attrs["index"]]
        if op == "find_first4_tree":
            key = ("find_first4_tree", tuple(args))
            if key not in self.macros:
                self.macros[key] = self.find_first4_tree(name, args, len(args).bit_length() - 1)
            return self.macros[key][attrs["result"]][attrs["slot"]]
        if op == "popcount_tree":
            return self.popcount(name, args, width)
        raise ValueError(f"unsupported IR operation {op}")

    def emit(self):
        validate(self.ir)
        inputs, outputs = self.ir["inputs"], self.ir["outputs"]
        declarations = [port_decl("input", item) for item in inputs]
        declarations += [port_decl("output", item) for item in outputs]
        for node in self.ir["nodes"]:
            self.wire(node["id"], node["width"], self.expression(node))

        assignments = []
        output_map = self.ir["output_map"]
        for item in outputs:
            if "array_len" in item:
                if item["name"] in output_map and isinstance(output_map[item["name"]], list):
                    drivers = output_map[item["name"]]
                    for i, drv in enumerate(drivers):
                        assignments.append(f"    assign {port_ref(item, i)} = {drv};")
                else:
                    for i in range(item["array_len"]):
                        key = f"{item['name']}[{i}]"
                        assignments.append(
                            f"    assign {port_ref(item, i)} = {output_map[key]};"
                        )
            else:
                key = item["name"]
                assignments.append(f"    assign {key} = {output_map[key]};")

        ir_ver = self.ir["ir_version"]
        return (
            f"// Generated from v{ir_ver} Hardware IR.\n"
            f"module {self.module_name} (\n    " + ",\n    ".join(declarations)
            + "\n);\n" + "\n".join(self.nets) + "\n\n"
            + "\n".join(assignments) + "\nendmodule\n"
        )


def emit_wrapper(n, variant):
    idx_width = n.bit_length() - 1
    count_width = idx_width + 1
    # The host samples cycle zero after the reset edge and then samples once
    # before each rising edge. The low four bits of rng_q encode requests.
    return f"""// Generated trace wrapper. alloc_idx slot k starts at bit k * {idx_width}.
module ooo_mini_ctrl_N{n}_{variant} (
    input wire clk,
    input wire rst,
    output wire grant_valid,
    output wire [{idx_width - 1}:0] grant_idx,
    output wire [{count_width - 1}:0] free_count,
    output wire [3:0] alloc_ok,
    output wire [{4 * idx_width - 1}:0] alloc_idx
);
    logic [{n - 1}:0] iq_valid_q;
    logic [{n - 1}:0] iq_ready_q;
    logic [{n - 1}:0] fl_free_q;
    logic [63:0] rng_q;

    function automatic [63:0] xorshift64(input [63:0] value);
        reg [63:0] x;
        begin
            x = value ^ (value << 13);
            x = x ^ (x >> 7);
            xorshift64 = x ^ (x << 17);
        end
    endfunction

    wire [63:0] trace_valid = xorshift64(rng_q);
    wire [63:0] trace_ready = xorshift64(trace_valid);
    wire [63:0] trace_free = xorshift64(trace_ready);
    wire [63:0] trace_rng = xorshift64(trace_free);

    always_ff @(posedge clk) begin
        if (rst) begin
            iq_valid_q <= '0;
            iq_ready_q <= '0;
            fl_free_q <= '0;
            rng_q <= 64'h0123456789abcdef;
        end else begin
            iq_valid_q <= trace_valid[{n - 1}:0];
            iq_ready_q <= trace_ready[{n - 1}:0];
            fl_free_q <= trace_free[{n - 1}:0];
            rng_q <= trace_rng;
        end
    end

    iq_priority_select_N{n}_{variant} u_iq (
        .valid(iq_valid_q),
        .ready(iq_ready_q),
        .grant_valid(grant_valid),
        .grant_idx(grant_idx)
    );

    rename_freelist_prefix_N{n}_{variant} u_freelist (
        .free_mask(fl_free_q),
        .req_valid(rng_q[3:0]),
        .free_count(free_count),
        .alloc_ok(alloc_ok),
        .alloc_idx(alloc_idx)
    );
endmodule
"""


def read_kernel(path, module, n, variant):
    ir = json.loads(path.read_text(encoding="utf-8"))
    validate(ir)
    require(ir["module"] == module and ir["params"]["N"] == n and
            ir["variant"] == ALL_VARIANTS[variant], f"unexpected kernel identity in {path}")
    return ir


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ir-dir", type=Path, default=DEFAULT_IR)
    parser.add_argument("--sv-dir", type=Path, default=DEFAULT_SV)
    parser.add_argument("--ir", type=Path, help="emit a single IR JSON file")
    parser.add_argument("--sv", type=Path, help="output SV path when using --ir")
    parser.add_argument("--top", help="module name override when using --ir")
    args = parser.parse_args()

    if args.ir is not None:
        ir = json.loads(args.ir.read_text(encoding="utf-8"))
        validate(ir)
        top = args.top or args.ir.name.removesuffix(".ir.json")
        out_path = args.sv or (args.sv_dir / f"{top}.sv")
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(Emitter(ir, top).emit(), encoding="utf-8")
        return

    args.sv_dir.mkdir(parents=True, exist_ok=True)

    for n in SIZES:
        for module in MODULES:
            base = f"{module}_N{n}"
            for variant in VARIANTS:
                stem = f"{base}_{variant}"
                ir = read_kernel(args.ir_dir / f"{stem}.ir.json", module, n, variant)
                if variant == "opt":
                    rewritten = read_kernel(
                        args.ir_dir / f"{base}_ir_opt.ir.json", module, n, variant,
                    )
                    require(structural_ir(ir) == structural_ir(rewritten),
                            f"optimized C and rewritten IR disagree for {base}")
                    ir = rewritten
                (args.sv_dir / f"{stem}.sv").write_text(
                    Emitter(ir, stem).emit(), encoding="utf-8",
                )
            ff4_path = args.ir_dir / f"{base}_ff4.ir.json"
            if ff4_path.is_file():
                ff4_stem = f"{base}_ff4"
                ff4_ir = read_kernel(ff4_path, module, n, "ff4")
                (args.sv_dir / f"{ff4_stem}.sv").write_text(
                    Emitter(ff4_ir, ff4_stem).emit(), encoding="utf-8",
                )
        for variant in VARIANTS:
            path = args.sv_dir / f"ooo_mini_ctrl_N{n}_{variant}.sv"
            path.write_text(emit_wrapper(n, variant), encoding="utf-8")

        # Also emit standalone Python Core IR freelist_alloc4 examples if present.
        for suffix in ("naive", "opt", "ff4"):
            ex_stem = f"freelist_alloc4_N{n}_{suffix}"
            ex_path = args.ir_dir / f"{ex_stem}.ir.json"
            if ex_path.is_file():
                ex_ir = read_kernel(ex_path, "freelist_alloc4", n, suffix)
                (args.sv_dir / f"{ex_stem}.sv").write_text(
                    Emitter(ex_ir, ex_stem).emit(), encoding="utf-8",
                )


if __name__ == "__main__":
    main()
