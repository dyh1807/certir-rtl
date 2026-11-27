#!/usr/bin/env python3
"""Emit packed-port SystemVerilog for v0.1 kernels and their trace wrapper."""

import argparse
import json
from pathlib import Path

from parse_c_to_ir import (
    DEFAULT_IR, MODULES, PREFIX_OPS, ROOT, SELECT_OPS, SIZES, VARIANTS, require, validate,
)
from rewrite_ir import structural_ir

DEFAULT_SV = ROOT / "out" / "sv"
OPERATORS = {
    "bit_and": "&", "bit_or": "|", "bit_xor": "^", "add": "+", "sub": "-",
    "lt": "<", "eq": "==",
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

    def intermediate(self, name, width, expression):
        unique = name
        suffix = 0
        while unique in self.used_names:
            suffix += 1
            unique = f"{name}_{suffix}"
        self.used_names.add(unique)
        return self.wire(unique, width, expression, keep=True)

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
        for item in outputs:
            if "array_len" in item:
                for i in range(item["array_len"]):
                    key = f"{item['name']}[{i}]"
                    assignments.append(
                        f"    assign {port_ref(item, i)} = {self.ir['output_map'][key]};"
                    )
            else:
                key = item["name"]
                assignments.append(f"    assign {key} = {self.ir['output_map'][key]};")

        return (
            "// Generated from v0.1 Hardware IR.\n"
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
            ir["variant"] == VARIANTS[variant], f"unexpected kernel identity in {path}")
    return ir


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ir-dir", type=Path, default=DEFAULT_IR)
    parser.add_argument("--sv-dir", type=Path, default=DEFAULT_SV)
    args = parser.parse_args()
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
        for variant in VARIANTS:
            path = args.sv_dir / f"ooo_mini_ctrl_N{n}_{variant}.sv"
            path.write_text(emit_wrapper(n, variant), encoding="utf-8")


if __name__ == "__main__":
    main()
