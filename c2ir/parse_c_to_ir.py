#!/usr/bin/env python3
"""Recognize the pilot's bounded kernels in concrete Clang C++ ASTs.

Each macro op in v0.1 returns a single word. Selector nodes have a `result`
attribute (`valid` or `index`). Prefix nodes return the inclusive sum ending
at `attrs.index`. These macros take one operand per entry, in ascending order.
An `input` uses `attrs.port` and, for an array, `attrs.index`. A `const` uses
`attrs.value`. Array output_map keys use the spelling `port[index]`.
"""

import argparse
import json
import math
from pathlib import Path
import re
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_IR = ROOT / "out" / "ir"
SIZES = (8, 16, 32, 64)
MODULES = ("iq_priority_select", "rename_freelist_prefix")
VARIANTS = {"naive": "naive_linear", "opt": "opt_tree"}
CLANG = "/usr/bin/clang"

# These patterns describe ASTs, not source text. For example, D is a typed
# declaration, F is a for with all three clauses, I is an if, B is break,
# and operators retain their AST nesting. Unsupported changes fail closed.
IQ_NAIVE = """
{
  =(grant_valid,false);
  =(grant_idx,0);
  F(D(int,i,0),<(i,N),post++(i),{
    I(&&([](valid,i),[](ready,i)),{
      =(grant_valid,true); =(grant_idx,i); B
    })
  })
}
"""

IQ_OPT = """
{
  D(bool[N],winner); D(uint32_t[N],index);
  F(D(int,i,0),<(i,N),post++(i),{
    =([](winner,i),&&([](valid,i),[](ready,i)));
    =([](index,i),i)
  });
  F(D(int,span,/(N,2)),>(span,0),/=(span,2),{
    F(D(int,i,0),<(i,span),post++(i),{
      =([](index,i),?([](winner,*(2,i)),[](index,*(2,i)),[](index,+(*(2,i),1))));
      =([](winner,i),||([](winner,*(2,i)),[](winner,+(*(2,i),1))))
    })
  });
  =(grant_valid,[](winner,0));
  =(grant_idx,?([](winner,0),[](index,0),0))
}
"""

FREELIST_NAIVE = """
{
  D(uint32_t[4],rank); D(uint32_t,requests,0);
  F(D(int,k,0),<(k,4),post++(k),{
    +=(requests,[](req_valid,k)); =([](rank,k),requests);
    =([](alloc_ok,k),false); =([](alloc_idx,k),0)
  });
  =(free_count,0);
  F(D(int,i,0),<(i,N),post++(i),{
    +=(free_count,[](free_mask,i));
    I([](free_mask,i),{
      F(D(int,k,0),<(k,4),post++(k),{
        I(&&([](req_valid,k),==(free_count,[](rank,k))),{
          =([](alloc_ok,k),true); =([](alloc_idx,k),i)
        })
      })
    })
  })
}
"""

FREELIST_OPT = """
{
  D(uint32_t[4],rank); D(uint32_t,requests,0);
  F(D(int,k,0),<(k,4),post++(k),{
    +=(requests,[](req_valid,k)); =([](rank,k),requests)
  });
  D(uint32_t[N],prefix); D(uint32_t[N],scratch); D(uint32_t[N],count);
  F(D(int,i,0),<(i,N),post++(i),{
    =([](prefix,i),[](free_mask,i)); =([](count,i),[](free_mask,i))
  });
  F(D(int,stride,1),<(stride,N),*=(stride,2),{
    F(D(int,i,0),<(i,N),post++(i),{
      =([](scratch,i),?(<(i,stride),[](prefix,i),+([](prefix,i),[](prefix,-(i,stride)))))
    });
    F(D(int,i,0),<(i,N),post++(i),{
      =([](prefix,i),[](scratch,i))
    })
  });
  F(D(int,span,/(N,2)),>(span,0),/=(span,2),{
    F(D(int,i,0),<(i,span),post++(i),{
      =([](count,i),+([](count,*(2,i)),[](count,+(*(2,i),1))))
    })
  });
  =(free_count,[](count,0));
  F(D(int,k,0),<(k,4),post++(k),{
    D(bool[N],match); D(uint32_t[N],index);
    F(D(int,i,0),<(i,N),post++(i),{
      =([](match,i),&&([](req_valid,k),&&([](free_mask,i),==([](prefix,i),[](rank,k)))));
      =([](index,i),?([](match,i),i,0))
    });
    F(D(int,span,/(N,2)),>(span,0),/=(span,2),{
      F(D(int,i,0),<(i,span),post++(i),{
        =([](match,i),||([](match,*(2,i)),[](match,+(*(2,i),1))));
        =([](index,i),|([](index,*(2,i)),[](index,+(*(2,i),1))))
      })
    });
    =([](alloc_ok,k),[](match,0)); =([](alloc_idx,k),[](index,0))
  })
}
"""

FUNCTIONS = (
    (MODULES[0], "naive", "iq_select_naive", IQ_NAIVE),
    (MODULES[0], "opt", "iq_select_tree", IQ_OPT),
    (MODULES[1], "naive", "freelist_alloc_naive", FREELIST_NAIVE),
    (MODULES[1], "opt", "freelist_alloc_tree", FREELIST_OPT),
)


def compact(text):
    return re.sub(r"\s+", "", text)


def ast_shape(node):
    kind = node["kind"]
    children = node.get("inner", [])
    if kind in {"ImplicitCastExpr", "ParenExpr", "ConstantExpr"}:
        if len(children) != 1:
            raise ValueError(f"unexpected number of children in {kind}")
        return ast_shape(children[0])
    if kind == "SubstNonTypeTemplateParmExpr":
        return ast_shape(children[-1])
    if kind == "DeclRefExpr":
        return node["referencedDecl"]["name"]
    if kind == "IntegerLiteral":
        return str(node["value"])
    if kind == "CXXBoolLiteralExpr":
        return "true" if node["value"] else "false"
    if kind == "BreakStmt":
        return "B"
    if kind == "CompoundStmt":
        filtered = [
            child for child in children
            if child["kind"] != "StaticAssertDecl"
            and not (child["kind"] == "DeclStmt" and len(child.get("inner", [])) == 1 and child["inner"][0].get("kind") == "StaticAssertDecl")
        ]
        return "{" + ";".join(ast_shape(child) for child in filtered) + "}"
    if kind == "DeclStmt":
        if len(children) != 1:
            raise ValueError("expected one declaration per statement")
        return ast_shape(children[0])
    if kind == "VarDecl":
        args = [compact(node["type"]["qualType"]), node["name"]]
        return "D(" + ",".join(args + [ast_shape(child) for child in children]) + ")"
    if kind == "ForStmt":
        if len(children) != 5 or children[1] or not all(
            children[index] for index in (0, 2, 3, 4)
        ):
            raise ValueError("expected a for loop with an explicit initializer, test, and step")
        children = [children[index] for index in (0, 2, 3, 4)]
        opcode = "F"
    elif kind == "UnaryOperator":
        opcode = ("post" if node.get("isPostfix") else "pre") + node["opcode"]
    elif kind in {"BinaryOperator", "CompoundAssignOperator"}:
        opcode = node["opcode"]
    elif kind in {"IfStmt", "ArraySubscriptExpr", "ConditionalOperator"}:
        opcode = {"IfStmt": "I", "ArraySubscriptExpr": "[]", "ConditionalOperator": "?"}[kind]
    else:
        raise ValueError(f"unsupported AST node {kind}")
    return opcode + "(" + ",".join(map(ast_shape, children)) + ")"


def concrete_ast(n):
    wrapper = f"""
#include "iq_priority_select.hpp"
#include "rename_freelist_prefix.hpp"
static_assert(sizeof(uint32_t) * __CHAR_BIT__ == 32);
void instantiate(const bool (&valid)[{n}], const bool (&ready)[{n}],
                 const bool (&free_mask)[{n}], const bool (&req_valid)[4],
                 bool &grant_valid, uint32_t &grant_idx, uint32_t &free_count,
                 bool (&alloc_ok)[4], uint32_t (&alloc_idx)[4]) {{
    iq_select_naive<{n}>(valid, ready, grant_valid, grant_idx);
    iq_select_tree<{n}>(valid, ready, grant_valid, grant_idx);
    freelist_alloc_naive<{n}>(free_mask, req_valid, free_count, alloc_ok, alloc_idx);
    freelist_alloc_tree<{n}>(free_mask, req_valid, free_count, alloc_ok, alloc_idx);
}}
"""
    command = [
        CLANG, "-std=c++17", "-x", "c++", "-I", str(ROOT / "c_src"),
        "-Xclang", "-ast-dump=json", "-fsyntax-only", "-",
    ]
    result = subprocess.run(command, input=wrapper, text=True, capture_output=True)
    if result.returncode != 0:
        raise RuntimeError(f"Clang failed for N={n}\n{result.stderr}")
    return json.loads(result.stdout)


def kernel_body(ast, module, function, n):
    definitions = []
    for template in ast["inner"]:
        if template["kind"] != "FunctionTemplateDecl" or template.get("name") != function:
            continue
        for definition in template.get("inner", []):
            if definition["kind"] != "FunctionDecl":
                continue
            children = definition.get("inner", [])
            args = [child for child in children if child["kind"] == "TemplateArgument"]
            bodies = [child for child in children if child["kind"] == "CompoundStmt"]
            if len(args) == 1 and str(args[0].get("value")) == str(n) and len(bodies) == 1:
                definitions.append((definition, bodies[0]))
    if len(definitions) != 1:
        raise ValueError(f"expected one instantiated body for {function}<{n}>")

    definition, body = definitions[0]
    if module == MODULES[0]:
        expected = (
            ("valid", f"constbool(&)[{n}]"), ("ready", f"constbool(&)[{n}]"),
            ("grant_valid", "bool&"), ("grant_idx", "uint32_t&"),
        )
    else:
        expected = (
            ("free_mask", f"constbool(&)[{n}]"), ("req_valid", "constbool(&)[4]"),
            ("free_count", "uint32_t&"), ("alloc_ok", "bool(&)[4]"),
            ("alloc_idx", "uint32_t(&)[4]"),
        )
    actual = tuple(
        (child["name"], compact(child["type"]["qualType"]))
        for child in definition["inner"] if child["kind"] == "ParmVarDecl"
    )
    if actual != expected:
        raise ValueError(f"{function}<{n}> has unexpected port types: {actual}")
    return body


def recognize(ast, module, variant, function, pattern, n):
    body = kernel_body(ast, module, function, n)
    actual = ast_shape(body)
    expected = compact(pattern).replace("N", str(n))
    # Clang represents N/2 as a binary expression in the loop initializer
    # and resolved N as an integer value in array types.
    if actual != expected:
        first = next(
            (i for i, (a, b) in enumerate(zip(actual, expected)) if a != b),
            min(len(actual), len(expected)),
        )
        raise ValueError(
            f"{function}<{n}> does not match the supported {variant} AST at "
            f"character {first}\nexpected: {expected[max(first - 24, 0):first + 96]}\n"
            f"actual:   {actual[max(first - 24, 0):first + 96]}"
        )

    header = (ROOT / "c_src" / f"{module}.hpp").read_bytes()
    loops = [child for child in body["inner"] if child["kind"] == "ForStmt"]
    primary = loops[-1] if module == MODULES[0] or variant == "naive" else loops[2]
    locations = {"primary": source_line(header, primary)}
    if module == MODULES[1] and variant == "opt":
        locations["popcount"] = source_line(header, loops[3])
    return locations


def source_line(header, node):
    offset = node["range"]["begin"]["offset"]
    if not 0 <= offset < len(header):
        raise ValueError("Clang source offset is outside the kernel header")
    return header.count(b"\n", 0, offset) + 1


def port(name, width, length=None):
    result = {"name": name, "width": width}
    if length is not None:
        result["array_len"] = length
    return result


def port_words(ports):
    for item in ports:
        name = item["name"]
        if "array_len" in item:
            for i in range(item["array_len"]):
                yield f"{name}[{i}]", item["width"]
        else:
            yield name, item["width"]


class KernelIR:
    def __init__(self, module, variant, n, inputs, outputs):
        self.data = {
            "ir_version": "0.1",
            "module": module,
            "variant": VARIANTS[variant],
            "params": {"N": n, "IDX_W": n.bit_length() - 1},
            "inputs": inputs,
            "outputs": outputs,
            "state_regs": [],
            "sram_ports": [],
            "nodes": [],
            "output_map": {},
        }
        self.constants = {}

    def node(self, op, width, inputs=(), **attrs):
        nodes = self.data["nodes"]
        node_id = f"n{len(nodes)}"
        nodes.append({
            "id": node_id, "op": op, "width": width, "inputs": list(inputs), "attrs": attrs,
        })
        return node_id

    def const(self, width, value):
        key = (width, value)
        if key not in self.constants:
            self.constants[key] = self.node("const", width, value=value)
        return self.constants[key]

    def bits(self, name, length):
        return [self.node("input", 1, port=name, index=i) for i in range(length)]

    def reduce_or(self, words, width):
        while len(words) > 1:
            words = [
                self.node("bit_or", width, (words[i], words[i + 1]))
                for i in range(0, len(words), 2)
            ]
        return words[0]

    def finish(self, output_map):
        self.data["output_map"] = output_map
        self.data["realizability"] = realizability(self.data)
        return self.data


def lower_iq(variant, n, locations):
    idx_width = n.bit_length() - 1
    ir = KernelIR(
        MODULES[0], variant, n,
        [port("valid", 1, n), port("ready", 1, n)],
        [port("grant_valid", 1), port("grant_idx", idx_width)],
    )
    valid = ir.bits("valid", n)
    ready = ir.bits("ready", n)
    eligible = [ir.node("bit_and", 1, pair) for pair in zip(valid, ready)]
    op = "priority_chain" if variant == "naive" else "balanced_select_tree"
    attrs = {"entries": n, "loop_bound": n, "source_line": locations["primary"]}
    grant_valid = ir.node(op, 1, eligible, result="valid", **attrs)
    grant_idx = ir.node(op, idx_width, eligible, result="index", **attrs)
    return ir.finish({"grant_valid": grant_valid, "grant_idx": grant_idx})


def lower_freelist(variant, n, locations):
    idx_width = n.bit_length() - 1
    count_width = idx_width + 1
    slots = 4
    ir = KernelIR(
        MODULES[1], variant, n,
        [port("free_mask", 1, n), port("req_valid", 1, slots)],
        [port("free_count", count_width), port("alloc_ok", 1, slots),
         port("alloc_idx", idx_width, slots)],
    )
    ir.data["params"].update(W=slots, COUNT_W=count_width)
    free_mask = ir.bits("free_mask", n)
    req_valid = ir.bits("req_valid", slots)
    op = "prefix_sum_chain" if variant == "naive" else "prefix_sum_tree"
    attrs = {"entries": n, "loop_bound": n, "source_line": locations["primary"]}
    prefix = [ir.node(op, count_width, free_mask, index=i, **attrs) for i in range(n)]
    zero_count = ir.const(count_width, 0)
    one_count = ir.const(count_width, 1)
    zero_index = ir.const(idx_width, 0)
    rank = zero_count
    output_map = {}
    for k, request in enumerate(req_valid):
        increment = ir.node("mux", count_width, (request, one_count, zero_count))
        rank = ir.node("add", count_width, (rank, increment))
        matches = []
        indices = []
        for i in range(n):
            same_rank = ir.node("eq", 1, (prefix[i], rank))
            entry = ir.node("bit_and", 1, (free_mask[i], same_rank))
            match = ir.node("bit_and", 1, (request, entry))
            index = ir.node("mux", idx_width, (match, ir.const(idx_width, i), zero_index))
            matches.append(match)
            indices.append(index)
        output_map[f"alloc_ok[{k}]"] = ir.reduce_or(matches, 1)
        output_map[f"alloc_idx[{k}]"] = ir.reduce_or(indices, idx_width)

    free_count = prefix[-1]
    if variant == "opt":
        free_count = ir.node(
            "popcount_tree", count_width, free_mask,
            entries=n, loop_bound=n, source_line=locations["popcount"],
        )
    output_map["free_count"] = free_count
    return ir.finish(output_map)


SELECT_OPS = {"priority_chain", "balanced_select_tree"}
PREFIX_OPS = {"prefix_sum_chain", "prefix_sum_tree"}
MACRO_OPS = SELECT_OPS | PREFIX_OPS | {"popcount_tree"}
BINARY_WORD_OPS = {"bit_and", "bit_or", "bit_xor", "add", "sub"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def validate(ir):
    """Check the straight-line, stateless portion of v0.1 used by the kernels."""
    require(ir["ir_version"] == "0.1", "unsupported IR version")
    require(ir["variant"] in VARIANTS.values(), "unsupported IR variant")
    require(not ir["state_regs"] and not ir["sram_ports"], "kernel IR must be stateless")
    for name, value in ir["params"].items():
        require(type(value) is int and value > 0, f"invalid parameter {name}")

    ports = {}
    for item in ir["inputs"] + ir["outputs"]:
        name = item["name"]
        require(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", name), f"invalid port {name}")
        require(name not in ports, f"duplicate port {name}")
        require(type(item["width"]) is int and item["width"] > 0, f"bad width for {name}")
        if "array_len" in item:
            length = item["array_len"]
            require(type(length) is int and length > 0, f"unbounded array {name}")
        ports[name] = item

    input_ports = {p["name"]: p for p in ir["inputs"]}
    widths = {}
    for node in ir["nodes"]:
        node_id, op, width = node["id"], node["op"], node["width"]
        require(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", node_id), f"invalid node id {node_id}")
        require(node_id not in widths and node_id not in ports, f"duplicate name {node_id}")
        require(type(width) is int and width > 0, f"invalid width at {node_id}")
        require(all(dep in widths for dep in node["inputs"]),
                f"{node_id} has an unknown, cyclic, or out-of-order dependency")
        args = [widths[dep] for dep in node["inputs"]]
        attrs = node["attrs"]
        context = f"invalid operands or type for {node_id} ({op})"
        if op == "const":
            value = attrs["value"]
            require(not args and type(value) is int and 0 <= value < 1 << width, context)
        elif op == "input":
            source = input_ports.get(attrs["port"])
            require(source is not None and not args and source["width"] == width, context)
            if "array_len" in source:
                index = attrs.get("index")
                require(type(index) is int and 0 <= index < source["array_len"], context)
            else:
                require("index" not in attrs, context)
        elif op in BINARY_WORD_OPS:
            require(args == [width, width], context)
        elif op == "bit_not":
            require(args == [width], context)
        elif op in {"lt", "eq"}:
            require(width == 1 and len(args) == 2 and args[0] == args[1], context)
        elif op == "mux":
            require(args == [1, width, width], context)
        elif op in MACRO_OPS:
            entries = attrs["entries"]
            require(type(entries) is int and entries > 1 and entries & (entries - 1) == 0,
                    context)
            require(len(args) == entries and all(arg == 1 for arg in args), context)
            if op in SELECT_OPS:
                result = attrs["result"]
                require(result in {"valid", "index"}, context)
                require(width == (1 if result == "valid" else entries.bit_length() - 1),
                        context)
            else:
                require(width == entries.bit_length(), context)
                if op in PREFIX_OPS:
                    index = attrs["index"]
                    require(type(index) is int and 0 <= index < entries, context)
        else:
            raise ValueError(f"unsupported IR operation {op}")
        widths[node_id] = width

    outputs = dict(port_words(ir["outputs"]))
    require(set(outputs) == set(ir["output_map"]), "output_map must drive each output word once")
    for name, width in outputs.items():
        node_id = ir["output_map"][name]
        require(widths.get(node_id) == width, f"invalid driver for {name}")


def realizability(ir):
    validate(ir)
    diagnostics = []
    for node in ir["nodes"]:
        op, attrs = node["op"], node["attrs"]
        if op not in MACRO_OPS:
            continue
        n = attrs["entries"]
        log_n = math.log2(n)
        # Report one path per shared network. Prefix nodes denote taps of
        # the same network, and the last tap covers its maximum depth.
        if op in SELECT_OPS and attrs["result"] != "index":
            continue
        if op in PREFIX_OPS and attrs["index"] != n - 1:
            continue

        rewrite = None
        if op == "priority_chain":
            category, depth = "SERIAL_PRIORITY_CHAIN", 2.5 * n + 6
            rewrite = "balanced_select_tree"
        elif op == "balanced_select_tree":
            category, depth = "PARALLEL_PRIORITY_TREE", 4.5 * log_n + 6
        elif op == "prefix_sum_chain":
            category, depth = "SERIAL_PREFIX_CHAIN", 3.2 * n + 10
            rewrite = "prefix_sum_tree and popcount_tree"
        elif op == "prefix_sum_tree":
            category, depth = "PARALLEL_PREFIX_TREE", 6.5 * log_n + 12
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


def write_json(path, data):
    path.write_text(json.dumps(data, indent=2, allow_nan=False) + "\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ir-dir", type=Path, default=DEFAULT_IR)
    args = parser.parse_args()
    args.ir_dir.mkdir(parents=True, exist_ok=True)

    start = time.perf_counter()
    timings = []
    for n in SIZES:
        parse_start = time.perf_counter()
        ast = concrete_ast(n)
        clang_ast_ms = (time.perf_counter() - parse_start) * 1000
        for module, variant, function, pattern in FUNCTIONS:
            lower_start = time.perf_counter()
            locations = recognize(ast, module, variant, function, pattern, n)
            lower = lower_iq if module == MODULES[0] else lower_freelist
            ir = lower(variant, n, locations)
            lower_ms = (time.perf_counter() - lower_start) * 1000
            path = args.ir_dir / f"{module}_N{n}_{variant}.ir.json"
            write_json(path, ir)
            timings.append({
                "file": path.name,
                "clang_ast_ms_shared_per_N": clang_ast_ms,
                "recognition_lowering_validation_diagnostics_ms": lower_ms,
                "parse_and_diagnostics_wall_ms": clang_ast_ms + lower_ms,
            })
    write_json(args.ir_dir / "parse_timings.json", {
        "wall_ms_including_json_writes": (time.perf_counter() - start) * 1000,
        "fo4_ps": 14,
        "target_ns": 0.50,
        "kernels": timings,
    })


if __name__ == "__main__":
    main()
