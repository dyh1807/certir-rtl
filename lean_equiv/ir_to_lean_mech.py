#!/usr/bin/env python3
"""Mechanical Hardware IR v0.3 JSON -> Lean 4 AST Exporter (zero manual transcription).

Deterministically compiles ANY stateful or combinational `ir_core` v0.1-v0.3 JSON file
into a standalone Lean 4 module defining:
  - `irModule : String`   (source module identifier)
  - `irVariant : String`  (IR variant identifier)
  - `irSha256 : String`   (cryptographic SHA-256 provenance of the exact source JSON)
  - `structure State`     (exact `state_regs` schema)
  - `structure Input`     (exact `inputs` schema)
  - `structure Output`    (exact `outputs` schema)
  - `def initState : State` (exact `reset_map`)
  - `def step (s : State) (inp : Input) : State × Output` (exact `comb_nodes`,
    `next_state_map`, `output_map`)

Zero module-specific hardcoding. Pure Lean 4.36.0 core (`import IRPrimitives`).
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
from typing import Any

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from ir_core.seq import (  # noqa: E402
    ONEHOT_OPS,
    PREFIX_OPS,
    SELECT_OPS,
    get_comb_nodes,
    ir_sha256_bytes,
    validate_ir,
)

DEFAULT_IR_DIR = ROOT / "out" / "ir_v03"
DEFAULT_OUT_DIR = HERE / "generated_v03"

BIN_LEAN_OPS = {
    "bit_and": "opAnd",
    "bit_or": "opOr",
    "bit_xor": "opXor",
    "add": "opAdd",
    "sub": "opSub",
    "shl": "opShl",
    "shr": "opShr",
    "eq": "opEq",
    "lt": "opLt",
}


def _lean_type(item: dict[str, Any]) -> str:
    w = item["width"]
    if "array_len" in item and item["array_len"] is not None:
        return f"List (BitVec {w})"
    return f"BitVec {w}"


def _lean_lit(w: int, v: int) -> str:
    return f"(opConst {w} {v})"


class LeanMechExporter:
    def __init__(self, ir: dict[str, Any], sha256_hex: str, namespace: str | None = None) -> None:
        validate_ir(ir)
        self.ir = ir
        self.sha256_hex = sha256_hex
        self.namespace = namespace or f"Gen_{ir['module']}"
        self.inputs = {p["name"]: p for p in ir["inputs"]}
        self.regs = {r["name"]: r for r in ir.get("state_regs", [])}
        self.nodes = get_comb_nodes(ir)
        self.let_lines: list[str] = []
        self.macro_cache: dict[Any, str] = {}

    def _emit_macro_let(self, base: str, expr: str) -> str:
        name = f"m_{base}_{len(self.macro_cache)}"
        self.let_lines.append(f"  let {name} := {expr}")
        return name

    def _node_expr(self, node: dict[str, Any]) -> str:
        op = node["op"]
        args = node["inputs"]
        attrs = node.get("attrs", {})
        w = node["width"]

        if op == "const":
            return _lean_lit(w, attrs["value"])
        if op == "input":
            pname = attrs["port"]
            p = self.inputs[pname]
            if "array_len" in p and p["array_len"] is not None:
                return f"getElemD inp.{pname} {attrs['index']}"
            return f"inp.{pname}"
        if op == "state_read":
            rname = attrs["reg"]
            r = self.regs[rname]
            if "array_len" in r and r["array_len"] is not None:
                return f"getElemD s.{rname} {attrs['index']}"
            return f"s.{rname}"
        if op in BIN_LEAN_OPS:
            return f"{BIN_LEAN_OPS[op]} {args[0]} {args[1]}"
        if op == "bit_not":
            return f"opNot {args[0]}"
        if op == "mux":
            return f"opMux {args[0]} {args[1]} {args[2]}"
        if op == "zext":
            return f"opZext {w} {args[0]}"
        if op == "trunc":
            lo = attrs.get("lo", 0)
            return f"opTrunc {w} {lo} {args[0]}"
        if op in ONEHOT_OPS:
            entries = attrs["entries"]
            flags = "[" + ", ".join(args[:entries]) + "]"
            data = "[" + ", ".join(args[entries:]) + "]"
            return f"opOnehotSelectTree {flags} {data}"
        if op in SELECT_OPS:
            key = (op, tuple(args))
            if key not in self.macro_cache:
                iw = len(args).bit_length() - 1
                fn = "opPriorityChain" if op == "priority_chain" else "opBalancedSelectTree"
                self.macro_cache[key] = self._emit_macro_let(
                    "sel", f"{fn} {iw} [" + ", ".join(args) + "]"
                )
            var = self.macro_cache[key]
            return f"{var}.1" if attrs["result"] == "valid" else f"{var}.2"
        if op in PREFIX_OPS:
            key = (op, w, tuple(args))
            if key not in self.macro_cache:
                fn = "opPrefixSumChain" if op == "prefix_sum_chain" else "opPrefixSumTree"
                self.macro_cache[key] = self._emit_macro_let(
                    "pfx", f"{fn} {w} [" + ", ".join(args) + "]"
                )
            var = self.macro_cache[key]
            return f"getElemD {var} {attrs['index']}"
        if op == "popcount_tree":
            return f"opPopcountTree {w} [" + ", ".join(args) + "]"
        if op == "find_first4_tree":
            key = ("find_first4_tree", tuple(args))
            if key not in self.macro_cache:
                iw = len(args).bit_length() - 1
                self.macro_cache[key] = self._emit_macro_let(
                    "ff4", f"opFindFirst4Tree {iw} [" + ", ".join(args) + "]"
                )
            var = self.macro_cache[key]
            slot = attrs["slot"]
            return f"{var}.v{slot}" if attrs["result"] == "valid" else f"{var}.i{slot}"
        raise ValueError(f"unsupported op {op!r}")

    def emit(self) -> str:
        lines: list[str] = [
            "import IRPrimitives",
            "",
            "set_option maxRecDepth 100000",
            "set_option maxHeartbeats 4000000",
            "",
            "open IRPrimitives",
            "",
            f"/-! Mechanically exported from `{self.ir['module']}.ir.json` (sha256={self.sha256_hex}).",
            "    Zero manual transcription. -/",
            "",
            f"namespace {self.namespace}",
            "",
            f'def irModule : String := "{self.ir["module"]}"',
            f'def irVariant : String := "{self.ir["variant"]}"',
            f'def irSha256 : String := "{self.sha256_hex}"',
            "",
        ]

        # Parameters
        for k, v in sorted(self.ir.get("params", {}).items()):
            lines.append(f"def param_{k} : Nat := {v}")
        if self.ir.get("params"):
            lines.append("")

        # State structure
        state_regs = self.ir.get("state_regs", [])
        if state_regs:
            lines.append("structure State where")
            for reg in state_regs:
                lines.append(f"  {reg['name']} : {_lean_type(reg)}")
            lines.append("  deriving DecidableEq, Repr")
        else:
            lines.append("structure State where")
            lines.append("  unit : Unit := ()")
            lines.append("  deriving DecidableEq, Repr")
        lines.append("")

        # Input structure
        lines.append("structure Input where")
        for p in self.ir["inputs"]:
            lines.append(f"  {p['name']} : {_lean_type(p)}")
        lines.append("  deriving DecidableEq, Repr")
        lines.append("")

        # Output structure
        lines.append("structure Output where")
        for p in self.ir["outputs"]:
            lines.append(f"  {p['name']} : {_lean_type(p)}")
        lines.append("  deriving DecidableEq, Repr")
        lines.append("")

        # initState
        reset_map = self.ir.get("reset_map", {})
        if state_regs:
            lines.append("def initState : State := {")
            for reg in state_regs:
                rname, w = reg["name"], reg["width"]
                if "array_len" in reg and reg["array_len"] is not None:
                    elems = ", ".join(
                        _lean_lit(w, reset_map[f"{rname}[{i}]"]) for i in range(reg["array_len"])
                    )
                    lines.append(f"  {rname} := [{elems}]")
                else:
                    lines.append(f"  {rname} := {_lean_lit(w, reset_map[rname])}")
            lines.append("}")
        else:
            lines.append("def initState : State := { unit := () }")
        lines.append("")

        # step function: emit every comb_node verbatim
        for node in self.nodes:
            expr = self._node_expr(node)
            self.let_lines.append(f"  let {node['id']} : BitVec {node['width']} := {expr}")

        lines.append("def step (s : State) (inp : Input) : State × Output :=")
        if not state_regs:
            lines.append("  let _ := s")
        lines.extend(self.let_lines)

        # Next state assembly
        next_map = self.ir.get("next_state_map", {})
        if state_regs:
            lines.append("  let nextState : State := {")
            for reg in state_regs:
                rname = reg["name"]
                if "array_len" in reg and reg["array_len"] is not None:
                    elems = ", ".join(next_map[f"{rname}[{i}]"] for i in range(reg["array_len"]))
                    lines.append(f"    {rname} := [{elems}]")
                else:
                    lines.append(f"    {rname} := {next_map[rname]}")
            lines.append("  }")
        else:
            lines.append("  let nextState : State := s")

        # Output assembly
        out_map = self.ir["output_map"]
        lines.append("  let out : Output := {")
        for p in self.ir["outputs"]:
            pname = p["name"]
            if "array_len" in p and p["array_len"] is not None:
                if pname in out_map and isinstance(out_map[pname], list):
                    elems = ", ".join(out_map[pname])
                else:
                    elems = ", ".join(out_map[f"{pname}[{i}]"] for i in range(p["array_len"]))
                lines.append(f"    {pname} := [{elems}]")
            else:
                lines.append(f"    {pname} := {out_map[pname]}")
        lines.append("  }")
        lines.append("  (nextState, out)")
        lines.append("")
        lines.append(f"end {self.namespace}")
        lines.append("")
        return "\n".join(lines)


def export_ir_to_lean(ir_path: Path, out_path: Path, namespace: str | None = None) -> Path:
    raw = ir_path.read_bytes()
    sha = ir_sha256_bytes(raw)
    ir = json.loads(raw.decode("utf-8"))
    lean_text = LeanMechExporter(ir, sha, namespace=namespace).emit()
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(lean_text, encoding="utf-8")
    return out_path


def export_ir_dir(ir_dir: Path, out_dir: Path) -> list[Path]:
    ir_files = sorted(ir_dir.glob("*.ir.json"))
    if not ir_files:
        raise FileNotFoundError(f"no *.ir.json files found in {ir_dir}")
    out_dir.mkdir(parents=True, exist_ok=True)
    exported: list[Path] = []
    for ir_path in ir_files:
        mod = ir_path.name.removesuffix(".ir.json")
        exported.append(export_ir_to_lean(ir_path, out_dir / f"Gen_{mod}.lean"))
    return exported


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ir-dir", type=Path, default=DEFAULT_IR_DIR)
    parser.add_argument("--out-dir", type=Path, default=DEFAULT_OUT_DIR)
    parser.add_argument("--ir", type=Path)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()

    if args.ir:
        mod = args.ir.name.removesuffix(".ir.json")
        out = args.out or (args.out_dir / f"Gen_{mod}.lean")
        export_ir_to_lean(args.ir, out)
        print(f"[LEAN-MECH] Exported {out}")
        return 0

    exported = export_ir_dir(args.ir_dir, args.out_dir)
    print(f"[LEAN-MECH] Exported {len(exported)} mechanical Lean 4 modules into {args.out_dir}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
