"""Embedded Python Core IR v0.2 builder for CertIR-RTL.

Constructs typed, validated Hardware IR JSON directly in Python without
depending on Clang AST quirks, while remaining 100% interoperable with
c2ir/ir_to_sv.py, c2ir/ir_lint.py, c2ir/verify_tv.py, eval_ppa/, and lean_equiv/.
"""

from .builder import (
    BINARY_WORD_OPS,
    IR_VERSION,
    MACRO_OPS,
    ONEHOT_OPS,
    PREFIX_OPS,
    SELECT_OPS,
    SHIFT_OPS,
    SUPPORTED_IR_VERSIONS,
    VARIANTS,
    IRBuilder,
    IRValidationError,
    Signal,
    Top4Signals,
    analyze_realizability,
    read_ir_json,
    validate_ir,
    write_ir_json,
)

__all__ = [
    "BINARY_WORD_OPS",
    "IR_VERSION",
    "MACRO_OPS",
    "ONEHOT_OPS",
    "PREFIX_OPS",
    "SELECT_OPS",
    "SHIFT_OPS",
    "SUPPORTED_IR_VERSIONS",
    "VARIANTS",
    "IRBuilder",
    "IRValidationError",
    "Signal",
    "Top4Signals",
    "analyze_realizability",
    "read_ir_json",
    "validate_ir",
    "write_ir_json",
]
