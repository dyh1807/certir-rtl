#!/usr/bin/env python3
"""Repository hygiene, privacy, and zero-sorry static gate for certir-rtl.

Scans all tracked source/doc directories (including ir_core/, c2ir/, c_src/,
lean_equiv/, eval_ppa/, tests/, scripts/, docs/, .github/) for:
  - Hardcoded personal /home/<user> paths
  - Proprietary foundry / PDK / library identifiers and binary artifacts
  - Internal host / user identifiers
  - Forbidden Lean 4 placeholders (sorry / sorryAx)
"""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
TEXT_EXTS = {
    ".py", ".hpp", ".cpp", ".h", ".c", ".sv", ".v", ".lean",
    ".md", ".yml", ".yaml", ".lib", ".toml", ".txt", ".sh",
}
BANNED_BINARY_EXTS = {".db", ".ddc"}
IGNORE_DIRS = {".git", "out", "build", "__pycache__", "generated", ".lake"}

BANNED_PATTERNS = [
    (re.compile(r"/home/[a-zA-Z0-9._-]+/"), "hardcoded personal /home/<user> path"),
    (
        re.compile(r"(?<![A-Za-z])(smic12|smic|tsmc|scc012[a-z0-9]*|scc12[a-z0-9]*|synopsys_pdk)(?![A-Za-z])", re.IGNORECASE),
        "proprietary foundry/PDK identifier",
    ),
    (
        re.compile(r"(?<![A-Za-z])ulvt(?![A-Za-z])", re.IGNORECASE),
        "proprietary ULVT library/cell identifier",
    ),
    (
        re.compile(r"[A-Za-z0-9_/-]+\.(?:db|ddc)\b", re.IGNORECASE),
        "proprietary compiled synthesis database (.db/.ddc) reference",
    ),
    (
        re.compile(r"(?<![A-Za-z])(descfly|qm4|iprc|eda-\d+)(?![A-Za-z])", re.IGNORECASE),
        "internal host/user identifier",
    ),
]
SORRY_RE = re.compile(r"\bsorry(?:Ax)?\b")


def iter_all_files(root: pathlib.Path = ROOT):
    for p in sorted(root.rglob("*")):
        if not p.is_file():
            continue
        if any(part in IGNORE_DIRS for part in p.relative_to(root).parts):
            continue
        yield p


def check_text(rel: str, text: str, *, is_lean: bool = False) -> list[str]:
    errors: list[str] = []
    for pat, desc in BANNED_PATTERNS:
        for idx, line in enumerate(text.splitlines(), 1):
            if pat.search(line):
                errors.append(f"{rel}:{idx}: {desc} -> {line.strip()[:100]}")
    if is_lean:
        for idx, line in enumerate(text.splitlines(), 1):
            if SORRY_RE.search(line):
                errors.append(f"{rel}:{idx}: forbidden Lean placeholder (sorry/sorryAx)")
    return errors


def scan_repo(root: pathlib.Path = ROOT) -> tuple[int, list[str]]:
    errors: list[str] = []
    checked = 0
    for p in iter_all_files(root):
        rel = str(p.relative_to(root))
        if rel == "scripts/check_hygiene.py":
            continue
        if p.suffix.lower() in BANNED_BINARY_EXTS:
            errors.append(f"{rel}: forbidden binary synthesis artifact ({p.suffix})")
            checked += 1
            continue
        if p.name == "Makefile" or p.suffix in TEXT_EXTS:
            checked += 1
            text = p.read_text(encoding="utf-8", errors="replace")
            errors.extend(check_text(rel, text, is_lean=(p.suffix == ".lean")))
    return checked, errors


def main() -> int:
    checked, errors = scan_repo(ROOT)
    if errors:
        print(f"[HYGIENE] FAILED ({len(errors)} issue(s) across {checked} files):", file=sys.stderr)
        for err in errors:
            print("  -", err, file=sys.stderr)
        return 1
    print(f"[HYGIENE] PASS ({checked} files checked, 0 privacy/hardcoded-path/PDK/sorry violations).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
