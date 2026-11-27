#!/usr/bin/env python3
"""Repository hygiene, privacy, and zero-sorry static gate for certir-rtl."""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
TEXT_EXTS = {".py", ".hpp", ".cpp", ".h", ".c", ".sv", ".lean", ".md", ".yml", ".yaml", ".lib", ".toml"}
IGNORE_DIRS = {".git", "out", "build", "__pycache__", "generated"}

BANNED_PATTERNS = [
    (re.compile(r"/home/[a-zA-Z0-9._-]+/"), "hardcoded personal /home/<user> path"),
    (re.compile(r"\b(smic12|smic|tsmc|synopsys_pdk)\b", re.IGNORECASE), "proprietary foundry/PDK identifier"),
    (re.compile(r"\b(descfly|qm4|iprc)\b", re.IGNORECASE), "internal host/user identifier"),
]
SORRY_RE = re.compile(r"\bsorry(?:Ax)?\b")


def iter_tracked_candidates():
    for p in sorted(ROOT.rglob("*")):
        if not p.is_file():
            continue
        if any(part in IGNORE_DIRS for part in p.relative_to(ROOT).parts):
            continue
        if p.name == "Makefile" or p.suffix in TEXT_EXTS:
            yield p


def main() -> int:
    errors = []
    checked = 0
    for p in iter_tracked_candidates():
        rel = p.relative_to(ROOT)
        if str(rel) == "scripts/check_hygiene.py":
            continue
        checked += 1
        text = p.read_text(encoding="utf-8", errors="replace")
        for pat, desc in BANNED_PATTERNS:
            for idx, line in enumerate(text.splitlines(), 1):
                if pat.search(line):
                    errors.append(f"{rel}:{idx}: {desc} -> {line.strip()[:100]}")
        if p.suffix == ".lean":
            for idx, line in enumerate(text.splitlines(), 1):
                if SORRY_RE.search(line):
                    errors.append(f"{rel}:{idx}: forbidden Lean placeholder (sorry/sorryAx)")
    if errors:
        print(f"[HYGIENE] FAILED ({len(errors)} issue(s) across {checked} files):", file=sys.stderr)
        for err in errors:
            print("  -", err, file=sys.stderr)
        return 1
    print(f"[HYGIENE] PASS ({checked} files checked, 0 privacy/hardcoded-path/sorry violations).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
