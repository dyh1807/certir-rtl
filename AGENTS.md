# AGENTS.md — CertIR-RTL Harness Rules

This repository is developed under a strict multi-oracle hardware harness connecting C++ control-plane models, a typed Hardware IR, Lean 4 formal equivalence proofs, and synthesizable SystemVerilog RTL.

## Core Rules

1. **`make check` is the mandatory merge gate.** Nothing is complete until `make check` (`hygiene`, `cosim`, `ppa`, `lean`) passes with exit code 0.
2. **Zero `sorry` policy.** Any `sorry` or `sorryAx` in `lean_equiv/*.lean` or generated Lean proofs is an automatic failure.
3. **Deterministic compilation only.** `C -> IR -> SystemVerilog` lowering must be 100% deterministic (Clang AST / typed IR passes). Never rely on non-deterministic LLM text generation to bypass deterministic lowering or verification.
4. **Clean separation of layers:**
   - Keep `c_src/` clean, readable, word-level `cur/next` C++17 (architectural / cycle-changing exploration).
   - Keep cycle-preserving structural timing rewrites (`O(N)` chain -> `O(log N)` tree, mux factoring, prefix trees) in `c2ir/` IR passes certified by `lean_equiv/`.
5. **Single source of truth for Hardware IR:** `docs/ir_spec.md` defines the exact IR JSON contract shared by `c2ir/`, `lean_equiv/`, and `eval_ppa/`. Any schema change must update `docs/ir_spec.md` and pass all 3 consumers in the same PR.
6. **Public-repo privacy & portability:** Never commit hardcoded personal paths (`/home/<user>`), proprietary foundry/PDK names, `.db`/`.ddc` binaries, or local logs. Tool discovery must use environment variables (`CLANG`, `YOSYS`, `LEAN`, `VERILATOR`) or `PATH` lookup.
7. **Git branching discipline:** Keep `main` always green. Work on short-lived `feat/*`, `ir/*`, `lean/*`, `ppa/*`, or `fix/*` branches and open PRs with passing `make check`.
