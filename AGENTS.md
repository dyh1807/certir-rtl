# AGENTS.md — CertIR-RTL Harness Rules

This repository is developed under a strict multi-oracle hardware harness connecting C++ control-plane models, an embedded Python Core IR builder (`ir_core/`, supporting combinational v0.2 and stateful v0.3 IR), a typed Hardware IR (`docs/ir_spec.md`), pre-synthesis anti-pattern linting, Yosys formal Translation Validation (combinational and one-step evert-DFF sequential), Lean 4 formal equivalence/contract/sequential/mechanical-export proofs, and synthesizable SystemVerilog RTL.

## Core Rules

1. **`make check` is the mandatory merge gate.** Nothing is complete until `make check` (`hygiene`, `c2ir`, `lint-ir`, `tv`, `cosim`, `ppa`, `lean`, `seq-ir`, `seq-tv`, `seq-lean`, `test`) passes with exit code 0.
2. **Zero `sorry` policy.** Any `sorry` or `sorryAx` in `lean_equiv/*.lean` or generated Lean proofs is an automatic failure. In the v0.3 mechanical proof suite, all public theorems must also pass `#print axioms` audit using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `bv_decide` / `Lean.ofReduceBool`.
3. **Deterministic compilation only.** `C -> IR -> SystemVerilog`, `ir_core -> IR -> SystemVerilog`, and `IR v0.3 -> Lean 4` mechanical export must be 100% deterministic (Clang AST / typed IR passes). Never rely on non-deterministic LLM text generation to bypass deterministic lowering or verification.
4. **Clean separation of layers:**
   - Keep `c_src/` clean, readable, word-level `cur/next` C++17 (architectural / cycle-changing exploration), or construct combinational/stateful Hardware IR directly via `ir_core/`.
   - Keep cycle-preserving structural timing rewrites (`O(N)` chain -> `O(log N)` tree, pure-boolean `find_first4_tree`, mux factoring, prefix trees) in `c2ir/` IR passes certified by `lean_equiv/` and `c2ir/verify_tv.py`, and certify stateful/latency-changing rewrites end-to-end via the v0.3 two-layer chain (mechanical Lean 4 refinement + one-step evert-DFF SV TV).
5. **Single source of truth for Hardware IR:** `docs/ir_spec.md` defines the exact IR JSON contract (v0.1, v0.2 & v0.3) shared by `ir_core/`, `c2ir/`, `lean_equiv/`, and `eval_ppa/`. Any schema change must update `docs/ir_spec.md` and pass all consumers in the same PR.
6. **Public-repo privacy & portability:** Never commit hardcoded personal paths (`/home/<user>`), proprietary foundry/PDK names, `.db`/`.ddc` binaries, proprietary Vt library identifiers, or local logs. Tool discovery must use environment variables (`CLANG`, `YOSYS`, `YOSYS_ABC`, `LEAN`, `VERILATOR`) or `PATH` lookup.
7. **Git branching discipline:** Keep `main` always green. Work on short-lived `feat/*`, `ir/*`, `lean/*`, `ppa/*`, or `fix/*` branches and open PRs with passing `make check`.
