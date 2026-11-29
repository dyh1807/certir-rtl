#!/usr/bin/env python3
"""Generate per-instance mechanical Lean 4 binding proofs `Bind_rename_N{N}.lean`.

Each generated file imports the exact mechanically exported `Gen_fifo_freelist_rename_N{N}`
and `Gen_ff4_freelist_rename_N{N}` (zero hand transcription) and proves inside the pure
Lean 4 kernel (zero proof placeholders, strictly standard axioms only) that:
  1. `mech_ff4_init_N{N}`  : `Gen_ff4_freelist_rename_N{N}.initState` == `hwFF4Init iw` (by `rfl`)
  2. `mech_fifo_init_N{N}` : `Gen_fifo_freelist_rename_N{N}.initState` == `hwFIFOInit iw` (by `rfl`)
  3. `mech_ff4_step_N{N}`  : forall s inp, `Gen_ff4_freelist_rename_N{N}.step s inp` == `hwFF4Step iw` (by `rfl`)
  4. `mech_fifo_step_N{N}` : forall s inp, `Gen_fifo_freelist_rename_N{N}.step s inp` == `hwFIFOStep iw` (by `rfl`)
  5. `mech_step_work_conserving_N{N}` : composes mechanical step equivalence with
     `HWRenameRefinement.hw_step_free_count_and_alloc_ok_exact`
  6. `mech_trace_bisim_N{N}` : composes mechanical init equivalence with
     `HWRenameRefinement.hw_rename_end_to_end_certified`
"""

from __future__ import annotations

import argparse
from pathlib import Path
from typing import Iterable

HERE = Path(__file__).resolve().parent
DEFAULT_OUT_DIR = HERE / "generated_v03"
SIZES = (8, 16, 32, 64, 128)


def render_binding(n: int) -> str:
    if n < 8 or (n & (n - 1)) != 0:
        raise ValueError(f"size N must be a power of two >= 8, got {n}")
    iw = n.bit_length() - 1
    return f"""import IRPrimitives
import HWRenameRefinement
import Gen_ff4_freelist_rename_N{n}
import Gen_fifo_freelist_rename_N{n}

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

/-! Mechanical Binding Proof for N = {n} (iw = {iw}).
    Binds the EXACT mechanically exported `Gen_ff4_freelist_rename_N{n}` and
    `Gen_fifo_freelist_rename_N{n}` directly to `HWRenameRefinement` & `StatefulRenameBisim`
    purely inside the Lean 4 kernel (zero proof placeholders, zero external SAT/compiler trust,
    strictly standard axioms only). -/

namespace Bind_rename_N{n}

open IRPrimitives
open StatefulRenameBisim
open HWRenameRefinement

def toHWFF4State (s : Gen_ff4_freelist_rename_N{n}.State) : HWFF4State {iw} :=
  ⟨s.free_mask, s.ckpt_mask, s.arch_mask, s.ckpt_valid, s.rat, s.ckpt_rat, s.arch_rat⟩

def toHWFF4Input (inp : Gen_ff4_freelist_rename_N{n}.Input) : HWRenameInput {iw} :=
  ⟨inp.req_valid, inp.req_rd, inp.commit_valid, inp.commit_rd, inp.commit_new_phys,
   inp.commit_old_phys, inp.take_ckpt, inp.resolve_ckpt, inp.flush_ckpt, inp.flush_arch⟩

def toHWFF4Output (out : Gen_ff4_freelist_rename_N{n}.Output) : HWRenameOutput {iw} :=
  ⟨out.free_count, out.alloc_ok, out.alloc_phys, out.rat_out, out.arch_rat_out⟩

def toHWFIFOState (s : Gen_fifo_freelist_rename_N{n}.State) : HWFIFOState {iw} :=
  ⟨s.fifo_mem, s.head, s.tail, s.ckpt_head, s.arch_head, s.free_cnt, s.ckpt_cnt,
   s.ckpt_valid, s.rat, s.ckpt_rat, s.arch_rat⟩

def toHWFIFOInput (inp : Gen_fifo_freelist_rename_N{n}.Input) : HWRenameInput {iw} :=
  ⟨inp.req_valid, inp.req_rd, inp.commit_valid, inp.commit_rd, inp.commit_new_phys,
   inp.commit_old_phys, inp.take_ckpt, inp.resolve_ckpt, inp.flush_ckpt, inp.flush_arch⟩

def toHWFIFOOutput (out : Gen_fifo_freelist_rename_N{n}.Output) : HWRenameOutput {iw} :=
  ⟨out.free_count, out.alloc_ok, out.alloc_phys, out.rat_out, out.arch_rat_out⟩

theorem mech_ff4_init_N{n} :
    toHWFF4State Gen_ff4_freelist_rename_N{n}.initState = hwFF4Init {iw} := rfl

theorem mech_fifo_init_N{n} :
    toHWFIFOState Gen_fifo_freelist_rename_N{n}.initState = hwFIFOInit {iw} := rfl

theorem mech_ff4_step_N{n}
    (s : Gen_ff4_freelist_rename_N{n}.State)
    (inp : Gen_ff4_freelist_rename_N{n}.Input) :
    let res := Gen_ff4_freelist_rename_N{n}.step s inp
    (toHWFF4State res.1, toHWFF4Output res.2) = hwFF4Step {iw} (toHWFF4State s) (toHWFF4Input inp) := rfl

theorem mech_fifo_step_N{n}
    (s : Gen_fifo_freelist_rename_N{n}.State)
    (inp : Gen_fifo_freelist_rename_N{n}.Input) :
    let res := Gen_fifo_freelist_rename_N{n}.step s inp
    (toHWFIFOState res.1, toHWFIFOOutput res.2) = hwFIFOStep {iw} (toHWFIFOState s) (toHWFIFOInput inp) := rfl

/-- End-to-end mechanical work-conservation & grant-equivalence theorem on the EXACT
    exported `Gen_ff4_freelist_rename_N{n}.step` and `Gen_fifo_freelist_rename_N{n}.step`! -/
theorem mech_step_work_conserving_N{n}
    (sFF4 : Gen_ff4_freelist_rename_N{n}.State)
    (sFIFO : Gen_fifo_freelist_rename_N{n}.State)
    (inpFF4 : Gen_ff4_freelist_rename_N{n}.Input)
    (inpFIFO : Gen_fifo_freelist_rename_N{n}.Input)
    (hInp : toHWFF4Input inpFF4 = toHWFIFOInput inpFIFO)
    (hLen : sFF4.free_mask.length = {n})
    (hCnt : sFIFO.free_cnt.toNat = popcount (sFF4.free_mask.map bv1ToBool))
    (hCkpt : sFF4.ckpt_valid = sFIFO.ckpt_valid) :
    let outFF4  := (Gen_ff4_freelist_rename_N{n}.step sFF4 inpFF4).2
    let outFIFO := (Gen_fifo_freelist_rename_N{n}.step sFIFO inpFIFO).2
    outFF4.free_count = outFIFO.free_count ∧ outFF4.alloc_ok = outFIFO.alloc_ok := by
  have h1 := congrArg Prod.snd (mech_ff4_step_N{n} sFF4 inpFF4)
  have h2 := congrArg Prod.snd (mech_fifo_step_N{n} sFIFO inpFIFO)
  dsimp only at h1 h2
  have hMain := hw_step_free_count_and_alloc_ok_exact {iw} (by decide)
    (toHWFF4State sFF4) (toHWFIFOState sFIFO) (toHWFF4Input inpFF4)
    (by simpa [toHWFF4State] using hLen) (by simpa [toHWFIFOState, toHWFF4State] using hCnt)
    (by simpa [toHWFF4State, toHWFIFOState] using hCkpt)
  rw [← hInp] at h2
  have hf : (toHWFF4Output (Gen_ff4_freelist_rename_N{n}.step sFF4 inpFF4).2).free_count =
      (toHWFIFOOutput (Gen_fifo_freelist_rename_N{n}.step sFIFO inpFIFO).2).free_count := by
    rw [h1, h2]; exact hMain.1
  have ho : (toHWFF4Output (Gen_ff4_freelist_rename_N{n}.step sFF4 inpFF4).2).alloc_ok =
      (toHWFIFOOutput (Gen_fifo_freelist_rename_N{n}.step sFIFO inpFIFO).2).alloc_ok := by
    rw [h1, h2]; exact hMain.2.1
  exact ⟨hf, ho⟩

theorem mech_trace_bisim_N{n} (trace : List (RenameEvent 4)) :
    (Gen_ff4_freelist_rename_N{n}.initState.free_mask.map bv1ToBool = (initFF4 4 {n}).freeMask ∧
     fifoSlice Gen_fifo_freelist_rename_N{n}.initState.fifo_mem
       Gen_fifo_freelist_rename_N{n}.initState.head
       Gen_fifo_freelist_rename_N{n}.initState.free_cnt.toNat = (initFIFO 4 {n}).fifo) ∧
    (let (s1f, obs1) := runTraceFIFO (initFIFO 4 {n}) trace
     let (s2f, obs2) := runTraceFF4 (initFF4 4 {n}) trace
     obs1 = obs2 ∧ ∃ π : PhysPerm {n}, RenameBisim 4 {n} π s1f s2f) := by
  have h := hw_rename_end_to_end_certified {iw} (by decide) trace
  simpa [← mech_ff4_init_N{n}, ← mech_fifo_init_N{n}, toHWFF4State, toHWFIFOState] using h

end Bind_rename_N{n}

#print axioms Bind_rename_N{n}.mech_ff4_init_N{n}
#print axioms Bind_rename_N{n}.mech_fifo_init_N{n}
#print axioms Bind_rename_N{n}.mech_ff4_step_N{n}
#print axioms Bind_rename_N{n}.mech_fifo_step_N{n}
#print axioms Bind_rename_N{n}.mech_step_work_conserving_N{n}
#print axioms Bind_rename_N{n}.mech_trace_bisim_N{n}
"""


def generate_bindings(out_dir: Path = DEFAULT_OUT_DIR, sizes: Iterable[int] = SIZES) -> list[Path]:
    out_dir.mkdir(parents=True, exist_ok=True)
    paths: list[Path] = []
    for n in sizes:
        p = out_dir / f"Bind_rename_N{n}.lean"
        p.write_text(render_binding(n), encoding="utf-8")
        paths.append(p)
    return paths


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out-dir", type=Path, default=DEFAULT_OUT_DIR)
    parser.add_argument("--sizes", type=int, nargs="+", default=list(SIZES))
    args = parser.parse_args()
    paths = generate_bindings(args.out_dir, sizes=args.sizes)
    print(f"[BIND] Generated {len(paths)} mechanical Lean binding modules in {args.out_dir}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
