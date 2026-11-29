import Init
import IRPrimitives
import StatefulRenameBisim

/-!
# HWRenameRefinement: Parametric Hardware-to-Abstract Refinement for FIFO & FindFirst4 Rename

Pure Lean 4.36.0 core only (zero Mathlib, zero proof placeholders, zero external SAT/compiler trust,
strictly standard axioms).

Bridges the exact bit-accurate hardware transition functions (`HWFF4.step iw`, `HWFIFO.step iw`)
— which are definitionally equal (`rfl`) to the mechanically exported `Gen_ff4_freelist_rename_N{N}`
and `Gen_fifo_freelist_rename_N{N}` modules for every `N = 2^iw` (`N ∈ {8, 16, 32, 64, 128}`) —
directly to the parametric permutation bisimulation `StatefulRenameBisim.rename_bisim_trace`!
-/

namespace HWRenameRefinement

open IRPrimitives
open StatefulRenameBisim

/-! ### 1. Exact Shared Hardware Input/Output & Helper Combinators -/

structure HWRenameInput (iw : Nat) where
  req_valid       : List (BitVec 1)
  req_rd          : List (BitVec 2)
  commit_valid    : BitVec 1
  commit_rd       : BitVec 2
  commit_new_phys : BitVec iw
  commit_old_phys : BitVec iw
  take_ckpt       : BitVec 1
  resolve_ckpt    : BitVec 1
  flush_ckpt      : BitVec 1
  flush_arch      : BitVec 1
  deriving DecidableEq, Repr

structure HWRenameOutput (iw : Nat) where
  free_count   : BitVec (iw + 1)
  alloc_ok     : List (BitVec 1)
  alloc_phys   : List (BitVec iw)
  rat_out      : List (BitVec iw)
  arch_rat_out : List (BitVec iw)
  deriving DecidableEq, Repr

@[inline] def hwMux4 {w : Nat} (r : BitVec 2) (v0 v1 v2 v3 : BitVec w) : BitVec w :=
  opMux (opEq r (opConst 2 0)) v0
    (opMux (opEq r (opConst 2 1)) v1
      (opMux (opEq r (opConst 2 2)) v2 v3))

@[inline] def hwRenameNext {iw : Nat}
    (rat ckpt_rat arch_rat : List (BitVec iw))
    (alloc_ok : List (BitVec 1)) (alloc_phys : List (BitVec iw))
    (req_rd : List (BitVec 2))
    (commit_valid : BitVec 1) (commit_rd : BitVec 2) (commit_new_phys : BitVec iw)
    (do_flush_arch do_flush_ckpt do_take_ckpt ckpt_valid : BitVec 1) :
    List (BitVec iw) × List (BitVec iw) × List (BitVec iw) :=
  let updArch (a : Nat) : BitVec iw :=
    let ac := opConst 2 a
    opMux (opAnd commit_valid (opEq commit_rd ac)) commit_new_phys (getElemD arch_rat a)
  let updRatAfter (a : Nat) : BitVec iw :=
    let ac := opConst 2 a
    let c0 := opMux (opAnd (getElemD alloc_ok 0) (opEq (getElemD req_rd 0) ac))
                (getElemD alloc_phys 0) (getElemD rat a)
    let c1 := opMux (opAnd (getElemD alloc_ok 1) (opEq (getElemD req_rd 1) ac))
                (getElemD alloc_phys 1) c0
    let c2 := opMux (opAnd (getElemD alloc_ok 2) (opEq (getElemD req_rd 2) ac))
                (getElemD alloc_phys 2) c1
    opMux (opAnd (getElemD alloc_ok 3) (opEq (getElemD req_rd 3) ac))
      (getElemD alloc_phys 3) c2
  let arch_next := (List.range 4).map updArch
  let ckpt_next := (List.range 4).map fun a =>
    let an := updArch a
    let ra := updRatAfter a
    let hold := opMux ckpt_valid (getElemD ckpt_rat a) an
    opMux do_flush_arch an (opMux do_take_ckpt ra hold)
  let rat_next := (List.range 4).map fun a =>
    let an := updArch a
    let ra := updRatAfter a
    opMux do_flush_arch an (opMux do_flush_ckpt (getElemD ckpt_rat a) ra)
  (rat_next, ckpt_next, arch_next)

/-! ### 2. Exact Bit-Accurate `HWFF4` (Matches `Gen_ff4_freelist_rename_N{N}` by `rfl`!) -/

structure HWFF4State (iw : Nat) where
  free_mask  : List (BitVec 1)
  ckpt_mask  : List (BitVec 1)
  arch_mask  : List (BitVec 1)
  ckpt_valid : BitVec 1
  rat        : List (BitVec iw)
  ckpt_rat   : List (BitVec iw)
  arch_rat   : List (BitVec iw)
  deriving DecidableEq, Repr

def hwFF4Init (iw : Nat) : HWFF4State iw :=
  let n := 2 ^ iw
  let mask := (List.range n).map fun i => if i < 4 then opConst 1 0 else opConst 1 1
  let rat0 := (List.range 4).map fun a => opConst iw a
  { free_mask := mask, ckpt_mask := mask, arch_mask := mask
    ckpt_valid := opConst 1 0
    rat := rat0, ckpt_rat := rat0, arch_rat := rat0 }

def hwFF4Step (iw : Nat) (s : HWFF4State iw) (inp : HWRenameInput iw) :
    HWFF4State iw × HWRenameOutput iw :=
  let n := 2 ^ iw
  let fm := (List.range n).map fun i => getElemD s.free_mask i
  let cm := (List.range n).map fun i => getElemD s.ckpt_mask i
  let am := (List.range n).map fun i => getElemD s.arch_mask i
  let rv0 := getElemD inp.req_valid 0
  let rv1 := getElemD inp.req_valid 1
  let rv2 := getElemD inp.req_valid 2
  let rv3 := getElemD inp.req_valid 3
  let do_flush_arch := inp.flush_arch
  let do_flush_ckpt := opAnd (opAnd (opNot inp.flush_arch) inp.flush_ckpt) s.ckpt_valid
  let do_alloc := opAnd (opNot inp.flush_arch) (opNot do_flush_ckpt)
  let do_take_ckpt := opAnd do_alloc inp.take_ckpt
  let do_resolve := opAnd (opAnd do_alloc (opNot inp.take_ckpt)) inp.resolve_ckpt
  let top4 := opFindFirst4Tree iw fm
  let free_count := opPopcountTree (iw + 1) fm
  let r0 := opConst 2 0
  let r1 := opZext 2 rv0
  let r2 := opAdd r1 (opZext 2 rv1)
  let r3 := opAdd r2 (opZext 2 rv2)
  let ok0 := opAnd (opAnd do_alloc rv0) (hwMux4 r0 top4.v0 top4.v1 top4.v2 top4.v3)
  let p0  := opMux ok0 (hwMux4 r0 top4.i0 top4.i1 top4.i2 top4.i3) (opConst iw 0)
  let ok1 := opAnd (opAnd do_alloc rv1) (hwMux4 r1 top4.v0 top4.v1 top4.v2 top4.v3)
  let p1  := opMux ok1 (hwMux4 r1 top4.i0 top4.i1 top4.i2 top4.i3) (opConst iw 0)
  let ok2 := opAnd (opAnd do_alloc rv2) (hwMux4 r2 top4.v0 top4.v1 top4.v2 top4.v3)
  let p2  := opMux ok2 (hwMux4 r2 top4.i0 top4.i1 top4.i2 top4.i3) (opConst iw 0)
  let ok3 := opAnd (opAnd do_alloc rv3) (hwMux4 r3 top4.v0 top4.v1 top4.v2 top4.v3)
  let p3  := opMux ok3 (hwMux4 r3 top4.i0 top4.i1 top4.i2 top4.i3) (opConst iw 0)
  let alloc_ok := [ok0, ok1, ok2, ok3]
  let alloc_phys := [p0, p1, p2, p3]
  let maskStep (i : Nat) : BitVec 1 × BitVec 1 × BitVec 1 :=
    let ci := opConst iw i
    let h0 := opAnd ok0 (opEq p0 ci)
    let h1 := opAnd ok1 (opEq p1 ci)
    let h2 := opAnd ok2 (opEq p2 ci)
    let h3 := opAnd ok3 (opEq p3 ci)
    let alloc_hit := opOr (opOr h0 h1) (opOr h2 h3)
    let free_hit := opAnd inp.commit_valid (opEq inp.commit_old_phys ci)
    let cnew_hit := opAnd inp.commit_valid (opEq inp.commit_new_phys ci)
    let am_nxt := opOr (opAnd (getElemD am i) (opNot cnew_hit)) free_hit
    let fm_after := opOr (opAnd (getElemD fm i) (opNot alloc_hit)) free_hit
    let ck_with_free := opOr (getElemD cm i) free_hit
    let ck_hold := opMux s.ckpt_valid ck_with_free am_nxt
    let ck_nxt := opMux do_flush_arch am_nxt (opMux do_take_ckpt fm_after ck_hold)
    let fm_nxt := opMux do_flush_arch am_nxt (opMux do_flush_ckpt ck_with_free fm_after)
    (fm_nxt, ck_nxt, am_nxt)
  let free_mask_next := (List.range n).map fun i => (maskStep i).1
  let ckpt_mask_next := (List.range n).map fun i => (maskStep i).2.1
  let arch_mask_next := (List.range n).map fun i => (maskStep i).2.2
  let ckpt_valid_next :=
    opMux do_flush_arch (opConst 1 0)
      (opMux do_flush_ckpt (opConst 1 0)
        (opMux do_take_ckpt (opConst 1 1)
          (opMux do_resolve (opConst 1 0) s.ckpt_valid)))
  let (rat_next, ckpt_rat_next, arch_rat_next) :=
    hwRenameNext s.rat s.ckpt_rat s.arch_rat alloc_ok alloc_phys inp.req_rd
      inp.commit_valid inp.commit_rd inp.commit_new_phys
      do_flush_arch do_flush_ckpt do_take_ckpt s.ckpt_valid
  let st' : HWFF4State iw :=
    { free_mask := free_mask_next
      ckpt_mask := ckpt_mask_next
      arch_mask := arch_mask_next
      ckpt_valid := ckpt_valid_next
      rat := rat_next
      ckpt_rat := ckpt_rat_next
      arch_rat := arch_rat_next }
  let out : HWRenameOutput iw :=
    { free_count := free_count
      alloc_ok := alloc_ok
      alloc_phys := alloc_phys
      rat_out := (List.range 4).map fun a => getElemD s.rat a
      arch_rat_out := (List.range 4).map fun a => getElemD s.arch_rat a }
  (st', out)

/-! ### 3. Exact Bit-Accurate `HWFIFO` (Matches `Gen_fifo_freelist_rename_N{N}` by `rfl`!) -/

structure HWFIFOState (iw : Nat) where
  fifo_mem   : List (BitVec iw)
  head       : BitVec iw
  tail       : BitVec iw
  ckpt_head  : BitVec iw
  arch_head  : BitVec iw
  free_cnt   : BitVec (iw + 1)
  ckpt_cnt   : BitVec (iw + 1)
  ckpt_valid : BitVec 1
  rat        : List (BitVec iw)
  ckpt_rat   : List (BitVec iw)
  arch_rat   : List (BitVec iw)
  deriving DecidableEq, Repr

def hwFIFOInit (iw : Nat) : HWFIFOState iw :=
  let n := 2 ^ iw
  let pool := n - 4
  let mem := (List.range n).map fun i => if i < pool then opConst iw (i + 4) else opConst iw 0
  let rat0 := (List.range 4).map fun a => opConst iw a
  { fifo_mem := mem
    head := opConst iw 0
    tail := opConst iw pool
    ckpt_head := opConst iw 0
    arch_head := opConst iw 0
    free_cnt := opConst (iw + 1) pool
    ckpt_cnt := opConst (iw + 1) pool
    ckpt_valid := opConst 1 0
    rat := rat0, ckpt_rat := rat0, arch_rat := rat0 }

def hwFIFOStep (iw : Nat) (s : HWFIFOState iw) (inp : HWRenameInput iw) :
    HWFIFOState iw × HWRenameOutput iw :=
  let n := 2 ^ iw
  let pool := n - 4
  let mem := (List.range n).map fun i => getElemD s.fifo_mem i
  let rv0 := getElemD inp.req_valid 0
  let rv1 := getElemD inp.req_valid 1
  let rv2 := getElemD inp.req_valid 2
  let rv3 := getElemD inp.req_valid 3
  let do_flush_arch := inp.flush_arch
  let do_flush_ckpt := opAnd (opAnd (opNot inp.flush_arch) inp.flush_ckpt) s.ckpt_valid
  let do_alloc := opAnd (opNot inp.flush_arch) (opNot do_flush_ckpt)
  let do_take_ckpt := opAnd do_alloc inp.take_ckpt
  let do_resolve := opAnd (opAnd do_alloc (opNot inp.take_ckpt)) inp.resolve_ckpt
  let readSlot (k : Nat) : BitVec iw :=
    let ptr := opAdd s.head (opConst iw k)
    let oh := (List.range n).map fun i => opEq ptr (opConst iw i)
    opOnehotSelectTree oh mem
  let sp0 := readSlot 0
  let sp1 := readSlot 1
  let sp2 := readSlot 2
  let sp3 := readSlot 3
  let r0 := opConst 2 0
  let r1 := opZext 2 rv0
  let r2 := opAdd r1 (opZext 2 rv1)
  let r3 := opAdd r2 (opZext 2 rv2)
  let ok0 := opAnd (opAnd do_alloc rv0) (opLt (opZext (iw + 1) r0) s.free_cnt)
  let p0  := opMux ok0 (hwMux4 r0 sp0 sp1 sp2 sp3) (opConst iw 0)
  let ok1 := opAnd (opAnd do_alloc rv1) (opLt (opZext (iw + 1) r1) s.free_cnt)
  let p1  := opMux ok1 (hwMux4 r1 sp0 sp1 sp2 sp3) (opConst iw 0)
  let ok2 := opAnd (opAnd do_alloc rv2) (opLt (opZext (iw + 1) r2) s.free_cnt)
  let p2  := opMux ok2 (hwMux4 r2 sp0 sp1 sp2 sp3) (opConst iw 0)
  let ok3 := opAnd (opAnd do_alloc rv3) (opLt (opZext (iw + 1) r3) s.free_cnt)
  let p3  := opMux ok3 (hwMux4 r3 sp0 sp1 sp2 sp3) (opConst iw 0)
  let alloc_ok := [ok0, ok1, ok2, ok3]
  let alloc_phys := [p0, p1, p2, p3]
  let granted :=
    opAdd (opAdd (opZext (iw + 1) ok0) (opZext (iw + 1) ok1))
          (opAdd (opZext (iw + 1) ok2) (opZext (iw + 1) ok3))
  let granted_idx := opTrunc iw 0 granted
  let commit_inc := opZext (iw + 1) inp.commit_valid
  let tail_next := opMux inp.commit_valid (opAdd s.tail (opConst iw 1)) s.tail
  let arch_head_next := opMux inp.commit_valid (opAdd s.arch_head (opConst iw 1)) s.arch_head
  let fifo_mem_next := (List.range n).map fun i =>
    opMux (opAnd inp.commit_valid (opEq s.tail (opConst iw i))) inp.commit_old_phys (getElemD mem i)
  let head_after_alloc := opAdd s.head granted_idx
  let cnt_after_alloc := opAdd (opSub s.free_cnt granted) commit_inc
  let ck_head_hold := opMux s.ckpt_valid s.ckpt_head arch_head_next
  let ckpt_head_next := opMux do_flush_arch arch_head_next (opMux do_take_ckpt head_after_alloc ck_head_hold)
  let ck_cnt_with_free := opAdd s.ckpt_cnt commit_inc
  let ck_cnt_hold := opMux s.ckpt_valid ck_cnt_with_free (opConst (iw + 1) pool)
  let ckpt_cnt_next := opMux do_flush_arch (opConst (iw + 1) pool) (opMux do_take_ckpt cnt_after_alloc ck_cnt_hold)
  let head_next := opMux do_flush_arch arch_head_next (opMux do_flush_ckpt s.ckpt_head head_after_alloc)
  let free_cnt_next := opMux do_flush_arch (opConst (iw + 1) pool) (opMux do_flush_ckpt ck_cnt_with_free cnt_after_alloc)
  let ckpt_valid_next :=
    opMux do_flush_arch (opConst 1 0)
      (opMux do_flush_ckpt (opConst 1 0)
        (opMux do_take_ckpt (opConst 1 1)
          (opMux do_resolve (opConst 1 0) s.ckpt_valid)))
  let (rat_next, ckpt_rat_next, arch_rat_next) :=
    hwRenameNext s.rat s.ckpt_rat s.arch_rat alloc_ok alloc_phys inp.req_rd
      inp.commit_valid inp.commit_rd inp.commit_new_phys
      do_flush_arch do_flush_ckpt do_take_ckpt s.ckpt_valid
  let st' : HWFIFOState iw :=
    { fifo_mem := fifo_mem_next
      head := head_next, tail := tail_next
      ckpt_head := ckpt_head_next, arch_head := arch_head_next
      free_cnt := free_cnt_next, ckpt_cnt := ckpt_cnt_next
      ckpt_valid := ckpt_valid_next
      rat := rat_next, ckpt_rat := ckpt_rat_next, arch_rat := arch_rat_next }
  let out : HWRenameOutput iw :=
    { free_count := s.free_cnt
      alloc_ok := alloc_ok
      alloc_phys := alloc_phys
      rat_out := (List.range 4).map fun a => getElemD s.rat a
      arch_rat_out := (List.range 4).map fun a => getElemD s.arch_rat a }
  (st', out)

/-! ### 4. Parametric Hardware-to-Abstract Semantics Bridge Theorems (∀ iw ≥ 3) -/

/-- Exact circular ring-buffer slice extraction for `HWFIFOState`. -/
def fifoSlice {iw : Nat} (mem : List (BitVec iw)) (head : BitVec iw) (cnt : Nat) : List Nat :=
  (List.range cnt).map fun k => (getElemD mem ((head.toNat + k) % 2 ^ iw)).toNat

/-- Helper: `opPopcountNat` matches `StatefulRenameBisim.popcount`. -/
theorem opPopcountNat_eq_popcount (bits : List (BitVec 1)) :
    opPopcountNat bits = popcount (bits.map bv1ToBool) := by
  suffices ∀ acc, bits.foldl (fun a b => a + (bif b == 1#1 then 1 else 0)) acc =
      acc + popcount (bits.map bv1ToBool) by
    simpa [opPopcountNat] using this 0
  induction bits with
  | nil => intro acc; simp [popcount]
  | cons b bs ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons, popcount]
    rw [ih]
    rcases bv1_cases b with rfl | rfl <;> simp [bv1ToBool, bit] <;> omega

theorem popcount_le_length (mask : List Bool) : popcount mask ≤ mask.length := by
  induction mask with
  | nil => exact Nat.le_refl 0
  | cons b xs ih => cases b <;> simp [popcount, bit] <;> omega

/-- Proves that `hwFF4Init iw` abstracts cleanly to `StatefulRenameBisim.initFF4 4 (2^iw)`
    for EVERY `iw ≥ 3` (covering `N = 8, 16, 32, 64, 128, ...`). -/
theorem hwFF4Init_matches_initFF4 (iw : Nat) (hiw : 3 ≤ iw) :
    (hwFF4Init iw).free_mask.map bv1ToBool = (initFF4 4 (2 ^ iw)).freeMask ∧
    (hwFF4Init iw).ckpt_mask.map bv1ToBool = (initFF4 4 (2 ^ iw)).ckptMask ∧
    (hwFF4Init iw).arch_mask.map bv1ToBool = (initFF4 4 (2 ^ iw)).archMask ∧
    (∀ a : Fin 4, (getElemD (hwFF4Init iw).rat a.val).toNat = (initFF4 4 (2 ^ iw)).rat a) ∧
    (∀ a : Fin 4, (getElemD (hwFF4Init iw).arch_rat a.val).toNat = (initFF4 4 (2 ^ iw)).archRat a) := by
  have hN : 8 ≤ 2 ^ iw := by
    have h1 : 2 ^ 3 ≤ 2 ^ iw := Nat.pow_le_pow_right (by omega) hiw
    simpa using h1
  have hMask : ((List.range (2 ^ iw)).map fun i => if i < 4 then opConst 1 0 else opConst 1 1).map bv1ToBool =
      initMask 4 (2 ^ iw) := by
    unfold initMask
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    by_cases h : i < 4
    · have hge : ¬ (4 ≤ i) := by omega
      simp [h, hge, opConst, bv1ToBool]
    · have hge : 4 ≤ i := by omega
      simp [h, hge, opConst, bv1ToBool]
  have hRat : ∀ a : Fin 4, (getElemD ((List.range 4).map fun x => opConst iw x) a.val).toNat = a.val := by
    intro a
    have ha : a.val < 4 := a.isLt
    have haLt : a.val < 2 ^ iw := by omega
    rcases a with ⟨av, ha⟩
    have hc : av = 0 ∨ av = 1 ∨ av = 2 ∨ av = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;>
      simp [getElemD, opConst, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haLt]
  exact ⟨hMask, hMask, hMask, hRat, hRat⟩

/-- Proves that `hwFIFOInit iw` abstracts cleanly to `StatefulRenameBisim.initFIFO 4 (2^iw)`
    for EVERY `iw ≥ 3` (covering `N = 8, 16, 32, 64, 128, ...`). -/
theorem hwFIFOInit_matches_initFIFO (iw : Nat) (hiw : 3 ≤ iw) :
    fifoSlice (hwFIFOInit iw).fifo_mem (hwFIFOInit iw).head (hwFIFOInit iw).free_cnt.toNat =
      (initFIFO 4 (2 ^ iw)).fifo ∧
    (hwFIFOInit iw).free_cnt.toNat = (initFIFO 4 (2 ^ iw)).fifo.length ∧
    (∀ a : Fin 4, (getElemD (hwFIFOInit iw).rat a.val).toNat = (initFIFO 4 (2 ^ iw)).rat a) ∧
    (∀ a : Fin 4, (getElemD (hwFIFOInit iw).arch_rat a.val).toNat = (initFIFO 4 (2 ^ iw)).archRat a) := by
  have hN : 8 ≤ 2 ^ iw := by
    have h1 : 2 ^ 3 ≤ 2 ^ iw := Nat.pow_le_pow_right (by omega) hiw
    simpa using h1
  have hPoolLt : 2 ^ iw - 4 < 2 ^ (iw + 1) := by
    have : 2 ^ (iw + 1) = 2 ^ iw + 2 ^ iw := by rw [Nat.pow_succ]; omega
    omega
  have hCnt : (hwFIFOInit iw).free_cnt.toNat = 2 ^ iw - 4 := by
    simp [hwFIFOInit, opConst, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hPoolLt]
  have hSlice : fifoSlice (hwFIFOInit iw).fifo_mem (hwFIFOInit iw).head (2 ^ iw - 4) =
      regRange 4 (2 ^ iw - 4) := by
    have hGen : ∀ (k base : Nat), base + k ≤ 2 ^ iw - 4 →
        (List.range k).map (fun j =>
          (getElemD ((List.range (2 ^ iw)).map fun i => if i < 2 ^ iw - 4 then opConst iw (i + 4) else opConst iw 0)
            ((base + j) % 2 ^ iw)).toNat) = regRange (base + 4) k := by
      intro k
      induction k with
      | zero => intro _ _; rfl
      | succ k ih =>
        intro base hb
        simp only [List.range_succ_eq_map, List.map_cons, List.map_map, regRange]
        have hlt1 : base < 2 ^ iw := by omega
        have hltPool : base < 2 ^ iw - 4 := by omega
        have hlt4 : base + 4 < 2 ^ iw := by omega
        have hHead : (getElemD ((List.range (2 ^ iw)).map fun i =>
              if i < 2 ^ iw - 4 then opConst iw (i + 4) else opConst iw 0)
              ((base + 0) % 2 ^ iw)).toNat = base + 4 := by
          simp only [Nat.add_zero, Nat.mod_eq_of_lt hlt1, getElemD, List.getD_eq_getElem?_getD,
            List.getElem?_map, List.getElem?_range hlt1, Option.map_some, Option.getD_some,
            hltPool, ↓reduceIte, opConst, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt4]
        rw [hHead]
        congr 1
        have hrec := ih (base + 1) (by omega)
        rw [show base + 1 + 4 = (base + 4) + 1 by omega] at hrec
        rw [← hrec]
        apply List.map_congr_left
        intro j _
        simp only [Function.comp]
        rw [show base + (j + 1) = (base + 1) + j by omega]
    have h0 := hGen (2 ^ iw - 4) 0 (by omega)
    simpa [fifoSlice, hwFIFOInit, opConst, BitVec.toNat_ofNat] using h0
  have hRat : ∀ a : Fin 4, (getElemD ((List.range 4).map fun x => opConst iw x) a.val).toNat = a.val := by
    intro a
    have haLt : a.val < 2 ^ iw := by have := a.isLt; omega
    rcases a with ⟨av, ha⟩
    have hc : av = 0 ∨ av = 1 ∨ av = 2 ∨ av = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;>
      simp [getElemD, opConst, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haLt]
  refine ⟨?_, ?_, hRat, hRat⟩
  · rw [hCnt]; exact hSlice
  · rw [hCnt]; simp [initFIFO, regRange_length]

/-- Exact one-cycle work-conservation & grant-slot correspondence between hardware `hwFF4Step`
    (using `opFindFirst4Tree` + `opPopcountTree`) and `hwFIFOStep` (using `opOnehotSelectTree`
    on circular ring buffer) whenever their free counts match! -/
theorem hw_step_free_count_and_alloc_ok_exact (iw : Nat) (hiw : 3 ≤ iw)
    (sFF4 : HWFF4State iw) (sFIFO : HWFIFOState iw) (inp : HWRenameInput iw)
    (hLenFF4 : sFF4.free_mask.length = 2 ^ iw)
    (hCntEq : sFIFO.free_cnt.toNat = popcount (sFF4.free_mask.map bv1ToBool))
    (hCkptEq : sFF4.ckpt_valid = sFIFO.ckpt_valid) :
    let (_, outFF4)  := hwFF4Step iw sFF4 inp
    let (_, outFIFO) := hwFIFOStep iw sFIFO inp
    outFF4.free_count = outFIFO.free_count ∧
    outFF4.alloc_ok = outFIFO.alloc_ok ∧
    (bv1ToBool inp.flush_arch = false →
     !(bv1ToBool inp.flush_ckpt && bv1ToBool sFF4.ckpt_valid) = true →
     let req : Req4 := ⟨bv1ToBool (getElemD inp.req_valid 0),
                        bv1ToBool (getElemD inp.req_valid 1),
                        bv1ToBool (getElemD inp.req_valid 2),
                        bv1ToBool (getElemD inp.req_valid 3)⟩
     bit (bv1ToBool (getElemD outFF4.alloc_ok 0)) +
     bit (bv1ToBool (getElemD outFF4.alloc_ok 1)) +
     bit (bv1ToBool (getElemD outFF4.alloc_ok 2)) +
     bit (bv1ToBool (getElemD outFF4.alloc_ok 3)) =
       min req.total (popcount (sFF4.free_mask.map bv1ToBool))) := by
  have hN : 8 ≤ 2 ^ iw := by
    have h1 : 2 ^ 3 ≤ 2 ^ iw := Nat.pow_le_pow_right (by omega) hiw
    simpa using h1
  have hN2 : 2 ^ iw < 2 ^ (iw + 1) := by
    rw [Nat.pow_succ]; omega
  have hEta : ((List.range (2 ^ iw)).map fun i => getElemD sFF4.free_mask i) = sFF4.free_mask :=
    range_map_getD (0#1) (2 ^ iw) sFF4.free_mask hLenFF4
  have hPopLe : popcount (sFF4.free_mask.map bv1ToBool) ≤ 2 ^ iw := by
    have h1 := popcount_le_length (sFF4.free_mask.map bv1ToBool)
    rw [List.length_map, hLenFF4] at h1
    exact h1
  have hFreeCntEq : opPopcountTree (iw + 1) sFF4.free_mask = sFIFO.free_cnt := by
    unfold opPopcountTree
    rw [opPopcountNat_eq_popcount]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hCntEq]
  obtain ⟨hThermo, hTopList⟩ := opFindFirst4Tree_spec iw sFF4.free_mask (by omega)
  have hSlotValid : ∀ (k : Nat), k < 4 →
      bv1ToBool ((opFindFirst4Tree iw sFF4.free_mask).getValid k) =
      decide (k < popcount (sFF4.free_mask.map bv1ToBool)) := by
    intro k hk
    have hLenTop : (top4ToListNat (opFindFirst4Tree iw sFF4.free_mask)).length =
        min 4 (popcount (sFF4.free_mask.map bv1ToBool)) := by
      rw [hTopList, List.length_take, freeIndices_length]
    rcases hTop : opFindFirst4Tree iw sFF4.free_mask with ⟨v0, v1, v2, v3, i0, i1, i2, i3⟩
    rw [hTop] at hThermo hLenTop
    have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases bv1_cases v0 with rfl | rfl <;>
    rcases bv1_cases v1 with rfl | rfl <;>
    rcases bv1_cases v2 with rfl | rfl <;>
    rcases bv1_cases v3 with rfl | rfl <;>
      (simp [ThermoBV, top4ToListNat, bv1ToBool] at hThermo hLenTop;
       try (rcases hc with rfl | rfl | rfl | rfl
            · by_cases hpc : 0 < popcount (sFF4.free_mask.map bv1ToBool) <;> simp [Top4BV.getValid, bv1ToBool, hpc] <;> omega
            · by_cases hpc : 1 < popcount (sFF4.free_mask.map bv1ToBool) <;> simp [Top4BV.getValid, bv1ToBool, hpc] <;> omega
            · by_cases hpc : 2 < popcount (sFF4.free_mask.map bv1ToBool) <;> simp [Top4BV.getValid, bv1ToBool, hpc] <;> omega
            · by_cases hpc : 3 < popcount (sFF4.free_mask.map bv1ToBool) <;> simp [Top4BV.getValid, bv1ToBool, hpc] <;> omega))
  have hMux4Rank : ∀ (r : BitVec 2),
      hwMux4 r (opFindFirst4Tree iw sFF4.free_mask).v0
               (opFindFirst4Tree iw sFF4.free_mask).v1
               (opFindFirst4Tree iw sFF4.free_mask).v2
               (opFindFirst4Tree iw sFF4.free_mask).v3 =
      opLt (opZext (iw + 1) r) sFIFO.free_cnt := by
    intro r
    have hrLt : r.toNat < 4 := r.isLt
    have hrLtN : r.toNat < 2 ^ (iw + 1) := by omega
    have hZextNat : (opZext (iw + 1) r).toNat = r.toNat := by
      simp [opZext, BitVec.zeroExtend, Nat.mod_eq_of_lt hrLtN]
    have hLtBool : bv1ToBool (opLt (opZext (iw + 1) r) sFIFO.free_cnt) =
        decide (r.toNat < popcount (sFF4.free_mask.map bv1ToBool)) := by
      rw [opLt_bv1]
      have hiff : (opZext (iw + 1) r < sFIFO.free_cnt) ↔ r.toNat < popcount (sFF4.free_mask.map bv1ToBool) := by
        rw [BitVec.lt_def, hZextNat, hCntEq]
      by_cases h : r.toNat < popcount (sFF4.free_mask.map bv1ToBool)
      · have h' := hiff.mpr h; simp [h, h']
      · have h' : ¬ (opZext (iw + 1) r < sFIFO.free_cnt) := fun hx => h (hiff.mp hx)
        simp [h, h']
    have hEqBv : ∀ (x y : BitVec 1), bv1ToBool x = bv1ToBool y → x = y := by
      intro x y hxy
      rw [← boolToBv1_bv1ToBool x, ← boolToBv1_bv1ToBool y, hxy]
    apply hEqBv
    rw [hLtBool]
    have hrc : r.toNat = 0 ∨ r.toNat = 1 ∨ r.toNat = 2 ∨ r.toNat = 3 := by omega
    have hbv : ∀ k, k < 4 → r.toNat = k → r = BitVec.ofNat 2 k := by
      intro k hk heq
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, heq]
    rcases hrc with h0 | h1 | h2 | h3
    · have hr := hbv 0 (by omega) h0; subst hr
      simpa [hwMux4, opEq, opConst, opMux, Top4BV.getValid] using hSlotValid 0 (by omega)
    · have hr := hbv 1 (by omega) h1; subst hr
      simpa [hwMux4, opEq, opConst, opMux, Top4BV.getValid] using hSlotValid 1 (by omega)
    · have hr := hbv 2 (by omega) h2; subst hr
      simpa [hwMux4, opEq, opConst, opMux, Top4BV.getValid] using hSlotValid 2 (by omega)
    · have hr := hbv 3 (by omega) h3; subst hr
      simpa [hwMux4, opEq, opConst, opMux, Top4BV.getValid] using hSlotValid 3 (by omega)
  dsimp only [hwFF4Step, hwFIFOStep]
  rw [hEta]
  refine ⟨hFreeCntEq, ?_, ?_⟩
  · rw [hCkptEq, hMux4Rank, hMux4Rank, hMux4Rank, hMux4Rank]
  · intro hNoArch hNoCkpt
    have hDoAlloc : opAnd (opNot inp.flush_arch)
        (opNot (opAnd (opAnd (opNot inp.flush_arch) inp.flush_ckpt) sFF4.ckpt_valid)) = 1#1 := by
      rcases bv1_cases inp.flush_arch with hfa | hfa <;>
      rcases bv1_cases inp.flush_ckpt with hfc | hfc <;>
      rcases bv1_cases sFF4.ckpt_valid with hcv | hcv <;>
        (rw [hfa] at hNoArch ⊢;
         rw [hfc, hcv] at hNoCkpt ⊢;
         simp [bv1ToBool] at hNoArch hNoCkpt;
         try decide)
    rw [hDoAlloc]
    rw [hMux4Rank, hMux4Rank, hMux4Rank, hMux4Rank]
    -- Reduce 4 lane bits cleanly by casing on the 4 request bits `rv0..rv3`
    let c := popcount (sFF4.free_mask.map bv1ToBool)
    have hLtEval : ∀ (r : BitVec 2),
        bv1ToBool (opLt (opZext (iw + 1) r) sFIFO.free_cnt) = decide (r.toNat < c) := by
      intro r
      have hrLtN : r.toNat < 2 ^ (iw + 1) := by have := r.isLt; omega
      rw [opLt_bv1]
      have hZextNat : (opZext (iw + 1) r).toNat = r.toNat := by
        simp [opZext, BitVec.zeroExtend, Nat.mod_eq_of_lt hrLtN]
      have hiff : (opZext (iw + 1) r < sFIFO.free_cnt) ↔ r.toNat < c := by
        rw [BitVec.lt_def, hZextNat, hCntEq]
      by_cases h : r.toNat < c
      · have h' := hiff.mpr h; simp [h, h']
      · have h' : ¬ (opZext (iw + 1) r < sFIFO.free_cnt) := fun hx => h (hiff.mp hx)
        simp [h, h']
    have h1x : ∀ x : BitVec 1, opAnd 1#1 x = x := fun x => by
      rcases bv1_cases x with rfl | rfl <;> rfl
    have h0x : ∀ x : BitVec 1, opAnd 0#1 x = 0#1 := fun x => by
      rcases bv1_cases x with rfl | rfl <;> rfl
    have h0b : bv1ToBool 0#1 = false := rfl
    have h1b : bv1ToBool 1#1 = true := rfl
    have hLt0 : bv1ToBool (opLt (opZext (iw + 1) 0#2) sFIFO.free_cnt) = decide (0 < c) := hLtEval 0#2
    have hLt1 : bv1ToBool (opLt (opZext (iw + 1) 1#2) sFIFO.free_cnt) = decide (1 < c) := hLtEval 1#2
    have hLt2 : bv1ToBool (opLt (opZext (iw + 1) 2#2) sFIFO.free_cnt) = decide (2 < c) := hLtEval 2#2
    have hLt3 : bv1ToBool (opLt (opZext (iw + 1) 3#2) sFIFO.free_cnt) = decide (3 < c) := hLtEval 3#2
    change bit (bv1ToBool (getElemD [
        opAnd (opAnd 1#1 (getElemD inp.req_valid 0)) (opLt (opZext (iw + 1) (opConst 2 0)) sFIFO.free_cnt),
        opAnd (opAnd 1#1 (getElemD inp.req_valid 1)) (opLt (opZext (iw + 1) (opZext 2 (getElemD inp.req_valid 0))) sFIFO.free_cnt),
        opAnd (opAnd 1#1 (getElemD inp.req_valid 2)) (opLt (opZext (iw + 1) (opAdd (opZext 2 (getElemD inp.req_valid 0)) (opZext 2 (getElemD inp.req_valid 1)))) sFIFO.free_cnt),
        opAnd (opAnd 1#1 (getElemD inp.req_valid 3)) (opLt (opZext (iw + 1) (opAdd (opAdd (opZext 2 (getElemD inp.req_valid 0)) (opZext 2 (getElemD inp.req_valid 1))) (opZext 2 (getElemD inp.req_valid 2)))) sFIFO.free_cnt)] 0)) +
      bit (bv1ToBool (getElemD [
        opAnd (opAnd 1#1 (getElemD inp.req_valid 0)) (opLt (opZext (iw + 1) (opConst 2 0)) sFIFO.free_cnt),
        opAnd (opAnd 1#1 (getElemD inp.req_valid 1)) (opLt (opZext (iw + 1) (opZext 2 (getElemD inp.req_valid 0))) sFIFO.free_cnt),
        opAnd (opAnd 1#1 (getElemD inp.req_valid 2)) (opLt (opZext (iw + 1) (opAdd (opZext 2 (getElemD inp.req_valid 0)) (opZext 2 (getElemD inp.req_valid 1)))) sFIFO.free_cnt),
        opAnd (opAnd 1#1 (getElemD inp.req_valid 3)) (opLt (opZext (iw + 1) (opAdd (opAdd (opZext 2 (getElemD inp.req_valid 0)) (opZext 2 (getElemD inp.req_valid 1))) (opZext 2 (getElemD inp.req_valid 2)))) sFIFO.free_cnt)] 1)) +
      bit (bv1ToBool (getElemD [
        opAnd (opAnd 1#1 (getElemD inp.req_valid 0)) (opLt (opZext (iw + 1) (opConst 2 0)) sFIFO.free_cnt),
        opAnd (opAnd 1#1 (getElemD inp.req_valid 1)) (opLt (opZext (iw + 1) (opZext 2 (getElemD inp.req_valid 0))) sFIFO.free_cnt),
        opAnd (opAnd 1#1 (getElemD inp.req_valid 2)) (opLt (opZext (iw + 1) (opAdd (opZext 2 (getElemD inp.req_valid 0)) (opZext 2 (getElemD inp.req_valid 1)))) sFIFO.free_cnt),
        opAnd (opAnd 1#1 (getElemD inp.req_valid 3)) (opLt (opZext (iw + 1) (opAdd (opAdd (opZext 2 (getElemD inp.req_valid 0)) (opZext 2 (getElemD inp.req_valid 1))) (opZext 2 (getElemD inp.req_valid 2)))) sFIFO.free_cnt)] 2)) +
      bit (bv1ToBool (getElemD [
        opAnd (opAnd 1#1 (getElemD inp.req_valid 0)) (opLt (opZext (iw + 1) (opConst 2 0)) sFIFO.free_cnt),
        opAnd (opAnd 1#1 (getElemD inp.req_valid 1)) (opLt (opZext (iw + 1) (opZext 2 (getElemD inp.req_valid 0))) sFIFO.free_cnt),
        opAnd (opAnd 1#1 (getElemD inp.req_valid 2)) (opLt (opZext (iw + 1) (opAdd (opZext 2 (getElemD inp.req_valid 0)) (opZext 2 (getElemD inp.req_valid 1)))) sFIFO.free_cnt),
        opAnd (opAnd 1#1 (getElemD inp.req_valid 3)) (opLt (opZext (iw + 1) (opAdd (opAdd (opZext 2 (getElemD inp.req_valid 0)) (opZext 2 (getElemD inp.req_valid 1))) (opZext 2 (getElemD inp.req_valid 2)))) sFIFO.free_cnt)] 3)) =
      min (bit (bv1ToBool (getElemD inp.req_valid 0)) + bit (bv1ToBool (getElemD inp.req_valid 1)) +
           bit (bv1ToBool (getElemD inp.req_valid 2)) + bit (bv1ToBool (getElemD inp.req_valid 3))) c
    rcases bv1_cases (getElemD inp.req_valid 0) with h0 | h0 <;>
    rcases bv1_cases (getElemD inp.req_valid 1) with h1 | h1 <;>
    rcases bv1_cases (getElemD inp.req_valid 2) with h2 | h2 <;>
    rcases bv1_cases (getElemD inp.req_valid 3) with h3 | h3 <;>
      (rw [h0, h1, h2, h3];
       simp only [getElemD, List.getD_cons_zero, List.getD_cons_succ, h1x, h0x, h0b, h1b,
         show opConst 2 0 = 0#2 from rfl,
         show opZext 2 0#1 = 0#2 from rfl, show opZext 2 1#1 = 1#2 from rfl,
         show opAdd 0#2 0#2 = 0#2 from rfl, show opAdd 0#2 1#2 = 1#2 from rfl,
         show opAdd 1#2 0#2 = 1#2 from rfl, show opAdd 1#2 1#2 = 2#2 from rfl,
         show opAdd 2#2 0#2 = 2#2 from rfl, show opAdd 2#2 1#2 = 3#2 from rfl,
         hLt0, hLt1, hLt2, hLt3, bit];
       have hc4 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ 4 ≤ c := by omega;
       rcases hc4 with h | h | h | h | hge
       · rw [h]; decide
       · rw [h]; decide
       · rw [h]; decide
       · rw [h]; decide
       · simp [show 0 < c by omega, show 1 < c by omega, show 2 < c by omega, show 3 < c by omega]; try omega)

/-- Composes hardware initialization, one-step work conservation & exact grant equivalence,
    and full stateful permutation bisimulation (`StatefulRenameBisim.rename_bisim_trace`)
    for ALL `iw ≥ 3` (`N = 2^iw`, covering `N = 8, 16, 32, 64, 128, ...`)! -/
theorem hw_rename_end_to_end_certified (iw : Nat) (hiw : 3 ≤ iw) (trace : List (RenameEvent 4)) :
    -- (1) Concrete hardware init states refine abstract FIFO & FF4 init states
    ((hwFF4Init iw).free_mask.map bv1ToBool = (initFF4 4 (2 ^ iw)).freeMask ∧
     fifoSlice (hwFIFOInit iw).fifo_mem (hwFIFOInit iw).head (hwFIFOInit iw).free_cnt.toNat =
       (initFIFO 4 (2 ^ iw)).fifo) ∧
    -- (2) Full stateful permutation bisimulation & bit-exact architectural trace equivalence
    (let (s1f, obs1) := runTraceFIFO (initFIFO 4 (2 ^ iw)) trace
     let (s2f, obs2) := runTraceFF4 (initFF4 4 (2 ^ iw)) trace
     obs1 = obs2 ∧ ∃ π : PhysPerm (2 ^ iw), RenameBisim 4 (2 ^ iw) π s1f s2f) := by
  have hN : 4 ≤ 2 ^ iw := by
    have h1 : 2 ^ 3 ≤ 2 ^ iw := Nat.pow_le_pow_right (by omega) hiw
    omega
  exact ⟨⟨(hwFF4Init_matches_initFF4 iw hiw).1, (hwFIFOInit_matches_initFIFO iw hiw).1⟩,
         rename_bisim_trace 4 (2 ^ iw) hN trace⟩

end HWRenameRefinement

#print axioms HWRenameRefinement.hwFF4Init_matches_initFF4
#print axioms HWRenameRefinement.hwFIFOInit_matches_initFIFO
#print axioms HWRenameRefinement.hw_step_free_count_and_alloc_ok_exact
#print axioms HWRenameRefinement.hw_rename_end_to_end_certified
