import Init
import IRPrimitives

/-!
# Module A: Stateful FIFO ↔ Bitvector FindFirst4 Rename Permutation Bisimulation

Pure Lean 4.36.0 core only (zero Mathlib, zero proof placeholders, zero external SAT/compiler trust,
strictly standard axioms).

Proves parametrically for ANY architectural/physical register counts `A ≤ N`
(covering RV64 `A = 32, N = 128` as well as concrete hardware instances `A = 4, N ∈ {8,16,32,64,128}`):
  1. **Exact Work Conservation & Progress** (`ff4Alloc4_matches_opFindFirst4Tree`, `bisim_alloc4_work_conserving`):
     Every cycle, `granted_count = min(req_count, free_count)` and every lane `k : Fin 4`
     has `alloc_ok_ff4 k = alloc_ok_fifo k`, connected directly to `IRPrimitives.opFindFirst4Tree`.
  2. **Explicit Dynamic Bijection (`PhysPerm N`)**:
     Maintains an explicit bijection `π : PhysReg ≃ PhysReg` (`fwd`/`inv` on `0..N-1`)
     dynamically updated by finite transpositions on each allocation lane whenever FIFO
     order differs from lowest-index bitvector `FindFirst4` order.
  3. **Full Stateful OoO Lifecycle**:
     Covers 4-wide speculative allocate + rename (`alloc4`), in-order commit & old-phys free (`commit`),
     speculative branch checkpoint capture (`takeCkpt`), checkpoint resolution (`resolveCkpt`),
     branch-mispredict rollback to checkpoint (`flushCkpt`), full architectural rollback (`flushArch`),
     AND a downstream permutation-invariant PRF consumer (`prf : Nat → Nat`).
  4. **End-to-End Trace Observational Equivalence (`rename_bisim_trace`)**:
     For ANY trace `ops : List (RenameEvent A)`, there exists a final bijection `π_f : PhysPerm N`
     such that `RenameBisim A N π_f s1_f s2_f` AND the entire architectural observation trace
     `(freeCount, allocOk, grantedCount, specArchVals, commitArchVals)` is **bit-for-bit identical**!
-/

namespace StatefulRenameBisim

open IRPrimitives

/-! ### 1. Basic List, Request, and Bit Helpers -/

def bit (b : Bool) : Nat := bif b then 1 else 0

structure Req4 where
  r0 : Bool
  r1 : Bool
  r2 : Bool
  r3 : Bool
  deriving DecidableEq, Repr

def Req4.get (req : Req4) (k : Fin 4) : Bool :=
  match k.val with
  | 0 => req.r0
  | 1 => req.r1
  | 2 => req.r2
  | _ => req.r3

def Req4.total (req : Req4) : Nat :=
  bit req.r0 + bit req.r1 + bit req.r2 + bit req.r3

def popcount : List Bool → Nat
  | [] => 0
  | b :: xs => popcount xs + bit b

def NodupList : List Nat → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NodupList xs

def BoundedList (N : Nat) (xs : List Nat) : Prop :=
  ∀ ⦃x : Nat⦄, x ∈ xs → x < N

def regRange (start : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => start :: regRange (start + 1) n

theorem regRange_length (start n : Nat) : (regRange start n).length = n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    change (regRange (start + 1) n).length + 1 = n + 1
    rw [ih (start + 1)]

theorem regRange_mem (x start n : Nat) :
    x ∈ regRange start n ↔ start ≤ x ∧ x < start + n := by
  induction n generalizing start with
  | zero =>
    constructor
    · intro h; exact (List.not_mem_nil h).elim
    · intro h; omega
  | succ n ih =>
    simp only [regRange, List.mem_cons, ih]
    omega

theorem regRange_nodup (start n : Nat) : NodupList (regRange start n) := by
  induction n generalizing start with
  | zero => exact True.intro
  | succ n ih =>
    refine ⟨?_, ih (start + 1)⟩
    intro h
    have h1 := ((regRange_mem start (start + 1) n).mp h).1
    omega

theorem nodup_append {xs ys : List Nat}
    (hx : NodupList xs) (hy : NodupList ys)
    (hdisj : ∀ x, x ∈ xs → x ∉ ys) : NodupList (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons a xs ih =>
    refine ⟨?_, ih hx.2 (fun x hxs hys => hdisj x (List.mem_cons.mpr (.inr hxs)) hys)⟩
    intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hx.1 h1
    · exact hdisj a (List.mem_cons.mpr (.inl rfl)) h2

theorem nodup_append_left {xs ys : List Nat} (h : NodupList (xs ++ ys)) : NodupList xs := by
  induction xs with
  | nil => exact True.intro
  | cons a xs ih =>
    exact ⟨fun ha => h.1 (List.mem_append.mpr (.inl ha)), ih h.2⟩

theorem nodup_append_disj {xs ys : List Nat} (h : NodupList (xs ++ ys)) :
    ∀ x, x ∈ xs → x ∉ ys := by
  induction xs with
  | nil => intro _ hx; exact (List.not_mem_nil hx).elim
  | cons a xs ih =>
    intro x hx hy
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1 (List.mem_append.mpr (.inr hy))
    · exact ih h.2 x hx hy

/-! ### 2. Bitvector Mask Lemmas & Exact `IRPrimitives.opFindFirst4Tree` Equivalence -/

def freeIndices (base : Nat) : List Bool → List Nat
  | [] => []
  | false :: xs => freeIndices (base + 1) xs
  | true :: xs => base :: freeIndices (base + 1) xs

theorem freeIndices_length (base : Nat) (mask : List Bool) :
    (freeIndices base mask).length = popcount mask := by
  induction mask generalizing base with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [freeIndices, popcount, bit, ih]

theorem freeIndices_sound (mask : List Bool) (base r : Nat) {i : Nat}
    (h : (freeIndices base mask)[r]? = some i) :
    ∃ j, i = base + j ∧ j < mask.length ∧ mask[j]? = some true := by
  induction mask generalizing base r with
  | nil => simp [freeIndices] at h
  | cons b xs ih =>
    cases b with
    | false =>
      obtain ⟨j, hj, hlen, hb⟩ := ih (base + 1) r h
      exact ⟨j + 1, by omega, by simp; omega, hb⟩
    | true =>
      cases r with
      | zero =>
        simp only [freeIndices, List.getElem?_cons_zero, Option.some.injEq] at h
        exact ⟨0, by omega, by simp, rfl⟩
      | succ r =>
        obtain ⟨j, hj, hlen, hb⟩ := ih (base + 1) r h
        exact ⟨j + 1, by omega, by simp; omega, hb⟩

private theorem freeIndices_head_aux (mask : List Bool) :
    ∀ (base i : Nat), (freeIndices base mask)[0]? = some (base + i) →
      i < mask.length ∧ mask[i]? = some true ∧
      freeIndices base (mask.set i false) = (freeIndices base mask).tail := by
  induction mask with
  | nil => intro base i h0; simp [freeIndices] at h0
  | cons b xs ih =>
    intro base i h0
    cases b with
    | true =>
      simp only [freeIndices, List.getElem?_cons_zero, Option.some.injEq] at h0
      have hi : i = 0 := by omega
      subst hi
      refine ⟨by simp, rfl, ?_⟩
      simp [List.set, freeIndices]
    | false =>
      have h0' : (freeIndices (base + 1) xs)[0]? = some (base + i) := h0
      obtain ⟨j, hj, _, _⟩ := freeIndices_sound xs (base + 1) 0 h0'
      have hij : i = j + 1 := by omega
      subst hij
      have harg : (freeIndices (base + 1) xs)[0]? = some ((base + 1) + j) := by
        rw [show (base + 1) + j = base + (j + 1) by omega]; exact h0'
      have hrec := ih (base + 1) j harg
      refine ⟨by simp; omega, hrec.2.1, ?_⟩
      simpa [List.set, freeIndices] using hrec.2.2

theorem freeIndices_head_eq_findFirst (mask : List Bool) (i : Nat)
    (h : (freeIndices 0 mask)[0]? = some i) :
    i < mask.length ∧ mask[i]? = some true ∧
      freeIndices 0 (mask.set i false) = (freeIndices 0 mask).tail :=
  freeIndices_head_aux mask 0 i (by simpa using h)

theorem popcount_set_false (mask : List Bool) (i : Nat) (h : mask[i]? = some true) :
    popcount (mask.set i false) + 1 = popcount mask := by
  induction mask generalizing i with
  | nil => simp at h
  | cons b xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [List.set, popcount, bit]
    | succ i =>
      simp only [List.set, popcount]
      have h1 := ih i h
      omega

theorem list_set_getElem?_eq (mask : List Bool) (i : Nat) (v : Bool) (h : i < mask.length) :
    (mask.set i v)[i]? = some v := by
  induction mask generalizing i with
  | nil => simp at h
  | cons b xs ih =>
    cases i with
    | zero => simp [List.set]
    | succ i =>
      simp only [List.length_cons] at h
      simpa [List.set] using ih i (by omega)

theorem list_set_getElem?_ne (mask : List Bool) (i j : Nat) (v : Bool) (hne : j ≠ i) :
    (mask.set i v)[j]? = mask[j]? := by
  induction mask generalizing i j with
  | nil => rfl
  | cons b xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact (hne rfl).elim
      | succ j => rfl
    | succ i =>
      cases j with
      | zero => rfl
      | succ j => exact ih i j (by omega)

theorem popcount_eq_zero_of_all_false (mask : List Bool)
    (h : ∀ i, i < mask.length → mask[i]? = some false) :
    popcount mask = 0 := by
  induction mask with
  | nil => rfl
  | cons b xs ih =>
    have hb : b = false := by
      have h0 := h 0 (by simp)
      simp at h0
      exact h0
    subst hb
    have htail : ∀ i, i < xs.length → xs[i]? = some false := fun i hi => h (i + 1) (by simp; omega)
    simp [popcount, bit, ih htail]

/-! ### 3. Bridging `IRPrimitives.opFindFirst4Tree` Directly to `freeIndices` -/

def top4ToListNat {iw : Nat} (t : Top4BV iw) : List Nat :=
  bif bv1ToBool t.v0 then t.i0.toNat ::
    (bif bv1ToBool t.v1 then t.i1.toNat ::
      (bif bv1ToBool t.v2 then t.i2.toNat ::
        (bif bv1ToBool t.v3 then [t.i3.toNat] else []) else []) else [])
  else []

def ThermoBV {iw : Nat} (t : Top4BV iw) : Prop :=
  (bv1ToBool t.v1 = true → bv1ToBool t.v0 = true) ∧
  (bv1ToBool t.v2 = true → bv1ToBool t.v1 = true) ∧
  (bv1ToBool t.v3 = true → bv1ToBool t.v2 = true)

set_option maxHeartbeats 4000000 in
theorem merge4BV_correct {iw : Nat} (l r : Top4BV iw)
    (hl : ThermoBV l) (hr : ThermoBV r) :
    ThermoBV (merge4BV l r) ∧
    top4ToListNat (merge4BV l r) = (top4ToListNat l ++ top4ToListNat r).take 4 := by
  rcases l with ⟨a, b, c, d, i0, i1, i2, i3⟩
  rcases r with ⟨e, f, g, h, j0, j1, j2, j3⟩
  rcases bv1_cases a with rfl | rfl <;>
  rcases bv1_cases b with rfl | rfl <;>
  rcases bv1_cases c with rfl | rfl <;>
  rcases bv1_cases d with rfl | rfl <;>
  rcases bv1_cases e with rfl | rfl <;>
  rcases bv1_cases f with rfl | rfl <;>
  rcases bv1_cases g with rfl | rfl <;>
  rcases bv1_cases h with rfl | rfl <;>
    simp_all [ThermoBV, merge4BV, top4ToListNat, bv1ToBool]

private def bvTreeIndexed {iw : Nat} : BVTree iw → List (Nat × Bool)
  | .empty => []
  | .leaf i b => [(i.toNat, bv1ToBool b)]
  | .node l r => bvTreeIndexed l ++ bvTreeIndexed r

private theorem take4_append_take4 (xs ys : List Nat) :
    (xs.take 4 ++ ys.take 4).take 4 = (xs ++ ys).take 4 := by
  have h : min (4 - min 4 xs.length) 4 = 4 - xs.length := by omega
  simp only [List.take_append, List.take_take, List.length_take, h, Nat.min_self]

theorem evalBVTree_correct {iw : Nat} (t : BVTree iw) :
    ThermoBV (evalBVTree t) ∧
    top4ToListNat (evalBVTree t) = ((bvTreeIndexed t).filter Prod.snd |>.map Prod.fst).take 4 := by
  induction t with
  | empty => exact ⟨by simp [evalBVTree, ThermoBV, bv1ToBool], rfl⟩
  | leaf i b =>
    rcases bv1_cases b with rfl | rfl <;>
      simp [evalBVTree, ThermoBV, top4ToListNat, bvTreeIndexed, bv1ToBool]
  | node l r ihl ihr =>
    obtain ⟨hlT, hlL⟩ := ihl
    obtain ⟨hrT, hrL⟩ := ihr
    obtain ⟨hmT, hmL⟩ := merge4BV_correct (evalBVTree l) (evalBVTree r) hlT hrT
    refine ⟨hmT, ?_⟩
    change top4ToListNat (merge4BV (evalBVTree l) (evalBVTree r)) = _
    rw [hmL, hlL, hrL]
    simp only [bvTreeIndexed, List.filter_append, List.map_append]
    exact take4_append_take4 _ _

private def enumBools (base : Nat) : List Bool → List (Nat × Bool)
  | [] => []
  | b :: xs => (base, b) :: enumBools (base + 1) xs

private theorem enumBools_append (base : Nat) (xs ys : List Bool) :
    enumBools base (xs ++ ys) = enumBools base xs ++ enumBools (base + xs.length) ys := by
  induction xs generalizing base with
  | nil => rfl
  | cons b xs ih =>
    simp only [List.cons_append, enumBools, List.length_cons]
    rw [ih (base + 1), show base + 1 + xs.length = base + (xs.length + 1) by omega]

private theorem enumBools_filter_eq_freeIndices (base : Nat) (xs : List Bool) :
    ((enumBools base xs).filter Prod.snd |>.map Prod.fst) = freeIndices base xs := by
  induction xs generalizing base with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [enumBools, freeIndices, ih]

private def buildTreeMirror (iw : Nat) : Nat → Nat → List (BitVec 1) → BVTree iw
  | 0, _, _ => .empty
  | fuel + 1, base, xs =>
    match xs with
    | [] => .empty
    | [b] => .leaf (BitVec.ofNat iw base) b
    | a :: b :: rest =>
      let full := a :: b :: rest
      let mid := full.length / 2
      .node (buildTreeMirror iw fuel base (full.take mid))
            (buildTreeMirror iw fuel (base + mid) (full.drop mid))

private theorem buildTreeMirror_indexed (iw fuel base : Nat) (bits : List (BitVec 1))
    (hfuel : bits.length ≤ fuel) (hbound : base + bits.length ≤ 2 ^ iw) :
    bvTreeIndexed (buildTreeMirror iw fuel base bits) =
      enumBools base (bits.map bv1ToBool) := by
  induction fuel generalizing base bits with
  | zero =>
    cases bits with
    | nil => rfl
    | cons _ _ => simp at hfuel
  | succ fuel ih =>
    cases bits with
    | nil => rfl
    | cons a tail =>
      cases tail with
      | nil =>
        have hlt : base < 2 ^ iw := by simp at hbound; omega
        simp [buildTreeMirror, bvTreeIndexed, enumBools, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      | cons b rest =>
        let full := a :: b :: rest
        let mid := full.length / 2
        have hfl : full.length ≤ fuel + 1 := hfuel
        have hbFull : base + full.length ≤ 2 ^ iw := hbound
        have hlen2 : 2 ≤ full.length := by simp [full]
        have hm : mid ≤ full.length := by dsimp [mid]; omega
        have htLen : (full.take mid).length = mid := List.length_take_of_le hm
        have hdLen : (full.drop mid).length = full.length - mid := List.length_drop
        have htF : (full.take mid).length ≤ fuel := by rw [htLen]; dsimp [mid]; omega
        have hdF : (full.drop mid).length ≤ fuel := by rw [hdLen]; dsimp [mid]; omega
        have htB : base + (full.take mid).length ≤ 2 ^ iw := by rw [htLen]; omega
        have hdB : (base + mid) + (full.drop mid).length ≤ 2 ^ iw := by rw [hdLen]; omega
        change bvTreeIndexed (buildTreeMirror iw fuel base (full.take mid)) ++
          bvTreeIndexed (buildTreeMirror iw fuel (base + mid) (full.drop mid)) =
          enumBools base (full.map bv1ToBool)
        rw [ih base (full.take mid) htF htB, ih (base + mid) (full.drop mid) hdF hdB]
        have hmapLen : ((full.take mid).map bv1ToBool).length = mid := by
          rw [List.length_map, htLen]
        calc
          _ = enumBools base ((full.take mid).map bv1ToBool ++ (full.drop mid).map bv1ToBool) := by
            rw [enumBools_append, hmapLen]
          _ = enumBools base ((full.take mid ++ full.drop mid).map bv1ToBool) := by
            rw [List.map_append]
          _ = enumBools base (full.map bv1ToBool) := by rw [List.take_append_drop]

private theorem buildTreeMirror_eq_ir (iw fuel base : Nat) (bits : List (BitVec 1)) :
    buildTreeMirror iw fuel base bits = IRPrimitives.buildBVTreeFuel iw fuel base bits := by
  induction fuel generalizing base bits with
  | zero => rfl
  | succ fuel ih =>
    cases bits with
    | nil => rfl
    | cons a tail =>
      cases tail with
      | nil => rfl
      | cons b rest =>
        change BVTree.node _ _ = BVTree.node _ _
        rw [ih, ih]

theorem opFindFirst4Tree_spec (iw : Nat) (bits : List (BitVec 1)) (hbound : bits.length ≤ 2 ^ iw) :
    ThermoBV (opFindFirst4Tree iw bits) ∧
    top4ToListNat (opFindFirst4Tree iw bits) = (freeIndices 0 (bits.map bv1ToBool)).take 4 := by
  unfold opFindFirst4Tree
  rw [← buildTreeMirror_eq_ir]
  obtain ⟨hT, hL⟩ := evalBVTree_correct (buildTreeMirror iw bits.length 0 bits)
  rw [buildTreeMirror_indexed iw bits.length 0 bits (Nat.le_refl _) (by omega),
      enumBools_filter_eq_freeIndices] at hL
  exact ⟨hT, hL⟩

/-! ### 4. Explicit Physical-Register Bijection (`PhysPerm N`) & Cardinality Preservation -/

structure PhysPerm (N : Nat) where
  fwd     : Nat → Nat
  inv     : Nat → Nat
  fwd_lt  : ∀ p, p < N → fwd p < N
  inv_lt  : ∀ q, q < N → inv q < N
  inv_fwd : ∀ p, p < N → inv (fwd p) = p
  fwd_inv : ∀ q, q < N → fwd (inv q) = q

def PhysPerm.id (N : Nat) : PhysPerm N :=
  { fwd := fun p => p
    inv := fun q => q
    fwd_lt := fun _ h => h
    inv_lt := fun _ h => h
    inv_fwd := fun _ _ => rfl
    fwd_inv := fun _ _ => rfl }

def swapFn (x y z : Nat) : Nat :=
  if z = x then y else if z = y then x else z

theorem swapFn_invol (x y z : Nat) : swapFn x y (swapFn x y z) = z := by
  unfold swapFn
  by_cases hzx : z = x
  · rw [hzx]
    by_cases hxy : y = x <;> simp [hxy]
  · by_cases hzy : z = y
    · rw [hzy]
      have hyx : y ≠ x := fun h => hzx (hzy.trans h)
      simp [hyx]
    · simp [hzx, hzy]

theorem swapFn_lt {N x y z : Nat} (hx : x < N) (hy : y < N) (hz : z < N) :
    swapFn x y z < N := by
  unfold swapFn
  split
  · exact hy
  · split
    · exact hx
    · exact hz

def PhysPerm.swap (N x y : Nat) (hx : x < N) (hy : y < N) : PhysPerm N :=
  { fwd := swapFn x y
    inv := swapFn x y
    fwd_lt := fun _ hz => swapFn_lt hx hy hz
    inv_lt := fun _ hz => swapFn_lt hx hy hz
    inv_fwd := fun z _ => swapFn_invol x y z
    fwd_inv := fun z _ => swapFn_invol x y z }

def PhysPerm.comp {N : Nat} (π₂ π₁ : PhysPerm N) : PhysPerm N :=
  { fwd := fun p => π₂.fwd (π₁.fwd p)
    inv := fun q => π₁.inv (π₂.inv q)
    fwd_lt := fun p hp => π₂.fwd_lt _ (π₁.fwd_lt p hp)
    inv_lt := fun q hq => π₁.inv_lt _ (π₂.inv_lt q hq)
    inv_fwd := fun p hp => by rw [π₂.inv_fwd _ (π₁.fwd_lt p hp), π₁.inv_fwd p hp]
    fwd_inv := fun q hq => by rw [π₁.fwd_inv _ (π₂.inv_lt q hq), π₂.fwd_inv q hq] }

theorem PhysPerm.fwd_inj {N : Nat} (π : PhysPerm N) {p1 p2 : Nat}
    (h1 : p1 < N) (h2 : p2 < N) (heq : π.fwd p1 = π.fwd p2) : p1 = p2 := by
  have h := congrArg π.inv heq
  rw [π.inv_fwd p1 h1, π.inv_fwd p2 h2] at h
  exact h

theorem PhysPerm.length_eq_popcount {N : Nat} (π : PhysPerm N) (xs : List Nat) (mask : List Bool)
    (hlen : mask.length = N) (hnodup : NodupList xs) (hbnd : BoundedList N xs)
    (hiff : ∀ p, p < N → (p ∈ xs ↔ mask[π.fwd p]? = some true)) :
    xs.length = popcount mask := by
  induction xs generalizing mask with
  | nil =>
    symm
    apply popcount_eq_zero_of_all_false
    intro q hq
    have hqN : q < N := by omega
    have hinvLt : π.inv q < N := π.inv_lt q hqN
    have hnot : mask[q]? ≠ some true := by
      intro ht
      rw [← π.fwd_inv q hqN] at ht
      exact List.not_mem_nil ((hiff (π.inv q) hinvLt).mpr ht)
    cases hget : mask[q]? with
    | none =>
      have hge := List.getElem?_eq_none_iff.mp hget
      omega
    | some b =>
      cases b with
      | true => exact (hnot hget).elim
      | false => rfl
  | cons a rest ih =>
    have haLt : a < N := hbnd (List.mem_cons.mpr (.inl rfl))
    have hqaLt : π.fwd a < N := π.fwd_lt a haLt
    have hmaskA : mask[π.fwd a]? = some true :=
      (hiff a haLt).mp (List.mem_cons.mpr (.inl rfl))
    let mask' := mask.set (π.fwd a) false
    have hlen' : mask'.length = N := by simp [mask', hlen]
    have hpop : popcount mask' + 1 = popcount mask := popcount_set_false mask (π.fwd a) hmaskA
    have hiff' : ∀ p, p < N → (p ∈ rest ↔ mask'[π.fwd p]? = some true) := by
      intro p hp
      by_cases hpa : p = a
      · subst hpa
        have hfalse : mask'[π.fwd p]? = some false :=
          list_set_getElem?_eq mask (π.fwd p) false (by omega)
        exact ⟨fun hmem => (hnodup.1 hmem).elim, fun ht => by rw [hfalse] at ht; cases ht⟩
      · have hne : π.fwd p ≠ π.fwd a := fun he => hpa (π.fwd_inj hp haLt he)
        have hsame : mask'[π.fwd p]? = mask[π.fwd p]? :=
          list_set_getElem?_ne mask (π.fwd a) (π.fwd p) false hne
        rw [hsame, ← hiff p hp, List.mem_cons]
        exact ⟨Or.inr, fun h => h.elim (fun he => (hpa he).elim) (fun hr => hr)⟩
    have hrec := ih mask' hlen' hnodup.2 (fun x hx => hbnd (List.mem_cons.mpr (.inr hx))) hiff'
    simp only [List.length_cons]
    omega

/-! ### 5. Stateful OoO Rename + Freelist Machines (FIFO vs Bitvector FindFirst4) -/

structure ROBEntry (A : Nat) where
  rd   : Fin A
  newP : Nat
  oldP : Nat
  deriving DecidableEq, Repr

structure FIFORenameState (A N : Nat) where
  fifo       : List Nat
  rob        : List (ROBEntry A)
  rat        : Fin A → Nat
  ckptRat    : Fin A → Nat
  archRat    : Fin A → Nat
  ckptValid  : Bool
  ckptRobLen : Nat
  ckptFree   : List Nat
  archFree   : List Nat
  prf        : Nat → Nat

structure FF4RenameState (A N : Nat) where
  freeMask   : List Bool
  ckptMask   : List Bool
  archMask   : List Bool
  rob        : List (ROBEntry A)
  rat        : Fin A → Nat
  ckptRat    : Fin A → Nat
  archRat    : Fin A → Nat
  ckptValid  : Bool
  ckptRobLen : Nat
  prf        : Nat → Nat

inductive RenameEvent (A : Nat) where
  | alloc4 (req : Req4) (rd : Fin 4 → Fin A) (vals : Fin 4 → Nat)
  | commit
  | takeCkpt
  | resolveCkpt
  | flushCkpt
  | flushArch

structure RenameObs (A : Nat) where
  freeCount      : Nat
  allocOk        : Fin 4 → Bool
  grantedCount   : Nat
  specArchVals   : Fin A → Nat
  commitArchVals : Fin A → Nat

def updateMap {A : Nat} (f : Fin A → Nat) (rd : Fin A) (p : Nat) : Fin A → Nat :=
  fun a => if a = rd then p else f a

def updatePRF (prf : Nat → Nat) (p v : Nat) : Nat → Nat :=
  fun x => if x = p then v else prf x

def robNewRegs {A : Nat} (rob : List (ROBEntry A)) : List Nat :=
  rob.map ROBEntry.newP

def replayROB {A : Nat} (base : Fin A → Nat) : List (ROBEntry A) → Fin A → Nat
  | [] => base
  | e :: rest => replayROB (updateMap base e.rd e.newP) rest

def ROBValidChain {A : Nat} (base : Fin A → Nat) : List (ROBEntry A) → Prop
  | [] => True
  | e :: rest => e.oldP = base e.rd ∧ ROBValidChain (updateMap base e.rd e.newP) rest

theorem replayROB_append {A : Nat} (base : Fin A → Nat) (xs ys : List (ROBEntry A)) :
    replayROB base (xs ++ ys) = replayROB (replayROB base xs) ys := by
  induction xs generalizing base with
  | nil => rfl
  | cons e xs ih => exact ih (updateMap base e.rd e.newP)

theorem robValidChain_append {A : Nat} (base : Fin A → Nat) (xs ys : List (ROBEntry A)) :
    ROBValidChain base (xs ++ ys) ↔
      ROBValidChain base xs ∧ ROBValidChain (replayROB base xs) ys := by
  induction xs generalizing base with
  | nil => simp [ROBValidChain, replayROB]
  | cons e xs ih =>
    simp only [List.cons_append, ROBValidChain, replayROB, ih]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

theorem replayROB_mem {A : Nat} (base : Fin A → Nat) (xs : List (ROBEntry A)) (a : Fin A) :
    (∃ b : Fin A, replayROB base xs a = base b) ∨ replayROB base xs a ∈ robNewRegs xs := by
  induction xs generalizing base with
  | nil => exact .inl ⟨a, rfl⟩
  | cons e xs ih =>
    rcases ih (updateMap base e.rd e.newP) with ⟨b, hb⟩ | hmem
    · unfold updateMap at hb
      by_cases hbd : b = e.rd
      · simp only [hbd, ↓reduceIte] at hb
        exact .inr (List.mem_cons.mpr (.inl hb))
      · simp only [hbd, ↓reduceIte] at hb
        exact .inl ⟨b, hb⟩
    · exact .inr (List.mem_cons.mpr (.inr hmem))

def initMask (A N : Nat) : List Bool :=
  (List.range N).map (fun i => decide (A ≤ i))

theorem initMask_length (A N : Nat) : (initMask A N).length = N := by
  simp [initMask]

theorem initMask_getElem? (A N i : Nat) (hi : i < N) :
    (initMask A N)[i]? = some (decide (A ≤ i)) := by
  simp [initMask, hi]

def initFIFO (A N : Nat) : FIFORenameState A N :=
  let pool := regRange A (N - A)
  { fifo := pool
    rob := []
    rat := fun a => a.val
    ckptRat := fun a => a.val
    archRat := fun a => a.val
    ckptValid := false
    ckptRobLen := 0
    ckptFree := pool
    archFree := pool
    prf := fun _ => 0 }

def initFF4 (A N : Nat) : FF4RenameState A N :=
  let m := initMask A N
  { freeMask := m
    ckptMask := m
    archMask := m
    rob := []
    rat := fun a => a.val
    ckptRat := fun a => a.val
    archRat := fun a => a.val
    ckptValid := false
    ckptRobLen := 0
    prf := fun _ => 0 }

def fifoAllocOne {A N : Nat} (s : FIFORenameState A N) (rd : Fin A) (val : Nat) :
    FIFORenameState A N × Bool :=
  match s.fifo with
  | [] => (s, false)
  | p :: rest =>
    let oldP := s.rat rd
    ({ s with
        fifo := rest
        rob := s.rob ++ [⟨rd, p, oldP⟩]
        rat := updateMap s.rat rd p
        prf := updatePRF s.prf p val }, true)

def ff4AllocOne {A N : Nat} (s : FF4RenameState A N) (rd : Fin A) (val : Nat) :
    FF4RenameState A N × Bool :=
  match (freeIndices 0 s.freeMask)[0]? with
  | none => (s, false)
  | some q =>
    let oldQ := s.rat rd
    ({ s with
        freeMask := s.freeMask.set q false
        rob := s.rob ++ [⟨rd, q, oldQ⟩]
        rat := updateMap s.rat rd q
        prf := updatePRF s.prf q val }, true)

def fifoAllocLane {A N : Nat} (s : FIFORenameState A N) (en : Bool) (rd : Fin A) (val : Nat) :
    FIFORenameState A N × Bool :=
  if en then fifoAllocOne s rd val else (s, false)

def ff4AllocLane {A N : Nat} (s : FF4RenameState A N) (en : Bool) (rd : Fin A) (val : Nat) :
    FF4RenameState A N × Bool :=
  if en then ff4AllocOne s rd val else (s, false)

def fifoAlloc4 {A N : Nat} (s : FIFORenameState A N) (req : Req4)
    (rd : Fin 4 → Fin A) (vals : Fin 4 → Nat) : FIFORenameState A N × (Fin 4 → Bool) :=
  let (s1, ok0) := fifoAllocLane s  req.r0 (rd 0) (vals 0)
  let (s2, ok1) := fifoAllocLane s1 req.r1 (rd 1) (vals 1)
  let (s3, ok2) := fifoAllocLane s2 req.r2 (rd 2) (vals 2)
  let (s4, ok3) := fifoAllocLane s3 req.r3 (rd 3) (vals 3)
  (s4, fun k => match k.val with | 0 => ok0 | 1 => ok1 | 2 => ok2 | _ => ok3)

def ff4Alloc4 {A N : Nat} (s : FF4RenameState A N) (req : Req4)
    (rd : Fin 4 → Fin A) (vals : Fin 4 → Nat) : FF4RenameState A N × (Fin 4 → Bool) :=
  let (s1, ok0) := ff4AllocLane s  req.r0 (rd 0) (vals 0)
  let (s2, ok1) := ff4AllocLane s1 req.r1 (rd 1) (vals 1)
  let (s3, ok2) := ff4AllocLane s2 req.r2 (rd 2) (vals 2)
  let (s4, ok3) := ff4AllocLane s3 req.r3 (rd 3) (vals 3)
  (s4, fun k => match k.val with | 0 => ok0 | 1 => ok1 | 2 => ok2 | _ => ok3)

def top4PopList {iw : Nat} (t : Top4BV iw) (n : Nat) : List Nat :=
  (top4ToListNat t).take n

def clearIndices (mask : List Bool) : List Nat → List Bool
  | [] => mask
  | i :: is => clearIndices (mask.set i false) is

theorem ff4AllocOne_freeIndices {A N : Nat} (s : FF4RenameState A N) (rd : Fin A) (val : Nat) :
    let (s', ok) := ff4AllocOne s rd val
    (ok = true ↔ 0 < popcount s.freeMask) ∧
    (ok = true → ∃ q, (freeIndices 0 s.freeMask)[0]? = some q ∧
      s'.freeMask = s.freeMask.set q false ∧
      freeIndices 0 s'.freeMask = (freeIndices 0 s.freeMask).tail ∧
      popcount s'.freeMask + 1 = popcount s.freeMask) := by
  cases h : (freeIndices 0 s.freeMask)[0]? with
  | none =>
    have hlen := List.getElem?_eq_none_iff.mp h
    rw [freeIndices_length] at hlen
    simp only [ff4AllocOne, h]
    exact ⟨⟨fun hc => Bool.noConfusion hc, fun hpos => by omega⟩, fun hc => Bool.noConfusion hc⟩
  | some q =>
    obtain ⟨hlt, hget, htail⟩ := freeIndices_head_eq_findFirst s.freeMask q h
    have hpop := popcount_set_false s.freeMask q hget
    have hpos : 0 < popcount s.freeMask := by omega
    simp only [ff4AllocOne, h]
    exact ⟨⟨fun _ => hpos, fun _ => True.intro⟩, fun _ => ⟨q, rfl, rfl, htail, hpop⟩⟩

theorem ff4Alloc4_matches_opFindFirst4Tree {A N iw : Nat} (s : FF4RenameState A N)
    (req : Req4) (rd : Fin 4 → Fin A) (vals : Fin 4 → Nat)
    (hlen : s.freeMask.length = N) (hN : N ≤ 2 ^ iw) :
    let bits := s.freeMask.map boolToBv1
    let top4 := opFindFirst4Tree iw bits
    let (s', okFn) := ff4Alloc4 s req rd vals
    let granted := bit (okFn 0) + bit (okFn 1) + bit (okFn 2) + bit (okFn 3)
    granted = min req.total (popcount s.freeMask) ∧
    s'.freeMask = clearIndices s.freeMask (top4PopList top4 granted) := by
  have hmap : (s.freeMask.map boolToBv1).map bv1ToBool = s.freeMask := by
    rw [List.map_map]
    have hcomp : bv1ToBool ∘ boolToBv1 = (fun x => x) := funext bv1ToBool_boolToBv1
    rw [hcomp, List.map_id']
  have hbitsLen : (s.freeMask.map boolToBv1).length ≤ 2 ^ iw := by
    rw [List.length_map, hlen]; exact hN
  have hTop := (opFindFirst4Tree_spec iw (s.freeMask.map boolToBv1) hbitsLen).2
  rw [hmap] at hTop
  have laneStep : ∀ (st : FF4RenameState A N) (en : Bool) (r : Fin A) (v : Nat),
      let (st', ok) := ff4AllocLane st en r v
      bit ok = min (bit en) (popcount st.freeMask) ∧
      popcount st'.freeMask = popcount st.freeMask - bit ok ∧
      st'.freeMask = clearIndices st.freeMask ((freeIndices 0 st.freeMask).take (bit ok)) ∧
      freeIndices 0 st'.freeMask = (freeIndices 0 st.freeMask).drop (bit ok) := by
    intro st en r v
    cases en with
    | false => simp [ff4AllocLane, bit, clearIndices]
    | true =>
      unfold ff4AllocLane
      simp only [↓reduceIte]
      have h1 := ff4AllocOne_freeIndices st r v
      dsimp only at h1 ⊢
      cases hok : (ff4AllocOne st r v).2 with
      | false =>
        have hzero : popcount st.freeMask = 0 := by
          cases hpc : popcount st.freeMask with
          | zero => rfl
          | succ k =>
            have ht := h1.1.mpr (by rw [hpc]; omega)
            rw [hok] at ht
            exact Bool.noConfusion ht
        have hsame : (ff4AllocOne st r v).1 = st := by
          unfold ff4AllocOne at hok ⊢
          cases hq : (freeIndices 0 st.freeMask)[0]? <;> simp_all
        simp [bit, hzero, hsame, clearIndices]
      | true =>
        obtain ⟨q, hq, hset, htail, hpop⟩ := h1.2 hok
        cases hfi : freeIndices 0 st.freeMask with
        | nil => rw [hfi] at hq; simp at hq
        | cons q0 qs =>
          rw [hfi] at hq htail
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
          subst q0
          refine ⟨by simp [bit]; omega, by simp [bit]; omega, ?_, ?_⟩
          · simp [bit, hset, clearIndices]
          · simpa [bit] using htail
  have hclearAppend : ∀ (m : List Bool) (xs ys : List Nat),
      clearIndices (clearIndices m xs) ys = clearIndices m (xs ++ ys) := by
    intro m xs ys
    induction xs generalizing m with
    | nil => rfl
    | cons x xs ih => exact ih (m.set x false)
  have htakeDrop : ∀ (l : List Nat) (a b : Nat),
      l.take a ++ (l.drop a).take b = l.take (a + b) := by
    intro l a b
    induction l generalizing a b with
    | nil => simp
    | cons x xs ih =>
      cases a with
      | zero => simp
      | succ a =>
        simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, Nat.succ_add]
        exact congrArg (List.cons x) (ih a b)
  unfold ff4Alloc4 top4PopList
  dsimp only
  let p0 := ff4AllocLane s req.r0 (rd 0) (vals 0)
  let p1 := ff4AllocLane p0.1 req.r1 (rd 1) (vals 1)
  let p2 := ff4AllocLane p1.1 req.r2 (rd 2) (vals 2)
  let p3 := ff4AllocLane p2.1 req.r3 (rd 3) (vals 3)
  obtain ⟨hg0, hp0, hm0, hf0⟩ := laneStep s req.r0 (rd 0) (vals 0)
  obtain ⟨hg1, hp1, hm1, hf1⟩ := laneStep p0.1 req.r1 (rd 1) (vals 1)
  obtain ⟨hg2, hp2, hm2, hf2⟩ := laneStep p1.1 req.r2 (rd 2) (vals 2)
  obtain ⟨hg3, hp3, hm3, hf3⟩ := laneStep p2.1 req.r3 (rd 3) (vals 3)
  change bit p0.2 = min (bit req.r0) (popcount s.freeMask) at hg0
  change popcount p0.1.freeMask = popcount s.freeMask - bit p0.2 at hp0
  change p0.1.freeMask = clearIndices s.freeMask ((freeIndices 0 s.freeMask).take (bit p0.2)) at hm0
  change freeIndices 0 p0.1.freeMask = (freeIndices 0 s.freeMask).drop (bit p0.2) at hf0
  change bit p1.2 = min (bit req.r1) (popcount p0.1.freeMask) at hg1
  change popcount p1.1.freeMask = popcount p0.1.freeMask - bit p1.2 at hp1
  change p1.1.freeMask = clearIndices p0.1.freeMask ((freeIndices 0 p0.1.freeMask).take (bit p1.2)) at hm1
  change freeIndices 0 p1.1.freeMask = (freeIndices 0 p0.1.freeMask).drop (bit p1.2) at hf1
  change bit p2.2 = min (bit req.r2) (popcount p1.1.freeMask) at hg2
  change popcount p2.1.freeMask = popcount p1.1.freeMask - bit p2.2 at hp2
  change p2.1.freeMask = clearIndices p1.1.freeMask ((freeIndices 0 p1.1.freeMask).take (bit p2.2)) at hm2
  change freeIndices 0 p2.1.freeMask = (freeIndices 0 p1.1.freeMask).drop (bit p2.2) at hf2
  change bit p3.2 = min (bit req.r3) (popcount p2.1.freeMask) at hg3
  change p3.1.freeMask = clearIndices p2.1.freeMask ((freeIndices 0 p2.1.freeMask).take (bit p3.2)) at hm3
  have hb0 : bit req.r0 ≤ 1 := by cases req.r0 <;> decide
  have hb1 : bit req.r1 ≤ 1 := by cases req.r1 <;> decide
  have hb2 : bit req.r2 ≤ 1 := by cases req.r2 <;> decide
  have hb3 : bit req.r3 ≤ 1 := by cases req.r3 <;> decide
  have hgrant : bit p0.2 + bit p1.2 + bit p2.2 + bit p3.2 = min req.total (popcount s.freeMask) := by
    unfold Req4.total; omega
  have hle4 : bit p0.2 + bit p1.2 + bit p2.2 + bit p3.2 ≤ 4 := by
    unfold Req4.total at hgrant; omega
  refine ⟨hgrant, ?_⟩
  change p3.1.freeMask =
    clearIndices s.freeMask
      ((top4ToListNat (opFindFirst4Tree iw (s.freeMask.map boolToBv1))).take
        (bit p0.2 + bit p1.2 + bit p2.2 + bit p3.2))
  rw [hTop, List.take_take, Nat.min_eq_left hle4]
  rw [hm3, hf2, hm2, hf1, hm1, hf0, hm0]
  rw [List.drop_drop, List.drop_drop]
  rw [hclearAppend, hclearAppend, hclearAppend]
  rw [← List.append_assoc, ← List.append_assoc]
  rw [htakeDrop, htakeDrop, htakeDrop]

def removeFirst (x : Nat) : List Nat → List Nat
  | [] => []
  | a :: xs => if a = x then xs else a :: removeFirst x xs

theorem removeFirst_spec (x : Nat) (xs : List Nat) (hnd : NodupList xs) (hmem : x ∈ xs) :
    NodupList (removeFirst x xs) ∧
    (∀ y, y ∈ removeFirst x xs ↔ y ∈ xs ∧ y ≠ x) ∧
    (removeFirst x xs).length + 1 = xs.length := by
  induction xs with
  | nil => exact (List.not_mem_nil hmem).elim
  | cons a xs ih =>
    by_cases ha : a = x
    · subst ha
      simp only [removeFirst, ↓reduceIte]
      refine ⟨hnd.2, ?_, rfl⟩
      intro y
      simp only [List.mem_cons]
      exact ⟨fun hy => ⟨.inr hy, fun he => hnd.1 (he ▸ hy)⟩,
             fun ⟨hy, hne⟩ => hy.elim (fun he => (hne he).elim) (fun h => h)⟩
    · have hmem' : x ∈ xs := (List.mem_cons.mp hmem).elim (fun h => (ha h.symm).elim) (fun h => h)
      obtain ⟨hnd', hm', hlen'⟩ := ih hnd.2 hmem'
      simp only [removeFirst, ha, ↓reduceIte]
      refine ⟨⟨fun hm => hnd.1 ((hm' a).mp hm).1, hnd'⟩, ?_, by simp; omega⟩
      intro y
      simp only [List.mem_cons, hm']
      exact ⟨fun h => h.elim (fun he => ⟨.inl he, fun hx => ha (he.symm.trans hx)⟩)
                             (fun ⟨hy, hne⟩ => ⟨.inr hy, hne⟩),
             fun ⟨h, hne⟩ => h.elim Or.inl (fun hy => Or.inr ⟨hy, hne⟩)⟩

def stepFIFO {A N : Nat} (s : FIFORenameState A N) (ev : RenameEvent A) :
    FIFORenameState A N × RenameObs A :=
  let noOk : Fin 4 → Bool := fun _ => false
  match ev with
  | .alloc4 req rd vals =>
    let (s', okFn) := fifoAlloc4 s req rd vals
    let granted := bit (okFn 0) + bit (okFn 1) + bit (okFn 2) + bit (okFn 3)
    (s', ⟨s.fifo.length, okFn, granted, fun a => s'.prf (s'.rat a), fun a => s'.prf (s'.archRat a)⟩)
  | .commit =>
    match s.rob with
    | [] =>
      (s, ⟨s.fifo.length, noOk, 0, fun a => s.prf (s.rat a), fun a => s.prf (s.archRat a)⟩)
    | e :: rest =>
      let keepCkpt := s.ckptValid && decide (0 < s.ckptRobLen)
      let newArchFree := removeFirst e.newP s.archFree ++ [e.oldP]
      let newArchRat := updateMap s.archRat e.rd e.newP
      let s' : FIFORenameState A N :=
        { s with
          fifo := s.fifo ++ [e.oldP]
          rob := rest
          archRat := newArchRat
          ckptValid := keepCkpt
          ckptRobLen := if keepCkpt then s.ckptRobLen - 1 else 0
          ckptFree := if keepCkpt then s.ckptFree ++ [e.oldP] else newArchFree
          ckptRat := if keepCkpt then s.ckptRat else newArchRat
          archFree := newArchFree }
      (s', ⟨s.fifo.length, noOk, 0, fun a => s'.prf (s'.rat a), fun a => s'.prf (s'.archRat a)⟩)
  | .takeCkpt =>
    let s' : FIFORenameState A N :=
      { s with ckptValid := true, ckptRat := s.rat, ckptRobLen := s.rob.length, ckptFree := s.fifo }
    (s', ⟨s.fifo.length, noOk, 0, fun a => s'.prf (s'.rat a), fun a => s'.prf (s'.archRat a)⟩)
  | .resolveCkpt =>
    let s' : FIFORenameState A N :=
      { s with ckptValid := false, ckptRobLen := 0, ckptFree := s.archFree, ckptRat := s.archRat }
    (s', ⟨s.fifo.length, noOk, 0, fun a => s'.prf (s'.rat a), fun a => s'.prf (s'.archRat a)⟩)
  | .flushCkpt =>
    if s.ckptValid then
      let s' : FIFORenameState A N :=
        { s with
          fifo := s.ckptFree
          rob := s.rob.take s.ckptRobLen
          rat := s.ckptRat
          ckptValid := false
          ckptRobLen := 0
          ckptFree := s.archFree
          ckptRat := s.archRat }
      (s', ⟨s.fifo.length, noOk, 0, fun a => s'.prf (s'.rat a), fun a => s'.prf (s'.archRat a)⟩)
    else
      (s, ⟨s.fifo.length, noOk, 0, fun a => s.prf (s.rat a), fun a => s.prf (s.archRat a)⟩)
  | .flushArch =>
    let s' : FIFORenameState A N :=
      { s with
        fifo := s.archFree
        rob := []
        rat := s.archRat
        ckptValid := false
        ckptRobLen := 0
        ckptFree := s.archFree
        ckptRat := s.archRat }
    (s', ⟨s.fifo.length, noOk, 0, fun a => s'.prf (s'.rat a), fun a => s'.prf (s'.archRat a)⟩)

def stepFF4 {A N : Nat} (s : FF4RenameState A N) (ev : RenameEvent A) :
    FF4RenameState A N × RenameObs A :=
  let noOk : Fin 4 → Bool := fun _ => false
  match ev with
  | .alloc4 req rd vals =>
    let (s', okFn) := ff4Alloc4 s req rd vals
    let granted := bit (okFn 0) + bit (okFn 1) + bit (okFn 2) + bit (okFn 3)
    (s', ⟨popcount s.freeMask, okFn, granted, fun a => s'.prf (s'.rat a), fun a => s'.prf (s'.archRat a)⟩)
  | .commit =>
    match s.rob with
    | [] =>
      (s, ⟨popcount s.freeMask, noOk, 0, fun a => s.prf (s.rat a), fun a => s.prf (s.archRat a)⟩)
    | e :: rest =>
      let keepCkpt := s.ckptValid && decide (0 < s.ckptRobLen)
      let newArch := (s.archMask.set e.newP false).set e.oldP true
      let newArchRat := updateMap s.archRat e.rd e.newP
      let s' : FF4RenameState A N :=
        { s with
          freeMask := s.freeMask.set e.oldP true
          archMask := newArch
          rob := rest
          archRat := newArchRat
          ckptValid := keepCkpt
          ckptRobLen := if keepCkpt then s.ckptRobLen - 1 else 0
          ckptMask := if keepCkpt then s.ckptMask.set e.oldP true else newArch
          ckptRat := if keepCkpt then s.ckptRat else newArchRat }
      (s', ⟨popcount s.freeMask, noOk, 0, fun a => s'.prf (s'.rat a), fun a => s'.prf (s'.archRat a)⟩)
  | .takeCkpt =>
    let s' : FF4RenameState A N :=
      { s with ckptValid := true, ckptRat := s.rat, ckptRobLen := s.rob.length, ckptMask := s.freeMask }
    (s', ⟨popcount s.freeMask, noOk, 0, fun a => s'.prf (s'.rat a), fun a => s'.prf (s'.archRat a)⟩)
  | .resolveCkpt =>
    let s' : FF4RenameState A N :=
      { s with ckptValid := false, ckptRobLen := 0, ckptMask := s.archMask, ckptRat := s.archRat }
    (s', ⟨popcount s.freeMask, noOk, 0, fun a => s'.prf (s'.rat a), fun a => s'.prf (s'.archRat a)⟩)
  | .flushCkpt =>
    if s.ckptValid then
      let s' : FF4RenameState A N :=
        { s with
          freeMask := s.ckptMask
          rob := s.rob.take s.ckptRobLen
          rat := s.ckptRat
          ckptValid := false
          ckptRobLen := 0
          ckptMask := s.archMask
          ckptRat := s.archRat }
      (s', ⟨popcount s.freeMask, noOk, 0, fun a => s'.prf (s'.rat a), fun a => s'.prf (s'.archRat a)⟩)
    else
      (s, ⟨popcount s.freeMask, noOk, 0, fun a => s.prf (s.rat a), fun a => s.prf (s.archRat a)⟩)
  | .flushArch =>
    let s' : FF4RenameState A N :=
      { s with
        freeMask := s.archMask
        rob := []
        rat := s.archRat
        ckptValid := false
        ckptRobLen := 0
        ckptMask := s.archMask
        ckptRat := s.archRat }
    (s', ⟨popcount s.freeMask, noOk, 0, fun a => s'.prf (s'.rat a), fun a => s'.prf (s'.archRat a)⟩)

/-! ### 6. Clean Algebraic Well-Formedness & Permutation Bisimulation Invariants -/

structure ValidFIFO (A N : Nat) (s : FIFORenameState A N) : Prop where
  fifoNodup   : NodupList s.fifo
  fifoBnd     : BoundedList N s.fifo
  ckptNodup   : NodupList s.ckptFree
  ckptBnd     : BoundedList N s.ckptFree
  archNodup   : NodupList s.archFree
  archBnd     : BoundedList N s.archFree
  robNewNodup : NodupList (robNewRegs s.rob)
  robNewBnd   : BoundedList N (robNewRegs s.rob)
  archRatBnd  : ∀ a : Fin A, s.archRat a < N
  archRatInj  : ∀ a1 a2 : Fin A, s.archRat a1 = s.archRat a2 → a1 = a2
  fifoDisjRobNew  : ∀ p, p ∈ s.fifo → p ∉ robNewRegs s.rob
  fifoDisjArchRat : ∀ p, p ∈ s.fifo → ∀ a : Fin A, p ≠ s.archRat a
  robNewDisjArch  : ∀ p, p ∈ robNewRegs s.rob → ∀ a : Fin A, p ≠ s.archRat a
  robChain        : ROBValidChain s.archRat s.rob
  ratEqReplay     : s.rat = replayROB s.archRat s.rob
  ckptLenLe       : s.ckptRobLen ≤ s.rob.length
  ckptRatEq       : s.ckptRat =
    if s.ckptValid then replayROB s.archRat (s.rob.take s.ckptRobLen) else s.archRat
  archPart        : ∀ p, p ∈ s.archFree ↔ p ∈ s.fifo ∨ p ∈ robNewRegs s.rob
  ckptPart        : ∀ p, p ∈ s.ckptFree ↔
    if s.ckptValid then (p ∈ s.fifo ∨ p ∈ robNewRegs (s.rob.drop s.ckptRobLen))
    else p ∈ s.archFree
  poolCons        : s.fifo.length + s.rob.length = N - A

theorem ValidFIFO.fifoSubCkpt {A N : Nat} {s : FIFORenameState A N} (hv : ValidFIFO A N s)
    {p : Nat} (hp : p ∈ s.fifo) : p ∈ s.ckptFree := by
  rw [hv.ckptPart]
  cases s.ckptValid
  · exact (hv.archPart p).mpr (.inl hp)
  · exact .inl hp

theorem ValidFIFO.ckptSubArch {A N : Nat} {s : FIFORenameState A N} (hv : ValidFIFO A N s)
    {p : Nat} (hp : p ∈ s.ckptFree) : p ∈ s.archFree := by
  rw [hv.ckptPart] at hp
  cases hcv : s.ckptValid with
  | false => simpa [hcv] using hp
  | true =>
    simp only [hcv, ↓reduceIte] at hp
    rw [hv.archPart]
    rcases hp with hf | hd
    · exact .inl hf
    · refine .inr ?_
      rw [← List.take_append_drop s.ckptRobLen s.rob]
      simp only [robNewRegs, List.map_append, List.mem_append]
      exact .inr hd

theorem ValidFIFO.replayBnd {A N : Nat} {s : FIFORenameState A N} (hv : ValidFIFO A N s)
    (pref : List (ROBEntry A)) (hsub : ∀ x, x ∈ robNewRegs pref → x ∈ robNewRegs s.rob)
    (a : Fin A) : replayROB s.archRat pref a < N := by
  rcases replayROB_mem s.archRat pref a with ⟨b, hb⟩ | hmem
  · rw [hb]; exact hv.archRatBnd b
  · exact hv.robNewBnd (hsub _ hmem)

theorem ValidFIFO.ratBnd {A N : Nat} {s : FIFORenameState A N} (hv : ValidFIFO A N s)
    (a : Fin A) : s.rat a < N := by
  rw [hv.ratEqReplay]
  exact hv.replayBnd s.rob (fun _ h => h) a

theorem ValidFIFO.ckptRatBnd {A N : Nat} {s : FIFORenameState A N} (hv : ValidFIFO A N s)
    (a : Fin A) : s.ckptRat a < N := by
  rw [hv.ckptRatEq]
  cases s.ckptValid
  · exact hv.archRatBnd a
  · refine hv.replayBnd (s.rob.take s.ckptRobLen) ?_ a
    intro x hx
    rw [← List.take_append_drop s.ckptRobLen s.rob]
    simp only [robNewRegs, List.map_append, List.mem_append]
    exact .inl hx

theorem ValidFIFO.fifoNotRat {A N : Nat} {s : FIFORenameState A N} (hv : ValidFIFO A N s)
    (a : Fin A) : s.rat a ∉ s.fifo := by
  rw [hv.ratEqReplay]
  intro hf
  rcases replayROB_mem s.archRat s.rob a with ⟨b, hb⟩ | hmem
  · exact hv.fifoDisjArchRat _ hf b hb
  · exact hv.fifoDisjRobNew _ hf hmem

theorem ValidFIFO.fifoNotCkptRat {A N : Nat} {s : FIFORenameState A N} (hv : ValidFIFO A N s)
    (a : Fin A) : s.ckptRat a ∉ s.fifo := by
  rw [hv.ckptRatEq]
  cases hcv : s.ckptValid with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    intro hf; exact hv.fifoDisjArchRat _ hf a rfl
  | true =>
    simp only [↓reduceIte]
    intro hf
    rcases replayROB_mem s.archRat (s.rob.take s.ckptRobLen) a with ⟨b, hb⟩ | hmem
    · exact hv.fifoDisjArchRat _ hf b hb
    · have hInRob : replayROB s.archRat (s.rob.take s.ckptRobLen) a ∈ robNewRegs s.rob := by
        have hEq : robNewRegs (s.rob.take s.ckptRobLen) ++ robNewRegs (s.rob.drop s.ckptRobLen) =
            robNewRegs s.rob := by
          simp only [robNewRegs, ← List.map_append, List.take_append_drop]
        rw [← hEq]
        exact List.mem_append.mpr (.inl hmem)
      exact hv.fifoDisjRobNew _ hf hInRob

theorem ValidFIFO.fifoNotArchRat {A N : Nat} {s : FIFORenameState A N} (hv : ValidFIFO A N s)
    (a : Fin A) : s.archRat a ∉ s.fifo :=
  fun hf => hv.fifoDisjArchRat _ hf a rfl

private theorem robOld_mem_aux {A : Nat} (base : Fin A → Nat) (xs : List (ROBEntry A))
    (hc : ROBValidChain base xs) (e : ROBEntry A) (he : e ∈ xs) :
    (∃ b : Fin A, e.oldP = base b) ∨ e.oldP ∈ robNewRegs xs := by
  induction xs generalizing base with
  | nil => exact (List.not_mem_nil he).elim
  | cons x xs ih =>
    rcases List.mem_cons.mp he with rfl | htail
    · exact .inl ⟨e.rd, hc.1⟩
    · rcases ih (updateMap base x.rd x.newP) hc.2 htail with ⟨b, hb⟩ | hm
      · unfold updateMap at hb
        by_cases hbx : b = x.rd
        · simp only [hbx, ↓reduceIte] at hb
          exact .inr (List.mem_cons.mpr (.inl hb))
        · simp only [hbx, ↓reduceIte] at hb
          exact .inl ⟨b, hb⟩
      · exact .inr (List.mem_cons.mpr (.inr hm))

theorem ValidFIFO.robOldBnd {A N : Nat} {s : FIFORenameState A N} (hv : ValidFIFO A N s)
    {e : ROBEntry A} (he : e ∈ s.rob) : e.oldP < N := by
  rcases robOld_mem_aux s.archRat s.rob hv.robChain e he with ⟨b, hb⟩ | hm
  · rw [hb]; exact hv.archRatBnd b
  · exact hv.robNewBnd hm

theorem ValidFIFO.fifoNotRobOld {A N : Nat} {s : FIFORenameState A N} (hv : ValidFIFO A N s)
    {e : ROBEntry A} (he : e ∈ s.rob) : e.oldP ∉ s.fifo := by
  intro hf
  rcases robOld_mem_aux s.archRat s.rob hv.robChain e he with ⟨b, hb⟩ | hm
  · exact hv.fifoDisjArchRat _ hf b hb
  · exact hv.fifoDisjRobNew _ hf hm

structure RenameBisim (A N : Nat) (π : PhysPerm N)
    (s1 : FIFORenameState A N) (s2 : FF4RenameState A N) : Prop where
  valid1      : ValidFIFO A N s1
  freeLen2    : s2.freeMask.length = N
  ckptLen2    : s2.ckptMask.length = N
  archLen2    : s2.archMask.length = N
  ratEq       : ∀ a : Fin A, π.fwd (s1.rat a) = s2.rat a
  ckptRatEq   : ∀ a : Fin A, π.fwd (s1.ckptRat a) = s2.ckptRat a
  archRatEq   : ∀ a : Fin A, π.fwd (s1.archRat a) = s2.archRat a
  ckptValidEq : s1.ckptValid = s2.ckptValid
  ckptLenEq   : s1.ckptRobLen = s2.ckptRobLen
  robEq       : s2.rob = s1.rob.map (fun e => ⟨e.rd, π.fwd e.newP, π.fwd e.oldP⟩)
  freeIff     : ∀ p, p < N → (p ∈ s1.fifo ↔ s2.freeMask[π.fwd p]? = some true)
  ckptIff     : ∀ p, p < N → (p ∈ s1.ckptFree ↔ s2.ckptMask[π.fwd p]? = some true)
  archIff     : ∀ p, p < N → (p ∈ s1.archFree ↔ s2.archMask[π.fwd p]? = some true)
  prfEq       : ∀ p, p < N → p ∉ s1.fifo → s2.prf (π.fwd p) = s1.prf p

theorem bisim_freeCount_eq {A N : Nat} {π : PhysPerm N}
    {s1 : FIFORenameState A N} {s2 : FF4RenameState A N}
    (hb : RenameBisim A N π s1 s2) :
    s1.fifo.length = popcount s2.freeMask :=
  π.length_eq_popcount s1.fifo s2.freeMask hb.freeLen2 hb.valid1.fifoNodup hb.valid1.fifoBnd hb.freeIff

theorem bisim_specArchVals_eq {A N : Nat} {π : PhysPerm N}
    {s1 : FIFORenameState A N} {s2 : FF4RenameState A N}
    (hb : RenameBisim A N π s1 s2) :
    (fun a : Fin A => s1.prf (s1.rat a)) = (fun a : Fin A => s2.prf (s2.rat a)) := by
  funext a
  rw [← hb.ratEq a, hb.prfEq (s1.rat a) (hb.valid1.ratBnd a) (hb.valid1.fifoNotRat a)]

theorem bisim_commitArchVals_eq {A N : Nat} {π : PhysPerm N}
    {s1 : FIFORenameState A N} {s2 : FF4RenameState A N}
    (hb : RenameBisim A N π s1 s2) :
    (fun a : Fin A => s1.prf (s1.archRat a)) = (fun a : Fin A => s2.prf (s2.archRat a)) := by
  funext a
  rw [← hb.archRatEq a, hb.prfEq (s1.archRat a) (hb.valid1.archRatBnd a) (hb.valid1.fifoNotArchRat a)]

/-! ### 7. Initial State Bisimulation -/

theorem init_rename_bisim (A N : Nat) (hAN : A ≤ N) :
    RenameBisim A N (PhysPerm.id N) (initFIFO A N) (initFF4 A N) := by
  have hBnd : BoundedList N (regRange A (N - A)) := by
    intro x hx
    have := ((regRange_mem x A (N - A)).mp hx).2
    omega
  have hDisjA : ∀ p, p ∈ regRange A (N - A) → ∀ a : Fin A, p ≠ a.val := by
    intro p hp a
    have hlo := ((regRange_mem p A (N - A)).mp hp).1
    have ha := a.isLt
    omega
  have hv : ValidFIFO A N (initFIFO A N) := {
    fifoNodup := regRange_nodup A (N - A)
    fifoBnd := hBnd
    ckptNodup := regRange_nodup A (N - A)
    ckptBnd := hBnd
    archNodup := regRange_nodup A (N - A)
    archBnd := hBnd
    robNewNodup := True.intro
    robNewBnd := fun _ h => (List.not_mem_nil h).elim
    archRatBnd := fun a => Nat.lt_of_lt_of_le a.isLt hAN
    archRatInj := fun _ _ h => Fin.ext h
    fifoDisjRobNew := fun _ _ h => List.not_mem_nil h
    fifoDisjArchRat := hDisjA
    robNewDisjArch := fun _ h => (List.not_mem_nil h).elim
    robChain := True.intro
    ratEqReplay := rfl
    ckptLenLe := Nat.le_refl 0
    ckptRatEq := rfl
    archPart := fun p => by simp [initFIFO, robNewRegs]
    ckptPart := fun p => by simp [initFIFO]
    poolCons := by simp [initFIFO, regRange_length]
  }
  have hIff : ∀ p, p < N → (p ∈ regRange A (N - A) ↔ (initMask A N)[p]? = some true) := by
    intro p hp
    rw [initMask_getElem? A N p hp, regRange_mem]
    constructor
    · intro h; simp [h.1]
    · intro h
      simp only [Option.some.injEq, decide_eq_true_eq] at h
      omega
  exact {
    valid1 := hv
    freeLen2 := initMask_length A N
    ckptLen2 := initMask_length A N
    archLen2 := initMask_length A N
    ratEq := fun _ => rfl
    ckptRatEq := fun _ => rfl
    archRatEq := fun _ => rfl
    ckptValidEq := rfl
    ckptLenEq := rfl
    robEq := rfl
    freeIff := hIff
    ckptIff := hIff
    archIff := hIff
    prfEq := fun _ _ _ => rfl
  }

/-! ### 8. Dynamic Transposition & Single-Lane / 4-Wide Allocation Bisimulation -/

private theorem swap_preserves_bisim {A N : Nat} {π : PhysPerm N}
    {s1 : FIFORenameState A N} {s2 : FF4RenameState A N}
    (hb : RenameBisim A N π s1 s2)
    {p q : Nat} (hp : p ∈ s1.fifo) (hqLt : q < N) (hqFree : s2.freeMask[q]? = some true) :
    let hpLt : p < N := hb.valid1.fifoBnd hp
    let x := π.fwd p
    let hxLt : x < N := π.fwd_lt p hpLt
    let π' := PhysPerm.comp (PhysPerm.swap N x q hxLt hqLt) π
    π'.fwd p = q ∧ RenameBisim A N π' s1 s2 := by
  intro hpLt x hxLt π'
  have hfix : ∀ r, r < N → r ∉ s1.fifo → π'.fwd r = π.fwd r := by
    intro r hr hnot
    change swapFn x q (π.fwd r) = π.fwd r
    have h1 : π.fwd r ≠ x := fun he => hnot (by
      have := π.fwd_inj hr hpLt he; subst this; exact hp)
    have h2 : π.fwd r ≠ q := fun he => hnot (by
      rw [hb.freeIff r hr, he]; exact hqFree)
    simp [swapFn, h1, h2]
  have hxFree : s2.freeMask[x]? = some true := (hb.freeIff p hpLt).mp hp
  have hxCkpt : s2.ckptMask[x]? = some true :=
    (hb.ckptIff p hpLt).mp (hb.valid1.fifoSubCkpt hp)
  have hxArch : s2.archMask[x]? = some true :=
    (hb.archIff p hpLt).mp (hb.valid1.ckptSubArch (hb.valid1.fifoSubCkpt hp))
  have hqInv : π.inv q ∈ s1.fifo := by
    have h1 := hb.freeIff (π.inv q) (π.inv_lt q hqLt)
    rw [π.fwd_inv q hqLt] at h1
    exact h1.mpr hqFree
  have hqCkpt : s2.ckptMask[q]? = some true := by
    have h1 := (hb.ckptIff (π.inv q) (π.inv_lt q hqLt)).mp (hb.valid1.fifoSubCkpt hqInv)
    rwa [π.fwd_inv q hqLt] at h1
  have hqArch : s2.archMask[q]? = some true := by
    have h1 := (hb.archIff (π.inv q) (π.inv_lt q hqLt)).mp
      (hb.valid1.ckptSubArch (hb.valid1.fifoSubCkpt hqInv))
    rwa [π.fwd_inv q hqLt] at h1
  have hmaskSwap : ∀ (m : List Bool), m[x]? = some true → m[q]? = some true →
      ∀ r, r < N → (m[π'.fwd r]? = some true ↔ m[π.fwd r]? = some true) := by
    intro m hmx hmq r _
    change m[swapFn x q (π.fwd r)]? = some true ↔ m[π.fwd r]? = some true
    unfold swapFn
    split
    · rename_i h1; rw [h1, hmx, hmq]
    · split
      · rename_i _ h2; rw [h2, hmx, hmq]
      · rfl
  refine ⟨by change swapFn x q (π.fwd p) = q; simp [swapFn, x], {
    valid1 := hb.valid1
    freeLen2 := hb.freeLen2
    ckptLen2 := hb.ckptLen2
    archLen2 := hb.archLen2
    ratEq := fun a => by
      rw [hfix _ (hb.valid1.ratBnd a) (hb.valid1.fifoNotRat a)]; exact hb.ratEq a
    ckptRatEq := fun a => by
      rw [hfix _ (hb.valid1.ckptRatBnd a) (hb.valid1.fifoNotCkptRat a)]; exact hb.ckptRatEq a
    archRatEq := fun a => by
      rw [hfix _ (hb.valid1.archRatBnd a) (hb.valid1.fifoNotArchRat a)]; exact hb.archRatEq a
    ckptValidEq := hb.ckptValidEq
    ckptLenEq := hb.ckptLenEq
    robEq := by
      rw [hb.robEq]
      apply List.map_congr_left
      intro e he
      have hnewLt : e.newP < N := hb.valid1.robNewBnd (List.mem_map.mpr ⟨e, he, rfl⟩)
      have hnewNot : e.newP ∉ s1.fifo := fun hf =>
        hb.valid1.fifoDisjRobNew _ hf (List.mem_map.mpr ⟨e, he, rfl⟩)
      have holdLt : e.oldP < N := hb.valid1.robOldBnd he
      have holdNot : e.oldP ∉ s1.fifo := hb.valid1.fifoNotRobOld he
      rw [hfix _ hnewLt hnewNot, hfix _ holdLt holdNot]
    freeIff := fun r hr => by rw [hb.freeIff r hr]; exact (hmaskSwap _ hxFree hqFree r hr).symm
    ckptIff := fun r hr => by rw [hb.ckptIff r hr]; exact (hmaskSwap _ hxCkpt hqCkpt r hr).symm
    archIff := fun r hr => by rw [hb.archIff r hr]; exact (hmaskSwap _ hxArch hqArch r hr).symm
    prfEq := fun r hr hnot => by rw [hfix r hr hnot]; exact hb.prfEq r hr hnot
  }⟩

private theorem fifoAllocOne_valid {A N : Nat} {s : FIFORenameState A N}
    (hv : ValidFIFO A N s) (rd : Fin A) (val : Nat) :
    ValidFIFO A N (fifoAllocOne s rd val).1 := by
  cases hf : s.fifo with
  | nil => simpa [fifoAllocOne, hf] using hv
  | cons p rest =>
    have hpMem : p ∈ s.fifo := by rw [hf]; exact List.mem_cons.mpr (.inl rfl)
    have hpLt : p < N := hv.fifoBnd hpMem
    have hnd : p ∉ rest ∧ NodupList rest := by
      have h0 := hv.fifoNodup; rw [hf] at h0; exact h0
    have hNewNot : p ∉ robNewRegs s.rob := hv.fifoDisjRobNew p hpMem
    have hArchNot : ∀ a : Fin A, p ≠ s.archRat a := hv.fifoDisjArchRat p hpMem
    have hRobApp : robNewRegs (s.rob ++ [({ rd := rd, newP := p, oldP := s.rat rd } : ROBEntry A)]) =
        robNewRegs s.rob ++ [p] := by
      simp [robNewRegs]
    have hTakeEq : (s.rob ++ [({ rd := rd, newP := p, oldP := s.rat rd } : ROBEntry A)]).take s.ckptRobLen =
        s.rob.take s.ckptRobLen :=
      List.take_append_of_le_length hv.ckptLenLe
    have hDropEq : (s.rob ++ [({ rd := rd, newP := p, oldP := s.rat rd } : ROBEntry A)]).drop s.ckptRobLen =
        s.rob.drop s.ckptRobLen ++ [({ rd := rd, newP := p, oldP := s.rat rd } : ROBEntry A)] :=
      List.drop_append_of_le_length hv.ckptLenLe
    simp only [fifoAllocOne, hf]
    refine {
      fifoNodup := hnd.2
      fifoBnd := fun x hx => hv.fifoBnd (by rw [hf]; exact List.mem_cons.mpr (.inr hx))
      ckptNodup := hv.ckptNodup
      ckptBnd := hv.ckptBnd
      archNodup := hv.archNodup
      archBnd := hv.archBnd
      robNewNodup := by
        rw [hRobApp]
        have hSingle : NodupList [p] := ⟨fun h => List.not_mem_nil h, True.intro⟩
        exact nodup_append hv.robNewNodup hSingle (fun x hx hm => by
          have he := List.mem_singleton.mp hm
          subst he; exact hNewNot hx)
      robNewBnd := by
        intro x hx
        rw [hRobApp, List.mem_append, List.mem_singleton] at hx
        rcases hx with hm | rfl
        · exact hv.robNewBnd hm
        · exact hpLt
      archRatBnd := hv.archRatBnd
      archRatInj := hv.archRatInj
      fifoDisjRobNew := by
        intro x hx hm
        rw [hRobApp, List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | rfl
        · exact hv.fifoDisjRobNew x (by rw [hf]; exact List.mem_cons.mpr (.inr hx)) hm
        · exact hnd.1 hx
      fifoDisjArchRat := fun x hx =>
        hv.fifoDisjArchRat x (by rw [hf]; exact List.mem_cons.mpr (.inr hx))
      robNewDisjArch := by
        intro x hx
        rw [hRobApp, List.mem_append, List.mem_singleton] at hx
        rcases hx with hm | rfl
        · exact hv.robNewDisjArch x hm
        · exact hArchNot
      robChain := by
        rw [robValidChain_append]
        exact ⟨hv.robChain, ⟨hv.ratEqReplay ▸ rfl, True.intro⟩⟩
      ratEqReplay := by
        rw [replayROB_append, ← hv.ratEqReplay]
        rfl
      ckptLenLe := by simp; have := hv.ckptLenLe; omega
      ckptRatEq := by rw [hTakeEq]; exact hv.ckptRatEq
      archPart := by
        intro x
        rw [hv.archPart x, hf, hRobApp, List.mem_cons, List.mem_append, List.mem_singleton]
        exact ⟨fun h => h.elim (fun h1 => h1.elim (fun he => .inr (.inr he)) .inl) (fun h2 => .inr (.inl h2)),
               fun h => h.elim (fun h1 => .inl (.inr h1)) (fun h2 => h2.elim .inr (fun he => .inl (.inl he)))⟩
      ckptPart := by
        intro x
        rw [hv.ckptPart x]
        cases hcv : s.ckptValid with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]
        | true =>
          simp only [↓reduceIte, hDropEq]
          rw [hf, List.mem_cons]
          simp only [robNewRegs, List.map_append, List.map_cons, List.map_nil,
            List.mem_append, List.mem_singleton]
          exact ⟨fun h => h.elim (fun h1 => h1.elim (fun he => .inr (.inr he)) .inl) (fun h2 => .inr (.inl h2)),
                 fun h => h.elim (fun h1 => .inl (.inr h1)) (fun h2 => h2.elim .inr (fun he => .inl (.inl he)))⟩
      poolCons := by
        have hp := hv.poolCons
        rw [hf, List.length_cons] at hp
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
    }

theorem allocOne_bisim {A N : Nat} {π : PhysPerm N}
    {s1 : FIFORenameState A N} {s2 : FF4RenameState A N}
    (hb : RenameBisim A N π s1 s2) (rd : Fin A) (val : Nat) :
    let (s1', ok1) := fifoAllocOne s1 rd val
    let (s2', ok2) := ff4AllocOne s2 rd val
    ok1 = ok2 ∧ ∃ π' : PhysPerm N, RenameBisim A N π' s1' s2' := by
  have hcnt := bisim_freeCount_eq hb
  cases hf : s1.fifo with
  | nil =>
    rw [hf, List.length_nil] at hcnt
    have hnone : (freeIndices 0 s2.freeMask)[0]? = none := by
      rw [List.getElem?_eq_none_iff, freeIndices_length]; omega
    simp only [fifoAllocOne, ff4AllocOne, hf, hnone]
    exact ⟨True.intro, π, hb⟩
  | cons p rest =>
    rw [hf, List.length_cons] at hcnt
    have hpos : 0 < (freeIndices 0 s2.freeMask).length := by
      rw [freeIndices_length]; omega
    cases hq : (freeIndices 0 s2.freeMask)[0]? with
    | none =>
      have := List.getElem?_eq_none_iff.mp hq; omega
    | some q =>
      obtain ⟨hqLen, hqFree, _⟩ := freeIndices_head_eq_findFirst s2.freeMask q hq
      have hqLt : q < N := by rw [hb.freeLen2] at hqLen; exact hqLen
      have hpMem : p ∈ s1.fifo := by rw [hf]; exact List.mem_cons.mpr (.inl rfl)
      have hpLt : p < N := hb.valid1.fifoBnd hpMem
      obtain ⟨halign, hbSwap⟩ := swap_preserves_bisim hb hpMem hqLt hqFree
      let π' := PhysPerm.comp (PhysPerm.swap N (π.fwd p) q (π.fwd_lt p hpLt) hqLt) π
      change π'.fwd p = q at halign
      change RenameBisim A N π' s1 s2 at hbSwap
      have hnd : p ∉ rest ∧ NodupList rest := by
        have h0 := hb.valid1.fifoNodup; rw [hf] at h0; exact h0
      have hv1' : ValidFIFO A N (fifoAllocOne s1 rd val).1 :=
        fifoAllocOne_valid hb.valid1 rd val
      simp only [fifoAllocOne, ff4AllocOne, hf, hq]
      refine ⟨True.intro, π', {
        valid1 := by simpa [fifoAllocOne, hf] using hv1'
        freeLen2 := by simp [hb.freeLen2]
        ckptLen2 := hb.ckptLen2
        archLen2 := hb.archLen2
        ratEq := fun a => by
          unfold updateMap
          by_cases had : a = rd
          · simp [had, halign]
          · simp [had, hbSwap.ratEq a]
        ckptRatEq := hbSwap.ckptRatEq
        archRatEq := hbSwap.archRatEq
        ckptValidEq := hbSwap.ckptValidEq
        ckptLenEq := hbSwap.ckptLenEq
        robEq := by
          simp only [List.map_append, List.map_cons, List.map_nil, hbSwap.robEq, halign, hbSwap.ratEq rd]
        freeIff := by
          intro r hr
          by_cases hrp : r = p
          · subst hrp
            have hfalse : (s2.freeMask.set q false)[q]? = some false :=
              list_set_getElem?_eq s2.freeMask q false (by rw [hb.freeLen2]; exact hqLt)
            rw [halign, hfalse]
            exact ⟨fun hm => (hnd.1 hm).elim, fun hc => by cases hc⟩
          · have hne : π'.fwd r ≠ q := fun he => hrp (π'.fwd_inj hr hpLt (he.trans halign.symm))
            rw [list_set_getElem?_ne s2.freeMask q (π'.fwd r) false hne, ← hbSwap.freeIff r hr,
                hf, List.mem_cons]
            exact ⟨Or.inr, fun h => h.elim (fun he => (hrp he).elim) (fun h => h)⟩
        ckptIff := hbSwap.ckptIff
        archIff := hbSwap.archIff
        prfEq := by
          intro r hr hnotRest
          unfold updatePRF
          by_cases hrp : r = p
          · subst hrp; simp [halign]
          · have hne : π'.fwd r ≠ q := fun he => hrp (π'.fwd_inj hr hpLt (he.trans halign.symm))
            have hnotFifo : r ∉ s1.fifo := by
              rw [hf, List.mem_cons]; intro h; exact h.elim hrp hnotRest
            simp [hrp, hne, hbSwap.prfEq r hr hnotFifo]
      }⟩

theorem allocLane_bisim {A N : Nat} {π : PhysPerm N}
    {s1 : FIFORenameState A N} {s2 : FF4RenameState A N}
    (hb : RenameBisim A N π s1 s2) (en : Bool) (rd : Fin A) (val : Nat) :
    let (s1', ok1) := fifoAllocLane s1 en rd val
    let (s2', ok2) := ff4AllocLane s2 en rd val
    ok1 = ok2 ∧ ∃ π' : PhysPerm N, RenameBisim A N π' s1' s2' := by
  cases en with
  | false => exact ⟨rfl, π, hb⟩
  | true => exact allocOne_bisim hb rd val

theorem alloc4_bisim {A N : Nat} {π : PhysPerm N}
    {s1 : FIFORenameState A N} {s2 : FF4RenameState A N}
    (hb : RenameBisim A N π s1 s2) (req : Req4) (rd : Fin 4 → Fin A) (vals : Fin 4 → Nat) :
    let (s1', ok1) := fifoAlloc4 s1 req rd vals
    let (s2', ok2) := ff4Alloc4 s2 req rd vals
    ok1 = ok2 ∧ ∃ π' : PhysPerm N, RenameBisim A N π' s1' s2' := by
  unfold fifoAlloc4 ff4Alloc4
  dsimp only
  obtain ⟨h0, π1, hb1⟩ := allocLane_bisim hb  req.r0 (rd 0) (vals 0)
  obtain ⟨h1, π2, hb2⟩ := allocLane_bisim hb1 req.r1 (rd 1) (vals 1)
  obtain ⟨h2, π3, hb3⟩ := allocLane_bisim hb2 req.r2 (rd 2) (vals 2)
  obtain ⟨h3, π4, hb4⟩ := allocLane_bisim hb3 req.r3 (rd 3) (vals 3)
  refine ⟨?_, π4, hb4⟩
  funext k
  rcases k with ⟨kv, hk⟩
  have hcases : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-! ### 9. Commit, Checkpoint, and Flush Bisimulation Steps (Same `π`!) -/

private theorem commitFIFO_valid {A N : Nat} {s : FIFORenameState A N}
    (hv : ValidFIFO A N s) {e : ROBEntry A} {rest : List (ROBEntry A)}
    (hrob : s.rob = e :: rest) :
    ValidFIFO A N (stepFIFO s .commit).1 := by
  have hChain := hv.robChain
  rw [hrob] at hChain
  have holdEq : e.oldP = s.archRat e.rd := hChain.1
  have hNewMem : e.newP ∈ robNewRegs s.rob := by rw [hrob]; exact List.mem_cons.mpr (.inl rfl)
  have hNewLt : e.newP < N := hv.robNewBnd hNewMem
  have hOldLt : e.oldP < N := holdEq ▸ hv.archRatBnd e.rd
  have hNewNd : e.newP ∉ robNewRegs rest ∧ NodupList (robNewRegs rest) := by
    have := hv.robNewNodup; rw [hrob] at this; exact this
  have hNewNotFifo : e.newP ∉ s.fifo := fun hf => hv.fifoDisjRobNew _ hf hNewMem
  have hOldNotFifo : e.oldP ∉ s.fifo := fun hf => hv.fifoDisjArchRat _ hf e.rd holdEq
  have hOldNotRobNew : e.oldP ∉ robNewRegs s.rob := fun hm => hv.robNewDisjArch _ hm e.rd holdEq
  have hOldNotRestNew : e.oldP ∉ robNewRegs rest := fun hm =>
    hOldNotRobNew (by rw [hrob]; exact List.mem_cons.mpr (.inr hm))
  have hOldNeNew : e.oldP ≠ e.newP := fun he =>
    hOldNotRobNew (by rw [hrob, he]; exact List.mem_cons.mpr (.inl rfl))
  have hNewArchMem : e.newP ∈ s.archFree := (hv.archPart e.newP).mpr (.inr hNewMem)
  obtain ⟨hRemNd, hRemMem, _⟩ := removeFirst_spec e.newP s.archFree hv.archNodup hNewArchMem
  have hOldNotArchFree : e.oldP ∉ s.archFree := by
    rw [hv.archPart]; intro h; exact h.elim hOldNotFifo hOldNotRobNew
  have hOldNotCkptFree : e.oldP ∉ s.ckptFree := fun hc => hOldNotArchFree (hv.ckptSubArch hc)
  have hOldNotRem : e.oldP ∉ removeFirst e.newP s.archFree :=
    fun hm => hOldNotArchFree ((hRemMem e.oldP).mp hm).1
  let keepCkpt := s.ckptValid && decide (0 < s.ckptRobLen)
  let newArchRat := updateMap s.archRat e.rd e.newP
  have hArchInj' : ∀ a1 a2 : Fin A, newArchRat a1 = newArchRat a2 → a1 = a2 := by
    intro a1 a2 heq
    unfold newArchRat updateMap at heq
    by_cases h1 : a1 = e.rd <;> by_cases h2 : a2 = e.rd
    · exact h1.trans h2.symm
    · simp only [h1, h2, ↓reduceIte] at heq
      exact (hv.robNewDisjArch e.newP hNewMem a2 heq).elim
    · simp only [h1, h2, ↓reduceIte] at heq
      exact (hv.robNewDisjArch e.newP hNewMem a1 heq.symm).elim
    · simp only [h1, h2, ↓reduceIte] at heq
      exact hv.archRatInj a1 a2 heq
  have hOldNotNewArchRat : ∀ a : Fin A, e.oldP ≠ newArchRat a := by
    intro a heq
    unfold newArchRat updateMap at heq
    by_cases ha : a = e.rd
    · simp only [ha, ↓reduceIte] at heq; exact hOldNeNew heq
    · simp only [ha, ↓reduceIte] at heq
      exact ha (hv.archRatInj e.rd a (holdEq.symm.trans heq)).symm
  have hDropPred : keepCkpt = true → rest.drop (s.ckptRobLen - 1) = s.rob.drop s.ckptRobLen := by
    intro hk
    have hpos : 0 < s.ckptRobLen := by
      simp only [keepCkpt, Bool.and_eq_true, decide_eq_true_eq] at hk; exact hk.2
    cases hck : s.ckptRobLen with
    | zero => omega
    | succ k => simp [hrob]
  have hTakePred : keepCkpt = true →
      replayROB newArchRat (rest.take (s.ckptRobLen - 1)) =
      replayROB s.archRat (s.rob.take s.ckptRobLen) := by
    intro hk
    have hpos : 0 < s.ckptRobLen := by
      simp only [keepCkpt, Bool.and_eq_true, decide_eq_true_eq] at hk; exact hk.2
    cases hck : s.ckptRobLen with
    | zero => omega
    | succ k => simp [hrob, replayROB, newArchRat]
  have hSingleNd : NodupList [e.oldP] := ⟨fun h => List.not_mem_nil h, True.intro⟩
  have hNewArchFreeNd : NodupList (removeFirst e.newP s.archFree ++ [e.oldP]) :=
    nodup_append hRemNd hSingleNd (fun x hx hm => by rw [List.mem_singleton.mp hm] at hx; exact hOldNotRem hx)
  have hNewArchFreeBnd : BoundedList N (removeFirst e.newP s.archFree ++ [e.oldP]) := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact hv.archBnd ((hRemMem x).mp h1).1
    · rw [List.mem_singleton.mp h2]; exact hOldLt
  simp only [stepFIFO, hrob]
  refine {
    fifoNodup := nodup_append hv.fifoNodup hSingleNd
      (fun x hx hm => by rw [List.mem_singleton.mp hm] at hx; exact hOldNotFifo hx)
    fifoBnd := fun x hx => (List.mem_append.mp hx).elim
      (fun h => hv.fifoBnd h) (fun h => by rw [List.mem_singleton.mp h]; exact hOldLt)
    ckptNodup := by
      cases hk : (s.ckptValid && decide (0 < s.ckptRobLen))
      · simpa [hk] using hNewArchFreeNd
      · simpa [hk] using nodup_append hv.ckptNodup hSingleNd
          (fun x hx hm => by rw [List.mem_singleton.mp hm] at hx; exact hOldNotCkptFree hx)
    ckptBnd := by
      cases hk : (s.ckptValid && decide (0 < s.ckptRobLen))
      · simpa [hk] using hNewArchFreeBnd
      · intro x hx
        simp only [↓reduceIte, List.mem_append, List.mem_singleton] at hx
        rcases hx with h1 | rfl
        · exact hv.ckptBnd h1
        · exact hOldLt
    archNodup := hNewArchFreeNd
    archBnd := hNewArchFreeBnd
    robNewNodup := hNewNd.2
    robNewBnd := fun x hx => hv.robNewBnd (by rw [hrob]; exact List.mem_cons.mpr (.inr hx))
    archRatBnd := fun a => by
      unfold updateMap
      by_cases ha : a = e.rd
      · simp [ha, hNewLt]
      · simp [ha, hv.archRatBnd a]
    archRatInj := hArchInj'
    fifoDisjRobNew := by
      intro p hp hm
      rcases List.mem_append.mp hp with h1 | h2
      · exact hv.fifoDisjRobNew p h1 (by rw [hrob]; exact List.mem_cons.mpr (.inr hm))
      · rw [List.mem_singleton.mp h2] at hm; exact hOldNotRestNew hm
    fifoDisjArchRat := by
      intro p hp a heq
      rcases List.mem_append.mp hp with h1 | h2
      · unfold updateMap at heq
        by_cases ha : a = e.rd
        · simp only [ha, ↓reduceIte] at heq; subst heq; exact hNewNotFifo h1
        · simp only [ha, ↓reduceIte] at heq; exact hv.fifoDisjArchRat p h1 a heq
      · rw [List.mem_singleton.mp h2] at heq; exact hOldNotNewArchRat a heq
    robNewDisjArch := by
      intro p hp a heq
      unfold updateMap at heq
      by_cases ha : a = e.rd
      · simp only [ha, ↓reduceIte] at heq; subst heq; exact hNewNd.1 hp
      · simp only [ha, ↓reduceIte] at heq
        exact hv.robNewDisjArch p (by rw [hrob]; exact List.mem_cons.mpr (.inr hp)) a heq
    robChain := hChain.2
    ratEqReplay := by
      have hr := hv.ratEqReplay; rw [hrob] at hr; exact hr
    ckptLenLe := by
      cases hk : (s.ckptValid && decide (0 < s.ckptRobLen))
      · simp
      · simp only [↓reduceIte]
        have hl := hv.ckptLenLe; rw [hrob, List.length_cons] at hl; omega
    ckptRatEq := by
      cases hk : (s.ckptValid && decide (0 < s.ckptRobLen)) with
      | false => simp
      | true =>
        have hcv : s.ckptValid = true := by
          simp only [Bool.and_eq_true] at hk; exact hk.1
        have hcr := hv.ckptRatEq
        simp only [hcv, ↓reduceIte] at hcr
        simp only [↓reduceIte]
        rw [hcr, ← hTakePred hk]
    archPart := by
      intro p
      rw [List.mem_append, List.mem_singleton, hRemMem p, hv.archPart p, hrob]
      simp only [robNewRegs, List.map_cons, List.mem_cons, List.mem_append]
      constructor
      · rintro (⟨hf | (he | hr), hne⟩ | ho)
        · exact .inl (.inl hf)
        · exact (hne he).elim
        · exact .inr hr
        · exact .inl (.inr (Or.inl ho))
      · rintro ((hf | ho) | hr)
        · exact .inl ⟨.inl hf, fun he => hNewNotFifo (he ▸ hf)⟩
        · rcases ho with ho | hn
          · exact .inr ho
          · exact (List.not_mem_nil hn).elim
        · exact .inl ⟨.inr (.inr hr), fun he => hNewNd.1 (he ▸ hr)⟩
    ckptPart := by
      intro p
      cases hk : (s.ckptValid && decide (0 < s.ckptRobLen)) with
      | false => simp
      | true =>
        have hcv : s.ckptValid = true := by
          simp only [Bool.and_eq_true] at hk; exact hk.1
        have hcp := hv.ckptPart p
        simp only [hcv, ↓reduceIte] at hcp
        simp only [↓reduceIte, List.mem_append, List.mem_singleton, hcp, hDropPred hk]
        exact ⟨fun h => h.elim (fun h1 => h1.elim (fun hf => .inl (.inl hf)) .inr) (fun he => .inl (.inr he)),
               fun h => h.elim (fun h1 => h1.elim (fun hf => .inl (.inl hf)) .inr) (fun hd => .inl (.inr hd))⟩
    poolCons := by
      have hp := hv.poolCons; rw [hrob, List.length_cons] at hp
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  }

theorem commit_bisim {A N : Nat} {π : PhysPerm N}
    {s1 : FIFORenameState A N} {s2 : FF4RenameState A N}
    (hb : RenameBisim A N π s1 s2) :
    RenameBisim A N π (stepFIFO s1 .commit).1 (stepFF4 s2 .commit).1 := by
  cases hrob1 : s1.rob with
  | nil =>
    have hrob2 : s2.rob = [] := by rw [hb.robEq, hrob1]; rfl
    simpa [stepFIFO, stepFF4, hrob1, hrob2] using hb
  | cons e rest =>
    have hrob2 : s2.rob = ⟨e.rd, π.fwd e.newP, π.fwd e.oldP⟩ ::
        rest.map (fun x => ⟨x.rd, π.fwd x.newP, π.fwd x.oldP⟩) := by
      rw [hb.robEq, hrob1]; rfl
    have hv1' : ValidFIFO A N (stepFIFO s1 .commit).1 := commitFIFO_valid hb.valid1 hrob1
    have hChain := hb.valid1.robChain; rw [hrob1] at hChain
    have holdEq : e.oldP = s1.archRat e.rd := hChain.1
    have hNewMem : e.newP ∈ robNewRegs s1.rob := by rw [hrob1]; exact List.mem_cons.mpr (.inl rfl)
    have hNewLt : e.newP < N := hb.valid1.robNewBnd hNewMem
    have hOldLt : e.oldP < N := holdEq ▸ hb.valid1.archRatBnd e.rd
    have hNewArchMem : e.newP ∈ s1.archFree := (hb.valid1.archPart e.newP).mpr (.inr hNewMem)
    obtain ⟨_, hRemMem, _⟩ := removeFirst_spec e.newP s1.archFree hb.valid1.archNodup hNewArchMem
    have hKeepEq : (s1.ckptValid && decide (0 < s1.ckptRobLen)) =
        (s2.ckptValid && decide (0 < s2.ckptRobLen)) := by
      rw [hb.ckptValidEq, hb.ckptLenEq]
    have hArchIff' : ∀ p, p < N →
        (p ∈ removeFirst e.newP s1.archFree ++ [e.oldP] ↔
         ((s2.archMask.set (π.fwd e.newP) false).set (π.fwd e.oldP) true)[π.fwd p]? = some true) := by
      intro p hp
      have hlen1 : (s2.archMask.set (π.fwd e.newP) false).length = N := by simp [hb.archLen2]
      by_cases hpo : p = e.oldP
      · rw [hpo, list_set_getElem?_eq _ (π.fwd e.oldP) true (by rw [hlen1]; exact π.fwd_lt e.oldP hOldLt)]
        simp
      · have hneO : π.fwd p ≠ π.fwd e.oldP := fun he => hpo (π.fwd_inj hp hOldLt he)
        rw [list_set_getElem?_ne _ (π.fwd e.oldP) (π.fwd p) true hneO]
        by_cases hpn : p = e.newP
        · rw [hpn, list_set_getElem?_eq _ (π.fwd e.newP) false (by rw [hb.archLen2]; exact π.fwd_lt e.newP hNewLt)]
          simp [hRemMem e.newP, hpn ▸ hpo]
        · have hneN : π.fwd p ≠ π.fwd e.newP := fun he => hpn (π.fwd_inj hp hNewLt he)
          rw [list_set_getElem?_ne _ (π.fwd e.newP) (π.fwd p) false hneN, ← hb.archIff p hp]
          simp [hRemMem p, hpo, hpn]
    simp only [stepFIFO, stepFF4, hrob1, hrob2]
    refine {
      valid1 := by simpa [stepFIFO, hrob1] using hv1'
      freeLen2 := by simp [hb.freeLen2]
      ckptLen2 := by cases hk : (s2.ckptValid && decide (0 < s2.ckptRobLen)) <;> simp [hb.ckptLen2, hb.archLen2]
      archLen2 := by simp [hb.archLen2]
      ratEq := hb.ratEq
      ckptRatEq := fun a => by
        rw [← hKeepEq]
        cases hk : (s1.ckptValid && decide (0 < s1.ckptRobLen))
        · simp only [Bool.false_eq_true, ↓reduceIte, updateMap]
          by_cases ha : a = e.rd <;> simp [ha, hb.archRatEq a]
        · simp only [↓reduceIte]; exact hb.ckptRatEq a
      archRatEq := fun a => by
        unfold updateMap
        by_cases ha : a = e.rd <;> simp [ha, hb.archRatEq a]
      ckptValidEq := hKeepEq
      ckptLenEq := by rw [← hKeepEq, hb.ckptLenEq]
      robEq := rfl
      freeIff := by
        intro p hp
        by_cases hpo : p = e.oldP
        · rw [hpo, list_set_getElem?_eq s2.freeMask (π.fwd e.oldP) true (by rw [hb.freeLen2]; exact π.fwd_lt e.oldP hOldLt)]
          simp
        · have hneO : π.fwd p ≠ π.fwd e.oldP := fun he => hpo (π.fwd_inj hp hOldLt he)
          rw [list_set_getElem?_ne s2.freeMask (π.fwd e.oldP) (π.fwd p) true hneO, ← hb.freeIff p hp]
          simp [hpo]
      ckptIff := by
        intro p hp
        rw [← hKeepEq]
        cases hk : (s1.ckptValid && decide (0 < s1.ckptRobLen)) with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact hArchIff' p hp
        | true =>
          simp only [↓reduceIte]
          by_cases hpo : p = e.oldP
          · rw [hpo, list_set_getElem?_eq s2.ckptMask (π.fwd e.oldP) true (by rw [hb.ckptLen2]; exact π.fwd_lt e.oldP hOldLt)]
            simp
          · have hneO : π.fwd p ≠ π.fwd e.oldP := fun he => hpo (π.fwd_inj hp hOldLt he)
            rw [list_set_getElem?_ne s2.ckptMask (π.fwd e.oldP) (π.fwd p) true hneO, ← hb.ckptIff p hp]
            simp [hpo]
      archIff := hArchIff'
      prfEq := fun p hp hnot => hb.prfEq p hp (fun hf => hnot (List.mem_append.mpr (.inl hf)))
    }

theorem takeCkpt_bisim {A N : Nat} {π : PhysPerm N}
    {s1 : FIFORenameState A N} {s2 : FF4RenameState A N}
    (hb : RenameBisim A N π s1 s2) :
    RenameBisim A N π (stepFIFO s1 .takeCkpt).1 (stepFF4 s2 .takeCkpt).1 := by
  have hv := hb.valid1
  have hv1' : ValidFIFO A N (stepFIFO s1 .takeCkpt).1 := {
    fifoNodup := hv.fifoNodup
    fifoBnd := hv.fifoBnd
    ckptNodup := hv.fifoNodup
    ckptBnd := hv.fifoBnd
    archNodup := hv.archNodup
    archBnd := hv.archBnd
    robNewNodup := hv.robNewNodup
    robNewBnd := hv.robNewBnd
    archRatBnd := hv.archRatBnd
    archRatInj := hv.archRatInj
    fifoDisjRobNew := hv.fifoDisjRobNew
    fifoDisjArchRat := hv.fifoDisjArchRat
    robNewDisjArch := hv.robNewDisjArch
    robChain := hv.robChain
    ratEqReplay := hv.ratEqReplay
    ckptLenLe := Nat.le_refl _
    ckptRatEq := by simp [stepFIFO, hv.ratEqReplay]
    archPart := hv.archPart
    ckptPart := fun p => by simp [stepFIFO, robNewRegs]
    poolCons := hv.poolCons
  }
  exact {
    valid1 := hv1'
    freeLen2 := hb.freeLen2
    ckptLen2 := hb.freeLen2
    archLen2 := hb.archLen2
    ratEq := hb.ratEq
    ckptRatEq := hb.ratEq
    archRatEq := hb.archRatEq
    ckptValidEq := rfl
    ckptLenEq := by simp [stepFIFO, stepFF4, hb.robEq]
    robEq := hb.robEq
    freeIff := hb.freeIff
    ckptIff := hb.freeIff
    archIff := hb.archIff
    prfEq := hb.prfEq
  }

theorem resolveCkpt_bisim {A N : Nat} {π : PhysPerm N}
    {s1 : FIFORenameState A N} {s2 : FF4RenameState A N}
    (hb : RenameBisim A N π s1 s2) :
    RenameBisim A N π (stepFIFO s1 .resolveCkpt).1 (stepFF4 s2 .resolveCkpt).1 := by
  have hv := hb.valid1
  have hv1' : ValidFIFO A N (stepFIFO s1 .resolveCkpt).1 := {
    fifoNodup := hv.fifoNodup
    fifoBnd := hv.fifoBnd
    ckptNodup := hv.archNodup
    ckptBnd := hv.archBnd
    archNodup := hv.archNodup
    archBnd := hv.archBnd
    robNewNodup := hv.robNewNodup
    robNewBnd := hv.robNewBnd
    archRatBnd := hv.archRatBnd
    archRatInj := hv.archRatInj
    fifoDisjRobNew := hv.fifoDisjRobNew
    fifoDisjArchRat := hv.fifoDisjArchRat
    robNewDisjArch := hv.robNewDisjArch
    robChain := hv.robChain
    ratEqReplay := hv.ratEqReplay
    ckptLenLe := Nat.zero_le _
    ckptRatEq := rfl
    archPart := hv.archPart
    ckptPart := fun _ => by simp [stepFIFO]
    poolCons := hv.poolCons
  }
  exact {
    valid1 := hv1'
    freeLen2 := hb.freeLen2
    ckptLen2 := hb.archLen2
    archLen2 := hb.archLen2
    ratEq := hb.ratEq
    ckptRatEq := hb.archRatEq
    archRatEq := hb.archRatEq
    ckptValidEq := rfl
    ckptLenEq := rfl
    robEq := hb.robEq
    freeIff := hb.freeIff
    ckptIff := hb.archIff
    archIff := hb.archIff
    prfEq := hb.prfEq
  }

private theorem nodup_length_eq_of_mem_iff (xs ys : List Nat)
    (hnx : NodupList xs) (hny : NodupList ys) (hiff : ∀ x, x ∈ xs ↔ x ∈ ys) :
    xs.length = ys.length := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y _ => exact (List.not_mem_nil ((hiff y).mpr (List.mem_cons.mpr (.inl rfl)))).elim
  | cons a xs ih =>
    have haY : a ∈ ys := (hiff a).mp (List.mem_cons.mpr (.inl rfl))
    obtain ⟨hndY', hmemY', hlenY'⟩ := removeFirst_spec a ys hny haY
    have hiff' : ∀ x, x ∈ xs ↔ x ∈ removeFirst a ys := by
      intro x
      rw [hmemY' x, ← hiff x, List.mem_cons]
      exact ⟨fun hx => ⟨.inr hx, fun he => hnx.1 (he ▸ hx)⟩,
             fun ⟨hx, hne⟩ => hx.elim (fun he => (hne he).elim) (fun h => h)⟩
    have hrec := ih (removeFirst a ys) hnx.2 hndY' hiff'
    simp only [List.length_cons]; omega

theorem flushCkpt_bisim {A N : Nat} {π : PhysPerm N}
    {s1 : FIFORenameState A N} {s2 : FF4RenameState A N}
    (hb : RenameBisim A N π s1 s2) :
    RenameBisim A N π (stepFIFO s1 .flushCkpt).1 (stepFF4 s2 .flushCkpt).1 := by
  cases hcv : s1.ckptValid with
  | false =>
    have hcv2 : s2.ckptValid = false := hb.ckptValidEq.symm.trans hcv
    simpa [stepFIFO, stepFF4, hcv, hcv2] using hb
  | true =>
    have hcv2 : s2.ckptValid = true := hb.ckptValidEq.symm.trans hcv
    have hv := hb.valid1
    have hSplit : s1.rob.take s1.ckptRobLen ++ s1.rob.drop s1.ckptRobLen = s1.rob :=
      List.take_append_drop _ _
    have hMapSplit : robNewRegs (s1.rob.take s1.ckptRobLen) ++ robNewRegs (s1.rob.drop s1.ckptRobLen) =
        robNewRegs s1.rob := by
      simp only [robNewRegs, ← List.map_append, hSplit]
    have hTakeNd : NodupList (robNewRegs (s1.rob.take s1.ckptRobLen)) := by
      have := hv.robNewNodup; rw [← hMapSplit] at this; exact nodup_append_left this
    have hTakeDropDisj : ∀ p, p ∈ robNewRegs (s1.rob.take s1.ckptRobLen) →
        p ∉ robNewRegs (s1.rob.drop s1.ckptRobLen) := by
      have := hv.robNewNodup; rw [← hMapSplit] at this; exact nodup_append_disj this
    have hChainTake : ROBValidChain s1.archRat (s1.rob.take s1.ckptRobLen) := by
      have := hv.robChain; rw [← hSplit, robValidChain_append] at this; exact this.1
    have hCkptLen : s1.ckptFree.length + (s1.rob.take s1.ckptRobLen).length = N - A := by
      have hDropNd : NodupList (robNewRegs (s1.rob.drop s1.ckptRobLen)) := by
        have := hv.robNewNodup; rw [← hMapSplit] at this
        have hDropOnly : ∀ {u v : List Nat}, NodupList (u ++ v) → NodupList v := by
          intro u v hu; induction u with
          | nil => exact hu
          | cons _ _ ihu => exact ihu hu.2
        exact hDropOnly this
      have hUnionNd : NodupList (s1.fifo ++ robNewRegs (s1.rob.drop s1.ckptRobLen)) :=
        nodup_append hv.fifoNodup hDropNd (fun x hf hd =>
          hv.fifoDisjRobNew x hf (by rw [← hMapSplit]; exact List.mem_append.mpr (.inr hd)))
      have hEqLen := nodup_length_eq_of_mem_iff s1.ckptFree
        (s1.fifo ++ robNewRegs (s1.rob.drop s1.ckptRobLen))
        hv.ckptNodup hUnionNd (fun x => by rw [hv.ckptPart x, hcv, List.mem_append]; simp)
      have hPool := hv.poolCons
      have hLe := hv.ckptLenLe
      have hTakeL : (s1.rob.take s1.ckptRobLen).length = s1.ckptRobLen :=
        List.length_take_of_le hLe
      have hDropL : (robNewRegs (s1.rob.drop s1.ckptRobLen)).length = s1.rob.length - s1.ckptRobLen := by
        simp [robNewRegs]
      rw [List.length_append, hDropL] at hEqLen
      omega
    have hv1' : ValidFIFO A N (stepFIFO s1 .flushCkpt).1 := by
      simp only [stepFIFO, hcv, ↓reduceIte]
      exact {
        fifoNodup := hv.ckptNodup
        fifoBnd := hv.ckptBnd
        ckptNodup := hv.archNodup
        ckptBnd := hv.archBnd
        archNodup := hv.archNodup
        archBnd := hv.archBnd
        robNewNodup := hTakeNd
        robNewBnd := fun x hx => hv.robNewBnd (by rw [← hMapSplit]; exact List.mem_append.mpr (.inl hx))
        archRatBnd := hv.archRatBnd
        archRatInj := hv.archRatInj
        fifoDisjRobNew := by
          intro p hp ht
          rw [hv.ckptPart p, hcv] at hp
          simp only [↓reduceIte] at hp
          rcases hp with hf | hd
          · exact hv.fifoDisjRobNew p hf (by rw [← hMapSplit]; exact List.mem_append.mpr (.inl ht))
          · exact hTakeDropDisj p ht hd
        fifoDisjArchRat := by
          intro p hp a heq
          have ha := hv.ckptSubArch hp
          rw [hv.archPart p] at ha
          rcases ha with hf | hr
          · exact hv.fifoDisjArchRat p hf a heq
          · exact hv.robNewDisjArch p hr a heq
        robNewDisjArch := fun p hp =>
          hv.robNewDisjArch p (by rw [← hMapSplit]; exact List.mem_append.mpr (.inl hp))
        robChain := hChainTake
        ratEqReplay := by
          have := hv.ckptRatEq; simpa [hcv] using this
        ckptLenLe := Nat.zero_le _
        ckptRatEq := rfl
        archPart := by
          intro p
          rw [hv.archPart p, hv.ckptPart p, hcv]
          simp only [↓reduceIte]
          rw [← hMapSplit, List.mem_append]
          exact ⟨fun h => h.elim (fun hf => .inl (.inl hf)) (fun hr => hr.elim .inr (fun hd => .inl (.inr hd))),
                 fun h => h.elim (fun h1 => h1.elim .inl (fun hd => .inr (.inr hd))) (fun ht => .inr (.inl ht))⟩
        ckptPart := fun _ => by simp
        poolCons := hCkptLen
      }
    simp only [stepFIFO, stepFF4, hcv, hcv2, ↓reduceIte]
    exact {
      valid1 := by simpa [stepFIFO, hcv] using hv1'
      freeLen2 := hb.ckptLen2
      ckptLen2 := hb.archLen2
      archLen2 := hb.archLen2
      ratEq := hb.ckptRatEq
      ckptRatEq := hb.archRatEq
      archRatEq := hb.archRatEq
      ckptValidEq := rfl
      ckptLenEq := rfl
      robEq := by rw [hb.robEq, hb.ckptLenEq, List.map_take]
      freeIff := hb.ckptIff
      ckptIff := hb.archIff
      archIff := hb.archIff
      prfEq := fun p hp hnotCkpt =>
        hb.prfEq p hp (fun hf => hnotCkpt (hv.fifoSubCkpt hf))
    }

theorem flushArch_bisim {A N : Nat} {π : PhysPerm N}
    {s1 : FIFORenameState A N} {s2 : FF4RenameState A N}
    (hb : RenameBisim A N π s1 s2) :
    RenameBisim A N π (stepFIFO s1 .flushArch).1 (stepFF4 s2 .flushArch).1 := by
  have hv := hb.valid1
  have hArchLen : s1.archFree.length = N - A := by
    have hUnionNd : NodupList (s1.fifo ++ robNewRegs s1.rob) :=
      nodup_append hv.fifoNodup hv.robNewNodup hv.fifoDisjRobNew
    have hEq := nodup_length_eq_of_mem_iff s1.archFree (s1.fifo ++ robNewRegs s1.rob)
      hv.archNodup hUnionNd (fun x => by rw [hv.archPart x, List.mem_append])
    rw [List.length_append] at hEq
    have hRN : (robNewRegs s1.rob).length = s1.rob.length := by simp [robNewRegs]
    have hPool := hv.poolCons
    omega
  have hv1' : ValidFIFO A N (stepFIFO s1 .flushArch).1 := {
    fifoNodup := hv.archNodup
    fifoBnd := hv.archBnd
    ckptNodup := hv.archNodup
    ckptBnd := hv.archBnd
    archNodup := hv.archNodup
    archBnd := hv.archBnd
    robNewNodup := True.intro
    robNewBnd := fun _ h => (List.not_mem_nil h).elim
    archRatBnd := hv.archRatBnd
    archRatInj := hv.archRatInj
    fifoDisjRobNew := fun _ _ h => List.not_mem_nil h
    fifoDisjArchRat := fun p hp a heq => by
      have hp' : p ∈ s1.archFree := hp
      rw [hv.archPart p] at hp'
      exact hp'.elim (fun hf => hv.fifoDisjArchRat p hf a heq) (fun hr => hv.robNewDisjArch p hr a heq)
    robNewDisjArch := fun _ h => (List.not_mem_nil h).elim
    robChain := True.intro
    ratEqReplay := rfl
    ckptLenLe := Nat.le_refl 0
    ckptRatEq := rfl
    archPart := fun _ => by simp [stepFIFO, robNewRegs]
    ckptPart := fun _ => by simp [stepFIFO]
    poolCons := by simp [stepFIFO, hArchLen]
  }
  exact {
    valid1 := hv1'
    freeLen2 := hb.archLen2
    ckptLen2 := hb.archLen2
    archLen2 := hb.archLen2
    ratEq := hb.archRatEq
    ckptRatEq := hb.archRatEq
    archRatEq := hb.archRatEq
    ckptValidEq := rfl
    ckptLenEq := rfl
    robEq := rfl
    freeIff := hb.archIff
    ckptIff := hb.archIff
    archIff := hb.archIff
    prfEq := fun p hp hnotArch =>
      hb.prfEq p hp (fun hf => hnotArch (hv.ckptSubArch (hv.fifoSubCkpt hf)))
  }

/-! ### 10. Unified Single-Step & Full-Trace Permutation Bisimulation Theorems -/

theorem rename_bisim_step {A N : Nat} {π : PhysPerm N}
    {s1 : FIFORenameState A N} {s2 : FF4RenameState A N}
    (hb : RenameBisim A N π s1 s2) (ev : RenameEvent A) :
    let (s1', obs1) := stepFIFO s1 ev
    let (s2', obs2) := stepFF4 s2 ev
    obs1 = obs2 ∧ ∃ π' : PhysPerm N, RenameBisim A N π' s1' s2' := by
  have hcnt := bisim_freeCount_eq hb
  cases ev with
  | alloc4 req rd vals =>
    have hAlloc := alloc4_bisim hb req rd vals
    have hok : (fifoAlloc4 s1 req rd vals).2 = (ff4Alloc4 s2 req rd vals).2 := hAlloc.1
    obtain ⟨π', hb'⟩ := hAlloc.2
    have hSpec : (fun a => (fifoAlloc4 s1 req rd vals).1.prf ((fifoAlloc4 s1 req rd vals).1.rat a)) =
        (fun a => (ff4Alloc4 s2 req rd vals).1.prf ((ff4Alloc4 s2 req rd vals).1.rat a)) :=
      bisim_specArchVals_eq hb'
    have hComm : (fun a => (fifoAlloc4 s1 req rd vals).1.prf ((fifoAlloc4 s1 req rd vals).1.archRat a)) =
        (fun a => (ff4Alloc4 s2 req rd vals).1.prf ((ff4Alloc4 s2 req rd vals).1.archRat a)) :=
      bisim_commitArchVals_eq hb'
    refine ⟨?_, π', hb'⟩
    change RenameObs.mk s1.fifo.length (fifoAlloc4 s1 req rd vals).2
        (bit ((fifoAlloc4 s1 req rd vals).2 0) + bit ((fifoAlloc4 s1 req rd vals).2 1) +
         bit ((fifoAlloc4 s1 req rd vals).2 2) + bit ((fifoAlloc4 s1 req rd vals).2 3))
        (fun a => (fifoAlloc4 s1 req rd vals).1.prf ((fifoAlloc4 s1 req rd vals).1.rat a))
        (fun a => (fifoAlloc4 s1 req rd vals).1.prf ((fifoAlloc4 s1 req rd vals).1.archRat a)) =
      RenameObs.mk (popcount s2.freeMask) (ff4Alloc4 s2 req rd vals).2
        (bit ((ff4Alloc4 s2 req rd vals).2 0) + bit ((ff4Alloc4 s2 req rd vals).2 1) +
         bit ((ff4Alloc4 s2 req rd vals).2 2) + bit ((ff4Alloc4 s2 req rd vals).2 3))
        (fun a => (ff4Alloc4 s2 req rd vals).1.prf ((ff4Alloc4 s2 req rd vals).1.rat a))
        (fun a => (ff4Alloc4 s2 req rd vals).1.prf ((ff4Alloc4 s2 req rd vals).1.archRat a))
    rw [hcnt, hok, hSpec, hComm]
  | commit =>
    have hb' := commit_bisim hb
    have hSpec := bisim_specArchVals_eq hb'
    have hComm := bisim_commitArchVals_eq hb'
    refine ⟨?_, π, hb'⟩
    cases hrob1 : s1.rob with
    | nil =>
      have hrob2 : s2.rob = [] := by rw [hb.robEq, hrob1]; rfl
      simp only [stepFIFO, stepFF4, hrob1, hrob2] at hSpec hComm ⊢
      rw [hcnt, hSpec, hComm]
    | cons e rest =>
      have hrob2 : s2.rob = ⟨e.rd, π.fwd e.newP, π.fwd e.oldP⟩ ::
          rest.map (fun x => ⟨x.rd, π.fwd x.newP, π.fwd x.oldP⟩) := by
        rw [hb.robEq, hrob1]; rfl
      simp only [stepFIFO, stepFF4, hrob1, hrob2] at hSpec hComm ⊢
      rw [hcnt, hSpec, hComm]
  | takeCkpt =>
    have hb' := takeCkpt_bisim hb
    have hSpec := bisim_specArchVals_eq hb'
    have hComm := bisim_commitArchVals_eq hb'
    refine ⟨?_, π, hb'⟩
    simp only [stepFIFO, stepFF4] at hSpec hComm ⊢
    rw [hcnt, hSpec, hComm]
  | resolveCkpt =>
    have hb' := resolveCkpt_bisim hb
    have hSpec := bisim_specArchVals_eq hb'
    have hComm := bisim_commitArchVals_eq hb'
    refine ⟨?_, π, hb'⟩
    simp only [stepFIFO, stepFF4] at hSpec hComm ⊢
    rw [hcnt, hSpec, hComm]
  | flushCkpt =>
    have hb' := flushCkpt_bisim hb
    refine ⟨?_, π, hb'⟩
    change (stepFIFO s1 .flushCkpt).2 = (stepFF4 s2 .flushCkpt).2
    cases hcv2 : s2.ckptValid with
    | false =>
      have hcv1 : s1.ckptValid = false := hb.ckptValidEq.trans hcv2
      have h1 : (stepFIFO s1 .flushCkpt).2 =
          ⟨s1.fifo.length, fun _ => false, 0, fun a => s1.prf (s1.rat a), fun a => s1.prf (s1.archRat a)⟩ := by
        simp [stepFIFO, hcv1]
      have h2 : (stepFF4 s2 .flushCkpt).2 =
          ⟨popcount s2.freeMask, fun _ => false, 0, fun a => s2.prf (s2.rat a), fun a => s2.prf (s2.archRat a)⟩ := by
        simp [stepFF4, hcv2]
      rw [h1, h2, hcnt, bisim_specArchVals_eq hb, bisim_commitArchVals_eq hb]
    | true =>
      have hcv1 : s1.ckptValid = true := hb.ckptValidEq.trans hcv2
      have h1 : (stepFIFO s1 .flushCkpt).2 =
          ⟨s1.fifo.length, fun _ => false, 0, fun a => s1.prf (s1.ckptRat a), fun a => s1.prf (s1.archRat a)⟩ := by
        simp [stepFIFO, hcv1]
      have h2 : (stepFF4 s2 .flushCkpt).2 =
          ⟨popcount s2.freeMask, fun _ => false, 0, fun a => s2.prf (s2.ckptRat a), fun a => s2.prf (s2.archRat a)⟩ := by
        simp [stepFF4, hcv2]
      have hCkVal : (fun a : Fin A => s1.prf (s1.ckptRat a)) = (fun a : Fin A => s2.prf (s2.ckptRat a)) := by
        funext a
        rw [← hb.ckptRatEq a, hb.prfEq (s1.ckptRat a) (hb.valid1.ckptRatBnd a) (hb.valid1.fifoNotCkptRat a)]
      rw [h1, h2, hcnt, hCkVal, bisim_commitArchVals_eq hb]
  | flushArch =>
    have hb' := flushArch_bisim hb
    have hSpec := bisim_specArchVals_eq hb'
    refine ⟨?_, π, hb'⟩
    simp only [stepFIFO, stepFF4] at hSpec ⊢
    rw [hcnt, hSpec]

def runTraceFIFO {A N : Nat} (s : FIFORenameState A N) :
    List (RenameEvent A) → FIFORenameState A N × List (RenameObs A)
  | [] => (s, [])
  | ev :: rest =>
    let (s', obs) := stepFIFO s ev
    let (sf, tl) := runTraceFIFO s' rest
    (sf, obs :: tl)

def runTraceFF4 {A N : Nat} (s : FF4RenameState A N) :
    List (RenameEvent A) → FF4RenameState A N × List (RenameObs A)
  | [] => (s, [])
  | ev :: rest =>
    let (s', obs) := stepFF4 s ev
    let (sf, tl) := runTraceFF4 s' rest
    (sf, obs :: tl)

/-- **MAIN THEOREM (Module A)**: For ANY architectural/physical sizes `A ≤ N` and ANY trace
    of 4-wide allocate / commit-free / checkpoint / flush events, Bitvector `FindFirst4`
    freelist+rename is permutation-bisimilar to Circular FIFO freelist+rename and produces
    **bit-for-bit identical** architectural observation traces under any permutation-invariant
    downstream consumer! -/
theorem rename_bisim_trace (A N : Nat) (hAN : A ≤ N) (trace : List (RenameEvent A)) :
    let (s1f, obs1) := runTraceFIFO (initFIFO A N) trace
    let (s2f, obs2) := runTraceFF4 (initFF4 A N) trace
    obs1 = obs2 ∧ ∃ π : PhysPerm N, RenameBisim A N π s1f s2f := by
  suffices ∀ (s1 : FIFORenameState A N) (s2 : FF4RenameState A N) (π : PhysPerm N),
      RenameBisim A N π s1 s2 →
      let (s1f, obs1) := runTraceFIFO s1 trace
      let (s2f, obs2) := runTraceFF4 s2 trace
      obs1 = obs2 ∧ ∃ π' : PhysPerm N, RenameBisim A N π' s1f s2f by
    exact this (initFIFO A N) (initFF4 A N) (PhysPerm.id N) (init_rename_bisim A N hAN)
  induction trace with
  | nil => intro s1 s2 π hb; exact ⟨rfl, π, hb⟩
  | cons ev rest ih =>
    intro s1 s2 π hb
    have hStep := rename_bisim_step hb ev
    have hObs : (stepFIFO s1 ev).2 = (stepFF4 s2 ev).2 := hStep.1
    obtain ⟨π1, hb1⟩ := hStep.2
    have hTail := ih (stepFIFO s1 ev).1 (stepFF4 s2 ev).1 π1 hb1
    have hTl : (runTraceFIFO (stepFIFO s1 ev).1 rest).2 = (runTraceFF4 (stepFF4 s2 ev).1 rest).2 := hTail.1
    obtain ⟨πf, hbf⟩ := hTail.2
    simp only [runTraceFIFO, runTraceFF4]
    exact ⟨by rw [hObs, hTl], πf, hbf⟩

/-- Exact per-cycle work conservation under bisimulation (both FIFO and FF4 grant
    `min(req.total, freeCount)` on every `alloc4` cycle!). -/
theorem bisim_alloc4_work_conserving {A N iw : Nat} {π : PhysPerm N}
    {s1 : FIFORenameState A N} {s2 : FF4RenameState A N}
    (hb : RenameBisim A N π s1 s2) (hN : N ≤ 2 ^ iw)
    (req : Req4) (rd : Fin 4 → Fin A) (vals : Fin 4 → Nat) :
    let (_, obs1) := stepFIFO s1 (.alloc4 req rd vals)
    let (_, obs2) := stepFF4 s2 (.alloc4 req rd vals)
    obs1.grantedCount = min req.total s1.fifo.length ∧
    obs2.grantedCount = min req.total (popcount s2.freeMask) ∧
    obs1.allocOk = obs2.allocOk ∧
    obs1.freeCount = obs2.freeCount := by
  have hStep := rename_bisim_step hb (.alloc4 req rd vals)
  have hObs : (stepFIFO s1 (.alloc4 req rd vals)).2 = (stepFF4 s2 (.alloc4 req rd vals)).2 := hStep.1
  obtain ⟨hGrant2, _⟩ := ff4Alloc4_matches_opFindFirst4Tree s2 req rd vals hb.freeLen2 hN
  have hCnt := bisim_freeCount_eq hb
  have hG2 : (stepFF4 s2 (.alloc4 req rd vals)).2.grantedCount = min req.total (popcount s2.freeMask) :=
    hGrant2
  have hG1 : (stepFIFO s1 (.alloc4 req rd vals)).2.grantedCount = min req.total s1.fifo.length := by
    rw [congrArg RenameObs.grantedCount hObs, hG2, ← hCnt]
  exact ⟨hG1, hG2, congrArg RenameObs.allocOk hObs, congrArg RenameObs.freeCount hObs⟩

end StatefulRenameBisim

#print axioms StatefulRenameBisim.merge4BV_correct
#print axioms StatefulRenameBisim.evalBVTree_correct
#print axioms StatefulRenameBisim.opFindFirst4Tree_spec
#print axioms StatefulRenameBisim.PhysPerm.length_eq_popcount
#print axioms StatefulRenameBisim.ff4Alloc4_matches_opFindFirst4Tree
#print axioms StatefulRenameBisim.init_rename_bisim
#print axioms StatefulRenameBisim.allocOne_bisim
#print axioms StatefulRenameBisim.alloc4_bisim
#print axioms StatefulRenameBisim.commit_bisim
#print axioms StatefulRenameBisim.takeCkpt_bisim
#print axioms StatefulRenameBisim.resolveCkpt_bisim
#print axioms StatefulRenameBisim.flushCkpt_bisim
#print axioms StatefulRenameBisim.flushArch_bisim
#print axioms StatefulRenameBisim.rename_bisim_step
#print axioms StatefulRenameBisim.rename_bisim_trace
#print axioms StatefulRenameBisim.bisim_alloc4_work_conserving
