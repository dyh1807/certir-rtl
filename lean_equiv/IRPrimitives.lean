import Init

/-!
# IRPrimitives: Canonical Operational Semantics of Hardware IR v0.3

Pure Lean 4.36.0 core only (zero Mathlib, zero proof placeholders, zero external SAT/compiler trust,
strictly standard axioms).

Every mechanically exported module produced by `ir_to_lean_mech.py` executes directly
over these exact operations.
-/

namespace IRPrimitives

@[inline] def opConst (w v : Nat) : BitVec w := BitVec.ofNat w v

@[inline] def opAnd {w : Nat} (a b : BitVec w) : BitVec w := a &&& b
@[inline] def opOr  {w : Nat} (a b : BitVec w) : BitVec w := a ||| b
@[inline] def opXor {w : Nat} (a b : BitVec w) : BitVec w := a ^^^ b
@[inline] def opNot {w : Nat} (a : BitVec w) : BitVec w := ~~~a
@[inline] def opAdd {w : Nat} (a b : BitVec w) : BitVec w := a + b
@[inline] def opSub {w : Nat} (a b : BitVec w) : BitVec w := a - b
@[inline] def opShl {w u : Nat} (a : BitVec w) (b : BitVec u) : BitVec w := a <<< b
@[inline] def opShr {w u : Nat} (a : BitVec w) (b : BitVec u) : BitVec w := a >>> b

@[inline] def opEq {w : Nat} (a b : BitVec w) : BitVec 1 :=
  bif a == b then 1#1 else 0#1

@[inline] def opLt {w : Nat} (a b : BitVec w) : BitVec 1 :=
  bif a < b then 1#1 else 0#1

@[inline] def opMux {w : Nat} (sel : BitVec 1) (t f : BitVec w) : BitVec w :=
  bif sel == 1#1 then t else f

@[inline] def opZext {w : Nat} (tw : Nat) (a : BitVec w) : BitVec tw :=
  BitVec.zeroExtend tw a

@[inline] def opTrunc {w : Nat} (tw lo : Nat) (a : BitVec w) : BitVec tw :=
  BitVec.extractLsb' lo tw a

@[inline] def getElemD {w : Nat} (xs : List (BitVec w)) (i : Nat) : BitVec w :=
  xs.getD i (0#w)

@[inline] def bv1ToBool (b : BitVec 1) : Bool := b == 1#1

@[inline] def boolToBv1 (b : Bool) : BitVec 1 := bif b then 1#1 else 0#1

theorem bv1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  have hlt : x.toNat < 2 := x.isLt
  have h01 : x.toNat = 0 ∨ x.toNat = 1 := by omega
  rcases h01 with h0 | h1
  · left
    apply BitVec.eq_of_toNat_eq
    simpa using h0
  · right
    apply BitVec.eq_of_toNat_eq
    simpa using h1

theorem bv1ToBool_boolToBv1 (b : Bool) : bv1ToBool (boolToBv1 b) = b := by
  cases b <;> rfl

theorem boolToBv1_bv1ToBool (x : BitVec 1) : boolToBv1 (bv1ToBool x) = x := by
  rcases bv1_cases x with rfl | rfl <;> rfl

theorem opNot_bv1 (x : BitVec 1) : bv1ToBool (opNot x) = !(bv1ToBool x) := by
  rcases bv1_cases x with rfl | rfl <;> rfl

theorem opAnd_bv1 (x y : BitVec 1) :
    bv1ToBool (opAnd x y) = (bv1ToBool x && bv1ToBool y) := by
  rcases bv1_cases x with rfl | rfl <;> rcases bv1_cases y with rfl | rfl <;> rfl

theorem opOr_bv1 (x y : BitVec 1) :
    bv1ToBool (opOr x y) = (bv1ToBool x || bv1ToBool y) := by
  rcases bv1_cases x with rfl | rfl <;> rcases bv1_cases y with rfl | rfl <;> rfl

theorem opMux_bv1 {w : Nat} (s : BitVec 1) (t f : BitVec w) :
    opMux s t f = (if bv1ToBool s then t else f) := by
  rcases bv1_cases s with rfl | rfl <;> rfl

theorem opEq_bv1 {w : Nat} (a b : BitVec w) :
    bv1ToBool (opEq a b) = (a == b) := by
  unfold opEq bv1ToBool
  cases h : (a == b) <;> rfl

theorem opLt_bv1 {w : Nat} (a b : BitVec w) :
    bv1ToBool (opLt a b) = decide (a < b) := by
  unfold opLt bv1ToBool
  by_cases h : a < b <;> simp [h]

theorem bv1ToBool_zero : bv1ToBool (0#1) = false := rfl
theorem bv1ToBool_one : bv1ToBool (1#1) = true := rfl

/-! ### Hardware Macro Operations -/

structure Top4BV (iw : Nat) where
  v0 : BitVec 1
  v1 : BitVec 1
  v2 : BitVec 1
  v3 : BitVec 1
  i0 : BitVec iw
  i1 : BitVec iw
  i2 : BitVec iw
  i3 : BitVec iw
  deriving DecidableEq, Repr

def Top4BV.getValid {iw : Nat} (t : Top4BV iw) : Nat → BitVec 1
  | 0 => t.v0
  | 1 => t.v1
  | 2 => t.v2
  | _ => t.v3

def Top4BV.getIndex {iw : Nat} (t : Top4BV iw) : Nat → BitVec iw
  | 0 => t.i0
  | 1 => t.i1
  | 2 => t.i2
  | _ => t.i3

def merge4BV {iw : Nat} (l r : Top4BV iw) : Top4BV iw :=
  bif l.v0 == 0#1 then r
  else bif l.v1 == 0#1 then ⟨l.v0, r.v0, r.v1, r.v2, l.i0, r.i0, r.i1, r.i2⟩
  else bif l.v2 == 0#1 then ⟨l.v0, l.v1, r.v0, r.v1, l.i0, l.i1, r.i0, r.i1⟩
  else bif l.v3 == 0#1 then ⟨l.v0, l.v1, l.v2, r.v0, l.i0, l.i1, l.i2, r.i0⟩
  else l

inductive BVTree (iw : Nat) where
  | empty : BVTree iw
  | leaf (idx : BitVec iw) (b : BitVec 1) : BVTree iw
  | node (l r : BVTree iw) : BVTree iw

def evalBVTree {iw : Nat} : BVTree iw → Top4BV iw
  | .empty => ⟨0#1, 0#1, 0#1, 0#1, 0#iw, 0#iw, 0#iw, 0#iw⟩
  | .leaf i b => ⟨b, 0#1, 0#1, 0#1, i, 0#iw, 0#iw, 0#iw⟩
  | .node l r => merge4BV (evalBVTree l) (evalBVTree r)

def buildBVTreeFuel (iw : Nat) : Nat → Nat → List (BitVec 1) → BVTree iw
  | 0, _, _ => .empty
  | fuel + 1, base, xs =>
    match xs with
    | [] => .empty
    | [b] => .leaf (BitVec.ofNat iw base) b
    | a :: b :: rest =>
      let full := a :: b :: rest
      let mid := full.length / 2
      .node (buildBVTreeFuel iw fuel base (full.take mid))
            (buildBVTreeFuel iw fuel (base + mid) (full.drop mid))

def opFindFirst4Tree (iw : Nat) (bits : List (BitVec 1)) : Top4BV iw :=
  evalBVTree (buildBVTreeFuel iw bits.length 0 bits)

def opPopcountNat (bits : List (BitVec 1)) : Nat :=
  bits.foldl (fun acc b => acc + (bif b == 1#1 then 1 else 0)) 0

def opPopcountTree (cw : Nat) (bits : List (BitVec 1)) : BitVec cw :=
  BitVec.ofNat cw (opPopcountNat bits)

private def priorityChainAux (iw base : Nat) : List (BitVec 1) → BitVec 1 × BitVec iw
  | [] => (0#1, 0#iw)
  | b :: bs =>
    if b == 1#1 then (1#1, BitVec.ofNat iw base)
    else priorityChainAux iw (base + 1) bs

def opPriorityChain (iw : Nat) (bits : List (BitVec 1)) : BitVec 1 × BitVec iw :=
  priorityChainAux iw 0 bits

def opBalancedSelectTree (iw : Nat) (bits : List (BitVec 1)) : BitVec 1 × BitVec iw :=
  opPriorityChain iw bits

private def prefixSumAux (cw : Nat) (acc : BitVec cw) : List (BitVec 1) → List (BitVec cw)
  | [] => []
  | b :: bs =>
    let nxt := acc + (bif b == 1#1 then 1#cw else 0#cw)
    nxt :: prefixSumAux cw nxt bs

def opPrefixSumChain (cw : Nat) (bits : List (BitVec 1)) : List (BitVec cw) :=
  prefixSumAux cw (0#cw) bits

def opPrefixSumTree (cw : Nat) (bits : List (BitVec 1)) : List (BitVec cw) :=
  opPrefixSumChain cw bits

def opOnehotSelectTree {w : Nat} (flags : List (BitVec 1)) (data : List (BitVec w)) : BitVec w :=
  ((flags.zip data).map fun p => bif p.1 == 1#1 then p.2 else 0#w).foldl (fun a x => a ||| x) (0#w)

/-! ### Algebraic Bridge Lemmas for Mechanically Exported IR Lists -/

private theorem range_map_getD_aux {α : Type} (d : α) (xs : List α) :
    (List.range xs.length).map (fun i => xs.getD i d) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    have hf : ((fun i => (a :: xs).getD i d) ∘ Nat.succ) = (fun i => xs.getD i d) :=
      funext fun _ => rfl
    rw [hf]
    exact congrArg (List.cons a) ih

theorem range_map_getD {α : Type} (d : α) (n : Nat) (xs : List α) (h : xs.length = n) :
    (List.range n).map (fun i => xs.getD i d) = xs := by
  subst h
  exact range_map_getD_aux d xs

private theorem foldl_or_zero {w : Nat} (xs : List (BitVec w)) (init : BitVec w)
    (h : ∀ x ∈ xs, x = 0#w) :
    xs.foldl (fun a x => a ||| x) init = init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    have hx : x = 0#w := h x (List.mem_cons.mpr (.inl rfl))
    subst hx
    have hzero : init ||| (0#w) = init := by
      apply BitVec.eq_of_toNat_eq
      simp
    simp only [List.foldl_cons, hzero]
    exact ih init (fun y hy => h y (List.mem_cons.mpr (.inr hy)))

private theorem foldl_or_single {w : Nat} (xs : List (BitVec w)) (init : BitVec w) :
    xs.foldl (fun a x => a ||| x) init = init ||| xs.foldl (fun a x => a ||| x) (0#w) := by
  induction xs generalizing init with
  | nil =>
    apply BitVec.eq_of_toNat_eq
    simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (init ||| x), ih ((0#w) ||| x)]
    have h0x : (0#w) ||| x = x := by
      apply BitVec.eq_of_toNat_eq
      simp
    rw [h0x]
    exact BitVec.or_assoc init x _

private theorem zip_eq_onehot_select_aux {iw w : Nat} (ptr : BitVec iw)
    (base : Nat) (data : List (BitVec w)) (hbound : base + data.length ≤ 2 ^ iw) :
    (((List.range data.length).map (fun j => opEq ptr (BitVec.ofNat iw (base + j)))).zip data
      |>.map (fun p => bif p.1 == 1#1 then p.2 else 0#w)).foldl (fun a x => a ||| x) (0#w) =
      if base ≤ ptr.toNat ∧ ptr.toNat < base + data.length then
        data.getD (ptr.toNat - base) (0#w)
      else 0#w := by
  induction data generalizing base with
  | nil =>
    simp only [List.length_nil, Nat.add_zero, List.range_zero, List.map_nil, List.zip_nil_left,
      List.foldl_nil]
    have hnot : ¬ (base ≤ ptr.toNat ∧ ptr.toNat < base) := by omega
    simp [hnot]
  | cons d ds ih =>
    simp only [List.length_cons] at hbound
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.zip_cons_cons, List.foldl_cons]
    have hstep : (fun x => opEq ptr (BitVec.ofNat iw (base + x))) ∘ Nat.succ =
        (fun j => opEq ptr (BitVec.ofNat iw ((base + 1) + j))) := by
      funext j
      change opEq ptr (BitVec.ofNat iw (base + (j + 1))) =
        opEq ptr (BitVec.ofNat iw ((base + 1) + j))
      rw [show base + (j + 1) = (base + 1) + j by omega]
    rw [hstep]
    have hb1 : (base + 1) + ds.length ≤ 2 ^ iw := by omega
    have htail := ih (base + 1) hb1
    rw [foldl_or_single, htail]
    have hbaseLt : base < 2 ^ iw := by omega
    have heq : (opEq ptr (BitVec.ofNat iw base) == 1#1) = decide (ptr.toNat = base) := by
      unfold opEq
      by_cases h : ptr.toNat = base
      · have hp : (ptr == BitVec.ofNat iw base) = true := by
          rw [beq_iff_eq]
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbaseLt, h]
        rw [hp]
        simp [h]
      · have hp : (ptr == BitVec.ofNat iw base) = false := by
          cases hbeq : (ptr == BitVec.ofNat iw base) with
          | false => rfl
          | true =>
            exfalso
            have hpeq := beq_iff_eq.mp hbeq
            have htn := congrArg BitVec.toNat hpeq
            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbaseLt] at htn
            exact h htn
        rw [hp]
        simp [h]
    rw [Nat.add_zero, heq]
    by_cases hp : ptr.toNat = base
    · have hcond1 : base ≤ ptr.toNat ∧ ptr.toNat < base + (ds.length + 1) := by omega
      have hcond2 : ¬ (base + 1 ≤ ptr.toNat ∧ ptr.toNat < base + 1 + ds.length) := by omega
      rw [ite_eq_right_iff.mpr (fun h => (hcond2 h).elim),
          ite_eq_left_iff.mpr (fun h => (h hcond1).elim)]
      simp only [hp, decide_true, Bool.cond_true, Nat.sub_self, List.getD_cons_zero]
      apply BitVec.eq_of_toNat_eq
      simp
    · have h0 : ((0#w) ||| (0#w)) = 0#w := by apply BitVec.eq_of_toNat_eq; simp
      have hd : decide (ptr.toNat = base) = false := decide_eq_false hp
      simp only [hd, Bool.cond_false, h0]
      by_cases hrange : base + 1 ≤ ptr.toNat ∧ ptr.toNat < base + 1 + ds.length
      · have hrange' : base ≤ ptr.toNat ∧ ptr.toNat < base + (ds.length + 1) := by omega
        have hsub : ptr.toNat - base = (ptr.toNat - (base + 1)) + 1 := by omega
        rw [ite_eq_left_iff.mpr (fun h => (h hrange).elim),
            ite_eq_left_iff.mpr (fun h => (h hrange').elim), hsub]
        simp only [List.getD_cons_succ]
        apply BitVec.eq_of_toNat_eq
        simp
      · have hrange' : ¬ (base ≤ ptr.toNat ∧ ptr.toNat < base + (ds.length + 1)) := by omega
        rw [ite_eq_right_iff.mpr (fun h => (hrange h).elim),
            ite_eq_right_iff.mpr (fun h => (hrange' h).elim)]
        exact h0

theorem opOnehotSelectTree_eq_getD {iw w : Nat} (ptr : BitVec iw) (data : List (BitVec w))
    (hlen : data.length = 2 ^ iw) :
    opOnehotSelectTree ((List.range (2 ^ iw)).map (fun i => opEq ptr (BitVec.ofNat iw i))) data =
      data.getD ptr.toNat (0#w) := by
  unfold opOnehotSelectTree
  have h0 := zip_eq_onehot_select_aux ptr 0 data (by omega)
  simp only [Nat.zero_add, hlen] at h0
  have hlt : 0 ≤ ptr.toNat ∧ ptr.toNat < 2 ^ iw := ⟨Nat.zero_le _, ptr.isLt⟩
  simpa [hlt] using h0

end IRPrimitives

#print axioms IRPrimitives.bv1_cases
#print axioms IRPrimitives.range_map_getD
#print axioms IRPrimitives.opOnehotSelectTree_eq_getD
