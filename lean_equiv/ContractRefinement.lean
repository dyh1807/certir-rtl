import Init

/- Verified with Lean 4.36.0 core only (zero Mathlib, zero placeholders, standard axioms only). -/

structure Req4 where
  r0 : Bool
  r1 : Bool
  r2 : Bool
  r3 : Bool
  deriving DecidableEq, Repr

structure Grant4 where
  ok0 : Bool
  ok1 : Bool
  ok2 : Bool
  ok3 : Bool
  idx0 : Nat
  idx1 : Nat
  idx2 : Nat
  idx3 : Nat
  nextMask : List Bool
  deriving DecidableEq, Repr

private def bit (b : Bool) : Nat := bif b then 1 else 0

def Req4.get (req : Req4) (k : Fin 4) : Bool :=
  match k.val with
  | 0 => req.r0
  | 1 => req.r1
  | 2 => req.r2
  | _ => req.r3

def Req4.rank (req : Req4) (k : Fin 4) : Nat :=
  match k.val with
  | 0 => 0
  | 1 => bit req.r0
  | 2 => bit req.r0 + bit req.r1
  | _ => bit req.r0 + bit req.r1 + bit req.r2

def Req4.total (req : Req4) : Nat :=
  bit req.r0 + bit req.r1 + bit req.r2 + bit req.r3

def Grant4.get (g : Grant4) (k : Fin 4) : Bool × Nat :=
  match k.val with
  | 0 => (g.ok0, g.idx0)
  | 1 => (g.ok1, g.idx1)
  | 2 => (g.ok2, g.idx2)
  | _ => (g.ok3, g.idx3)

def okCount (g : Grant4) : Nat :=
  bit (g.get 0).1 + bit (g.get 1).1 + bit (g.get 2).1 + bit (g.get 3).1

def popcount : List Bool → Nat
  | [] => 0
  | b :: xs => popcount xs + bit b

private theorem nat4_cases (n : Nat) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n := by
  by_cases h0 : n = 0
  · exact Or.inl h0
  by_cases h1 : n = 1
  · exact Or.inr (Or.inl h1)
  by_cases h2 : n = 2
  · exact Or.inr (Or.inr (Or.inl h2))
  by_cases h3 : n = 3
  · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))

private theorem fin4_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  rcases nat4_cases k.val with h | h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  · have hk := k.isLt
    omega

private theorem bit_le (b : Bool) : bit b ≤ 1 := by
  cases b <;> decide

theorem Req4.total_le (req : Req4) : req.total ≤ 4 := by
  have h0 := bit_le req.r0
  have h1 := bit_le req.r1
  have h2 := bit_le req.r2
  have h3 := bit_le req.r3
  unfold Req4.total
  omega

theorem Req4.rank_lt (req : Req4) (k : Fin 4) : req.rank k < 4 := by
  have h0 := bit_le req.r0
  have h1 := bit_le req.r1
  have h2 := bit_le req.r2
  rcases fin4_cases k with rfl | rfl | rfl | rfl
  · change 0 < 4; omega
  · change bit req.r0 < 4
    omega
  · change bit req.r0 + bit req.r1 < 4
    omega
  · change bit req.r0 + bit req.r1 + bit req.r2 < 4
    omega

private theorem Req4.rank_strict (req : Req4) {k j : Fin 4}
    (hkj : k < j) (hk : req.get k = true) : req.rank k < req.rank j := by
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp_all [Fin.lt_def, Req4.get, Req4.rank, bit] <;> omega

private theorem decide_eq_of_iff {p q : Prop} [Decidable p] [Decidable q]
    (h : p ↔ q) : decide p = decide q := by
  by_cases hp : p
  · have hq := h.mp hp
    simp [hp, hq]
  · have hq : ¬ q := fun hq => hp (h.mpr hq)
    simp [hp, hq]

/- Exclusive scans and their shared allocation interface. -/

private def scan (add : Nat → Nat → Nat) (p : Nat) : List Bool → List Nat
  | [] => []
  | b :: xs => p :: scan add (add p (bit b)) xs

def exactExclPrefix (mask : List Bool) : List Nat :=
  scan Nat.add 0 mask

private theorem scan_get (mask : List Bool) (p i : Nat) (hi : i < mask.length) :
    (scan Nat.add p mask)[i]? = some (p + popcount (mask.take i)) := by
  induction mask generalizing p i with
  | nil => simp at hi
  | cons b xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have h : i < xs.length := by simpa using hi
      change (scan Nat.add (p + bit b) xs)[i]? =
        some (p + (popcount (xs.take i) + bit b))
      rw [ih (p + bit b) i h]
      congr 1
      omega

theorem exactExclPrefix_at (mask : List Bool) (i : Nat) (hi : i < mask.length) :
    (exactExclPrefix mask)[i]? = some (popcount (mask.take i)) := by
  simpa only [exactExclPrefix, Nat.zero_add] using scan_get mask 0 i hi

private def lookupWith (base : Nat) :
    List Bool → List Nat → Nat → Option Nat
  | b :: xs, p :: ps, r =>
      bif b && decide (p = r) then some base
      else lookupWith (base + 1) xs ps r
  | _, _, _ => none

private def clearWith (mask : List Bool) (pfx : List Nat) (n : Nat) : List Bool :=
  (mask.zip pfx).map fun p => p.1 && !(decide (p.2 < n))

def exactLookup (mask : List Bool) (r : Nat) : Option Nat :=
  lookupWith 0 mask (exactExclPrefix mask) r

private def laneResult (requested : Bool) (result : Option Nat) : Bool × Nat :=
  bif requested then
    match result with
    | some i => (true, i)
    | none => (false, 0)
  else (false, 0)

private def assemble (req : Req4) (lookup : Nat → Option Nat)
    (nextMask : List Bool) : Grant4 :=
  let lane := fun k : Fin 4 => laneResult (req.get k) (lookup (req.rank k))
  ⟨(lane 0).1, (lane 1).1, (lane 2).1, (lane 3).1,
   (lane 0).2, (lane 1).2, (lane 2).2, (lane 3).2, nextMask⟩

private theorem assemble_congr (req : Req4) (f g : Nat → Option Nat)
    (xs ys : List Bool) (hf : ∀ r, r < 4 → f r = g r) (hm : xs = ys) :
    assemble req f xs = assemble req g ys := by
  unfold assemble
  simp only [hf _ (req.rank_lt 0), hf _ (req.rank_lt 1),
    hf _ (req.rank_lt 2), hf _ (req.rank_lt 3), hm]

def exactAlloc4 (mask : List Bool) (req : Req4) : Grant4 :=
  assemble req (exactLookup mask) (clearWith mask (exactExclPrefix mask) req.total)

/- Saturated addition forms a monoid on the values from zero through four. -/

def sat4Add (a b : Nat) : Nat := min (a + b) 4

theorem sat4Add_assoc (a b c : Nat) :
    sat4Add (sat4Add a b) c = sat4Add a (sat4Add b c) := by
  simp only [sat4Add]
  omega

theorem sat4Add_zero_left (a : Nat) (ha : a ≤ 4) : sat4Add 0 a = a := by
  simpa only [sat4Add, Nat.zero_add] using Nat.min_eq_left ha

theorem sat4Add_zero_right (a : Nat) (ha : a ≤ 4) : sat4Add a 0 = a :=
  Nat.min_eq_left ha

theorem sat4Add_bound (a b : Nat) : sat4Add a b ≤ 4 :=
  Nat.min_le_right _ _

def sat4ExclPrefix (mask : List Bool) : List Nat :=
  scan sat4Add 0 mask

private theorem scan_sat (mask : List Bool) (p : Nat) :
    scan sat4Add (min p 4) mask = (scan Nat.add p mask).map (fun n => min n 4) := by
  induction mask generalizing p with
  | nil => rfl
  | cons b xs ih =>
    change min p 4 :: scan sat4Add (sat4Add (min p 4) (bit b)) xs =
      min p 4 :: (scan Nat.add (p + bit b) xs).map (fun n => min n 4)
    have h : sat4Add (min p 4) (bit b) = min (p + bit b) 4 := by
      unfold sat4Add
      omega
    rw [h, ih]

theorem sat4ExclPrefix_eq_min (mask : List Bool) :
    sat4ExclPrefix mask = (exactExclPrefix mask).map (fun x => min x 4) :=
  scan_sat mask 0

private theorem lookupWith_sat (mask : List Bool) (pfx : List Nat)
    (base r : Nat) (hr : r < 4) :
    lookupWith base mask (pfx.map (fun p => min p 4)) r =
      lookupWith base mask pfx r := by
  induction mask generalizing base pfx with
  | nil => rfl
  | cons b xs ih =>
    cases pfx with
    | nil => rfl
    | cons p ps =>
      have h : decide (min p 4 = r) = decide (p = r) :=
        decide_eq_of_iff (by omega)
      change
        (bif b && decide (min p 4 = r) then some base
         else lookupWith (base + 1) xs (ps.map (fun x => min x 4)) r) =
        (bif b && decide (p = r) then some base
         else lookupWith (base + 1) xs ps r)
      rw [h, ih]

private theorem clearWith_sat (mask : List Bool) (pfx : List Nat)
    (n : Nat) (hn : n ≤ 4) :
    clearWith mask (pfx.map (fun p => min p 4)) n = clearWith mask pfx n := by
  induction mask generalizing pfx with
  | nil => rfl
  | cons b xs ih =>
    cases pfx with
    | nil => rfl
    | cons p ps =>
      have h : decide (min p 4 < n) = decide (p < n) :=
        decide_eq_of_iff (by omega)
      change (b && !(decide (min p 4 < n))) ::
          clearWith xs (ps.map (fun x => min x 4)) n =
        (b && !(decide (p < n))) :: clearWith xs ps n
      rw [h, ih]

def sat4Alloc4 (mask : List Bool) (req : Req4) : Grant4 :=
  let pfx := sat4ExclPrefix mask
  assemble req (lookupWith 0 mask pfx) (clearWith mask pfx req.total)

theorem sat4_prefix_equiv (mask : List Bool) (req : Req4) :
    sat4Alloc4 mask req = exactAlloc4 mask req := by
  unfold sat4Alloc4 exactAlloc4 exactLookup
  simp only [sat4ExclPrefix_eq_min]
  apply assemble_congr
  · intro r hr
    exact lookupWith_sat mask (exactExclPrefix mask) 0 r hr
  · exact clearWith_sat mask (exactExclPrefix mask) req.total req.total_le

/- Ordered free indices and quota-based clearing connect both implementations. -/

private def freeIndices (base : Nat) : List Bool → List Nat
  | [] => []
  | false :: xs => freeIndices (base + 1) xs
  | true :: xs => base :: freeIndices (base + 1) xs

private theorem freeIndices_length (base : Nat) (mask : List Bool) :
    (freeIndices base mask).length = popcount mask := by
  induction mask generalizing base with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [freeIndices, popcount, bit, ih]

private theorem lookupWith_scan (mask : List Bool) (base p r : Nat) :
    lookupWith base mask (scan Nat.add p mask) (p + r) = (freeIndices base mask)[r]? := by
  induction mask generalizing base p r with
  | nil => rfl
  | cons b xs ih =>
    cases b with
    | false => exact ih (base + 1) p r
    | true =>
      cases r with
      | zero =>
        change (bif decide (p = p) then some base
          else lookupWith (base + 1) xs (scan Nat.add (p + 1) xs) p) = some base
        simp
      | succ r =>
        have hd : decide (p = p + (r + 1)) = false := by
          have hn : p ≠ p + (r + 1) := by omega
          exact decide_eq_false hn
        change
          (bif decide (p = p + (r + 1)) then some base
           else lookupWith (base + 1) xs (scan Nat.add (p + 1) xs) (p + (r + 1))) =
          (freeIndices (base + 1) xs)[r]?
        rw [hd]
        change lookupWith (base + 1) xs (scan Nat.add (p + 1) xs) (p + (r + 1)) = _
        rw [show p + (r + 1) = (p + 1) + r by omega]
        exact ih (base + 1) (p + 1) r

private theorem exactLookup_eq (mask : List Bool) (r : Nat) :
    exactLookup mask r = (freeIndices 0 mask)[r]? := by
  unfold exactLookup exactExclPrefix
  simpa only [Nat.zero_add] using lookupWith_scan mask 0 0 r

private theorem freeIndex_sound (mask : List Bool) (base r : Nat) {i : Nat}
    (h : (freeIndices base mask)[r]? = some i) :
    ∃ j, i = base + j ∧ mask[j]? = some true ∧ popcount (mask.take j) = r := by
  induction mask generalizing base r with
  | nil =>
    change ([] : List Nat)[r]? = some i at h
    simp at h
  | cons b xs ih =>
    cases b with
    | false =>
      change (freeIndices (base + 1) xs)[r]? = some i at h
      obtain ⟨j, hj, hb, hp⟩ := ih (base + 1) r h
      exact ⟨j + 1, by omega, hb, hp⟩
    | true =>
      cases r with
      | zero =>
        change some base = some i at h
        exact ⟨0, (Option.some.inj h).symm, rfl, rfl⟩
      | succ r =>
        change (freeIndices (base + 1) xs)[r]? = some i at h
        obtain ⟨j, hj, hb, hp⟩ := ih (base + 1) r h
        exact ⟨j + 1, by omega, hb, congrArg (fun n => n + 1) hp⟩

private theorem freeIndex_complete (mask : List Bool) (base i : Nat)
    (h : mask[i]? = some true) :
    (freeIndices base mask)[popcount (mask.take i)]? = some (base + i) := by
  induction mask generalizing base i with
  | nil => simp at h
  | cons b xs ih =>
    cases i with
    | zero =>
      cases b with
      | false =>
        change some false = some true at h
        cases h
      | true => rfl
    | succ i =>
      have hh := ih (base + 1) i (show xs[i]? = some true from h)
      rw [show (base + 1) + i = base + (i + 1) by omega] at hh
      cases b <;> exact hh

theorem exactLookup_eq_some_iff (mask : List Bool) (r i : Nat) :
    exactLookup mask r = some i ↔ mask[i]? = some true ∧ popcount (mask.take i) = r := by
  rw [exactLookup_eq]
  constructor
  · intro h
    obtain ⟨j, hj, hb, hp⟩ := freeIndex_sound mask 0 r h
    have he : i = j := by omega
    subst j
    exact ⟨hb, hp⟩
  · rintro ⟨hb, hp⟩
    rw [← hp]
    simpa only [Nat.zero_add] using freeIndex_complete mask 0 i hb

private def keep (n : Nat) : List Bool → List Bool
  | [] => []
  | false :: xs => false :: keep n xs
  | true :: xs =>
    match n with
    | 0 => true :: keep 0 xs
    | k + 1 => false :: keep k xs

private theorem keep_true (n : Nat) (xs : List Bool) :
    keep n (true :: xs) = (!(decide (0 < n))) :: keep (n - 1) xs := by
  cases n <;> simp [keep]

private theorem clearWith_scan (mask : List Bool) (p n : Nat) :
    clearWith mask (scan Nat.add p mask) n = keep (n - p) mask := by
  induction mask generalizing p with
  | nil => rfl
  | cons b xs ih =>
    cases b with
    | false => exact congrArg (List.cons false) (ih p)
    | true =>
      rw [keep_true]
      change (!(decide (p < n))) :: clearWith xs (scan Nat.add (p + 1) xs) n =
        (!(decide (0 < n - p))) :: keep (n - p - 1) xs
      have h : decide (p < n) = decide (0 < n - p) :=
        decide_eq_of_iff (by omega)
      rw [h, ih, show n - (p + 1) = n - p - 1 by omega]

private theorem exact_next (mask : List Bool) (req : Req4) :
    (exactAlloc4 mask req).nextMask = keep req.total mask :=
  clearWith_scan mask 0 req.total

private theorem keep_count (mask : List Bool) (n : Nat) :
    popcount (keep n mask) = popcount mask - n := by
  induction mask generalizing n with
  | nil =>
    change 0 = 0 - n
    omega
  | cons b xs ih =>
    cases b with
    | false => exact ih n
    | true =>
      cases n with
      | zero =>
        change popcount (keep 0 xs) + 1 = popcount xs + 1
        rw [ih]
        omega
      | succ n =>
        change popcount (keep n xs) = popcount xs + 1 - (n + 1)
        rw [ih]
        omega

def enumFrom (base : Nat) : List Bool → List (Nat × Bool)
  | [] => []
  | b :: xs => (base, b) :: enumFrom (base + 1) xs

theorem enumFrom_eq_zipIdx (base : Nat) (mask : List Bool) :
    enumFrom base mask = (mask.zipIdx base).map (fun p => (p.2, p.1)) := by
  induction mask generalizing base with
  | nil => rfl
  | cons b xs ih => exact congrArg (List.cons (base, b)) (ih (base + 1))

private theorem enumFrom_append (base : Nat) (xs ys : List Bool) :
    enumFrom base (xs ++ ys) = enumFrom base xs ++ enumFrom (base + xs.length) ys := by
  induction xs generalizing base with
  | nil => rfl
  | cons b xs ih =>
    change (base, b) :: enumFrom (base + 1) (xs ++ ys) =
      (base, b) :: (enumFrom (base + 1) xs ++ enumFrom (base + (xs.length + 1)) ys)
    rw [ih, show (base + 1) + xs.length = base + (xs.length + 1) by omega]

private theorem freeIndices_filter (base : Nat) (mask : List Bool) :
    ((enumFrom base mask).filter Prod.snd |>.map Prod.fst) = freeIndices base mask := by
  induction mask generalizing base with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [enumFrom, freeIndices, ih]

private theorem enumFrom_lower (base : Nat) (mask : List Bool) (p : Nat × Bool)
    (h : p ∈ enumFrom base mask) : base ≤ p.1 := by
  induction mask generalizing base with
  | nil => simp [enumFrom] at h
  | cons b xs ih =>
    simp only [enumFrom, List.mem_cons] at h
    rcases h with he | hm
    · rw [he]
      exact Nat.le_refl base
    · have hb := ih (base + 1) hm
      omega

private def clearByIndices (base : Nat) (mask : List Bool) (chosen : List Nat) : List Bool :=
  (enumFrom base mask).map fun p => p.2 && !(decide (p.1 ∈ chosen))

private theorem clearByIndices_drop_before (base : Nat) (mask : List Bool)
    (i : Nat) (chosen : List Nat) (hi : i < base) :
    clearByIndices base mask (i :: chosen) = clearByIndices base mask chosen := by
  unfold clearByIndices
  apply List.map_congr_left
  intro p hp
  have hne : p.1 ≠ i := by
    have hb := enumFrom_lower base mask p hp
    omega
  have hd : decide (p.1 ∈ i :: chosen) = decide (p.1 ∈ chosen) :=
    decide_eq_of_iff (by simp [hne])
  rw [hd]

private theorem clearByIndices_take (base : Nat) (mask : List Bool) (n : Nat) :
    clearByIndices base mask ((freeIndices base mask).take n) = keep n mask := by
  induction mask generalizing base n with
  | nil => rfl
  | cons b xs ih =>
    cases b with
    | false => exact congrArg (List.cons false) (ih (base + 1) n)
    | true =>
      cases n with
      | zero => exact congrArg (List.cons true) (ih (base + 1) 0)
      | succ n =>
        let chosen := (freeIndices (base + 1) xs).take n
        change (true && !(decide (base ∈ base :: chosen))) ::
            clearByIndices (base + 1) xs (base :: chosen) = false :: keep n xs
        have hd : decide (base ∈ base :: chosen) = true := by simp
        rw [hd, clearByIndices_drop_before _ _ _ _ (by omega)]
        exact congrArg (List.cons false) (ih (base + 1) n)

/- Fixed-slot tree datapath. Each merge branch is a Boolean-selected wiring case. -/

structure Top4 where
  v0 : Bool
  v1 : Bool
  v2 : Bool
  v3 : Bool
  i0 : Nat
  i1 : Nat
  i2 : Nat
  i3 : Nat
  deriving DecidableEq, Repr

def Thermometer (t : Top4) : Prop :=
  (t.v1 = true → t.v0 = true) ∧
  (t.v2 = true → t.v1 = true) ∧
  (t.v3 = true → t.v2 = true)

def Top4.toList (t : Top4) : List Nat :=
  bif t.v0 then t.i0 ::
    (bif t.v1 then t.i1 ::
      (bif t.v2 then t.i2 :: (bif t.v3 then [t.i3] else []) else [])
     else [])
  else []

def merge4 (l r : Top4) : Top4 :=
  bif !l.v0 then r
  else bif !l.v1 then ⟨l.v0, r.v0, r.v1, r.v2, l.i0, r.i0, r.i1, r.i2⟩
  else bif !l.v2 then ⟨l.v0, l.v1, r.v0, r.v1, l.i0, l.i1, r.i0, r.i1⟩
  else bif !l.v3 then ⟨l.v0, l.v1, l.v2, r.v0, l.i0, l.i1, l.i2, r.i0⟩
  else l

set_option maxHeartbeats 4000000 in
private theorem merge4_correct (l r : Top4) (hl : Thermometer l) (hr : Thermometer r) :
    Thermometer (merge4 l r) ∧
      (merge4 l r).toList = (l.toList ++ r.toList).take 4 := by
  rcases l with ⟨a, b, c, d, i, j, k, m⟩
  rcases r with ⟨e, f, g, h, u, v, w, z⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases e <;> cases f <;> cases g <;> cases h <;>
    simp_all [Thermometer, merge4, Top4.toList] <;> rfl

theorem merge4_toList (l r : Top4) (hl : Thermometer l) (hr : Thermometer r) :
    (merge4 l r).toList = (l.toList ++ r.toList).take 4 :=
  (merge4_correct l r hl hr).2

inductive MaskTree where
  | empty : MaskTree
  | leaf (idx : Nat) (b : Bool) : MaskTree
  | node (l r : MaskTree) : MaskTree

def evalTree : MaskTree → Top4
  | .empty => ⟨false, false, false, false, 0, 0, 0, 0⟩
  | .leaf i b => ⟨b, false, false, false, i, 0, 0, 0⟩
  | .node l r => merge4 (evalTree l) (evalTree r)

def treeBits : MaskTree → List Bool
  | .empty => []
  | .leaf _ b => [b]
  | .node l r => treeBits l ++ treeBits r

def treeIndexed : MaskTree → List (Nat × Bool)
  | .empty => []
  | .leaf i b => [(i, b)]
  | .node l r => treeIndexed l ++ treeIndexed r

theorem evalTree_thermometer (t : MaskTree) : Thermometer (evalTree t) := by
  induction t with
  | empty => simp [evalTree, Thermometer]
  | leaf i b => simp [evalTree, Thermometer]
  | node l r ihl ihr => exact (merge4_correct (evalTree l) (evalTree r) ihl ihr).1

private theorem take4_append_take4 (xs ys : List Nat) :
    (xs.take 4 ++ ys.take 4).take 4 = (xs ++ ys).take 4 := by
  have h : min (4 - min 4 xs.length) 4 = 4 - xs.length := by omega
  simp only [List.take_append, List.take_take, List.length_take, h, Nat.min_self]

theorem evalTree_toList (t : MaskTree) :
    (evalTree t).toList = ((treeIndexed t).filter Prod.snd |>.map Prod.fst).take 4 := by
  induction t with
  | empty => rfl
  | leaf i b => cases b <;> rfl
  | node l r ihl ihr =>
    change (merge4 (evalTree l) (evalTree r)).toList =
      (((treeIndexed l ++ treeIndexed r).filter Prod.snd).map Prod.fst).take 4
    rw [merge4_toList _ _ (evalTree_thermometer l) (evalTree_thermometer r), ihl, ihr]
    rw [List.filter_append, List.map_append]
    exact take4_append_take4 _ _

def Top4.lookup (t : Top4) : Nat → Option Nat
  | 0 => bif t.v0 then some t.i0 else none
  | 1 => bif t.v1 then some t.i1 else none
  | 2 => bif t.v2 then some t.i2 else none
  | 3 => bif t.v3 then some t.i3 else none
  | _ => none

private theorem Top4.lookup_eq (t : Top4) (r : Nat) (ht : Thermometer t) (hr : r < 4) :
    t.lookup r = t.toList[r]? := by
  have h : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by
    rcases nat4_cases r with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · omega
  rcases h with rfl | rfl | rfl | rfl <;>
    rcases t with ⟨a, b, c, d, i, j, k, m⟩ <;>
    cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [Thermometer] <;> rfl

private theorem Top4.toList_length_le (t : Top4) : t.toList.length ≤ 4 := by
  rcases t with ⟨a, b, c, d, i, j, k, m⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [Top4.toList]

def isConsumed (t : Top4) (n i : Nat) : Bool :=
  (decide (0 < n) && t.v0 && decide (i = t.i0)) ||
  (decide (1 < n) && t.v1 && decide (i = t.i1)) ||
  (decide (2 < n) && t.v2 && decide (i = t.i2)) ||
  (decide (3 < n) && t.v3 && decide (i = t.i3))

set_option maxHeartbeats 2000000 in
private theorem isConsumed_eq (t : Top4) (n i : Nat) (ht : Thermometer t) :
    isConsumed t n i = decide (i ∈ t.toList.take n) := by
  by_cases hn : 4 ≤ n
  · rw [List.take_of_length_le (Nat.le_trans t.toList_length_le hn)]
    have h0 : 0 < n := by omega
    have h1 : 1 < n := by omega
    have h2 : 2 < n := by omega
    have h3 : 3 < n := by omega
    rcases t with ⟨a, b, c, d, x, y, z, w⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp_all [Thermometer, isConsumed, Top4.toList, Bool.or_assoc]
  · rcases nat4_cases n with rfl | rfl | rfl | rfl | h
    · simp [isConsumed]
    · rcases t with ⟨a, b, c, d, x, y, z, w⟩
      cases a <;> cases b <;> cases c <;> cases d <;>
        simp_all [Thermometer, isConsumed, Top4.toList]
    · rcases t with ⟨a, b, c, d, x, y, z, w⟩
      cases a <;> cases b <;> cases c <;> cases d <;>
        simp_all [Thermometer, isConsumed, Top4.toList]
    · rcases t with ⟨a, b, c, d, x, y, z, w⟩
      cases a <;> cases b <;> cases c <;> cases d <;>
        simp_all [Thermometer, isConsumed, Top4.toList, Bool.or_assoc]
    · exact False.elim (hn h)

def findFirst4Alloc4FromTop4 (mask : List Bool) (top : Top4) (req : Req4) : Grant4 :=
  assemble req top.lookup
    (mask.zipIdx.map fun p => p.1 && !(isConsumed top req.total p.2))

private theorem clearTop_eq (mask : List Bool) (top : Top4) (n : Nat)
    (ht : Thermometer top) :
    (mask.zipIdx.map fun p => p.1 && !(isConsumed top n p.2)) =
      clearByIndices 0 mask (top.toList.take n) := by
  unfold clearByIndices
  rw [enumFrom_eq_zipIdx, List.map_map]
  apply List.map_congr_left
  intro p _
  change (p.1 && !(isConsumed top n p.2)) =
    (p.1 && !(decide (p.2 ∈ top.toList.take n)))
  rw [isConsumed_eq top n p.2 ht]

theorem findFirst4_tree_equiv (t : MaskTree) (mask : List Bool)
    (h : treeIndexed t = mask.zipIdx.map (fun p => (p.2, p.1))) (req : Req4) :
    findFirst4Alloc4FromTop4 mask (evalTree t) req = exactAlloc4 mask req := by
  have ht : (evalTree t).toList = (freeIndices 0 mask).take 4 := by
    rw [evalTree_toList, h, ← enumFrom_eq_zipIdx, freeIndices_filter]
  have hv := evalTree_thermometer t
  unfold findFirst4Alloc4FromTop4 exactAlloc4
  apply assemble_congr
  · intro r hr
    rw [Top4.lookup_eq _ r hv hr, ht, List.getElem?_take_of_lt hr, exactLookup_eq]
  · rw [clearTop_eq _ _ _ hv, ht, List.take_take, Nat.min_eq_left req.total_le,
      clearByIndices_take]
    exact (exact_next mask req).symm

/- The builder splits each non-leaf range into floor and ceiling halves.
   Fuel bounds recursion and is sufficient whenever it covers the input length. -/

private def buildTreeFuel : Nat → Nat → List Bool → MaskTree
  | 0, _, _ => .empty
  | fuel + 1, base, mask =>
    match mask with
    | [] => .empty
    | [b] => .leaf base b
    | a :: b :: xs =>
      let mask := a :: b :: xs
      let mid := mask.length / 2
      .node (buildTreeFuel fuel base (mask.take mid))
        (buildTreeFuel fuel (base + mid) (mask.drop mid))

def buildTree (base : Nat) (mask : List Bool) : MaskTree :=
  buildTreeFuel mask.length base mask

private theorem buildTreeFuel_indexed (fuel base : Nat) (mask : List Bool)
    (h : mask.length ≤ fuel) :
    treeIndexed (buildTreeFuel fuel base mask) = enumFrom base mask := by
  induction fuel generalizing base mask with
  | zero =>
    cases mask with
    | nil => rfl
    | cons b xs => simp at h
  | succ fuel ih =>
    cases mask with
    | nil => rfl
    | cons a tail =>
      cases tail with
      | nil => rfl
      | cons b xs =>
        let mask := a :: b :: xs
        let mid := mask.length / 2
        have hl : mask.length ≤ fuel + 1 := h
        have h2 : 2 ≤ mask.length := by simp [mask]
        have hm : mid ≤ mask.length := by
          dsimp [mid]
          omega
        have ht : (mask.take mid).length ≤ fuel := by
          rw [List.length_take_of_le hm]
          dsimp [mid]
          omega
        have hd : (mask.drop mid).length ≤ fuel := by
          rw [List.length_drop]
          dsimp [mid]
          omega
        change treeIndexed (buildTreeFuel fuel base (mask.take mid)) ++
          treeIndexed (buildTreeFuel fuel (base + mid) (mask.drop mid)) = enumFrom base mask
        rw [ih base (mask.take mid) ht, ih (base + mid) (mask.drop mid) hd]
        calc
          _ = enumFrom base (mask.take mid ++ mask.drop mid) := by
            rw [enumFrom_append, List.length_take_of_le hm]
          _ = enumFrom base mask := by rw [List.take_append_drop]

theorem buildTree_indexed (base : Nat) (mask : List Bool) :
    treeIndexed (buildTree base mask) = enumFrom base mask :=
  buildTreeFuel_indexed mask.length base mask (Nat.le_refl _)

theorem findFirst4_balanced_equiv (mask : List Bool) (req : Req4) :
    findFirst4Alloc4FromTop4 mask (evalTree (buildTree 0 mask)) req = exactAlloc4 mask req := by
  apply findFirst4_tree_equiv
  rw [buildTree_indexed, enumFrom_eq_zipIdx]

/- Contract guarantees. -/

private theorem exact_get (mask : List Bool) (req : Req4) (k : Fin 4) :
    (exactAlloc4 mask req).get k = laneResult (req.get k) (exactLookup mask (req.rank k)) := by
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;> rfl

private theorem exact_valid (mask : List Bool) (req : Req4) (k : Fin 4)
    (h : ((exactAlloc4 mask req).get k).1 = true) :
    req.get k = true ∧ exactLookup mask (req.rank k) = some ((exactAlloc4 mask req).get k).2 := by
  rw [exact_get] at h ⊢
  cases hb : req.get k <;> cases hi : exactLookup mask (req.rank k) <;>
    simp_all [laneResult]

theorem alloc4_all_were_free (mask : List Bool) (req : Req4) (k : Fin 4)
    (h : ((exactAlloc4 mask req).get k).1 = true) :
    mask[((exactAlloc4 mask req).get k).2]? = some true :=
  ((exactLookup_eq_some_iff mask _ _).mp (exact_valid mask req k h).2).1

private theorem popcount_take_mono (mask : List Bool) {i j : Nat} (h : i ≤ j) :
    popcount (mask.take i) ≤ popcount (mask.take j) := by
  induction mask generalizing i j with
  | nil => simp
  | cons b xs ih =>
    cases i with
    | zero => exact Nat.zero_le _
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        change popcount (xs.take i) + bit b ≤ popcount (xs.take j) + bit b
        exact Nat.add_le_add_right (ih (i := i) (j := j) (by omega)) _

theorem alloc4_disjoint (mask : List Bool) (req : Req4) (k j : Fin 4)
    (hkj : k < j)
    (hk : ((exactAlloc4 mask req).get k).1 = true)
    (hj : ((exactAlloc4 mask req).get j).1 = true) :
    ((exactAlloc4 mask req).get k).2 < ((exactAlloc4 mask req).get j).2 := by
  obtain ⟨hkReq, hkLookup⟩ := exact_valid mask req k hk
  have hjLookup := (exact_valid mask req j hj).2
  have hkRank := ((exactLookup_eq_some_iff mask _ _).mp hkLookup).2
  have hjRank := ((exactLookup_eq_some_iff mask _ _).mp hjLookup).2
  have hr := req.rank_strict hkj hkReq
  rcases Nat.lt_or_ge ((exactAlloc4 mask req).get k).2 ((exactAlloc4 mask req).get j).2 with hlt | hge
  · exact hlt
  · have hm := popcount_take_mono mask hge
    omega

private theorem exact_ok (mask : List Bool) (req : Req4) (k : Fin 4) :
    ((exactAlloc4 mask req).get k).1 =
      (req.get k && decide (req.rank k < popcount mask)) := by
  rw [exact_get, exactLookup_eq]
  cases req.get k with
  | false => rfl
  | true =>
    cases h : (freeIndices 0 mask)[req.rank k]? with
    | none =>
      have hn := List.getElem?_eq_none_iff.mp h
      rw [freeIndices_length] at hn
      have hh : ¬ req.rank k < popcount mask := by omega
      change false = decide (req.rank k < popcount mask)
      simp [hh]
    | some i =>
      obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp h
      rw [freeIndices_length] at hi
      change true = decide (req.rank k < popcount mask)
      simp [hi]

private theorem req_count (req : Req4) (n : Nat) :
    bit (req.get 0 && decide (req.rank 0 < n)) +
    bit (req.get 1 && decide (req.rank 1 < n)) +
    bit (req.get 2 && decide (req.rank 2 < n)) +
    bit (req.get 3 && decide (req.rank 3 < n)) = min n req.total := by
  rcases nat4_cases n with rfl | rfl | rfl | rfl | hn
  · rcases req with ⟨a, b, c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  · rcases req with ⟨a, b, c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  · rcases req with ⟨a, b, c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  · rcases req with ⟨a, b, c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  · have ht : req.total ≤ n := Nat.le_trans req.total_le hn
    have he (k : Fin 4) : (req.get k && decide (req.rank k < n)) = req.get k := by
      have hk := Nat.lt_of_lt_of_le (req.rank_lt k) hn
      simp [hk]
    simp only [he, Nat.min_eq_right ht]
    <;> rfl

theorem alloc4_work_conserving (mask : List Bool) (req : Req4) :
    okCount (exactAlloc4 mask req) = min (popcount mask) req.total := by
  simp only [okCount, exact_ok]
  exact req_count req (popcount mask)

theorem alloc4_popcount_conservation (mask : List Bool) (req : Req4) :
    popcount (exactAlloc4 mask req).nextMask + okCount (exactAlloc4 mask req) = popcount mask := by
  rw [exact_next, keep_count, alloc4_work_conserving]
  omega

#print axioms Req4.total_le
#print axioms Req4.rank_lt
#print axioms exactExclPrefix_at
#print axioms exactLookup_eq_some_iff
#print axioms sat4Add_assoc
#print axioms sat4Add_zero_left
#print axioms sat4Add_zero_right
#print axioms sat4Add_bound
#print axioms sat4ExclPrefix_eq_min
#print axioms sat4_prefix_equiv
#print axioms merge4_toList
#print axioms evalTree_toList
#print axioms evalTree_thermometer
#print axioms buildTree_indexed
#print axioms findFirst4_tree_equiv
#print axioms findFirst4_balanced_equiv
#print axioms alloc4_all_were_free
#print axioms alloc4_disjoint
#print axioms alloc4_popcount_conservation
#print axioms alloc4_work_conserving
