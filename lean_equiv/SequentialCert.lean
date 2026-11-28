import Init

/- Verified with Lean 4.36.0 core only (zero Mathlib, zero placeholders, standard axioms only). -/

def NodupList : List Nat → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NodupList xs

def DisjointList (xs ys : List Nat) : Prop :=
  ∀ ⦃x : Nat⦄, x ∈ xs → x ∉ ys

def BoundedList (n : Nat) (xs : List Nat) : Prop :=
  ∀ ⦃x : Nat⦄, x ∈ xs → x < n

private theorem nodupAppend {xs ys : List Nat}
    (hx : NodupList xs) (hy : NodupList ys) (hd : DisjointList xs ys) :
    NodupList (xs ++ ys) := by
  revert hx hd
  induction xs with
  | nil =>
    intro _ _
    exact hy
  | cons a xs ih =>
    intro hx hd
    change a ∉ xs ∧ NodupList xs at hx
    change a ∉ xs ++ ys ∧ NodupList (xs ++ ys)
    constructor
    · intro ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hx.1 ha
      · exact hd (List.mem_cons.mpr (.inl rfl)) ha
    · apply ih hx.2
      intro x hxs hys
      exact hd (List.mem_cons.mpr (.inr hxs)) hys

private def regRange (start : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => start :: regRange (start + 1) n

private theorem regRange_length (start n : Nat) :
    (regRange start n).length = n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    change (regRange (start + 1) n).length + 1 = n + 1
    rw [ih (start + 1)]

private theorem regRange_mem (x start n : Nat) :
    x ∈ regRange start n ↔ start ≤ x ∧ x < start + n := by
  induction n generalizing start with
  | zero =>
    constructor
    · intro h
      exact (List.not_mem_nil h).elim
    · intro h
      omega
  | succ n ih =>
    simp only [regRange, List.mem_cons, ih] <;> omega

private theorem regRange_nodup (start n : Nat) : NodupList (regRange start n) := by
  induction n generalizing start with
  | zero => exact True.intro
  | succ n ih =>
    change start ∉ regRange (start + 1) n ∧ NodupList (regRange (start + 1) n)
    refine ⟨?_, ih (start + 1)⟩
    intro h
    have hLower := ((regRange_mem start (start + 1) n).mp h).1
    omega

-- Replace the first occurrence in place. An empty replacement erases it.
private def editReg (target : Nat) (inserted : List Nat) : List Nat → List Nat
  | [] => []
  | a :: xs => if a = target then inserted ++ xs else a :: editReg target inserted xs

private theorem editReg_spec (target : Nat) (inserted xs : List Nat)
    (hInserted : NodupList inserted) (hxs : NodupList xs)
    (hDisjoint : DisjointList inserted xs) (hTarget : target ∈ xs) :
    NodupList (editReg target inserted xs) ∧
    (∀ x, x ∈ editReg target inserted xs ↔ (x ∈ xs ∧ x ≠ target) ∨ x ∈ inserted) ∧
    (editReg target inserted xs).length + 1 = xs.length + inserted.length := by
  revert hxs hDisjoint hTarget
  induction xs with
  | nil =>
    intro _ _ hTarget
    exact (List.not_mem_nil hTarget).elim
  | cons a xs ih =>
    intro hxs hDisjoint hTarget
    change a ∉ xs ∧ NodupList xs at hxs
    have hTail : DisjointList inserted xs := by
      intro x hi hx
      exact hDisjoint hi (List.mem_cons.mpr (.inr hx))
    by_cases ha : a = target
    · subst a
      simp only [editReg, ↓reduceIte]
      refine ⟨nodupAppend hInserted hxs.2 hTail, ?_, ?_⟩
      · intro x
        simp only [List.mem_append, List.mem_cons]
        constructor
        · rintro (hi | hx)
          · exact .inr hi
          · refine .inl ⟨.inr hx, ?_⟩
            intro he
            subst x
            exact hxs.1 hx
        · rintro (⟨hx, hne⟩ | hi)
          · rcases hx with he | hx
            · exact (hne he).elim
            · exact .inr hx
          · exact .inl hi
      · simp only [List.length_append, List.length_cons]
        omega
    · have ht : target ∈ xs := by
        rcases List.mem_cons.mp hTarget with he | ht
        · exact (ha he.symm).elim
        · exact ht
      obtain ⟨hn, hm, hl⟩ := ih hxs.2 hTail ht
      simp only [editReg, ha, ↓reduceIte]
      refine ⟨⟨?_, hn⟩, ?_, ?_⟩
      · intro h
        rcases (hm a).mp h with h | h
        · exact hxs.1 h.1
        · exact hDisjoint h (List.mem_cons.mpr (.inl rfl))
      · intro x
        simp only [List.mem_cons, hm]
        constructor
        · rintro (he | hx)
          · exact .inl ⟨.inl he, fun ht' => ha (he.symm.trans ht')⟩
          · rcases hx with hx | hi
            · exact .inl ⟨.inr hx.1, hx.2⟩
            · exact .inr hi
        · rintro (⟨hx, hne⟩ | hi)
          · rcases hx with he | hx
            · exact .inl he
            · exact .inr (.inl ⟨hx, hne⟩)
          · exact .inr (.inr hi)
      · simp only [List.length_cons]
        omega

structure FreelistState where
  free : List Nat
  inFlight : List Nat
  arch : List Nat
  snapFree : List Nat

inductive FreelistOp where
  | idle
  | alloc (k : Nat)
  | retireFree (newReg oldReg : Nat)
  | flush

structure ValidFreelist (N : Nat) (s : FreelistState) : Prop where
  freeNodup : NodupList s.free
  flightNodup : NodupList s.inFlight
  archNodup : NodupList s.arch
  snapNodup : NodupList s.snapFree
  freeFlight : DisjointList s.free s.inFlight
  freeArch : DisjointList s.free s.arch
  flightArch : DisjointList s.inFlight s.arch
  snapshotMem : ∀ x, x ∈ s.snapFree ↔ (x ∈ s.free ∨ x ∈ s.inFlight)
  snapshotLength : s.snapFree.length = s.free.length + s.inFlight.length
  archLength : s.arch.length = 32
  poolLength : s.free.length + s.inFlight.length = N - 32
  freeBound : BoundedList N s.free
  flightBound : BoundedList N s.inFlight
  archBound : BoundedList N s.arch
  snapBound : BoundedList N s.snapFree

def initFreelist (N : Nat) : FreelistState :=
  let free := regRange 32 (N - 32)
  ⟨free, [], regRange 0 32, free⟩

private def allocOne (s : FreelistState) : FreelistState :=
  match s.free with
  | [] => s
  | r :: rest => { s with free := rest, inFlight := r :: s.inFlight }

private def allocMany (count : Nat) (s : FreelistState) : FreelistState :=
  match count with
  | 0 => s
  | n + 1 => allocMany n (allocOne s)

private def commitFreelist (s : FreelistState) (newReg oldReg : Nat) : FreelistState :=
  ⟨oldReg :: s.free, editReg newReg [] s.inFlight,
    editReg oldReg [newReg] s.arch, editReg newReg [oldReg] s.snapFree⟩

private def flushFreelist (s : FreelistState) : FreelistState :=
  { s with free := s.snapFree, inFlight := [] }

def stepFreelist (s : FreelistState) (op : FreelistOp) : FreelistState :=
  match op with
  | .idle => s
  | .alloc k => allocMany (min k 4) s
  | .retireFree newReg oldReg =>
    if newReg ∈ s.inFlight ∧ oldReg ∈ s.arch then commitFreelist s newReg oldReg else s
  | .flush => flushFreelist s

def runFreelistTrace (s : FreelistState) (ops : List FreelistOp) : FreelistState :=
  ops.foldl stepFreelist s

theorem initFreelist_valid (N : Nat) (hN : 32 ≤ N) :
    ValidFreelist N (initFreelist N) := by
  have hFreeBound : BoundedList N (regRange 32 (N - 32)) := by
    intro x hx
    have h := ((regRange_mem x 32 (N - 32)).mp hx).2
    omega
  refine {
    freeNodup := regRange_nodup 32 (N - 32)
    flightNodup := True.intro
    archNodup := regRange_nodup 0 32
    snapNodup := regRange_nodup 32 (N - 32)
    freeFlight := ?_
    freeArch := ?_
    flightArch := ?_
    snapshotMem := ?_
    snapshotLength := rfl
    archLength := regRange_length 0 32
    poolLength := regRange_length 32 (N - 32)
    freeBound := hFreeBound
    flightBound := ?_
    archBound := ?_
    snapBound := hFreeBound
  }
  · intro _ _ h
    exact List.not_mem_nil h
  · intro x hf ha
    have hLower := ((regRange_mem x 32 (N - 32)).mp hf).1
    have hUpper := ((regRange_mem x 0 32).mp ha).2
    omega
  · intro _ h _
    exact List.not_mem_nil h
  · intro x
    change x ∈ regRange 32 (N - 32) ↔ x ∈ regRange 32 (N - 32) ∨ x ∈ ([] : List Nat)
    exact ⟨Or.inl, fun h => h.elim id (fun hn => (List.not_mem_nil hn).elim)⟩
  · intro _ h
    exact (List.not_mem_nil h).elim
  · intro x hx
    have hUpper := ((regRange_mem x 0 32).mp hx).2
    omega

private theorem allocOne_valid {N : Nat} {s : FreelistState}
    (hv : ValidFreelist N s) : ValidFreelist N (allocOne s) := by
  cases s with
  | mk free flying arch snap =>
    cases free with
    | nil => exact hv
    | cons r tail =>
      change ValidFreelist N ⟨tail, r :: flying, arch, snap⟩
      have hFree : r ∉ tail ∧ NodupList tail := hv.freeNodup
      have hr : r ∈ r :: tail := List.mem_cons.mpr (.inl rfl)
      have hSnapMem : ∀ x, x ∈ snap ↔ x ∈ r :: tail ∨ x ∈ flying := hv.snapshotMem
      have hSnapLen : snap.length = (r :: tail).length + flying.length :=
        hv.snapshotLength
      have hPoolLen : (r :: tail).length + flying.length = N - 32 := hv.poolLength
      refine {
        freeNodup := hFree.2
        flightNodup := ⟨hv.freeFlight hr, hv.flightNodup⟩
        archNodup := hv.archNodup
        snapNodup := hv.snapNodup
        freeFlight := ?_
        freeArch := ?_
        flightArch := ?_
        snapshotMem := ?_
        snapshotLength := ?_
        archLength := hv.archLength
        poolLength := ?_
        freeBound := ?_
        flightBound := ?_
        archBound := hv.archBound
        snapBound := hv.snapBound
      }
      · intro x hx hf
        rcases List.mem_cons.mp hf with he | hf
        · subst x
          exact hFree.1 hx
        · exact hv.freeFlight (List.mem_cons.mpr (.inr hx)) hf
      · intro _ hx ha
        exact hv.freeArch (List.mem_cons.mpr (.inr hx)) ha
      · intro x hx ha
        rcases List.mem_cons.mp hx with he | hx
        · subst x
          exact hv.freeArch hr ha
        · exact hv.flightArch hx ha
      · intro x
        change x ∈ snap ↔ x ∈ tail ∨ x ∈ r :: flying
        rw [hSnapMem x]
        simp only [List.mem_cons]
        constructor
        · rintro ((he | ht) | hf)
          · exact .inr (.inl he)
          · exact .inl ht
          · exact .inr (.inr hf)
        · rintro (ht | (he | hf))
          · exact .inl (.inr ht)
          · exact .inl (.inl he)
          · exact .inr hf
      · change snap.length = tail.length + (r :: flying).length
        simp only [List.length_cons] at hSnapLen ⊢
        omega
      · change tail.length + (r :: flying).length = N - 32
        simp only [List.length_cons] at hPoolLen ⊢
        omega
      · intro _ hx
        exact hv.freeBound (List.mem_cons.mpr (.inr hx))
      · intro x hx
        rcases List.mem_cons.mp hx with he | hx
        · subst x
          exact hv.freeBound hr
        · exact hv.flightBound hx

private theorem allocMany_valid (count : Nat) {N : Nat} {s : FreelistState}
    (hv : ValidFreelist N s) : ValidFreelist N (allocMany count s) := by
  induction count generalizing s with
  | zero => exact hv
  | succ count ih =>
    change ValidFreelist N (allocMany count (allocOne s))
    apply ih
    exact allocOne_valid hv

private theorem commitFreelist_valid {N : Nat} {s : FreelistState} {newReg oldReg : Nat}
    (hv : ValidFreelist N s) (hNew : newReg ∈ s.inFlight) (hOld : oldReg ∈ s.arch) :
    ValidFreelist N (commitFreelist s newReg oldReg) := by
  have noOldFree : oldReg ∉ s.free := fun h => hv.freeArch h hOld
  have noOldFlight : oldReg ∉ s.inFlight := fun h => hv.flightArch h hOld
  have noNewFree : newReg ∉ s.free := fun h => hv.freeFlight h hNew
  have noNewArch : newReg ∉ s.arch := hv.flightArch hNew
  have noOldSnap : oldReg ∉ s.snapFree := by
    intro h
    exact ((hv.snapshotMem oldReg).mp h).elim noOldFree noOldFlight
  have newNeOld : newReg ≠ oldReg := by
    intro h
    apply noNewArch
    rw [h]
    exact hOld
  have hNewSnap : newReg ∈ s.snapFree := (hv.snapshotMem newReg).mpr (.inr hNew)
  have hNewFresh : DisjointList [newReg] s.arch := by
    intro x hx
    have he := List.mem_singleton.mp hx
    subst x
    exact noNewArch
  have hOldFresh : DisjointList [oldReg] s.snapFree := by
    intro x hx
    have he := List.mem_singleton.mp hx
    subst x
    exact noOldSnap
  have hEmpty : DisjointList [] s.inFlight := by
    intro _ hx
    exact (List.not_mem_nil hx).elim
  have hSingle (r : Nat) : NodupList [r] :=
    ⟨fun h => List.not_mem_nil h, True.intro⟩
  obtain ⟨hnI, hmI, hlI⟩ :=
    editReg_spec newReg [] s.inFlight True.intro hv.flightNodup hEmpty hNew
  obtain ⟨hnA, hmA, hlA⟩ :=
    editReg_spec oldReg [newReg] s.arch (hSingle newReg) hv.archNodup hNewFresh hOld
  obtain ⟨hnS, hmS, hlS⟩ :=
    editReg_spec newReg [oldReg] s.snapFree (hSingle oldReg) hv.snapNodup hOldFresh hNewSnap
  have memFlight (x : Nat) :
      x ∈ editReg newReg [] s.inFlight ↔ x ∈ s.inFlight ∧ x ≠ newReg := by
    simpa only [List.not_mem_nil, or_false] using hmI x
  have memArch (x : Nat) :
      x ∈ editReg oldReg [newReg] s.arch ↔ (x ∈ s.arch ∧ x ≠ oldReg) ∨ x = newReg := by
    simpa only [List.mem_singleton] using hmA x
  have memSnap (x : Nat) :
      x ∈ editReg newReg [oldReg] s.snapFree ↔
        (x ∈ s.snapFree ∧ x ≠ newReg) ∨ x = oldReg := by
    simpa only [List.mem_singleton] using hmS x
  change (editReg newReg [] s.inFlight).length + 1 = s.inFlight.length at hlI
  change (editReg oldReg [newReg] s.arch).length + 1 = s.arch.length + 1 at hlA
  change (editReg newReg [oldReg] s.snapFree).length + 1 = s.snapFree.length + 1 at hlS
  have hSnapLen := hv.snapshotLength
  have hArchLen := hv.archLength
  have hPoolLen := hv.poolLength
  change ValidFreelist N
    ⟨oldReg :: s.free, editReg newReg [] s.inFlight,
      editReg oldReg [newReg] s.arch, editReg newReg [oldReg] s.snapFree⟩
  refine {
    freeNodup := ⟨noOldFree, hv.freeNodup⟩
    flightNodup := hnI
    archNodup := hnA
    snapNodup := hnS
    freeFlight := ?_
    freeArch := ?_
    flightArch := ?_
    snapshotMem := ?_
    snapshotLength := ?_
    archLength := ?_
    poolLength := ?_
    freeBound := ?_
    flightBound := ?_
    archBound := ?_
    snapBound := ?_
  }
  · intro x hf hi
    have hi' := ((memFlight x).mp hi).1
    rcases List.mem_cons.mp hf with he | hf
    · subst x
      exact noOldFlight hi'
    · exact hv.freeFlight hf hi'
  · intro x hf ha
    rcases List.mem_cons.mp hf with he | hf
    · rcases (memArch x).mp ha with ha | heNew
      · exact ha.2 he
      · exact newNeOld (heNew.symm.trans he)
    · rcases (memArch x).mp ha with ha | he
      · exact hv.freeArch hf ha.1
      · subst x
        exact noNewFree hf
  · intro x hi ha
    have hi' := (memFlight x).mp hi
    rcases (memArch x).mp ha with ha | he
    · exact hv.flightArch hi'.1 ha.1
    · exact hi'.2 he
  · intro x
    change x ∈ editReg newReg [oldReg] s.snapFree ↔
      x ∈ oldReg :: s.free ∨ x ∈ editReg newReg [] s.inFlight
    rw [memSnap x, List.mem_cons, memFlight x]
    constructor
    · rintro (⟨hs, hne⟩ | he)
      · rcases (hv.snapshotMem x).mp hs with hf | hi
        · exact .inl (.inr hf)
        · exact .inr ⟨hi, hne⟩
      · exact .inl (.inl he)
    · rintro ((he | hf) | ⟨hi, hne⟩)
      · exact .inr he
      · refine .inl ⟨(hv.snapshotMem x).mpr (.inl hf), ?_⟩
        intro he
        subst x
        exact noNewFree hf
      · exact .inl ⟨(hv.snapshotMem x).mpr (.inr hi), hne⟩
  · change (editReg newReg [oldReg] s.snapFree).length =
      (oldReg :: s.free).length + (editReg newReg [] s.inFlight).length
    simp only [List.length_cons]
    omega
  · change (editReg oldReg [newReg] s.arch).length = 32
    omega
  · change (oldReg :: s.free).length + (editReg newReg [] s.inFlight).length = N - 32
    simp only [List.length_cons]
    omega
  · intro x hf
    rcases List.mem_cons.mp hf with he | hf
    · subst x
      exact hv.archBound hOld
    · exact hv.freeBound hf
  · intro x hi
    exact hv.flightBound ((memFlight x).mp hi).1
  · intro x ha
    rcases (memArch x).mp ha with ha | he
    · exact hv.archBound ha.1
    · subst x
      exact hv.flightBound hNew
  · intro x hs
    rcases (memSnap x).mp hs with hs | he
    · exact hv.snapBound hs.1
    · subst x
      exact hv.archBound hOld

private theorem flushFreelist_valid {N : Nat} {s : FreelistState}
    (hv : ValidFreelist N s) : ValidFreelist N (flushFreelist s) := by
  change ValidFreelist N ⟨s.snapFree, [], s.arch, s.snapFree⟩
  refine {
    freeNodup := hv.snapNodup
    flightNodup := True.intro
    archNodup := hv.archNodup
    snapNodup := hv.snapNodup
    freeFlight := ?_
    freeArch := ?_
    flightArch := ?_
    snapshotMem := ?_
    snapshotLength := rfl
    archLength := hv.archLength
    poolLength := hv.snapshotLength.trans hv.poolLength
    freeBound := hv.snapBound
    flightBound := ?_
    archBound := hv.archBound
    snapBound := hv.snapBound
  }
  · intro _ _ h
    exact List.not_mem_nil h
  · intro x hs ha
    rcases (hv.snapshotMem x).mp hs with hf | hi
    · exact hv.freeArch hf ha
    · exact hv.flightArch hi ha
  · intro _ h _
    exact List.not_mem_nil h
  · intro x
    change x ∈ s.snapFree ↔ x ∈ s.snapFree ∨ x ∈ ([] : List Nat)
    exact ⟨Or.inl, fun h => h.elim id (fun hn => (List.not_mem_nil hn).elim)⟩
  · intro _ h
    exact (List.not_mem_nil h).elim

theorem stepFreelist_preserves (N : Nat) (s : FreelistState) (op : FreelistOp)
    (hv : ValidFreelist N s) : ValidFreelist N (stepFreelist s op) := by
  cases op with
  | idle => exact hv
  | alloc k => exact allocMany_valid (min k 4) hv
  | retireFree newReg oldReg =>
    by_cases h : newReg ∈ s.inFlight ∧ oldReg ∈ s.arch
    · simp only [stepFreelist, h]
      exact commitFreelist_valid hv h.1 h.2
    · simp only [stepFreelist, h]
      exact hv
  | flush => exact flushFreelist_valid hv

theorem runFreelistTrace_valid (N : Nat) (s : FreelistState) (ops : List FreelistOp)
    (hv : ValidFreelist N s) : ValidFreelist N (runFreelistTrace s ops) := by
  induction ops generalizing s with
  | nil => exact hv
  | cons op rest ih =>
    change ValidFreelist N (runFreelistTrace (stepFreelist s op) rest)
    exact ih (stepFreelist s op) (stepFreelist_preserves N s op hv)

theorem freelist_trace_conservation (N : Nat) (hN : 32 ≤ N) (ops : List FreelistOp) :
    let sf := runFreelistTrace (initFreelist N) ops
    DisjointList sf.free sf.inFlight ∧ sf.free.length + sf.inFlight.length = N - 32 := by
  have hv := runFreelistTrace_valid N (initFreelist N) ops (initFreelist_valid N hN)
  exact ⟨hv.freeFlight, hv.poolLength⟩

structure CtrlState where
  iqValid : List Bool
  iqReady : List Bool
  iqRobTag : List Nat
  robCount : Nat
  robCap : Nat
  robReadyHead : Bool

-- Payloads are Nat encodings of 64-bit words, copied opaquely by the slice.
structure DataState where
  iqSrcData : List Nat
  robResultData : List Nat
  prfValues : List Nat

structure FullState where
  ctrl : CtrlState
  data : DataState

structure CtrlInput where
  dispValid : Bool
  dispReady : Bool
  dispRobTag : Nat
  wbValid : Bool
  wbRobTag : Nat
  wbMarksHead : Bool
  flush : Bool

structure FullInput where
  ctrl : CtrlInput
  dispPayload : Nat
  wbPayload : Nat

structure TimingObs where
  issued : Bool
  issueIdx : Nat
  committed : Bool
  stalled : Bool
  robOcc : Nat

def findFirstEligible : List Bool → List Bool → Option Nat
  | v :: vs, r :: rs =>
    if v && r then some 0 else (findFirstEligible vs rs).map Nat.succ
  | _, _ => none

private def findFirstFree : List Bool → Option Nat
  | [] => none
  | v :: vs => if v then (findFirstFree vs).map Nat.succ else some 0

-- Sparse payload lists grow on write. The IQ valid list determines IQ capacity.
private def writeSlot {α : Type} [Inhabited α] (value : α) : Nat → List α → List α
  | 0, [] => [value]
  | 0, _ :: xs => value :: xs
  | i + 1, [] => default :: writeSlot value i []
  | i + 1, x :: xs => x :: writeSlot value i xs

private def wakeSlots (wbTag : Nat) : List Bool → List Nat → List Bool
  | [], _ => []
  | r :: rs, [] => r :: rs
  | r :: rs, tag :: tags => (r || (tag == wbTag)) :: wakeSlots wbTag rs tags

private structure CyclePlan where
  issueSlot : Option Nat
  dispSlot : Option Nat
  commit : Bool
  next : CtrlState

-- Issue and commit sample the old ready bits. Dispatch may reuse the issued IQ
-- slot in the same cycle. ROB space is checked against pre-cycle occupancy.
private def planCtrl (c : CtrlState) (inp : CtrlInput) : CyclePlan :=
  if inp.flush then
    ⟨none, none, false,
      { c with
        iqValid := c.iqValid.map (fun _ => false)
        robCount := 0
        robReadyHead := false }⟩
  else
    let issueSlot := findFirstEligible c.iqValid c.iqReady
    let validAfterIssue :=
      match issueSlot with
      | none => c.iqValid
      | some i => writeSlot false i c.iqValid
    let readyAfterWake :=
      if inp.wbValid then wakeSlots inp.wbRobTag c.iqReady c.iqRobTag else c.iqReady
    let commit := decide (0 < c.robCount) && c.robReadyHead
    let afterCommit := c.robCount - (if commit then 1 else 0)
    let dispSlot :=
      if inp.dispValid && decide (c.robCount < c.robCap) then
        findFirstFree validAfterIssue
      else none
    -- A writeback marked for the pre-cycle head belongs to that head.
    let headReady := decide (0 < c.robCount) && !commit &&
      (c.robReadyHead || (inp.wbValid && inp.wbMarksHead))
    let afterIssue : CtrlState :=
      { c with
        iqValid := validAfterIssue
        iqReady := readyAfterWake
        robCount := afterCommit
        robReadyHead := headReady }
    let next :=
      match dispSlot with
      | none => afterIssue
      | some i =>
        { afterIssue with
          iqValid := writeSlot true i validAfterIssue
          iqReady := writeSlot inp.dispReady i readyAfterWake
          iqRobTag := writeSlot inp.dispRobTag i c.iqRobTag
          robCount := afterCommit + 1 }
    ⟨issueSlot, dispSlot, commit, next⟩

def stepCtrl (c : CtrlState) (inp : CtrlInput) : CtrlState :=
  (planCtrl c inp).next

private def stepData (s : FullState) (inp : FullInput) (p : CyclePlan) : DataState :=
  if inp.ctrl.flush then s.data
  else
    let prf :=
      match p.issueSlot with
      | none => s.data.prfValues
      | some i =>
        let payload := (s.data.iqSrcData[i]?).getD 0
        -- This slice addresses the issue-result PRF view by the issued ROB tag.
        let reg := (s.ctrl.iqRobTag[i]?).getD 0
        writeSlot payload reg s.data.prfValues
    let results :=
      if inp.ctrl.wbValid then
        writeSlot inp.wbPayload inp.ctrl.wbRobTag s.data.robResultData
      else s.data.robResultData
    let operands :=
      match p.dispSlot with
      | none => s.data.iqSrcData
      | some i => writeSlot inp.dispPayload i s.data.iqSrcData
    ⟨operands, results, prf⟩

def stepFull (s : FullState) (inp : FullInput) : FullState :=
  let plan := planCtrl s.ctrl inp.ctrl
  ⟨plan.next, stepData s inp plan⟩

-- Occupancy is sampled after the cycle. The issue index is meaningful when issued.
def obsCtrl (c : CtrlState) (inp : CtrlInput) : TimingObs :=
  let plan := planCtrl c inp
  ⟨plan.issueSlot.isSome, plan.issueSlot.getD 0, plan.commit,
    inp.dispValid && plan.dispSlot.isNone, plan.next.robCount⟩

def obsFull (s : FullState) (inp : FullInput) : TimingObs :=
  obsCtrl s.ctrl inp.ctrl

def runFullTrace (s : FullState) (trace : List FullInput) : FullState :=
  trace.foldl stepFull s

def runCtrlTrace (c : CtrlState) (trace : List CtrlInput) : CtrlState :=
  trace.foldl stepCtrl c

def obsFullTrace (s : FullState) : List FullInput → List TimingObs
  | [] => []
  | i :: trace => obsFull s i :: obsFullTrace (stepFull s i) trace

def obsCtrlTrace (c : CtrlState) : List CtrlInput → List TimingObs
  | [] => []
  | i :: trace => obsCtrl c i :: obsCtrlTrace (stepCtrl c i) trace

theorem timing_noninterference_step (s1 s2 : FullState) (i1 i2 : FullInput)
    (hc : s1.ctrl = s2.ctrl) (hi : i1.ctrl = i2.ctrl) :
    (stepFull s1 i1).ctrl = (stepFull s2 i2).ctrl ∧ obsFull s1 i1 = obsFull s2 i2 := by
  change stepCtrl s1.ctrl i1.ctrl = stepCtrl s2.ctrl i2.ctrl ∧
    obsCtrl s1.ctrl i1.ctrl = obsCtrl s2.ctrl i2.ctrl
  rw [hc, hi]
  exact ⟨rfl, rfl⟩

theorem timing_abstraction_bisim (s : FullState) (trace : List FullInput) :
    (runFullTrace s trace).ctrl = runCtrlTrace s.ctrl (trace.map FullInput.ctrl) ∧
    obsFullTrace s trace = obsCtrlTrace s.ctrl (trace.map FullInput.ctrl) := by
  induction trace generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons i trace ih =>
    have hTail := ih (stepFull s i)
    constructor
    · change (runFullTrace (stepFull s i) trace).ctrl =
        runCtrlTrace (stepCtrl s.ctrl i.ctrl) (trace.map FullInput.ctrl)
      exact hTail.1
    · change obsCtrl s.ctrl i.ctrl :: obsFullTrace (stepFull s i) trace =
        obsCtrl s.ctrl i.ctrl :: obsCtrlTrace (stepCtrl s.ctrl i.ctrl) (trace.map FullInput.ctrl)
      exact congrArg (fun xs => obsCtrl s.ctrl i.ctrl :: xs) hTail.2

-- An offered value represents valid high. The consumer supplies outReady.
structure HandshakeInput where
  offered : Option Nat
  outReady : Bool

-- The direct path has no payload storage. This field is its transfer log.
structure DirectState where
  transferred : List Nat

def directBeat (i : HandshakeInput) : Option Nat :=
  if i.outReady then i.offered else none

def stepDirect (s : DirectState) (i : HandshakeInput) : DirectState :=
  ⟨s.transferred ++ (directBeat i).toList⟩

def runDirectTrace (s : DirectState) (trace : List HandshakeInput) : DirectState :=
  trace.foldl stepDirect s

structure PipeState where
  buf : Option Nat

abbrev Pipe2State := PipeState

def pipeInReady (s : PipeState) (i : HandshakeInput) : Bool :=
  s.buf.isNone || i.outReady

def pipeIngress (s : PipeState) (i : HandshakeInput) : HandshakeInput :=
  ⟨i.offered, pipeInReady s i⟩

def pipeAccept (s : PipeState) (i : HandshakeInput) : Option Nat :=
  directBeat (pipeIngress s i)

def pipeEmit (s : PipeState) (i : HandshakeInput) : Option Nat :=
  if i.outReady then s.buf else none

-- The consumer sees the old buffer. A simultaneous dequeue/enqueue replaces it.
def stepPipe (s : PipeState) (i : HandshakeInput) : PipeState :=
  if pipeInReady s i then ⟨i.offered⟩ else s

structure PipeHistory where
  pipe : Pipe2State
  accepted : List Nat
  emitted : List Nat

def PipeRefines (h : PipeHistory) : Prop :=
  h.emitted ++ h.pipe.buf.toList = h.accepted

def stepPipeHistory (h : PipeHistory) (i : HandshakeInput) : PipeHistory :=
  ⟨stepPipe h.pipe i, h.accepted ++ (pipeAccept h.pipe i).toList,
    h.emitted ++ (pipeEmit h.pipe i).toList⟩

def runPipeTrace (h : PipeHistory) (trace : List HandshakeInput) : PipeHistory :=
  trace.foldl stepPipeHistory h

def emptyPipeHistory : PipeHistory := ⟨⟨none⟩, [], []⟩

private theorem pipeCycle_balance (s : PipeState) (i : HandshakeInput) :
    (pipeEmit s i).toList ++ (stepPipe s i).buf.toList =
      s.buf.toList ++ (pipeAccept s i).toList := by
  cases s with
  | mk buf =>
    cases i with
    | mk offered ready =>
      cases buf <;> cases offered <;> cases ready <;> rfl

theorem pipeRefines_step (h : PipeHistory) (i : HandshakeInput) (hh : PipeRefines h) :
    PipeRefines (stepPipeHistory h i) := by
  change h.emitted ++ h.pipe.buf.toList = h.accepted at hh
  change (h.emitted ++ (pipeEmit h.pipe i).toList) ++ (stepPipe h.pipe i).buf.toList =
    h.accepted ++ (pipeAccept h.pipe i).toList
  calc
    (h.emitted ++ (pipeEmit h.pipe i).toList) ++ (stepPipe h.pipe i).buf.toList =
        h.emitted ++ ((pipeEmit h.pipe i).toList ++ (stepPipe h.pipe i).buf.toList) :=
      List.append_assoc _ _ _
    _ = h.emitted ++ (h.pipe.buf.toList ++ (pipeAccept h.pipe i).toList) :=
      congrArg (fun xs => h.emitted ++ xs) (pipeCycle_balance h.pipe i)
    _ = (h.emitted ++ h.pipe.buf.toList) ++ (pipeAccept h.pipe i).toList :=
      (List.append_assoc _ _ _).symm
    _ = h.accepted ++ (pipeAccept h.pipe i).toList :=
      congrArg (fun xs => xs ++ (pipeAccept h.pipe i).toList) hh

private theorem runPipeTrace_valid (h : PipeHistory) (trace : List HandshakeInput)
    (hh : PipeRefines h) : PipeRefines (runPipeTrace h trace) := by
  induction trace generalizing h with
  | nil => exact hh
  | cons i trace ih =>
    change PipeRefines (runPipeTrace (stepPipeHistory h i) trace)
    exact ih (stepPipeHistory h i) (pipeRefines_step h i hh)

-- The reference direct path observes the ready signal at the pipe's producer
-- interface, which includes the register's ability to accept while empty.
def pipeIngressTrace (s : PipeState) : List HandshakeInput → List HandshakeInput
  | [] => []
  | i :: trace => pipeIngress s i :: pipeIngressTrace (stepPipe s i) trace

private theorem directTracksIngress (h : PipeHistory) (trace : List HandshakeInput) :
    (runDirectTrace ⟨h.accepted⟩ (pipeIngressTrace h.pipe trace)).transferred =
      (runPipeTrace h trace).accepted := by
  induction trace generalizing h with
  | nil => rfl
  | cons i trace ih =>
    change
      (runDirectTrace ⟨(stepPipeHistory h i).accepted⟩
        (pipeIngressTrace (stepPipeHistory h i).pipe trace)).transferred =
      (runPipeTrace (stepPipeHistory h i) trace).accepted
    exact ih (stepPipeHistory h i)

theorem pipe_valid_ready_stream_refinement (trace : List HandshakeInput) :
    let final := runPipeTrace emptyPipeHistory trace
    PipeRefines final ∧
      (runDirectTrace ⟨[]⟩ (pipeIngressTrace emptyPipeHistory.pipe trace)).transferred =
        final.accepted :=
  ⟨runPipeTrace_valid emptyPipeHistory trace (by rfl), directTracksIngress emptyPipeHistory trace⟩

#print axioms initFreelist_valid
#print axioms stepFreelist_preserves
#print axioms freelist_trace_conservation
#print axioms timing_noninterference_step
#print axioms timing_abstraction_bisim
#print axioms pipe_valid_ready_stream_refinement
