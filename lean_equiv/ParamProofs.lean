import Std.Tactic.BVDecide

private def weight (b : Bool) : Nat := if b then 1 else 0

def priorityChain : List Bool → Option Nat
  | [] => none
  | true :: _ => some 0
  | false :: xs => (priorityChain xs).map Nat.succ

private theorem priority_append (xs ys : List Bool) :
    priorityChain (xs ++ ys) =
      match priorityChain xs with
      | some i => some i
      | none => (priorityChain ys).map (· + xs.length) := by
  induction xs with
  | nil =>
    cases hy : priorityChain ys <;> simp [priorityChain, hy]
  | cons b xs ih =>
    cases b
    · cases hx : priorityChain xs <;> cases hy : priorityChain ys <;>
        simp [priorityChain, ih, hx, hy, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm, Nat.succ_eq_add_one]
    · simp [priorityChain]

private theorem left_shorter (xs : List Bool) (h : ¬ xs.length < 2) :
    (xs.take (xs.length / 2)).length < xs.length := by
  simp only [List.length_take]
  omega

private theorem right_shorter (xs : List Bool) (h : ¬ xs.length < 2) :
    (xs.drop (xs.length / 2)).length < xs.length := by
  simp only [List.length_drop]
  omega

private theorem split_induction (P : List Bool → Prop)
    (small : ∀ xs, xs.length < 2 → P xs)
    (join : ∀ xs, ¬ xs.length < 2 →
      P (xs.take (xs.length / 2)) → P (xs.drop (xs.length / 2)) → P xs)
    (xs : List Bool) : P xs := by
  by_cases h : xs.length < 2
  · exact small xs h
  · exact join xs h
      (split_induction P small join (xs.take (xs.length / 2)))
      (split_induction P small join (xs.drop (xs.length / 2)))
termination_by xs.length
decreasing_by
  all_goals first | exact left_shorter xs h | exact right_shorter xs h

def balancedSelectTree (xs : List Bool) : Option Nat :=
  if h : xs.length < 2 then priorityChain xs
  else
    let left := xs.take (xs.length / 2)
    let right := xs.drop (xs.length / 2)
    match balancedSelectTree left with
    | some i => some i
    | none => (balancedSelectTree right).map (· + left.length)
termination_by xs.length
decreasing_by
  all_goals first | exact left_shorter xs h | exact right_shorter xs h

theorem balancedSelectTree_eq_priorityChain (xs : List Bool) :
    balancedSelectTree xs = priorityChain xs := by
  apply split_induction (fun ys => balancedSelectTree ys = priorityChain ys) _ _ xs
  · intro ys h
    rw [balancedSelectTree, dif_pos h]
  · intro ys h hl hr
    rw [balancedSelectTree, dif_neg h]
    simp only [hl, hr]
    simpa only [List.take_append_drop] using
      (priority_append (ys.take (ys.length / 2)) (ys.drop (ys.length / 2))).symm

def popcountChain : List Bool → Nat
  | [] => 0
  | b :: xs => weight b + popcountChain xs

private theorem popcount_append (xs ys : List Bool) :
    popcountChain (xs ++ ys) = popcountChain xs + popcountChain ys := by
  induction xs with
  | nil => simp [popcountChain]
  | cons b xs ih => simp [popcountChain, ih, Nat.add_assoc]

def popcountTree (xs : List Bool) : Nat :=
  if h : xs.length < 2 then popcountChain xs
  else popcountTree (xs.take (xs.length / 2)) + popcountTree (xs.drop (xs.length / 2))
termination_by xs.length
decreasing_by
  all_goals first | exact left_shorter xs h | exact right_shorter xs h

theorem popcountTree_eq_popcountChain (xs : List Bool) :
    popcountTree xs = popcountChain xs := by
  apply split_induction (fun ys => popcountTree ys = popcountChain ys) _ _ xs
  · intro ys h
    rw [popcountTree, dif_pos h]
  · intro ys h hl hr
    rw [popcountTree, dif_neg h, hl, hr, ← popcount_append, List.take_append_drop]

private def prefixFrom (base : Nat) : List Bool → List Nat
  | [] => []
  | b :: xs => base :: prefixFrom (base + weight b) xs

def prefixSumChain (xs : List Bool) : List Nat := prefixFrom 0 xs

private theorem prefix_shift (a b : Nat) (xs : List Bool) :
    prefixFrom (a + b) xs = (prefixFrom b xs).map (a + ·) := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [prefixFrom, List.map_cons, Nat.add_assoc]
    rw [ih (b + weight x)]

private theorem prefix_append_from (base : Nat) (xs ys : List Bool) :
    prefixFrom base (xs ++ ys) =
      prefixFrom base xs ++ prefixFrom (base + popcountChain xs) ys := by
  induction xs generalizing base with
  | nil => simp [prefixFrom, popcountChain]
  | cons x xs ih =>
    simp only [List.cons_append, prefixFrom, popcountChain, ih, Nat.add_assoc]

private theorem prefix_append (xs ys : List Bool) :
    prefixSumChain (xs ++ ys) =
      prefixSumChain xs ++ (prefixSumChain ys).map (popcountChain xs + ·) := by
  have hs := prefix_shift (popcountChain xs) 0 ys
  simp only [Nat.add_zero] at hs
  simp only [prefixSumChain, prefix_append_from, Nat.zero_add, hs]

def prefixSumTree (xs : List Bool) : List Nat :=
  if h : xs.length < 2 then prefixSumChain xs
  else
    let left := xs.take (xs.length / 2)
    let right := xs.drop (xs.length / 2)
    prefixSumTree left ++ (prefixSumTree right).map (popcountTree left + ·)
termination_by xs.length
decreasing_by
  all_goals first | exact left_shorter xs h | exact right_shorter xs h

theorem prefixSumTree_eq_prefixSumChain (xs : List Bool) :
    prefixSumTree xs = prefixSumChain xs := by
  apply split_induction (fun ys => prefixSumTree ys = prefixSumChain ys) _ _ xs
  · intro ys h
    rw [prefixSumTree, dif_pos h]
  · intro ys h hl hr
    rw [prefixSumTree, dif_neg h]
    simp only [hl, hr, popcountTree_eq_popcountChain]
    simpa only [List.take_append_drop] using
      (prefix_append (ys.take (ys.length / 2)) (ys.drop (ys.length / 2))).symm

def allocKth : List Bool → List Nat → Nat → Option Nat
  | b :: xs, p :: ps, k =>
    if b && (p == k) then some 0 else (allocKth xs ps k).map Nat.succ
  | _, _, _ => none

theorem renameAlloc_tree_eq_chain (xs : List Bool) (k : Nat) :
    allocKth xs (prefixSumTree xs) k = allocKth xs (prefixSumChain xs) k := by
  rw [prefixSumTree_eq_prefixSumChain]
