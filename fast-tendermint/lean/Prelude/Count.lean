/-
The number of elements of a list that satisfy a predicate.

The proofs count processes. `count L S` is the number of elements of the list
`L` that satisfy `S`. When `L` holds each process one time, `count L S` is the
cardinality of the set `S`. The predicate needs no decidability, because
`count` uses classical logic.
-/

namespace FastTendermintLean

open Classical

variable {α : Type}

/-- The number of elements of `L` that satisfy `S`. -/
noncomputable def count (L : List α) (S : α → Prop) : Nat :=
  L.countP (fun a => decide (S a))

@[simp] theorem count_nil (S : α → Prop) : count [] S = 0 := rfl

theorem count_cons (a : α) (L : List α) (S : α → Prop) :
    count (a :: L) S = count L S + (if S a then 1 else 0) := by
  unfold count
  rw [List.countP_cons]
  by_cases h : S a <;> simp [h]

theorem count_le_length (L : List α) (S : α → Prop) : count L S ≤ L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [count_cons]; simp only [List.length_cons]
    by_cases h : S a <;> simp [h] <;> omega

/-- A larger predicate on the elements of `L` has a larger count. -/
theorem count_mono {L : List α} {S T : α → Prop} (h : ∀ a ∈ L, S a → T a) :
    count L S ≤ count L T := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [count_cons, count_cons]
    have ih' := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    have ha := h a (List.mem_cons_self ..)
    by_cases hs : S a
    · simp [hs, ha hs]; omega
    · by_cases ht : T a <;> simp [hs, ht] <;> omega

/-- Two predicates that agree on the elements of `L` have the same count. -/
theorem count_congr {L : List α} {S T : α → Prop} (h : ∀ a ∈ L, S a ↔ T a) :
    count L S = count L T :=
  Nat.le_antisymm (count_mono fun a ha => (h a ha).1) (count_mono fun a ha => (h a ha).2)

/-- The counts of a union and of an intersection add to the two counts. -/
theorem count_union_add_inter (L : List α) (S T : α → Prop) :
    count L (fun a => S a ∨ T a) + count L (fun a => S a ∧ T a) =
      count L S + count L T := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [count_cons, count_cons, count_cons, count_cons]
    by_cases hs : S a <;> by_cases ht : T a <;> simp [hs, ht] <;> omega

theorem count_union_le (L : List α) (S T : α → Prop) :
    count L (fun a => S a ∨ T a) ≤ count L S + count L T := by
  have := count_union_add_inter L S T; omega

/-- A predicate splits into the part in `T` and the part outside `T`. -/
theorem count_split (L : List α) (S T : α → Prop) :
    count L S = count L (fun a => S a ∧ T a) + count L (fun a => S a ∧ ¬ T a) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [count_cons, count_cons, count_cons]
    by_cases hs : S a <;> by_cases ht : T a <;> simp [hs, ht] <;> omega

/-- The count of a predicate that no element of `L` satisfies is 0. -/
theorem count_eq_zero {L : List α} {S : α → Prop} (h : ∀ a ∈ L, ¬ S a) : count L S = 0 := by
  induction L with
  | nil => simp
  | cons b L ih =>
    rw [count_cons, ih (fun a ha => h a (List.mem_cons_of_mem b ha))]
    simp [h b (List.mem_cons_self ..)]

/-- A predicate with a positive count holds for an element of `L`. -/
theorem exists_of_count_pos {L : List α} {S : α → Prop} (h : 0 < count L S) :
    ∃ a ∈ L, S a := by
  apply Classical.byContradiction
  intro hne
  have : count L S = 0 := count_eq_zero (fun a ha hs => hne ⟨a, ha, hs⟩)
  omega

end FastTendermintLean
