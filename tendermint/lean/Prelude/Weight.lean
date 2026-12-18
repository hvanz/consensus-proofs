/-
The weighted-quorum arithmetic that `Weighting` in `Async/Model.lean` is
built on. This module holds `wsum` and its lemmas, including monotonicity
(`wsum_mono`) and inclusion-exclusion (`wsum_union_add_inter`). The quorum
facts that need the `Weighting` structure are in `Async/Model.lean`.
-/
import Prelude.Set

/-- This type is the validator set, with the weight of each entry. -/
abbrev ValidatorWeights (Validator : Type) := List (Validator × Nat)

attribute [local instance] Classical.propDecidable

/-- This function gives the weight of the entries that a set selects. -/
noncomputable def wsum {Validator : Type} (ws : ValidatorWeights Validator)
    (Q : Set Validator) : Nat :=
  ws.foldl (fun acc e => if e.fst ∈ Q then acc + e.snd else acc) 0

-- `autoImplicit` is off for this package, so the validator type `V` needs a
-- binder of its own. `wsum` above carries its own, because it predates these
-- lemmas.
variable {V : Type}

/-- `wsum` folds from `0`, and `List.foldl` moves the accumulator at each
step. Every induction on the list needs this generalisation first. -/
theorem wsum_foldl (ws : ValidatorWeights V) (Q : Set V) (a : Nat) :
    ws.foldl (fun acc e => if e.fst ∈ Q then acc + e.snd else acc) a
      = a + ws.foldl (fun acc e => if e.fst ∈ Q then acc + e.snd else acc) 0 := by
  induction ws generalizing a with
  | nil => simp
  | cons e ws ih =>
      rw [List.foldl_cons, List.foldl_cons]
      by_cases h : e.fst ∈ Q
      · rw [ite_eq_left h, ite_eq_left h, ih (a + e.snd), ih (0 + e.snd)]; omega
      · rw [ite_eq_right h, ite_eq_right h, ih a]

theorem wsum_nil (Q : Set V) : wsum ([] : ValidatorWeights V) Q = 0 := by
  unfold wsum; rfl

/-- Every proof below uses this recursion. -/
theorem wsum_cons (e : V × Nat) (ws : ValidatorWeights V) (Q : Set V) :
    wsum (e :: ws) Q = (if e.fst ∈ Q then e.snd else 0) + wsum ws Q := by
  unfold wsum
  rw [List.foldl_cons, wsum_foldl]
  by_cases h : e.fst ∈ Q <;> simp [h]

theorem wsum_empty (ws : ValidatorWeights V) : wsum ws (∅ : Set V) = 0 := by
  induction ws with
  | nil => simp [wsum_nil]
  | cons e ws ih => rw [wsum_cons, ih]; simp

/-- A larger set selects at least as much weight. -/
theorem wsum_mono {ws : ValidatorWeights V} {Q₁ Q₂ : Set V} (h : Q₁ ⊆ Q₂) :
    wsum ws Q₁ ≤ wsum ws Q₂ := by
  induction ws with
  | nil => simp [wsum_nil]
  | cons e ws ih =>
      rw [wsum_cons, wsum_cons]
      by_cases h1 : e.fst ∈ Q₁
      · rw [ite_eq_left h1, ite_eq_left (h h1)]; omega
      · rw [ite_eq_right h1]
        by_cases h2 : e.fst ∈ Q₂
        · rw [ite_eq_left h2]; omega
        · rw [ite_eq_right h2]; omega

/-- This lemma states inclusion-exclusion for weights. -/
theorem wsum_union_add_inter (ws : ValidatorWeights V) (Q₁ Q₂ : Set V) :
    wsum ws Q₁ + wsum ws Q₂ = wsum ws (Q₁ ∪ Q₂) + wsum ws (Q₁ ∩ Q₂) := by
  induction ws with
  | nil => simp [wsum_nil]
  | cons e ws ih =>
      rw [wsum_cons, wsum_cons, wsum_cons, wsum_cons]
      by_cases h1 : e.fst ∈ Q₁ <;> by_cases h2 : e.fst ∈ Q₂ <;>
        simp [h1, h2] <;> omega

/-! ## Sanity checks on concrete validator weights -/

private abbrev ProbeV := Fin 4

private def probeWeights : ValidatorWeights ProbeV := [(0, 1), (1, 1), (2, 1), (3, 1)]

example : wsum probeWeights (Set.univ : Set ProbeV) = 4 := by
  simp [probeWeights, wsum_cons, wsum_nil]

example : wsum probeWeights ({3} : Set ProbeV) = 1 := by
  simp [probeWeights, wsum_cons, wsum_nil, Set.mem_singleton_iff]

example (Q : Set ProbeV) : wsum probeWeights Q ≤ wsum probeWeights Set.univ :=
  wsum_mono (Set.subset_univ _)
