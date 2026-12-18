/-
The case of `3f+1` validators of weight 1.

`Weighting` counts weight, not validators. When each validator has weight 1,
the weight of a set is the number of its validators. Then, with `3f+1`
validators, a Byzantine quorum holds at least `2f+1` validators, and a weak
quorum holds at least `f+1` validators. The fault bound then allows at most
`f` faulty validators. This module proves the three facts.
`Weighting.ofUnit` makes a `Weighting` from `3f+1` distinct validators and at
most `f` faulty ones.

`countIn vs Q` counts the entries of the list `vs` that are in `Q`. The field
`nodup` of `Weighting` keeps each validator to one entry, so `countIn` is then
the number of validators of `Q`.
-/
import Async.Model

namespace TendermintLean.Async

attribute [local instance] Classical.propDecidable

variable {Validator : Type}

/-- This function gives the weight 1 to each validator of `vs`. -/
def unitWeights (vs : List Validator) : ValidatorWeights Validator :=
  vs.map (fun p => (p, 1))

/-- This function gives the number of entries of `vs` that are in `Q`. -/
noncomputable def countIn (vs : List Validator) (Q : Set Validator) : Nat :=
  (vs.filter (fun p => decide (p ∈ Q))).length

/-- With weight 1 for each entry, the weight of a set is its count. -/
theorem wsum_unitWeights (vs : List Validator) (Q : Set Validator) :
    wsum (unitWeights vs) Q = countIn vs Q := by
  induction vs with
  | nil => simp [unitWeights, countIn, wsum_nil]
  | cons p vs ih =>
      show wsum ((p, 1) :: unitWeights vs) Q = _
      rw [wsum_cons, ih]
      by_cases h : p ∈ Q <;> simp [countIn, h] <;> omega

/-- Each entry of `vs` is in `Set.univ`. -/
theorem countIn_univ (vs : List Validator) :
    countIn vs Set.univ = vs.length := by
  simp [countIn]

/-- With `3f+1` validators of weight 1, the fault bound allows at most `f`
faulty validators. -/
theorem faultBound_unitWeights_iff {vs : List Validator} {f : Nat}
    (hn : vs.length = 3 * f + 1) (F : Set Validator) :
    3 * wsum (unitWeights vs) F < wsum (unitWeights vs) Set.univ ↔
      countIn vs F ≤ f := by
  rw [wsum_unitWeights, wsum_unitWeights, countIn_univ, hn]
  omega

/-- The validators of `unitWeights vs` are the entries of `vs`. -/
theorem map_fst_unitWeights (vs : List Validator) :
    (unitWeights vs).map Prod.fst = vs := by
  induction vs with
  | nil => rfl
  | cons p vs ih => exact congrArg (p :: ·) ih

namespace Weighting

variable (w : Weighting Validator) (f : Nat) {vs : List Validator}

/-- With `3f+1` validators of weight 1, a Byzantine quorum is a set of at least
`2f+1` validators. -/
theorem byzQuorum_iff_unit (hw : w.weights = unitWeights vs)
    (hn : vs.length = 3 * f + 1) {Q : Set Validator} :
    Q ∈ w.byzQuorum ↔ 2 * f + 1 ≤ countIn vs Q := by
  have ht : w.total = 3 * f + 1 := by
    rw [w.total_eq, hw, wsum_unitWeights, countIn_univ, hn]
  show 2 * w.total < 3 * wsum w.weights Q ↔ _
  rw [ht, hw, wsum_unitWeights]
  omega

/-- With `3f+1` validators of weight 1, a weak quorum is a set of at least
`f+1` validators. -/
theorem weakQuorum_iff_unit (hw : w.weights = unitWeights vs)
    (hn : vs.length = 3 * f + 1) {W : Set Validator} :
    W ∈ w.weakQuorum ↔ f + 1 ≤ countIn vs W := by
  have ht : w.total = 3 * f + 1 := by
    rw [w.total_eq, hw, wsum_unitWeights, countIn_univ, hn]
  show w.total < 3 * wsum w.weights W ↔ _
  rw [ht, hw, wsum_unitWeights]
  omega

end Weighting

/-- This function makes a `Weighting` from `3f+1` distinct validators of
weight 1, and a set `F` of at most `f` of them. -/
noncomputable def Weighting.ofUnit (vs : List Validator) (hnd : vs.Nodup)
    (F : Set Validator) (f : Nat) (hn : vs.length = 3 * f + 1)
    (hF : countIn vs F ≤ f) : Weighting Validator where
  weights := unitWeights vs
  nodup := (map_fst_unitWeights vs).symm ▸ hnd
  faulty := F
  faultBound := (faultBound_unitWeights_iff hn F).2 hF

/-! ## A model of the hypotheses

Four validators of weight 1, with one faulty validator. This is the case
`f = 1`. The model shows that the hypotheses of the theorems above can be true
together. -/

/-- The notation `{a, b}` gives `Insert.insert`, and `Set.mem_insert_iff` is
stated for `Set.insert`. This lemma lets `simp` read the notation. -/
private theorem mem_insert_notation {a b : Nat} {s : Set Nat} :
    a ∈ (Insert.insert b s : Set Nat) ↔ a = b ∨ a ∈ s := Iff.rfl

/-- This structure gives four validators of weight 1, and the faulty validator
`3`. -/
noncomputable def unitProbe : Weighting Nat :=
  Weighting.ofUnit [0, 1, 2, 3] (by decide) {3} 1 rfl (by simp [countIn])

example : ({0, 1, 2} : Set Nat) ∈ unitProbe.byzQuorum :=
  (Weighting.byzQuorum_iff_unit unitProbe 1 rfl rfl).2 (by simp [countIn, mem_insert_notation])

example : ({0, 1} : Set Nat) ∉ unitProbe.byzQuorum := by
  rw [Weighting.byzQuorum_iff_unit unitProbe 1 rfl rfl]
  simp [countIn, mem_insert_notation]

example : ({0, 1} : Set Nat) ∈ unitProbe.weakQuorum := by
  rw [Weighting.weakQuorum_iff_unit unitProbe 1 rfl rfl]
  simp [countIn, mem_insert_notation]

example : ({0} : Set Nat) ∉ unitProbe.weakQuorum := by
  rw [Weighting.weakQuorum_iff_unit unitProbe 1 rfl rfl]
  simp [countIn]

/-- `ofUnit` makes a `Weighting` from `3f+1` distinct validators and at most
`f` faulty ones. -/
example : (Weighting.ofUnit [0, 1, 2, 3] (by decide) ({3} : Set Nat) 1 rfl
    (by simp [countIn])).faulty = {3} := rfl

/-- Two faulty validators of four break the bound for `f = 1`. -/
example : ¬ (3 * wsum (unitWeights [0, 1, 2, 3]) ({2, 3} : Set Nat)
    < wsum (unitWeights [0, 1, 2, 3]) Set.univ) := by
  rw [faultBound_unitWeights_iff (f := 1) rfl]
  simp [countIn, mem_insert_notation]

end TendermintLean.Async
