/-
The weighted quorum family of the `Async` layer.

`Byzantine.FaultModel` carries `honestNonEmpty`, `byzQuorumIntersection` and
`weakQuorumHasHonest` as undischarged fields. `Weighting` discharges all three
by weight arithmetic over the validator weights.
-/
import Byzantine.Model
import Prelude.Weight

namespace TendermintLean.Async

variable {Validator : Type}

/-! ## The weighted fault model -/

/-- This structure gives the validator weights, and the bound on the
faulty weight.

`faultBound` says that the faulty weight is under a third of the total. With
`3f+1` validators of weight 1 and at most `f` faulty ones, it reads
`3 * f < 3 * f + 1`. So it is more general than a bound on the number of faulty
validators.

`nodup` keeps each validator to one entry. No theorem below needs it. A repeat
does not weaken `faultBound`. A duplicated entry carries the same weight as
one merged entry, and `wsum` cannot tell the two lists apart. The example
below the theorems proves that. The field becomes necessary when a list of
validators is mapped onto a list of weights. -/
structure Weighting (Validator : Type) where
  weights : ValidatorWeights Validator
  nodup : (weights.map Prod.fst).Nodup
  faulty : Set Validator
  faultBound : 3 * wsum weights faulty < wsum weights Set.univ

namespace Weighting

variable (w : Weighting Validator)

/-- This function gives the total of the validator weights. -/
noncomputable def total : Nat := wsum w.weights Set.univ

/-- This definition is the set of Byzantine quorums. Each one has more than
two thirds of the total weight. -/
def byzQuorum : Set (Set Validator) :=
  {Q | 2 * w.total < 3 * wsum w.weights Q}

/-- This definition is the set of weak quorums. Each one has more than one
third of the total weight. -/
def weakQuorum : Set (Set Validator) :=
  {W | w.total < 3 * wsum w.weights W}

/-- This definition is the set of honest validators: each validator that is
not faulty. -/
def Honest : Set Validator := {p | p ∉ w.faulty}

/-- `total` unfolds to a `wsum`. `omega` treats the two as separate atoms, so
every arithmetic proof below carries this equation as a hypothesis. -/
theorem total_eq : w.total = wsum w.weights Set.univ := rfl

/-- The faulty set and the honest set partition the total weight. -/
theorem faulty_add_honest :
    wsum w.weights w.faulty + wsum w.weights w.Honest = w.total := by
  have h := wsum_union_add_inter w.weights w.faulty w.Honest
  have hu : w.faulty ∪ w.Honest = (Set.univ : Set Validator) := by
    apply Set.ext; intro x
    constructor
    · intro _; exact Set.mem_univ x
    · intro _
      rcases Classical.em (x ∈ w.faulty) with hx | hx
      · exact Or.inl hx
      · exact Or.inr hx
  have hi : w.faulty ∩ w.Honest = (∅ : Set Validator) := by
    apply Set.ext; intro x
    constructor
    · intro hx; exact absurd hx.1 hx.2
    · intro hx; exact absurd hx (Set.notMem_empty x)
  rw [hu, hi, wsum_empty] at h
  rw [total_eq]
  omega

/-- Two Byzantine quorums have an honest validator in common.

Two Byzantine quorums each outweigh two thirds of the total, so their
intersection outweighs one third by inclusion-exclusion. The faulty set is
under one third, so the intersection is not a subset of it. -/
theorem byzQuorumIntersection :
    ∀ Q₁ ∈ w.byzQuorum, ∀ Q₂ ∈ w.byzQuorum,
      ∃ p, p ∈ Q₁ ∧ p ∈ Q₂ ∧ p ∉ w.faulty := by
  intro Q₁ h1 Q₂ h2
  simp only [byzQuorum, Set.mem_ofPred_eq] at h1 h2
  have hie := wsum_union_add_inter w.weights Q₁ Q₂
  have hun : wsum w.weights (Q₁ ∪ Q₂) ≤ w.total := by
    rw [total_eq]; exact wsum_mono (Set.subset_univ _)
  have hfb := w.faultBound
  have htot := w.total_eq
  have hnot : ¬ Q₁ ∩ Q₂ ⊆ w.faulty := by
    intro hsub
    have hm := wsum_mono (ws := w.weights) hsub
    omega
  rw [Set.not_subset] at hnot
  obtain ⟨p, hp, hpf⟩ := hnot
  exact ⟨p, hp.1, hp.2, hpf⟩

/-- Each weak quorum has an honest validator. A weak quorum outweighs the
faulty set, so it is not a subset of it. -/
theorem weakQuorumHasHonest :
    ∀ W ∈ w.weakQuorum, ∃ p ∈ W, p ∉ w.faulty := by
  intro W hW
  simp only [weakQuorum, Set.mem_ofPred_eq] at hW
  have hfb := w.faultBound
  have htot := w.total_eq
  have hnot : ¬ W ⊆ w.faulty := by
    intro hsub
    have hm := wsum_mono (ws := w.weights) hsub
    omega
  rw [Set.not_subset] at hnot
  obtain ⟨p, hp, hpf⟩ := hnot
  exact ⟨p, hp, hpf⟩

/-- The honest set is itself a Byzantine quorum. This fact is not a field of
`FaultModel`. A later liveness proof needs it. -/
theorem quorumAvailable : ∃ Q ∈ w.byzQuorum, Q ⊆ w.Honest := by
  refine ⟨w.Honest, ?_, Set.subset.refl _⟩
  simp only [byzQuorum, Set.mem_ofPred_eq]
  have hp := w.faulty_add_honest
  have hfb := w.faultBound
  have htot := w.total_eq
  omega

/-- At least one validator is honest. An empty honest set would make the
faulty weight the total, and `faultBound` then reads `3 * t < t`. -/
theorem honestNonEmpty : ∃ p : Validator, p ∉ w.faulty := by
  rcases Classical.em (∃ p : Validator, p ∉ w.faulty) with h | h
  · exact h
  · exfalso
    have hall : ∀ x : Validator, x ∈ w.faulty := by
      intro x
      rcases Classical.em (x ∈ w.faulty) with hx | hx
      · exact hx
      · exact absurd ⟨x, hx⟩ h
    have hH : w.Honest = (∅ : Set Validator) := by
      apply Set.ext; intro x
      constructor
      · intro hx; exact absurd (hall x) hx
      · intro hx; exact absurd hx (Set.notMem_empty x)
    have hp := w.faulty_add_honest
    rw [hH, wsum_empty] at hp
    have hfb := w.faultBound
    have htot := w.total_eq
    omega

/-- This definition gives the `Byzantine.FaultModel` this weighting supplies.
Every layer above `Byzantine` reads the two quorum fields; this is the one place
that discharges them. -/
noncomputable def toFaultModel : Byzantine.FaultModel Validator where
  faulty := w.faulty
  byzQuorum := w.byzQuorum
  weakQuorum := w.weakQuorum
  honestNonEmpty := w.honestNonEmpty
  byzQuorumIntersection := w.byzQuorumIntersection
  weakQuorumHasHonest := w.weakQuorumHasHonest

end Weighting

/-! ## Sanity checks on a concrete unit-weight instance -/

private abbrev ProbeV := Fin 4

private def probeWeights : ValidatorWeights ProbeV := [(0, 1), (1, 1), (2, 1), (3, 1)]

/-- This example gives four validators of weight 1, one of them faulty: the
`3f+1` model at `f = 1`, with no cardinality anywhere. -/
noncomputable def probeWeighting : Weighting ProbeV where
  weights := probeWeights
  nodup := by decide
  faulty := {3}
  faultBound := by
    simp [probeWeights, wsum_cons, wsum_nil, Set.mem_singleton_iff]

example : probeWeighting.total = 4 := by
  simp [Weighting.total, probeWeighting, probeWeights, wsum_cons, wsum_nil]

example : probeWeighting.toFaultModel.faulty = ({3} : Set ProbeV) := rfl

/-- The quorum family is inhabited. Three of the four unit-weight validators
outweigh two thirds of the total. Without a witness of this kind, every
theorem above could hold with `byzQuorum` empty. -/
example : ({0, 1, 2} : Set ProbeV) ∈ probeWeighting.byzQuorum := by
  simp +decide [Weighting.byzQuorum, Weighting.total, probeWeighting,
    probeWeights, wsum_cons, wsum_nil]

/-- `nodup` does not guard `faultBound`. A list of validator weights that
repeats a validator selects the same weight as the list that merges the repeat
into one entry. `wsum` cannot tell the two lists apart, so a repeat buys no
weaker fault bound. -/
example (Q : Set ProbeV) :
    wsum [((0 : ProbeV), 1), (0, 1), (1, 1), (2, 1)] Q
      = wsum [((0 : ProbeV), 2), (1, 1), (2, 1)] Q := by
  by_cases h0 : (0 : ProbeV) ∈ Q <;>
    simp [wsum_cons, wsum_nil, h0] <;> omega

/-- An empty list of validator weights admits no `Weighting`: `faultBound`
would read `3 * 0 < 0`.
Without this, every quorum family could be empty and every theorem above
vacuous. -/
example (w : Weighting ProbeV) (h : w.weights = []) : False := by
  have hfb := w.faultBound
  rw [h, wsum_nil, wsum_nil] at hfb
  omega

/-- `nodup` is carried and not consumed. Every theorem above argues about weight
and never about validators, so each one holds with or without the field. The
field becomes necessary when a list of validators is mapped onto a list of
weights. A duplicate entry in that map would count one validator twice. -/
example : (probeWeighting.weights.map Prod.fst).Nodup := probeWeighting.nodup

end TendermintLean.Async
