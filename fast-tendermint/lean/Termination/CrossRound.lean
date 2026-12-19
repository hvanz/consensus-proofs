/-
Theorem 7 of the paper: eventually a correct process decides.
-/
import Termination.WithinRound

namespace FastTendermintLean.Termination

open FastTendermintLean.PartialSync

variable {P V : Type} [DecidableEq P] (M : Model P V) (T : Timing)

/-- The lowest bound of a good round. -/
def GoodMin : Nat :=
  if T.GST + 1 ≥ 2 * T.Delta + T.T0Precommit then T.GST + 1 else 2 * T.Delta + T.T0Precommit

omit [DecidableEq P] in
/-- `GoodAboveMin`: a round above `GoodMin` with a correct proposer is good. -/
theorem goodAboveMin {r : Nat} (hr : r > GoodMin T) (hp : M.Correct (M.proposer r)) :
    Good M T r := by
  unfold GoodMin at hr
  refine ⟨?_, ?_, hp⟩ <;> split at hr <;> omega

omit [DecidableEq P] in
/-- Some process is correct, because `n > 5f`. -/
theorem exists_correct : ∃ p, M.Correct p := by
  obtain ⟨h1, h2, h3⟩ := M.processesFacts
  exact M.exists_of_card_pos (by omega)

omit [DecidableEq P] in
/-- `GoodExists`: under `TerminationConditions`, a good round exists. -/
theorem goodExists (hc : TerminationConditions M T) : ∃ r, Good M T r := by
  obtain ⟨p, hp⟩ := exists_correct M
  obtain ⟨r, hr, hpr⟩ := hc.1 p hp (GoodMin T)
  exact ⟨r, goodAboveMin M T hr (hpr ▸ hp)⟩

/-- `SomeDecidesEv`: under `TerminationConditions`, eventually a correct process
decides. -/
theorem someDecidesEv {σ : Nat → State P V} (hspec : Spec M T σ)
    (hc : TerminationConditions M T) : ∃ i, SomeDecided M (σ i) := by
  apply Classical.byContradiction
  intro hno
  have hnd : ∀ i, NoDecision M (σ i) := fun i p hp =>
    Classical.byContradiction fun hd => hno ⟨i, p, hp, hd⟩
  obtain ⟨r, hr⟩ := goodExists M T hc
  exact noGoodRoundUndecided M T hspec hnd hc hr

end FastTendermintLean.Termination
