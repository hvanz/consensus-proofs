/-
Lemmas 5 and 6 of the paper: while no correct process decides, no correct
process enters a good round.

The invariants of a good round put a bound on the clock while no correct
process decides. The clock gets past each bound. Thus no correct process
enters a good round while no correct process decides.
-/
import Termination.Base
import Termination.NonZeno
import Termination.RoundProgress
import Termination.WithinRoundInv

namespace FastTendermintLean.Termination

open FastTendermintLean.PartialSync

variable {P V : Type} [DecidableEq P] (M : Model P V) (T : Timing)

/-! ## The invariants in each state of a behavior -/

/-- `RBox`: while no correct process decides, `RCore` holds in each state. -/
theorem rBox {σ : Nat → State P V} (hspec : Spec M T σ) (hnd : ∀ i, NoDecision M (σ i))
    (i : Nat) : RCore M T (σ i) :=
  have hr := reachable_of_spec M T hspec i
  ⟨termInvThm M T hr, clockInvThm M T hr, roundInvThm M T hr, hnd i⟩

/-- `WithinRoundBox`: while no correct process decides, `RCore` and
`WithinRoundInv` hold in each state. -/
theorem withinRoundBox {σ : Nat → State P V} (hspec : Spec M T σ)
    (hnd : ∀ i, NoDecision M (σ i)) (i : Nat) :
    RCore M T (σ i) ∧ WithinRoundInv M T (σ i) := by
  refine ⟨rBox M T hspec hnd i, ?_⟩
  induction i with
  | zero => exact initWithinRound M T hspec.1
  | succ i ih =>
    rcases hspec.2.1 i with hn | hs
    · exact withinRoundStep M T (rBox M T hspec hnd i) (rBox M T hspec hnd (i + 1)) ih hn
    · rw [hs]; exact ih

/-! ## The clock -/

/-- Only `tick` changes the clock, and it adds 1. -/
theorem now_mono {s s' : State P V} (hn : Next M T s s') : s.now ≤ s'.now := by
  obtain ⟨a, _, rfl⟩ := hn
  cases a <;> simp only [effect, broadcast, startRound] <;> (try split) <;> simp

/-- The clock of a behavior does not go back. -/
theorem now_le {σ : Nat → State P V} (hspec : Spec M T σ) {i j : Nat} (hij : i ≤ j) :
    (σ i).now ≤ (σ j).now := by
  induction hij with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rename_i k _
    rcases hspec.2.1 k with hn | hs
    · exact Nat.le_trans ih (now_mono M T hn)
    · rw [hs]; exact ih

/-! ## Lemmas 5 and 6 -/

omit [DecidableEq P] in
/-- `DecisionBoundState`: while no correct process decides, the clock is at most
`DecisionBound(r)` after the first entry into the good round `r`. -/
theorem decisionBoundState {s : State P V} (hw : WithinRoundInv M T s) {r : Nat}
    (hg : GoodRound M T r) (he : EnteredIn M s r) :
    (s.now : Int) ≤ First M s r + DecisionBound T r := by
  unfold DecisionBound
  by_cases hp : NoProposal M s r
  · have h := hw.proposeBy r hg he hp
    push_cast
    omega
  · simp only [NoProposal, Classical.not_forall, Classical.not_not] at hp
    obtain ⟨v, vr, hm⟩ := hp
    have h1 := hw.decideBy r hg he v vr hm
    have h2 := (hw.proposalFacts r hg he v vr hm).2.1
    have h3 := T.deltaPos
    unfold PrecommitDue at h1
    push_cast
    omega

/-- `EnteredEvAll`: while no correct process decides, a correct process enters
each round. -/
theorem enteredEvAll {σ : Nat → State P V} (hspec : Spec M T σ)
    (hnd : ∀ i, NoDecision M (σ i)) (r : Nat) : ∃ i, SomeEntered M r (σ i) :=
  enteredReach M T hspec (rBox M T hspec hnd)
    (clockReaches M T hspec (fun i => ⟨(rBox M T hspec hnd i).1, (rBox M T hspec hnd i).2.1⟩) hnd)
    r

/-- `NoFirstAt`: while no correct process decides, no correct process enters
the good round `r`. -/
theorem noFirstAt {σ : Nat → State P V} (hspec : Spec M T σ) (hnd : ∀ i, NoDecision M (σ i))
    {r : Nat} (hg : GoodRound M T r) (c : Int) (i : Nat) : ¬ FirstAt M r c (σ i) := by
  intro hf
  have hbox := withinRoundBox M T hspec hnd
  have hstable : ∀ k, FirstAt M r c (σ (i + k)) := by
    intro k
    induction k with
    | zero => exact hf
    | succ k ih =>
      rcases hspec.2.1 (i + k) with hn | hs
      · have h := firstStable M T (hbox (i + k)).1.1 (hbox (i + k + 1)).1.1 hn ih.1
        exact ⟨h.1, h.2.trans ih.2⟩
      · show FirstAt M r c (σ (i + k + 1))
        rw [hs]; exact ih
  obtain ⟨j, hj⟩ := clockReaches M T hspec (fun i => ⟨(hbox i).1.1, (hbox i).1.2.1⟩) hnd
    (c + DecisionBound T r + 1).toNat
  have hb := decisionBoundState M T (hbox (i + j)).2 hg (hstable j).1
  rw [(hstable j).2] at hb
  have hm := now_le M T hspec (Nat.le_add_left j i)
  have ht := Int.self_le_toNat (c + DecisionBound T r + 1)
  omega

/-- `NoGoodRoundUndecided`: a good round and no decision give a
contradiction. -/
theorem noGoodRoundUndecided {σ : Nat → State P V} (hspec : Spec M T σ)
    (hnd : ∀ i, NoDecision M (σ i)) (hc : TerminationConditions M T) {r : Nat} (hg : Good M T r) :
    False := by
  obtain ⟨i, hi⟩ := enteredEvAll M T hspec hnd r
  exact noFirstAt M T hspec hnd (goodRoundFromGood M T hc hg) (First M (σ i) r) i ⟨hi, rfl⟩

end FastTendermintLean.Termination
