/-
The proof of Agreement of the asynchronous specification.

The inductive invariant is `AsyncHelpers ∧ EscapeInv`. A step of one of the
six actions that both specifications have is a step of the untimed
specification. Its proof uses the step lemmas of the untimed specification.
The proof has its own case for the four other actions.
-/
import Async.Inv
import Spec.Proofs

namespace FastTendermintLean.Async

open Classical

variable {P V : Type} [DecidableEq P] (M : Model P V)

/-- A step of one of the six common actions is a step of the untimed
specification, and it does not change `pc`. -/
theorem commonStep {a : Spec.Action P V} {s : State P V}
    (ha : Spec.enabled M a s.toState) :
    Spec.Next M s.toState (Spec.effect M a s.toState) := ⟨a, ha, rfl⟩

/-- A step of `proposeAsync` is a step of `propose` with no update of the
valid pair. -/
theorem proposeAsyncStep {s : State P V} {p : P} {v : V}
    (ha : enabled M (.proposeAsync p v) s) :
    Spec.Next M s.toState (effect M (.proposeAsync p v) s).toState := by
  obtain ⟨hp, hnp, hpr, h1, h2⟩ := ha
  refine ⟨.propose p (s.valid p) v, ⟨hp, hnp, hpr, Or.inr rfl, h1, h2⟩, ?_⟩
  simp [effect, Spec.effect, Function.update_eq_self]

omit [DecidableEq P] in
/-- The step of L46 to L50 when the test of L47 is true. Its untimed image is
the step of L48 to L50 of the untimed specification, with L48 read in `E`. -/
theorem timeoutAtFacts {s : State P V} {p : P} {r : Nat} {E : Set (Msg P V)} {w : Option V}
    (ha : enabled M (.onTimeoutPrecommitAt p r E w) s) (ht : TimeoutTest s p r) :
    E ⊆ s.sent ∧ M.LargeAnyIn E r ∧ (∀ v, w = some v → M.SmallIn E r (some v))
      ∧ ((r : Int) > (s.valid p).round → (∃ v, M.SmallIn E r (some v)) → w ≠ none) := by
  obtain ⟨hE, hl, hlearn, hno⟩ := ha.2.2 ht
  refine ⟨fun m hm => (hE hm).1, hl, fun v hv => ?_, fun hgt hex hw => ?_⟩
  · by_cases hla : LearnsAtIn M E s p r
    · obtain ⟨v', hv', hs⟩ := hlearn hla
      rw [hv] at hv'; cases hv'; exact hs
    · rw [hno hla] at hv; cases hv
  · obtain ⟨v', hv', -⟩ := hlearn ⟨hgt, hex⟩
    rw [hw] at hv'; cases hv'

omit [DecidableEq P] in
theorem initAsyncInv {s : State P V} (h : Init s) :
    AsyncHelpers M s ∧ Spec.EscapeInv M s.toState :=
  ⟨⟨Spec.initHelpers M h.1, fun p r _ hpc => absurd (h.2 p r) hpc⟩, Spec.initEscape M h.1⟩

/-- A timer that `setPc` did not change keeps its state. -/
theorem setPc_other {pc : P → Nat → PcState} {p q : P} {r r' : Nat} {x : PcState}
    (h : setPc pc p r x q r' ≠ pc q r') : q = p ∧ r' = r := by
  by_cases hqp : q = p
  · subst hqp
    by_cases hr : r' = r
    · exact ⟨rfl, hr⟩
    · simp [setPc, hr] at h
  · simp [setPc, hqp] at h

omit [DecidableEq P] in
/-- The new timer states keep `ScheduledHasQuorum`. -/
theorem scheduledStep {s s' : State P V} (hsq : ScheduledHasQuorum M s)
    (hsub : s.sent ⊆ s'.sent)
    (hpc : ∀ p r, M.Correct p → s'.pc p r ≠ .off → s.pc p r ≠ .off ∨ M.LargeAnyIn s'.sent r) :
    ScheduledHasQuorum M s' := by
  intro p r hp hne
  rcases hpc p r hp hne with h | h
  · exact M.largeAnyIn_mono hsub (hsq p r hp h)
  · exact h

theorem asyncInvStep {s s' : State P V} (hh : AsyncHelpers M s)
    (he : Spec.EscapeInv M s.toState) (hn : Next M s s') :
    AsyncHelpers M s' ∧ Spec.EscapeInv M s'.toState := by
  obtain ⟨hh, hsq⟩ := hh
  obtain ⟨a, ha, rfl⟩ := hn
  -- The common actions: the untimed step lemmas, and `pc` does not change.
  have common : ∀ (b : Spec.Action P V), Spec.enabled M b s.toState →
      AsyncHelpers M { s with toState := Spec.effect M b s.toState }
        ∧ Spec.EscapeInv M (Spec.effect M b s.toState) := fun b hb =>
    ⟨⟨Spec.helpersStep M hh (commonStep M hb),
      scheduledStep M hsq (Spec.sent_mono M (commonStep M hb)) fun p r _ h => Or.inl h⟩,
      Spec.escapeStep M hh he (commonStep M hb)⟩
  cases a with
  | proposeAsync p v =>
    have hstep := proposeAsyncStep M ha
    exact ⟨⟨Spec.helpersStep M hh hstep,
      scheduledStep M hsq (Spec.sent_mono M hstep) fun p r _ h => Or.inl h⟩,
      Spec.escapeStep M hh he hstep⟩
  | waitForValidStep p r v =>
    obtain ⟨-, -, -, -, -, -, hgt, hs⟩ := ha
    exact ⟨⟨Spec.validOnlyHelpers M hh hs, scheduledStep M hsq (fun _ h => h) fun p r _ h => Or.inl h⟩,
      Spec.validOnlyEscape M he (by omega)⟩
  | quorumAny p r E =>
    obtain ⟨-, -, -, hE, hl⟩ := ha
    refine ⟨⟨hh, scheduledStep M hsq (fun _ h => h) fun q r' _ h => ?_⟩, he⟩
    by_cases hc : setPc s.pc p r .on q r' = s.pc q r'
    · exact Or.inl (hc ▸ h)
    · obtain ⟨rfl, rfl⟩ := setPc_other hc
      exact Or.inr (M.largeAnyIn_mono (fun m hm => (hE hm).1) hl)
  | onTimeoutPrecommitAt p r E w =>
    have hp := ha.1
    have hon := ha.2.1
    have hsched : ∀ s' : State P V, s.sent ⊆ s'.sent → s'.pc = setPc s.pc p r .done →
        ScheduledHasQuorum M s' := by
      intro s' hsub hpc'
      refine scheduledStep M hsq hsub fun q r' _ h => Or.inl ?_
      rw [hpc'] at h
      by_cases hc : setPc s.pc p r .done q r' = s.pc q r'
      · exact hc ▸ h
      · obtain ⟨rfl, rfl⟩ := setPc_other hc
        rw [hon]; simp
    by_cases ht : TimeoutTest s p r
    · obtain ⟨hE, hl, hw, hlearn⟩ := timeoutAtFacts M ha ht
      have hh' := Spec.timeoutAtHelpers M hh hp ht.1 fun v hv => M.smallIn_mono hE (hw v hv)
      simp only [effect, ht, ite_true]
      exact ⟨⟨hh', hsched _ (fun _ h => h) rfl⟩,
        Spec.timeoutAtEscape M hh he hp hE hl ht.1 hlearn⟩
    · simp only [effect, ht, ite_false]
      exact ⟨⟨hh, hsched _ (fun _ h => h) rfl⟩, he⟩
  | freshProposal p v => exact common _ ha
  | reProposal p v vr => exact common _ ha
  | observation p v => exact common _ ha
  | onTimeoutPropose p => exact common _ ha
  | decision p v => exact common _ ha
  | faultyStep p m => exact common _ ha

/-- `AsyncInvThm`: the invariant holds in each reachable state. -/
theorem asyncInvThm {s : State P V} (h : Reachable M s) :
    AsyncHelpers M s ∧ Spec.EscapeInv M s.toState := by
  induction h with
  | init hi => exact initAsyncInv M hi
  | step _ hn ih => exact asyncInvStep M ih.1 ih.2 hn

/-- `AsyncAgreementThm`: no two correct processes decide different values, in
each reachable state of the asynchronous specification. -/
theorem asyncAgreementThm {s : State P V} (h : Reachable M s) : Spec.Agreement M s.toState :=
  Spec.agreementFromInv M (asyncInvThm M h).1.helpers (asyncInvThm M h).2

end FastTendermintLean.Async
