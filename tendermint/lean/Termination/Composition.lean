/-
The composition of the termination proof, with its parts as hypotheses, and
the three statements that need no induction over a behavior.

`lemma7Selection_of_parts` gives an honest decision from four parts.
`termination_of_parts` gives the decision of each honest validator from that
decision and its propagation. The later modules prove the parts from `Spec`.
-/
import Termination.Spec

namespace TendermintLean.Termination

open TendermintLean.PartialSync TendermintLean.Temporal
open TendermintLean.Byzantine (Context)
open TendermintLean.Async (Weighting)

variable {Validator Value : Type} [ctx : Context Validator Value]

/-- The condition of the termination theorem is the recurrence of each honest
proposer. The two statements are the same formula. -/
theorem proposerRecurrence_of_conditions {W : Weighting Validator}
    (h : EveryHonestProposesAgain (Value := Value) W) :
    ProposerRecurrence (Value := Value) W :=
  h

/-- The timeouts of each round at or above `2 * delta` are above `2 * delta`.
Each timeout grows by at least 1 in each round, and starts above 0. -/
theorem timeoutsSufficientBeyond (T : Timing) : TimeoutsSufficientBeyond T := by
  intro r hr
  have hmul : r ≤ r * T.tDelta := Nat.le_mul_of_pos_right r T.tDeltaPos
  have := T.t0ProposePos
  have := T.t0PrevotePos
  have := T.t0PrecommitPos
  simp only [Lemma5Timeouts, Timing.propose, Timing.prevote, Timing.precommit]
  omega

omit ctx in
/-- If eventually each honest validator has decided, then each honest validator
eventually decides. This is true of each behavior. -/
theorem allDecidedLeadsToEach {W : Weighting Validator}
    {σ : Nat → State Validator Value} : AllDecidedLeadsToEach W σ := by
  intro p hp ⟨i, hi⟩
  exact ⟨i, hi p hp⟩

/-- An honest validator eventually decides, from four parts. Good rounds
recur or a decision occurs. A recurrence of good rounds gives a decision or a
lock after GST. A lock after GST, with the recurrence, gives a decision. -/
theorem lemma7Selection_of_parts {T : Timing} {W : Weighting Validator}
    {σ : Nat → State Validator Value}
    (hgr : GoodRoundRecurrence T W σ) (hrr : RecurringResolution T W σ)
    (hlr : LockRetryTerminates T W σ) (hprog : ProgressBeyond T W σ) :
    Lemma7Selection W σ := by
  intro hc
  cases hgr (proposerRecurrence_of_conditions hc) (timeoutsSufficientBeyond T) hprog with
  | inl h => exact h
  | inr hinf =>
    cases hrr hinf with
    | inl h => exact h
    | inr hlock => exact hlr ⟨hinf, hlock⟩

/-- Each honest validator eventually decides, from an honest decision and its
propagation. -/
theorem termination_of_parts {W : Weighting Validator}
    {σ : Nat → State Validator Value}
    (h7 : Lemma7Selection W σ) (hdp : DecisionPropagates W σ) :
    Termination W σ := by
  intro hc p hp
  exact allDecidedLeadsToEach p hp (hdp.eventually (h7 hc))

end TendermintLean.Termination
