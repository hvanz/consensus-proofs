/-
The termination theorem of `PartialSync`.

Under `Spec`, and with each honest validator in the list of the weights, each
honest validator eventually decides if each honest validator proposes again
above each round. The proof composes the parts that the other modules of
`Termination/` prove.
-/
import Termination.LockRetry

namespace TendermintLean.Termination

open TendermintLean.PartialSync TendermintLean.Temporal
open TendermintLean.Byzantine (Context)
open TendermintLean.Async (Weighting)

variable {Validator Value : Type} [ctx : Context Validator Value]
  [DecidableEq Validator] [DecidableEq Value]

/-- This theorem is `Lemma7Selection`: if each honest validator proposes again,
an honest validator eventually decides. -/
theorem lemma7Selection_of_spec {T : Timing} {W : Weighting Validator}
    {σ : Nat → State Validator Value}
    (hfin : ∀ p, p ∉ W.faulty → p ∈ W.weights.map Prod.fst) (h : Spec T W σ) :
    Lemma7Selection W σ :=
  lemma7Selection_of_parts (goodRoundRecurrence_of_spec h) (recurringResolution_of_spec hfin h)
    (lockRetryTerminates_of_spec hfin h) (progressBeyond_of_spec hfin h)

/-- This theorem is the termination of `PartialSync`. Under `Spec`, with each
honest validator in the list of the weights, if each honest validator proposes
again above each round, then each honest validator eventually decides. -/
theorem partialSync_termination (T : Timing) (W : Weighting Validator)
    (hfin : ∀ p, p ∉ W.faulty → p ∈ W.weights.map Prod.fst)
    (σ : Nat → State Validator Value) (hσ : Spec T W σ) :
    Termination W σ :=
  termination_of_parts (lemma7Selection_of_spec hfin hσ) (decisionPropagates_of_spec hfin hσ)

end TendermintLean.Termination
