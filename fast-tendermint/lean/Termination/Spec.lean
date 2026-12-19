/-
The specification with fairness of the timed specification, and the
statement of Termination.

A behavior is a function `Nat → State`. `Spec` says that a behavior starts in
an initial state, that each step is a `Next` step or a stutter, and that the
behavior is fair. `Fairness` gives weak fairness to each family of actions of
a correct process, and to `tick`. A family is enabled when one of its actions
is enabled and changes the state.
-/
import PartialSync.InvWithinRound
import Prelude.Temporal

namespace FastTendermintLean.Termination

open FastTendermintLean.PartialSync FastTendermintLean.Temporal

variable {P V : Type}

/-- The families of actions that are weakly fair. A family holds the actions
with the same constructor and the same parameters, except the choices that the
step makes. A faulty step is in no family. -/
inductive Family (P V : Type) where
  | tPropose (p : P)
  | tWaitForValidStep (p : P)
  | tFreshProposal (p : P)
  | tReProposal (p : P)
  | tObservation (p : P)
  | tQuorumAny (p : P) (r : Nat)
  | tDecision (p : P) (v : V)
  | tOnTimeoutPropose (p : P)
  | tOnTimeoutPrecommit (p : P) (r : Nat)
  | deliver (p : P)
  | tick

/-- The process of a family. `tick` has none. -/
def Family.agent : Family P V → Option P
  | .tPropose p | .tWaitForValidStep p | .tFreshProposal p | .tReProposal p
  | .tObservation p | .tQuorumAny p _ | .tDecision p _ | .tOnTimeoutPropose p
  | .tOnTimeoutPrecommit p _ | .deliver p => some p
  | .tick => none

/-- The family of an action. A faulty step has none. -/
def familyOf : Action P V → Option (Family P V)
  | .tPropose p _ => some (.tPropose p)
  | .tWaitForValidStep p _ _ => some (.tWaitForValidStep p)
  | .tFreshProposal p _ => some (.tFreshProposal p)
  | .tReProposal p _ _ => some (.tReProposal p)
  | .tObservation p _ => some (.tObservation p)
  | .tQuorumAny p r => some (.tQuorumAny p r)
  | .tDecision p v => some (.tDecision p v)
  | .tOnTimeoutPropose p => some (.tOnTimeoutPropose p)
  | .tOnTimeoutPrecommit p r _ => some (.tOnTimeoutPrecommit p r)
  | .tFaultyStep _ _ _ => none
  | .deliver p => some (.deliver p)
  | .tick => some .tick

variable [DecidableEq P] (M : Model P V) (T : Timing)

/-- A family is enabled in `s` if one of its actions is enabled in `s`, and that
action changes the state. -/
def FamEnabled (f : Family P V) (s : State P V) : Prop :=
  ∃ a, familyOf a = some f ∧ enabled M T a s ∧ effect M T a s ≠ s

/-- A step of a family is a step of one of its actions that changes the
state. -/
def FamStep (f : Family P V) (s s' : State P V) : Prop :=
  ∃ a, familyOf a = some f ∧ enabled M T a s ∧ s' = effect M T a s ∧ s' ≠ s

/-- Each family of a correct process, and `tick`, is weakly fair. -/
def Fairness (σ : Nat → State P V) : Prop :=
  ∀ f : Family P V, (∀ p, f.agent = some p → M.Correct p) →
    WeakFair σ (FamEnabled M T f) (FamStep M T f)

/-- The specification: the behavior starts in an initial state, each step is a
`Next` step or leaves the state unchanged, and the behavior is fair. -/
def Spec (σ : Nat → State P V) : Prop :=
  Init M T (σ 0) ∧ (∀ i, Next M T (σ i) (σ (i + 1)) ∨ σ (i + 1) = σ i) ∧ Fairness M T σ

/-- `Termination`: under `TerminationConditions`, each correct process
decides. -/
def Termination (σ : Nat → State P V) : Prop :=
  TerminationConditions M T → ∀ p, M.Correct p → ∃ i, (σ i).decision p ≠ none

/-- The invariants of the proof of the progress of the rounds, while no correct
process decides. -/
def RCore (s : State P V) : Prop :=
  TermInv M T s ∧ ClockInv M s ∧ RoundInv M T s ∧ NoDecision M s

/-- A correct process entered round `r`. -/
def SomeEntered (r : Nat) (s : State P V) : Prop :=
  ∃ p, M.Correct p ∧ s.enteredAt p r ≠ OFF

/-- A correct process decided. -/
def SomeDecided (s : State P V) : Prop :=
  ∃ p, M.Correct p ∧ s.decision p ≠ none

/-- A correct process entered round `r`, and the first entry was at the time
`c`. -/
def FirstAt (r : Nat) (c : Int) (s : State P V) : Prop :=
  EnteredIn M s r ∧ First M s r = c

/-- Each state of a behavior of `Spec` is reachable. -/
theorem reachable_of_spec {σ : Nat → State P V} (h : Spec M T σ) (i : Nat) :
    Reachable M T (σ i) := by
  induction i with
  | zero => exact .init h.1
  | succ i ih =>
    rcases h.2.1 i with hn | hs
    · exact .step ih hn
    · rw [hs]; exact ih

end FastTendermintLean.Termination
