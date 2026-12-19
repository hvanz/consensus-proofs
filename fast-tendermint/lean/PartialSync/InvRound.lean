/-
The invariants of the proof that the correct processes enter each round while
no correct process decides. Definitions only.
-/
import PartialSync.Inv

namespace FastTendermintLean.PartialSync

variable {P V : Type} (M : Model P V) (T : Timing)

/-- The messages of `S` whose delivery deadline is before the time `t`. -/
def DueBefore (s : State P V) (S : Set (Msg P V)) (t : Nat) : Set (Msg P V) :=
  fun m => m ∈ S ∧ DeliveryDeadline T s m < t

/-- If `n - f` precommits of round `r` were due before a time `t` in the past,
then each correct process left round `r`, or its timer of round `r` expired, or
its timer of round `r` expires at or before `t + timeoutPrecommit(r)`. -/
def CatchUpInv (s : State P V) : Prop :=
  ∀ q r t, M.Correct q → t ≤ s.now → M.LargeAnyIn (DueBefore T s s.sent t) r →
    s.round q > r ∨ s.pc q r = .done
    ∨ (s.pc q r = .on ∧ s.pcDeadline q r ≤ t + T.TimeoutPrecommit r)

/-- A correct process in the step `propose` in the highest round leaves the
step `propose` before the end of its two timeouts. -/
def StepBound (s : State P V) : Prop :=
  ∀ q, M.Correct q → s.step q = .propose → (∀ p, M.Correct p → s.round p ≤ s.round q) →
    (s.now : Int) ≤ s.enteredAt q (s.round q)
      + (T.TimeoutPropose (s.round q) : Int) + (T.TimeoutPrecommit (s.round q) : Int)

/-- The invariant of the progress of the rounds. -/
structure RoundInv (s : State P V) : Prop where
  catchUpInv : CatchUpInv M T s
  stepBound : StepBound M T s

end FastTendermintLean.PartialSync
