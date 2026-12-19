/-
The invariant of the proof of Agreement of the asynchronous specification.
Definitions only.
-/
import Async.Spec
import Spec.Inv

namespace FastTendermintLean.Async

variable {P V : Type} (M : Model P V)

/-- If L34 fired for `p` in round `r`, then `sent` has `n - f` precommits of
round `r`. -/
def ScheduledHasQuorum (s : State P V) : Prop :=
  ∀ p r, M.Correct p → s.pc p r ≠ .off → M.LargeAnyIn s.sent r

/-- The helper invariants of the untimed specification, and
`ScheduledHasQuorum`. The Lean type of `pc` gives the type of the timers. -/
structure AsyncHelpers (s : State P V) : Prop where
  helpers : Spec.Helpers M s.toState
  scheduledHasQuorum : ScheduledHasQuorum M s

end FastTendermintLean.Async
