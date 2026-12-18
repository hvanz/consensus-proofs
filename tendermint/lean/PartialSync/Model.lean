/-
The constants of the `PartialSync` layer: the timing bounds and the three
timeout functions.

`Async/Model.lean` proves the three quorum facts by weight.
`Async/UnitWeights.lean` gives the case of `3f+1` validators of weight 1.
-/
import Byzantine.Model

namespace TendermintLean.PartialSync

/-- This structure holds the six timing constants of the partial synchrony
model. Each constant other than `gst` is positive. With `0 < delta`, the
delivery deadline of a message is later than its send time.

`gst` has no positivity assumption. `gst = 0` means that the system is
synchronous from the start. -/
structure Timing where
  delta : Nat
  gst : Nat
  t0Propose : Nat
  t0Prevote : Nat
  t0Precommit : Nat
  tDelta : Nat
  deltaPos : 0 < delta
  t0ProposePos : 0 < t0Propose
  t0PrevotePos : 0 < t0Prevote
  t0PrecommitPos : 0 < t0Precommit
  tDeltaPos : 0 < tDelta

/-- This definition is the propose timeout of round `r`. It grows by `tDelta`
in each round. A round is a `Nat`, as in `Byzantine`. -/
def Timing.propose (t : Timing) (r : Nat) : Nat :=
  t.t0Propose + r * t.tDelta

/-- This definition is the prevote timeout of round `r`. It grows by `tDelta`
in each round. -/
def Timing.prevote (t : Timing) (r : Nat) : Nat :=
  t.t0Prevote + r * t.tDelta

/-- This definition is the precommit timeout of round `r`. It grows by
`tDelta` in each round. -/
def Timing.precommit (t : Timing) (r : Nat) : Nat :=
  t.t0Precommit + r * t.tDelta

end TendermintLean.PartialSync
