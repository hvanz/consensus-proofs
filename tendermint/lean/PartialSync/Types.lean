/-
The timer index of the `PartialSync` layer.
-/

namespace TendermintLean.PartialSync

/-- This inductive type names the three timeouts of a round. It indexes the
timer function of each validator, `timer : Validator → TimerKind → Option Nat`.
-/
inductive TimerKind where
  | propose
  | prevote
  | precommit
  deriving DecidableEq, Repr

end TendermintLean.PartialSync
