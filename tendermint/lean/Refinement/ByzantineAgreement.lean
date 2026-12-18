/-
Agreement for the `Byzantine` layer, by transfer along the refinement chain.

```text
Voting  <-  Operational  <-  Byzantine
```

Agreement is proved once, on the `Voting` layer. Each refinement proof transfers
reachability. Agreement mentions `decision` only, and both refinement mappings
are the identity on that field, so the property transfers with reachability and
needs no restatement at either step.

The other safety goal of the `Byzantine` layer, `Validity`, stays stated and
unproved. It is a short direct induction at the Byzantine layer, and it does
not need this chain.
-/
import Refinement.ByzantineToOperational

namespace TendermintLean.Refinement

open TendermintLean.Byzantine

variable {Validator Value : Type} [ctx : Context Validator Value]
  [DecidableEq Validator] [DecidableEq Value] {F : FaultModel Validator}
  {s : State Validator Value}

/-- Agreement for the `Byzantine` layer: two honest validators that have
decided agree.

The Operational image sets `validators := F.Honest`, so the abstract
statement unfolds to the Byzantine one. -/
theorem byzantine_agreement (h : Reachable F s) : Agreement F s :=
  OperationalToVoting.agreement (ByzantineToOperational.reachable_proj h)

/-- This theorem proves the first conjunct of `SafetyGoals`, which is what
this work closes. The other one, `Validity`, stays open. -/
theorem byzantine_safety_agreement :
    ∀ s : State Validator Value, Reachable F s → Agreement F s :=
  fun _ h => byzantine_agreement h

end TendermintLean.Refinement
