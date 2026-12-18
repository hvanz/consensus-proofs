/-
Agreement for the `Async` layer, by transfer along the refinement chain.

```text
Voting  <-  Operational  <-  Byzantine  <-  Async
```

Agreement is proved once, on the `Voting` layer. Each refinement proof transfers
reachability. Agreement mentions `decision` only, and every refinement mapping
in the chain is the identity on that field, so the property transfers with
reachability and needs no restatement at any step. The `Async` refinement
mapping drops `rcvd`, which no safety property reads.

The other safety goal of the layer, `Validity`, stays stated and unproved, as
it does at the `Byzantine` layer.
-/
import Refinement.AsyncToByzantine
import Refinement.ByzantineAgreement

namespace TendermintLean.Refinement

open TendermintLean.Byzantine

variable {Validator Value : Type} [ctx : Context Validator Value]
  [DecidableEq Validator] [DecidableEq Value] {F : FaultModel Validator}
  {s : Async.State Validator Value}

/-- Agreement for the `Async` layer: two honest validators that have decided
agree.

`Byzantine.Agreement F (proj s)` and `Async.Agreement F s` are the same
proposition. The refinement mapping keeps `locals`, and Agreement reads no
other field. -/
theorem async_agreement (h : Async.Reachable F s) : Async.Agreement F s :=
  byzantine_agreement (AsyncToByzantine.reachable_proj h)

/-- This theorem proves the first conjunct of the `Async` safety goals. -/
theorem async_safety_agreement :
    ∀ s : Async.State Validator Value, Async.Reachable F s →
      Async.Agreement F s :=
  fun _ h => async_agreement h

end TendermintLean.Refinement
