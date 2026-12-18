/-
Agreement for the `PartialSync` layer, by transfer along the refinement chain.

```text
Voting  <-  Operational  <-  Byzantine  <-  Async  <-  PartialSync
```

`Refinement/PartialSyncToAsync.lean` transfers reachability from `PartialSync`
to `Async`, and `Refinement/AsyncAgreement.lean` proves agreement on `Async`.
The refinement mapping keeps `locals`, and agreement reads no other field, so
the property transfers with reachability.

`Termination/Base.lean` proves validity on `PartialSync` directly, as
`validity_of_reachable`.
-/
import Refinement.PartialSyncToAsync
import Refinement.AsyncAgreement

namespace TendermintLean.Refinement

open TendermintLean.Byzantine

variable {Validator Value : Type} [ctx : Context Validator Value]
  [DecidableEq Validator] [DecidableEq Value] {T : PartialSync.Timing}
  {F : FaultModel Validator} {s : PartialSync.State Validator Value}

/-- Agreement for the `PartialSync` layer: two honest validators that have
decided agree.

`Async.Agreement F (proj s)` and `PartialSync.Agreement F s` are the same
proposition, because the refinement mapping keeps `locals`. -/
theorem partialSync_agreement (h : PartialSync.Reachable T F s) :
    PartialSync.Agreement F s :=
  async_agreement (PartialSyncToAsync.reachable_proj h)

end TendermintLean.Refinement
