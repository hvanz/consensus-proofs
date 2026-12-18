/-
Safety for the `PartialSync` layer, by transfer along the refinement (design,
Section 5.1, item 7).

```text
Async  <-  PartialSync
```

`Refinement/PartialSyncToAsync.lean` transfers reachability from `PartialSync` to
`Async`. The safety results of `Safety/` hold on `Async`. They read the pool, the
views and the flags only, and the refinement mapping keeps these fields. Thus the
results hold on `PartialSync` with the same statement.
-/
import Refinement.PartialSyncToAsync
import Safety.Consistency

namespace SimplexLean.Refinement

variable {Process Tx : Type} [DecidableEq Process] [DecidableEq Tx]
  {T : PartialSync.Timing} {C : Config Process} {s : PartialSync.State Process Tx}

/-- Lemma 1 for the `PartialSync` layer: a message with an honest sender in the view
of an honest process is in the pool. -/
theorem partialSync_noForgery (h : PartialSync.Reachable T C s) {p : Process}
    (hp : C.Honest p) {m : Message Process Tx} (hm : m ∈ s.view p)
    (hh : C.Honest m.sender) : m ∈ s.sent :=
  Async.lemma1_noForgery (PartialSyncToAsync.reachable_toState h) hp hm hh

/-- Lemma 2 for the `PartialSync` layer. -/
theorem partialSync_notarizedUnique (hr : PartialSync.Reachable T C s)
    (h : Nat) {b b' : Block Tx} (hne : b ≠ b') (hb : b ≠ .dummy h)
    (hb' : b' ≠ .dummy h) :
    ¬ (HasNotarization C (honestView C s.toState) h b
      ∧ HasNotarization C (honestView C s.toState) h b') :=
  Async.lemma2_notarizedUnique (PartialSyncToAsync.reachable_toState hr) h hne hb hb'

/-- Lemma 3 for the `PartialSync` layer. -/
theorem partialSync_noDummyNotarization (hr : PartialSync.Reachable T C s)
    {h : Nat} (hf : HasFinalization C (honestView C s.toState) h) :
    ¬ HasNotarization C (honestView C s.toState) h (.dummy h) :=
  Async.lemma3_noDummyNotarization (PartialSyncToAsync.reachable_toState hr) hf

/-- Theorem 2, consistency, for the `PartialSync` layer: let LOG be an output of the
honest process p, and let LOG′ be an output of the honest process q. Then LOG is a
prefix of LOG′, or LOG′ is a prefix of LOG. -/
theorem partialSync_consistency (hr : PartialSync.Reachable T C s) {p q : Process}
    (hp : C.Honest p) (hq : C.Honest q) {l l' : List Tx}
    (hl : l ∈ Outputs C (s.view p)) (hl' : l' ∈ Outputs C (s.view q)) :
    l <+: l' ∨ l' <+: l :=
  Async.theorem2_consistency (PartialSyncToAsync.reachable_toState hr) hp hq hl hl'

end SimplexLean.Refinement
