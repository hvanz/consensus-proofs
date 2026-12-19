/-
The refinement of `PartialSync` to `Async` (design, Section 5.1, item 7).

The state of `PartialSync` extends the state of `Async`. The refinement mapping
keeps the `Async` part, `toState`, and it drops the clock, the send times, the
timer expiry and the ghost entry times.

* Each step of `PartialSync` other than `tick` is the step of `Async` with the same
  name and the same arguments. It has the guard of this step, and a time
  condition in the case of `fireTimer`. It has the effect of this step on the
  `Async` part.
* The step `tick` changes only the clock, so it is a stutter step.

Thus each reachable state of `PartialSync` maps to a reachable state of `Async`.
The same is true for the steps with no forgery. The safety invariants of `Async`
then hold in `PartialSync`.
-/
import PartialSync.Spec

namespace SimplexLean.Refinement.PartialSyncToAsync

variable {Process Tx : Type}

section Simulation

variable [DecidableEq Process] [DecidableEq Tx] (T : PartialSync.Timing)
  (C : Config Process) (s : PartialSync.State Process Tx)

/-- The effect of a step of `PartialSync` on the `Async` part is the effect of the
`Async` step with the same name. -/
theorem effect_step (a : Async.Action Process Tx) :
    (PartialSync.effect T C (.step a) s).toState = Async.effect C a s.toState := by
  cases a <;> rfl

/-- The step `tick` does not change the `Async` part. -/
theorem effect_tick : (PartialSync.effect T C .tick s).toState = s.toState := rfl

variable {T C s}

omit [DecidableEq Process] [DecidableEq Tx] in
/-- An initial state of `PartialSync` maps to an initial state of `Async`. -/
theorem init_toState (h : PartialSync.Init T C s) : Async.Init C s.toState := h.1

/-- Each legal step of `PartialSync` with no forgery is the `Async` step with the same
name, or it is the step `tick`, which is a stutter step. -/
theorem step_simulation {a : PartialSync.Action Process Tx}
    (hl : PartialSync.legal C a) (he : PartialSync.enabledNF T C a s) :
    (∃ a', a = .step a' ∧ Async.legal C a' ∧ Async.enabledNF C a' s.toState
      ∧ (PartialSync.effect T C a s).toState = Async.effect C a' s.toState)
    ∨ (a = .tick ∧ (PartialSync.effect T C a s).toState = s.toState) := by
  cases a with
  | step a' => exact Or.inl ⟨a', rfl, hl, he.1, effect_step T C s a'⟩
  | tick => exact Or.inr ⟨rfl, effect_tick T C s⟩

/-- Each step of `PartialSync` takes a state that maps to a reachable state to a
state that maps to a reachable state. -/
theorem reachable_step (hs : Async.ReachableNF C s.toState)
    {a : PartialSync.Action Process Tx} (hl : PartialSync.legal C a)
    (he : PartialSync.enabledNF T C a s) :
    Async.ReachableNF C (PartialSync.effect T C a s).toState := by
  rcases step_simulation hl he with ⟨a', _, hl', he', heq⟩ | ⟨_, heq⟩
  · rw [heq]
    exact Async.ReachableNF.step hs hl' he'
  · rw [heq]
    exact hs

/-- Each reachable state of `PartialSync` maps to a reachable state of `Async`. -/
theorem reachable_toStateNF (h : PartialSync.ReachableNF T C s) :
    Async.ReachableNF C s.toState := by
  induction h with
  | init hi => exact Async.ReachableNF.init (init_toState hi)
  | step _ hl he ih => exact reachable_step ih hl he

/-- Each reachable state of the `PartialSync` model maps to a reachable state of the
`Async` model. -/
theorem reachable_toState (h : PartialSync.Reachable T C s) :
    Async.Reachable C s.toState := by
  induction h with
  | init hi => exact Async.Reachable.init (init_toState hi)
  | @step s a _ hl he ih =>
    cases a with
    | step a' =>
      rw [effect_step]
      exact Async.Reachable.step ih hl he.1
    | tick => exact ih

end Simulation

end SimplexLean.Refinement.PartialSyncToAsync
