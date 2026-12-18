/-
The refinement proof that `PartialSync` refines `Async`.

`PartialSync` is `Async` with a clock, timers, send times and two history
fields. The refinement mapping keeps the local states and the received pools.
Its global pool is the set of messages that have a send time. It drops the
clock, the timers and the history fields.

One `PartialSync` step maps to zero, one or two `Async` steps.

* `tick`, `scheduleTimeoutPrevote` and `scheduleTimeoutPrecommit` change no
  mapped field, so they are stuttering steps.
* The three timeout actions map to `prevoteNil`, `precommitNil` and
  `advanceRound`. The guard of each timeout action is the `Async` guard with a
  timer condition added.
* `deliver p` maps to the `Async` delivery of the messages that are available
  to `p`.
* A step that broadcasts a message `m` also puts `m` into one received pool.
  This is the pool of the sender, or the pool of the first correct receiver
  for `faultyStep`. `Async` broadcasts `m` in one step, and delivers `{m}` to
  that pool in a second step.
* Each other action maps to the action with the same name and arguments.

Each other guard reads the same fields as its `Async` guard, so the proof needs
no invariant. Safety is a property of the reachable states, so a step that
maps to two steps is not a problem.
-/
import PartialSync.Spec
import Async.Spec

namespace TendermintLean.Refinement.PartialSyncToAsync

open TendermintLean.Byzantine

variable {Validator Value : Type}

/-! ## The refinement mapping -/

/-- The abstract state keeps the local states and the received pools. Its
global pool is the set of messages that have a send time. -/
def proj (s : PartialSync.State Validator Value) : Async.State Validator Value :=
  { locals := s.locals, sent := PartialSync.sent s, rcvd := s.rcvd }

/-- The mapped state is equal to an `Async` state when the three fields are
equal. -/
theorem proj_eq {s : PartialSync.State Validator Value}
    {t : Async.State Validator Value} (hl : s.locals = t.locals)
    (hs : PartialSync.sent s = t.sent) (hr : s.rcvd = t.rcvd) : proj s = t := by
  cases t
  cases hl
  cases hs
  cases hr
  rfl

/-- The refinement mapping takes an initial state to an initial `Async`
state. -/
theorem init_proj {T : PartialSync.Timing} {s : PartialSync.State Validator Value}
    (h : PartialSync.Init T s) : Async.Init (proj s) := by
  refine ⟨h.1, ?_, h.2.2.1⟩
  apply Set.ext
  intro m
  simp [proj, PartialSync.sent, h.2.1 m]

/-- A broadcast adds its message to the global pool. -/
theorem sent_broadcast [DecidableEq Validator] [DecidableEq Value]
    (s : PartialSync.State Validator Value) (p : Validator)
    (m : Message Validator Value) :
    PartialSync.sent (s.broadcast p m) = PartialSync.sent s ∪ {m} := by
  apply Set.ext
  intro x
  by_cases hx : x = m
  · subst hx
    simp [PartialSync.sent, PartialSync.State.broadcast]
  · simp [PartialSync.sent, PartialSync.State.broadcast, hx]

/-! ## The step lemma -/

section Simulation

variable [ctx : Context Validator Value] [DecidableEq Validator] [DecidableEq Value]
  {T : PartialSync.Timing} {F : FaultModel Validator}

/-- A state that is equal to a reachable state is reachable. -/
theorem reachable_of_eq {t u : Async.State Validator Value}
    (h : Async.Reachable F t) (e : u = t) : Async.Reachable F u :=
  e ▸ h

/-- An `Async` step that broadcasts `m`, and then the delivery of `{m}` to the
honest validator `q`, lead from a reachable state to a reachable state. -/
theorem reachable_send_deliver {t : Async.State Validator Value}
    {b : Async.Action Validator Value} {m : Message Validator Value} {q : Validator}
    (ht : Async.Reachable F t) (hl : Async.legal F b) (he : Async.enabled F b t)
    (hm : m ∈ (Async.effect b t).sent) (hq : q ∉ F.faulty) :
    Async.Reachable F (Async.effect (.deliver q {m}) (Async.effect b t)) :=
  Async.Reachable.step (a := .deliver q {m}) (ht.step hl he) hq
    (fun x hx => by
      simp only [Set.mem_singleton_iff] at hx
      subst hx
      exact hm)

/-- This theorem is the step lemma, over all 16 actions. Each step leads from
a state whose mapped state is reachable to a state whose mapped state is
reachable. -/
theorem reachable_step {s : PartialSync.State Validator Value}
    {a : PartialSync.Action Validator Value}
    (hs : Async.Reachable F (proj s)) (hl : PartialSync.legal F a)
    (he : PartialSync.enabled T F a s) :
    Async.Reachable F (proj (PartialSync.effect T a s)) := by
  cases a with
  | propose p v =>
    exact reachable_of_eq
      (reachable_send_deliver (b := .propose p v)
        (m := proposalMsg p (s.locals p).round v (s.locals p).valid.round)
        hs (hl p rfl) he (Or.inr rfl) (hl p rfl))
      (proj_eq rfl (sent_broadcast s p _) rfl)
  | onTimeoutPropose p =>
    exact reachable_of_eq
      (reachable_send_deliver (b := .prevoteNil p)
        (m := prevoteMsg p (s.locals p).round none)
        hs (hl p rfl) he.1 (Or.inr rfl) (hl p rfl))
      (proj_eq rfl (sent_broadcast s p _) rfl)
  | onProposalNoPOL p prop =>
    exact reachable_of_eq
      (reachable_send_deliver (b := .onProposalNoPOL p prop)
        (m := prevoteMsg p (s.locals p).round
          (voteForFresh ctx.valid (s.locals p) prop.value))
        hs (hl p rfl) he (Or.inr rfl) (hl p rfl))
      (proj_eq rfl (sent_broadcast s p _) rfl)
  | onProposalWithPOL p prop =>
    exact reachable_of_eq
      (reachable_send_deliver (b := .onProposalWithPOL p prop)
        (m := prevoteMsg p (s.locals p).round
          (voteForPOL ctx.valid (s.locals p) prop.value (prop.polRound.getD 0)))
        hs (hl p rfl) he (Or.inr rfl) (hl p rfl))
      (proj_eq rfl (sent_broadcast s p _) rfl)
  | scheduleTimeoutPrevote p =>
    exact reachable_of_eq hs rfl
  | onPrevoteQuorumValueFirstTime p prop =>
    exact reachable_of_eq
      (reachable_send_deliver (b := .onPrevoteQuorumValueFirstTime p prop)
        (m := precommitMsg p (s.locals p).round (some prop.value))
        hs (hl p rfl) he (Or.inr rfl) (hl p rfl))
      (proj_eq rfl (sent_broadcast s p _) rfl)
  | onPrevoteQuorumValueLateUpdate p prop =>
    exact reachable_of_eq
      (Async.Reachable.step (a := .onPrevoteQuorumValueLateUpdate p prop) hs (hl p rfl) he)
      rfl
  | onPrevoteQuorumNil p =>
    exact reachable_of_eq
      (reachable_send_deliver (b := .onPrevoteQuorumNil p)
        (m := precommitMsg p (s.locals p).round none)
        hs (hl p rfl) he (Or.inr rfl) (hl p rfl))
      (proj_eq rfl (sent_broadcast s p _) rfl)
  | onTimeoutPrevote p =>
    exact reachable_of_eq
      (reachable_send_deliver (b := .precommitNil p)
        (m := precommitMsg p (s.locals p).round none)
        hs (hl p rfl) he.1 (Or.inr rfl) (hl p rfl))
      (proj_eq rfl (sent_broadcast s p _) rfl)
  | scheduleTimeoutPrecommit p =>
    exact reachable_of_eq hs rfl
  | onPrecommitQuorumValue p prop =>
    exact reachable_of_eq
      (Async.Reachable.step (a := .onPrecommitQuorumValue p prop) hs (hl p rfl) he)
      rfl
  | onTimeoutPrecommit p =>
    exact reachable_of_eq
      (Async.Reachable.step (a := .advanceRound p) hs (hl p rfl) he.1)
      rfl
  | skipRound p r =>
    exact reachable_of_eq
      (Async.Reachable.step (a := .skipRound p r) hs (hl p rfl) he)
      rfl
  | deliver p =>
    exact reachable_of_eq
      (Async.Reachable.step (a := .deliver p (PartialSync.available s p)) hs (hl p rfl)
        (fun _ hx => hx.1))
      rfl
  | faultyStep p m c =>
    exact reachable_of_eq
      (reachable_send_deliver (b := .faultyStep p m) (m := m)
        hs hl he.1 (Or.inr rfl) he.2.2)
      (proj_eq rfl (sent_broadcast s c m) rfl)
  | tick =>
    exact reachable_of_eq hs rfl

/-- The refinement proof transfers reachability. -/
theorem reachable_proj {s : PartialSync.State Validator Value}
    (h : PartialSync.Reachable T F s) : Async.Reachable F (proj s) := by
  induction h with
  | init hi => exact .init (init_proj hi)
  | step _ hl he ih => exact reachable_step ih hl he

end Simulation

end TendermintLean.Refinement.PartialSyncToAsync
