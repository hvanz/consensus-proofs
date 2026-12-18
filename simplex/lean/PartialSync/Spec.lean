/-
The `PartialSync` level of the Simplex model: the `Async` level with the clock,
the send times, the timer expiry and the deadlines of the honest messages
(design, Section 2.8).

Each step other than `tick` has the guard of the `Async` step with the same
name, and it changes the `Async` part of the state as that step does. The step
`fireTimer` also needs the clock at the timer expiry or later. The step `tick`
changes only the clock.
-/
import Async.Spec

namespace SimplexLean.PartialSync

open Classical

variable {Process Tx : Type}

/-- This structure holds the timing constants: δ (`delta`), GST (`gst`) and Δ
(`timerDelta`), with δ < Δ. There is no lower bound on δ. -/
structure Timing where
  delta : Nat
  gst : Nat
  timerDelta : Nat
  deltaLt : delta < timerDelta

/-! ## State -/

/-- This structure is the global state: the `Async` state, the clock `now`, the
send time of each message of the pool, the timer expiry of each process, and
the ghost entry times. `enteredAt p h = some e` tells that `p` entered
iteration h at time e. No step reads `enteredAt`. -/
structure State (Process Tx : Type) extends Async.State Process Tx where
  now : Nat
  -- The send time of each message of the pool. No step reads it for a message
  -- that is not in the pool.
  sentTime : Message Process Tx → Nat
  -- The time when the timer of the current iteration fires.
  timerExpiry : Process → Nat
  -- The ghost entry times.
  enteredAt : Process → Nat → Option Nat

/-- This definition is the initial state. The `Async` part is an initial
state of `Async`, the clock is at 0, and the proposal of L₁ has the send time 0.
Each timer of iteration 1 fires at 3Δ. Each process entered iteration 1 at
time 0, and no other iteration. -/
def Init (T : Timing) (C : Config Process) (s : State Process Tx) : Prop :=
  Async.Init C s.toState ∧ s.now = 0 ∧ (∀ m, m ∈ s.sent → s.sentTime m = 0)
  ∧ (∀ p, s.timerExpiry p = 3 * T.timerDelta)
  ∧ (∀ p h, s.enteredAt p h = if h = 1 then some 0 else none)

/-! ## Actions -/

/-- This type lists the steps of `PartialSync`: each step of `Async`, and the
step `tick`, which adds 1 to the clock. -/
inductive Action (Process Tx : Type) where
  | step (a : Async.Action Process Tx)
  | tick

/-- A step of `Async` is legal as in `Async`. The step `tick` is legal. -/
def legal (C : Config Process) : Action Process Tx → Prop
  | .step a => Async.legal C a
  | .tick => True

/-! ## Guards -/

section Guards

variable [DecidableEq Tx] (T : Timing) (C : Config Process) (s : State Process Tx)

/-- An honest message sent at time s has the deadline max(GST, s+δ). The
definition is read only for a message of the pool. -/
def deadline (m : Message Process Tx) : Nat := max T.gst (s.sentTime m + T.delta)

/-- The time condition of a step: the timer of the iteration of `p` fires only
at its expiry time or later. The other steps have no time condition. -/
def timeGuard : Async.Action Process Tx → Prop
  | .fireTimer p => s.timerExpiry p ≤ s.now
  | _ => True

/-- The honest process `p` can do a step of Section 2.6 of the design. The
guard of `tick` reads this definition. -/
def CanStep (p : Process) : Prop :=
  (∃ m, Async.CheckProposalGuard C s.toState p m)
  ∨ (Async.FireTimerGuard s.toState p ∧ s.timerExpiry p ≤ s.now)
  ∨ (∃ c c', Async.NextIterationGuard C s.toState p c c')

/-- The guard of `tick` has three parts:
1. a delivery is pending, or the timer of an honest process did not fire;
2. no honest process can do a step of Section 2.6 of the design;
3. `now` is less than the deadline of each pending delivery of an honest
   message to an honest process. -/
def TickGuard : Prop :=
  ((∃ q, C.Honest q ∧ ∃ m, m ∈ s.sent ∧ m ∉ s.view q)
    ∨ ∃ p, C.Honest p ∧ s.timerFired p = false)
  ∧ (∀ p, C.Honest p → ¬ CanStep C s p)
  ∧ (∀ q, C.Honest q → ∀ m, m ∈ s.sent → m ∉ s.view q → s.now < deadline T s m)

end Guards

/-- This function gives the guard of each step. -/
def enabled [DecidableEq Tx] (T : Timing) (C : Config Process) :
    Action Process Tx → State Process Tx → Prop
  | .step a, s => Async.enabled C a s.toState ∧ timeGuard s a
  | .tick, s => TickGuard T C s

/-! ## Effects -/

section Effects

variable [DecidableEq Process] [DecidableEq Tx] (T : Timing) (C : Config Process)

/-- The send times after a step from `s`: a message that is new in the pool
gets the time `now`, and each other message keeps its time. -/
noncomputable def stamp (s : State Process Tx) : Message Process Tx → Nat :=
  fun m => if m ∈ s.sent then s.sentTime m else s.now

/-- This function gives the effect of each step. A step of `Async` changes the
`Async` part as in `Async`. The step `nextIteration p` also starts the timer of
the new iteration, and it records the entry time of `p`. -/
noncomputable def effect : Action Process Tx → State Process Tx → State Process Tx
  | .tick, s => { s with now := s.now + 1 }
  | .step (.nextIteration p c c'), s =>
      { toState := Async.effect C (.nextIteration p c c') s.toState,
        now := s.now,
        sentTime := stamp s,
        timerExpiry := Function.update s.timerExpiry p (s.now + 3 * T.timerDelta),
        enteredAt := Function.update s.enteredAt p
          (Function.update (s.enteredAt p) (s.iteration p + 1) (some s.now)) }
  | .step a, s =>
      { s with toState := Async.effect C a s.toState, sentTime := stamp s }

end Effects

/-! ## Runs -/

section Dynamics

variable [DecidableEq Process] [DecidableEq Tx] (T : Timing) (C : Config Process)

/-- This definition is the next-state relation: a legal, enabled step takes
`s` to `s'`. -/
def Next (s s' : State Process Tx) : Prop :=
  ∃ a, legal C a ∧ enabled T C a s ∧ s' = effect T C a s

/-- This type gives the reachable states: each initial state, and each state
that a legal, enabled step reaches from a reachable state. -/
inductive Reachable : State Process Tx → Prop where
  | init {s : State Process Tx} (h : Init T C s) : Reachable s
  | step {s : State Process Tx} {a : Action Process Tx}
      (hs : Reachable s) (hl : legal C a) (he : enabled T C a s) :
      Reachable (effect T C a s)

end Dynamics

end SimplexLean.PartialSync
