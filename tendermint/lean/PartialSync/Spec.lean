/-
State, actions and safety properties of the `PartialSync` layer: the partial
synchrony model, with a clock, send times, received pools and timers.

The state holds eleven variables. Safety needs nine of them: `round`, `step`,
`locked`, `valid`, `decision`, `sentTime`, `rcvd`, `timer` and `now`. The first
five are in `Byzantine.LocalState`, as in the `Byzantine` layer. The last two
variables, `enteredAt` and `decidedRound`, record when a validator entered each
round and at which round it decided. No guard reads them, and only the
termination proof needs them.
-/
import Byzantine.Spec
import PartialSync.Types
import PartialSync.Model

namespace TendermintLean.PartialSync

open TendermintLean.Byzantine

variable {Validator Value : Type}

/-! ## State -/

/-- This structure is the global state. `locals` bundles the five algorithm
variables per validator, as `Byzantine.State` does. The four timing
variables stay separate. `sentTime` gives the send time of each sent message,
and `sent` is its support. `rcvd` is the received set of each validator, which
the guards read in place of the global pool. `timer` holds the three absolute
deadlines, and `now` is the clock. `enteredAt` and `decidedRound` are history
fields that no guard reads. -/
structure State (Validator Value : Type) where
  locals : Validator → LocalState Value
  sentTime : Message Validator Value → Option Nat
  rcvd : Validator → Set (Message Validator Value)
  timer : Validator → TimerKind → Option Nat
  now : Nat
  -- The time at which a validator entered a round. `none` means that the
  -- validator has not entered the round.
  enteredAt : Validator → Nat → Option Nat
  -- The round of the proposal on which a validator decided. `none` means that
  -- the validator has not decided.
  decidedRound : Validator → Option Nat

/-- This definition is the global pool: the support of `sentTime`. It is not a
variable. -/
def sent (s : State Validator Value) : Set (Message Validator Value) :=
  {m | (s.sentTime m).isSome}

/-- This definition is the set of messages that `p` can receive now: each sent
message that `p` has not received, with a send time that is not after `now`.
-/
def available (s : State Validator Value) (p : Validator) :
    Set (Message Validator Value) :=
  {m ∈ sent s | m ∉ s.rcvd p ∧ ∀ t ∈ s.sentTime m, t ≤ s.now}

/-- This definition is the initial state. Every pool is empty, and the clock
is at 0. The propose timer is set for round 0 (Algorithm 1, line 21), and every
other timer is off. Each validator entered round 0 at time 0, and no validator
has decided. -/
def Init (T : Timing) (s : State Validator Value) : Prop :=
  (∀ p, s.locals p = LocalState.init)
  ∧ (∀ m, s.sentTime m = none)
  ∧ (∀ p, s.rcvd p = ∅)
  ∧ (∀ p, s.timer p = fun k => if k = .propose then some (T.propose 0) else none)
  ∧ s.now = 0
  ∧ (∀ p, s.enteredAt p = fun r => if r = 0 then some 0 else none)
  ∧ (∀ p, s.decidedRound p = none)

namespace State

variable [DecidableEq Validator] [DecidableEq Value]

/-- Replace the local state of one validator. -/
def setLocal (s : State Validator Value) (p : Validator) (l : LocalState Value) :
    State Validator Value :=
  { s with locals := Function.update s.locals p l }

/-- Set the step of one validator. -/
def setStep (s : State Validator Value) (p : Validator) (st : Step) :
    State Validator Value :=
  s.setLocal p { s.locals p with step := st }

/-- Replace the whole timer function of one validator. -/
def setTimers (s : State Validator Value) (p : Validator)
    (tf : TimerKind → Option Nat) : State Validator Value :=
  { s with timer := Function.update s.timer p tf }

/-- Replace one timer of one validator. -/
def setTimer (s : State Validator Value) (p : Validator) (k : TimerKind)
    (v : Option Nat) : State Validator Value :=
  s.setTimers p (Function.update (s.timer p) k v)

/-- Record that `p` enters round `r` now. -/
def setEnteredAt (s : State Validator Value) (p : Validator) (r : Nat) :
    State Validator Value :=
  { s with
    enteredAt := Function.update s.enteredAt p (Function.update (s.enteredAt p) r (some s.now)) }

/-- Record that `p` decided on the proposal of round `r`. -/
def setDecidedRound (s : State Validator Value) (p : Validator) (r : Nat) :
    State Validator Value :=
  { s with decidedRound := Function.update s.decidedRound p (some r) }

/-- Record the send time of `m`, and deliver `m` to `p`.

This is also the effect of `faultyStep`, where `p` is the first correct
receiver and not the sender. The state update has the same form, so one
function does both. -/
def broadcast (s : State Validator Value) (p : Validator)
    (m : Message Validator Value) : State Validator Value :=
  { s with
    sentTime := Function.update s.sentTime m (some s.now)
    rcvd := Function.update s.rcvd p (s.rcvd p ∪ {m}) }

/-- Deliver to `p` each message that is available to it. This is the effect
of `deliver`. -/
def receiveAvailable (s : State Validator Value) (p : Validator) :
    State Validator Value :=
  { s with rcvd := Function.update s.rcvd p (s.rcvd p ∪ available s p) }

end State

/-- This function gives the timers of a validator that starts round `r`. The
propose timer is set for round `r`, and the other timers are off. -/
def resetTimers (T : Timing) (s : State Validator Value) (r : Nat) :
    TimerKind → Option Nat
  | .propose => some (s.now + T.propose r)
  | .prevote => none
  | .precommit => none

/-! ## Actions -/

/-- This type lists the 16 actions of `Next`. Fourteen are the actions of
`Byzantine` and the two actions that set a timer, with a clock or a timer
added. `deliver` and `tick` are new. -/
inductive Action (Validator Value : Type) where
  -- The proposer `p` broadcasts a proposal for `v`, lines 14 to 19.
  | propose (p : Validator) (v : Value)
  -- The propose timer of `p` expires, and `p` prevotes nil, lines 57 to 60.
  | onTimeoutPropose (p : Validator)
  -- `p` prevotes on a proposal that has no POL round, lines 22 to 27.
  | onProposalNoPOL (p : Validator) (prop : Proposal Validator Value)
  -- `p` prevotes on a proposal that has a POL round below its round, lines 28
  -- to 33.
  | onProposalWithPOL (p : Validator) (prop : Proposal Validator Value)
  -- `p` sees a prevote quorum for any value, and sets its prevote timer,
  -- lines 34 to 35.
  | scheduleTimeoutPrevote (p : Validator)
  -- `p` sees a prevote quorum for the proposed value in the prevote step. It
  -- locks the value and precommits it, lines 36 to 43.
  | onPrevoteQuorumValueFirstTime (p : Validator) (prop : Proposal Validator Value)
  -- `p` sees a prevote quorum for the proposed value after the prevote step.
  -- It updates only its valid record, lines 36 to 43.
  | onPrevoteQuorumValueLateUpdate (p : Validator) (prop : Proposal Validator Value)
  -- `p` sees a prevote quorum for nil, and precommits nil, lines 44 to 46.
  | onPrevoteQuorumNil (p : Validator)
  -- The prevote timer of `p` expires, and `p` precommits nil, lines 61 to 64.
  | onTimeoutPrevote (p : Validator)
  -- `p` sees a precommit quorum for any value, and sets its precommit timer,
  -- lines 47 to 48.
  | scheduleTimeoutPrecommit (p : Validator)
  -- `p` sees a precommit quorum for the proposed value, and decides it, lines
  -- 49 to 54.
  | onPrecommitQuorumValue (p : Validator) (prop : Proposal Validator Value)
  -- The precommit timer of `p` expires, and `p` moves to the next round, lines
  -- 65 to 67.
  | onTimeoutPrecommit (p : Validator)
  -- `p` skips to the round `r`, where a weak quorum is, lines 55 to 56.
  | skipRound (p : Validator) (r : Nat)
  -- `p` receives each message that is available to it.
  | deliver (p : Validator)
  -- The faulty validator `p` sends the message `m`. `c` is the first correct
  -- receiver.
  | faultyStep (p : Validator) (m : Message Validator Value) (c : Validator)
  -- The clock advances by one unit. It is the one action with no agent.
  | tick

/-- This function gives the validator that takes the action. `tick` has
none. -/
def Action.agent : Action Validator Value → Option Validator
  | .propose p _ | .onTimeoutPropose p | .onProposalNoPOL p _
  | .onProposalWithPOL p _ | .scheduleTimeoutPrevote p
  | .onPrevoteQuorumValueFirstTime p _ | .onPrevoteQuorumValueLateUpdate p _
  | .onPrevoteQuorumNil p | .onTimeoutPrevote p | .scheduleTimeoutPrecommit p
  | .onPrecommitQuorumValue p _ | .onTimeoutPrecommit p | .skipRound p _
  | .deliver p | .faultyStep p _ _ => some p
  | .tick => none

/-- This predicate holds of the 13 computation steps of a validator.
`deliver`, `faultyStep` and `tick` are not computation steps. -/
def Action.isComputation : Action Validator Value → Prop
  | .deliver _ | .faultyStep _ _ _ | .tick => False
  | _ => True

/-- This definition states who may take the action. Only a faulty validator
takes `faultyStep`. Each other action with an agent needs an honest agent.
`tick` has no agent, so the wildcard case holds of it vacuously. -/
def legal (F : FaultModel Validator) : Action Validator Value → Prop
  | .faultyStep p _ _ => p ∈ F.faulty
  | a => ∀ p ∈ a.agent, p ∉ F.faulty

/-! ## Network and clock helpers -/

/-- This definition is the set of pending deliveries: each pair of an honest
validator and a sent message that the validator has not received. -/
def pendingDeliveries (F : FaultModel Validator) (s : State Validator Value) :
    Set (Validator × Message Validator Value) :=
  {pm | pm.1 ∈ F.Honest ∧ pm.2 ∈ sent s ∧ pm.2 ∉ s.rcvd pm.1}

/-- This definition is the time by which `m` must be delivered: `delta` after
the later of its send time and GST. It is applied only to a sent message, where
`sentTime m` is defined. The default `0` of `getD` is never read there.
`Operational.effect` uses `getD` on the lock round in the same way. -/
def deliveryDeadline (T : Timing) (s : State Validator Value)
    (m : Message Validator Value) : Nat :=
  (if (s.sentTime m).getD 0 ≥ T.gst then (s.sentTime m).getD 0 else T.gst) + T.delta

/-- A message that is sent at `now`, at or after GST, has a delivery deadline
later than `now`. Thus a message that is sent now does not stop the clock. -/
theorem now_lt_deliveryDeadline_of_sent_now (T : Timing)
    (s : State Validator Value) (m : Message Validator Value)
    (hm : s.sentTime m = some s.now) (hgst : T.gst ≤ s.now) :
    s.now < deliveryDeadline T s m := by
  have := T.deltaPos
  simp only [deliveryDeadline, hm, Option.getD_some]
  split <;> omega

/-- A scheduled timer of `p` is live only while `p` is in the step whose
timeout action the timer guards. -/
def timerLive (s : State Validator Value) (p : Validator) : TimerKind → Prop
  | .propose => (s.locals p).step = .propose
  | .prevote => (s.locals p).step = .prevote
  | .precommit => (s.locals p).step ≠ .decided

/-- This definition is the non-Zeno condition. Time advances only while a
delivery or a live scheduled timer is pending. -/
def tickUseful (F : FaultModel Validator) (s : State Validator Value) : Prop :=
  (pendingDeliveries F s).Nonempty
  ∨ ∃ p ∈ F.Honest, ∃ k : TimerKind, ∃ t, s.timer p k = some t ∧ s.now < t ∧ timerLive s p k

/-! ## The computation condition, written out

This section writes out the condition that `p` has an enabled computation
step, one disjunct for each computation action. It copies the guards, and it
does not refer to `enabled`. `enabled` uses this predicate as the guard of
`tick`, so `enabled` does not refer to itself. `canCompute` below derives the
same condition from `enabled`, and `canCompute_iff` proves that the two agree.
-/
def canComputeTranscribed (F : FaultModel Validator) [ctx : Context Validator Value]
    (p : Validator) (s : State Validator Value) : Prop :=
  ((s.locals p).step = .propose
    ∧ ctx.proposer (s.locals p).round = p
    ∧ ¬ ∃ m ∈ proposalsAt (sent s) (s.locals p).round, m.sender = some p)
  ∨ ((s.locals p).step = .propose
    ∧ ∃ t, s.timer p .propose = some t ∧ t ≤ s.now)
  ∨ ((s.locals p).step = .propose
    ∧ ∃ prop ∈ proposalsFromProposerAt (s.rcvd p) (s.locals p).round,
        prop.polRound = none)
  ∨ ((s.locals p).step = .propose
    ∧ ∃ prop ∈ proposalsFromProposerAt (s.rcvd p) (s.locals p).round,
        ∃ vr ∈ prop.polRound, vr < (s.locals p).round
          ∧ ExistsPrevoteQuorum F (s.rcvd p) (some prop.value) vr)
  ∨ ((s.locals p).step = .prevote
    ∧ s.timer p .prevote = none
    ∧ ExistsAnyPrevoteQuorum F (s.rcvd p) (s.locals p).round)
  ∨ ((s.locals p).step = .prevote
    ∧ ∃ prop ∈ proposalsFromProposerAt (s.rcvd p) (s.locals p).round,
        ExistsPrevoteQuorum F (s.rcvd p) (some prop.value) (s.locals p).round
        ∧ ctx.valid prop.value)
  ∨ (((s.locals p).step = .precommit ∨ (s.locals p).step = .decided)
    ∧ (s.locals p).valid.RoundLt (s.locals p).round
    ∧ ∃ prop ∈ proposalsFromProposerAt (s.rcvd p) (s.locals p).round,
        ExistsPrevoteQuorum F (s.rcvd p) (some prop.value) (s.locals p).round
        ∧ ctx.valid prop.value)
  ∨ ((s.locals p).step = .prevote
    ∧ ExistsPrevoteQuorum F (s.rcvd p) none (s.locals p).round)
  ∨ ((s.locals p).step = .prevote
    ∧ ∃ t, s.timer p .prevote = some t ∧ t ≤ s.now)
  ∨ ((s.locals p).step ≠ .decided
    ∧ s.timer p .precommit = none
    ∧ ExistsAnyPrecommitQuorum F (s.rcvd p) (s.locals p).round)
  ∨ ((s.locals p).decision = none
    ∧ ∃ prop : Proposal Validator Value,
        prop ∈ proposalsFromProposerAt (s.rcvd p) prop.round
        ∧ ExistsPrecommitQuorum F (s.rcvd p) (some prop.value) prop.round
        ∧ ctx.valid prop.value)
  ∨ ((s.locals p).step ≠ .decided
    ∧ ∃ t, s.timer p .precommit = some t ∧ t ≤ s.now)
  ∨ ((s.locals p).step ≠ .decided
    ∧ ∃ r : Nat, ExistsWeakQuorumAt F (s.rcvd p) r ∧ r > (s.locals p).round)

/-! ### Guards -/

/-- This function gives the guard of each action. Fourteen are the guards of
`Byzantine.enabled`, which read `s.rcvd p` in place of the global pool, and two
are new. The duplicate check of `propose` and the guard `canComputeTranscribed`
of `tick` read the global `sent`. At these two places, the guard of a validator
reads messages that the validator possibly has not received yet. -/
def enabled (T : Timing) (F : FaultModel Validator) [ctx : Context Validator Value] :
    Action Validator Value → State Validator Value → Prop
  | .propose p v, s =>
      (s.locals p).step = .propose
      ∧ ctx.proposer (s.locals p).round = p
      ∧ (¬ ∃ m ∈ proposalsAt (sent s) (s.locals p).round, m.sender = some p)
      ∧ (match (s.locals p).valid.value with
         | some w => v = w
         | none => ctx.valid v)
  | .onTimeoutPropose p, s =>
      (s.locals p).step = .propose
      ∧ ∃ t, s.timer p .propose = some t ∧ t ≤ s.now
  | .onProposalNoPOL p prop, s =>
      (s.locals p).step = .propose
      ∧ prop ∈ proposalsFromProposerAt (s.rcvd p) (s.locals p).round
      ∧ prop.polRound = none
  | .onProposalWithPOL p prop, s =>
      (s.locals p).step = .propose
      ∧ prop ∈ proposalsFromProposerAt (s.rcvd p) (s.locals p).round
      ∧ ∃ vr ∈ prop.polRound, vr < (s.locals p).round
          ∧ ExistsPrevoteQuorum F (s.rcvd p) (some prop.value) vr
  | .scheduleTimeoutPrevote p, s =>
      (s.locals p).step = .prevote
      ∧ s.timer p .prevote = none
      ∧ ExistsAnyPrevoteQuorum F (s.rcvd p) (s.locals p).round
  | .onPrevoteQuorumValueFirstTime p prop, s =>
      (s.locals p).step = .prevote
      ∧ prop ∈ proposalsFromProposerAt (s.rcvd p) (s.locals p).round
      ∧ ExistsPrevoteQuorum F (s.rcvd p) (some prop.value) (s.locals p).round
      ∧ ctx.valid prop.value
  | .onPrevoteQuorumValueLateUpdate p prop, s =>
      ((s.locals p).step = .precommit ∨ (s.locals p).step = .decided)
      ∧ (s.locals p).valid.RoundLt (s.locals p).round
      ∧ prop ∈ proposalsFromProposerAt (s.rcvd p) (s.locals p).round
      ∧ ExistsPrevoteQuorum F (s.rcvd p) (some prop.value) (s.locals p).round
      ∧ ctx.valid prop.value
  | .onPrevoteQuorumNil p, s =>
      (s.locals p).step = .prevote
      ∧ ExistsPrevoteQuorum F (s.rcvd p) none (s.locals p).round
  | .onTimeoutPrevote p, s =>
      (s.locals p).step = .prevote
      ∧ ∃ t, s.timer p .prevote = some t ∧ t ≤ s.now
  | .scheduleTimeoutPrecommit p, s =>
      (s.locals p).step ≠ .decided
      ∧ s.timer p .precommit = none
      ∧ ExistsAnyPrecommitQuorum F (s.rcvd p) (s.locals p).round
  | .onPrecommitQuorumValue p prop, s =>
      (s.locals p).decision = none
      ∧ prop ∈ proposalsFromProposerAt (s.rcvd p) prop.round
      ∧ ExistsPrecommitQuorum F (s.rcvd p) (some prop.value) prop.round
      ∧ ctx.valid prop.value
  | .onTimeoutPrecommit p, s =>
      (s.locals p).step ≠ .decided
      ∧ ∃ t, s.timer p .precommit = some t ∧ t ≤ s.now
  | .skipRound p r, s =>
      (s.locals p).step ≠ .decided
      ∧ ExistsWeakQuorumAt F (s.rcvd p) r
      ∧ r > (s.locals p).round
  | .deliver p, s =>
      (available s p).Nonempty
  | .faultyStep p m c, s =>
      m.sender = some p ∧ s.sentTime m = none ∧ c ∉ F.faulty
  | .tick, s =>
      tickUseful F s
      ∧ (¬ ∃ p ∈ F.Honest, canComputeTranscribed F p s)
      ∧ ∀ pm ∈ pendingDeliveries F s, s.now < deliveryDeadline T s pm.2

/-! ### Effects -/

/-- This function gives the next state of each action. Each arm changes only
the fields that it names, so every other field keeps its value. -/
def effect (T : Timing) [ctx : Context Validator Value] [DecidableEq Validator]
    [DecidableEq Value] :
    Action Validator Value → State Validator Value → State Validator Value
  | .propose p v, s =>
      s.broadcast p (proposalMsg p (s.locals p).round v (s.locals p).valid.round)
  | .onTimeoutPropose p, s =>
      ((s.broadcast p (prevoteMsg p (s.locals p).round none)).setStep p .prevote).setTimer
        p .propose none
  | .onProposalNoPOL p prop, s =>
      ((s.broadcast p
            (prevoteMsg p (s.locals p).round
              (voteForFresh ctx.valid (s.locals p) prop.value))).setStep p .prevote).setTimer
        p .propose none
  | .onProposalWithPOL p prop, s =>
      ((s.broadcast p
            (prevoteMsg p (s.locals p).round
              (voteForPOL ctx.valid (s.locals p) prop.value
                (prop.polRound.getD 0)))).setStep p .prevote).setTimer p .propose none
  | .scheduleTimeoutPrevote p, s =>
      s.setTimer p .prevote (some (s.now + T.prevote (s.locals p).round))
  | .onPrevoteQuorumValueFirstTime p prop, s =>
      (s.broadcast p (precommitMsg p (s.locals p).round (some prop.value))).setLocal p
        { s.locals p with
          step := .precommit
          locked := ⟨some prop.value, some (s.locals p).round⟩
          valid := ⟨some prop.value, some (s.locals p).round⟩ }
  | .onPrevoteQuorumValueLateUpdate p prop, s =>
      s.setLocal p { s.locals p with valid := ⟨some prop.value, some (s.locals p).round⟩ }
  | .onPrevoteQuorumNil p, s =>
      (s.broadcast p (precommitMsg p (s.locals p).round none)).setStep p .precommit
  | .onTimeoutPrevote p, s =>
      ((s.broadcast p (precommitMsg p (s.locals p).round none)).setStep p .precommit).setTimer
        p .prevote none
  | .scheduleTimeoutPrecommit p, s =>
      s.setTimer p .precommit (some (s.now + T.precommit (s.locals p).round))
  | .onPrecommitQuorumValue p prop, s =>
      (s.setLocal p
          { s.locals p with decision := some prop.value, step := .decided }).setDecidedRound
        p prop.round
  | .onTimeoutPrecommit p, s =>
      ((s.setLocal p
          { s.locals p with round := (s.locals p).round + 1, step := .propose }).setTimers
        p (resetTimers T s ((s.locals p).round + 1))).setEnteredAt p ((s.locals p).round + 1)
  | .skipRound p r, s =>
      ((s.setLocal p { s.locals p with round := r, step := .propose }).setTimers p
        (resetTimers T s r)).setEnteredAt p r
  | .deliver p, s =>
      s.receiveAvailable p
  | .faultyStep _ m c, s =>
      s.broadcast c m
  | .tick, s =>
      { s with now := s.now + 1 }

/-! ### The history fields -/

section History

variable [ctx : Context Validator Value] [DecidableEq Validator] [DecidableEq Value]

/-- A timeout of the precommit step records the entry of `p` into the next
round at the current time. -/
theorem effect_onTimeoutPrecommit_enteredAt (T : Timing) (p : Validator)
    (s : State Validator Value) :
    (effect T (.onTimeoutPrecommit p) s).enteredAt p ((s.locals p).round + 1)
      = some s.now := by
  simp [effect, State.setEnteredAt, State.setTimers, State.setLocal]

/-- A round skip records the entry of `p` into round `r` at the current
time. -/
theorem effect_skipRound_enteredAt (T : Timing) (p : Validator) (r : Nat)
    (s : State Validator Value) :
    (effect T (.skipRound p r) s).enteredAt p r = some s.now := by
  simp [effect, State.setEnteredAt, State.setTimers, State.setLocal]

/-- A decision records the round of the proposal on which `p` decided. This
round can differ from the round of `p`. -/
theorem effect_onPrecommitQuorumValue_decidedRound (T : Timing) (p : Validator)
    (prop : Proposal Validator Value) (s : State Validator Value) :
    (effect T (.onPrecommitQuorumValue p prop) s).decidedRound p = some prop.round := by
  simp [effect, State.setDecidedRound, State.setLocal]

omit [DecidableEq Validator] [DecidableEq Value] in
/-- No guard reads the history fields. Two states that differ only in these
fields enable the same actions. Thus, without the history fields, the
reachable states are the same as in a model that does not have these fields. -/
theorem enabled_history_independent (T : Timing) (F : FaultModel Validator)
    (a : Action Validator Value) (s : State Validator Value)
    (e : Validator → Nat → Option Nat) (d : Validator → Option Nat) :
    enabled T F a { s with enteredAt := e, decidedRound := d } ↔ enabled T F a s := by
  cases a <;> exact Iff.rfl

end History

/-! ## CanCompute, derived -/

/-- This definition says that `p` has a legal, enabled computation step. No
safety proof reads this form, and the guard of `tick` uses
`canComputeTranscribed`. `canCompute_iff` is the one proved link between the
two. So it is also the link between the guard of `tick` and the thirteen
computation guards above. -/
def canCompute (T : Timing) (F : FaultModel Validator) [Context Validator Value]
    [DecidableEq Validator] [DecidableEq Value] (p : Validator)
    (s : State Validator Value) : Prop :=
  ∃ a : Action Validator Value, a.isComputation ∧ a.agent = some p ∧ enabled T F a s

/-- This theorem is an equivalence check. The derived `canCompute`
and the written-out `canComputeTranscribed` agree, case by case over the 13
computation actions. A failing case would mean that a guard in `enabled`
disagrees with its disjunct in `canComputeTranscribed`. -/
theorem canCompute_iff (T : Timing) (F : FaultModel Validator) [ctx : Context Validator Value]
    [DecidableEq Validator] [DecidableEq Value] (p : Validator) (s : State Validator Value) :
    canCompute T F p s ↔ canComputeTranscribed F p s := by
  constructor
  · rintro ⟨a, hcomp, hag, hen⟩
    cases a with
    | propose q v =>
      simp only [Action.agent, Option.some.injEq] at hag; subst hag
      exact Or.inl ⟨hen.1, hen.2.1, hen.2.2.1⟩
    | onTimeoutPropose q =>
      simp only [Action.agent, Option.some.injEq] at hag; subst hag
      exact Or.inr <| Or.inl hen
    | onProposalNoPOL q prop =>
      simp only [Action.agent, Option.some.injEq] at hag; subst hag
      exact Or.inr <| Or.inr <| Or.inl ⟨hen.1, prop, hen.2.1, hen.2.2⟩
    | onProposalWithPOL q prop =>
      simp only [Action.agent, Option.some.injEq] at hag; subst hag
      exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hen.1, prop, hen.2.1, hen.2.2⟩
    | scheduleTimeoutPrevote q =>
      simp only [Action.agent, Option.some.injEq] at hag; subst hag
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl hen
    | onPrevoteQuorumValueFirstTime q prop =>
      simp only [Action.agent, Option.some.injEq] at hag; subst hag
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨hen.1, prop, hen.2.1, hen.2.2.1, hen.2.2.2⟩
    | onPrevoteQuorumValueLateUpdate q prop =>
      simp only [Action.agent, Option.some.injEq] at hag; subst hag
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨hen.1, hen.2.1, prop, hen.2.2.1, hen.2.2.2.1, hen.2.2.2.2⟩
    | onPrevoteQuorumNil q =>
      simp only [Action.agent, Option.some.injEq] at hag; subst hag
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl hen
    | onTimeoutPrevote q =>
      simp only [Action.agent, Option.some.injEq] at hag; subst hag
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
        <| Or.inl hen
    | scheduleTimeoutPrecommit q =>
      simp only [Action.agent, Option.some.injEq] at hag; subst hag
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
        <| Or.inl hen
    | onPrecommitQuorumValue q prop =>
      simp only [Action.agent, Option.some.injEq] at hag; subst hag
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
        <| Or.inr <| Or.inl ⟨hen.1, prop, hen.2.1, hen.2.2.1, hen.2.2.2⟩
    | onTimeoutPrecommit q =>
      simp only [Action.agent, Option.some.injEq] at hag; subst hag
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
        <| Or.inr <| Or.inr <| Or.inl hen
    | skipRound q r =>
      simp only [Action.agent, Option.some.injEq] at hag; subst hag
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
        <| Or.inr <| Or.inr <| Or.inr ⟨hen.1, r, hen.2.1, hen.2.2⟩
    | deliver _ => exact hcomp.elim
    | faultyStep _ _ _ => exact hcomp.elim
    | tick => exact hcomp.elim
  · rintro (h | h | h | h | h | h | h | h | h | h | h | h | h)
    · obtain ⟨h1, h2, h3⟩ := h
      cases hval : (s.locals p).valid.value with
      | none =>
        obtain ⟨v, hv⟩ := ctx.validNonEmpty
        exact ⟨.propose p v, trivial, rfl, h1, h2, h3, by rw [hval]; exact hv⟩
      | some w =>
        exact ⟨.propose p w, trivial, rfl, h1, h2, h3, by rw [hval]⟩
    · exact ⟨.onTimeoutPropose p, trivial, rfl, h⟩
    · obtain ⟨h1, prop, hmem, hpol⟩ := h
      exact ⟨.onProposalNoPOL p prop, trivial, rfl, h1, hmem, hpol⟩
    · obtain ⟨h1, prop, hmem, hc⟩ := h
      exact ⟨.onProposalWithPOL p prop, trivial, rfl, h1, hmem, hc⟩
    · exact ⟨.scheduleTimeoutPrevote p, trivial, rfl, h⟩
    · obtain ⟨h1, prop, hmem, hc, hd⟩ := h
      exact ⟨.onPrevoteQuorumValueFirstTime p prop, trivial, rfl, h1, hmem, hc, hd⟩
    · obtain ⟨h1, h2, prop, hmem, hc, hd⟩ := h
      exact ⟨.onPrevoteQuorumValueLateUpdate p prop, trivial, rfl, h1, h2, hmem, hc, hd⟩
    · exact ⟨.onPrevoteQuorumNil p, trivial, rfl, h⟩
    · exact ⟨.onTimeoutPrevote p, trivial, rfl, h⟩
    · exact ⟨.scheduleTimeoutPrecommit p, trivial, rfl, h⟩
    · obtain ⟨h1, prop, hmem, hc, hd⟩ := h
      exact ⟨.onPrecommitQuorumValue p prop, trivial, rfl, h1, hmem, hc, hd⟩
    · exact ⟨.onTimeoutPrecommit p, trivial, rfl, h⟩
    · obtain ⟨h1, r, hc, hd⟩ := h
      exact ⟨.skipRound p r, trivial, rfl, h1, hc, hd⟩

/-! ## Next-state relation and reachability -/

section Dynamics

variable [ctx : Context Validator Value] [DecidableEq Validator] [DecidableEq Value]

/-- This definition is the next-state relation: a legal, enabled action takes
`s` to `s'`. -/
def Next (T : Timing) (F : FaultModel Validator) (s s' : State Validator Value) : Prop :=
  ∃ a, legal F a ∧ enabled T F a s ∧ s' = effect T a s

/-- This type gives the reachable states: each initial state, and each state
that a legal, enabled action reaches from a reachable state. It has no
fairness condition. A fairness condition only removes behaviors, so it cannot
change which safety properties hold. -/
inductive Reachable (T : Timing) (F : FaultModel Validator) :
    State Validator Value → Prop where
  | init {s : State Validator Value} (h : Init T s) : Reachable T F s
  | step {s : State Validator Value} {a : Action Validator Value}
      (hs : Reachable T F s) (hl : legal F a) (he : enabled T F a s) :
      Reachable T F (effect T a s)

end Dynamics

/-! ## Safety properties -/

section Safety

variable [ctx : Context Validator Value] [DecidableEq Validator] [DecidableEq Value]

/-- This property is agreement. Two honest validators that have decided have
the same decision. -/
def Agreement (F : FaultModel Validator) (s : State Validator Value) : Prop :=
  ∀ p ∈ F.Honest, ∀ q ∈ F.Honest,
    (s.locals p).decision ≠ none → (s.locals q).decision ≠ none →
      (s.locals p).decision = (s.locals q).decision

/-- This property is validity. Each honest decision is application-valid. -/
def Validity (F : FaultModel Validator) (s : State Validator Value) : Prop :=
  ∀ p ∈ F.Honest, ∀ v, (s.locals p).decision = some v → ctx.valid v

end Safety

end TendermintLean.PartialSync
