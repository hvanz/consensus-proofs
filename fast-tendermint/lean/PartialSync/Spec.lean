/-
The timed specification of Algorithm 1, under partial synchrony.

This specification adds a clock, timers, received sets and delivery deadlines
to the asynchronous specification. The model of time and messages is the
model of the timed Tendermint specification.

Each action matches Algorithm 1, one to one. A correct action reads the
messages in `rcvd p`, and never `sent`. Each quorum counts distinct senders in
`rcvd p`. No action adds a guard, an atomic step or a priority that the
pseudo-code does not have.

The timed actions have the prefix `t`, because the asynchronous specification
already has the names of the actions.
-/
import Async.Spec

namespace FastTendermintLean.PartialSync

open Classical

variable {P V : Type}

/-- The constants of time. `Delta` is the bound on the message delay after
`GST`, the Δ of the paper. -/
structure Timing where
  Delta : Nat
  GST : Nat
  T0Propose : Nat
  T0Precommit : Nat
  TDeltaPropose : Nat
  TDeltaPrecommit : Nat
  deltaPos : 0 < Delta
  t0ProposePos : 0 < T0Propose
  t0PrecommitPos : 0 < T0Precommit
  tDeltaProposePos : 0 < TDeltaPropose
  tDeltaPrecommitPos : 0 < TDeltaPrecommit

/-- `timeoutPropose(r)`. -/
def Timing.TimeoutPropose (T : Timing) (r : Nat) : Nat := T.T0Propose + r * T.TDeltaPropose

/-- `timeoutPrecommit(r)`. -/
def Timing.TimeoutPrecommit (T : Timing) (r : Nat) : Nat :=
  T.T0Precommit + r * T.TDeltaPrecommit

/-- The value of a timer that is not set. -/
def OFF : Int := -1

/-- The state.

`sent` holds the messages that are available to the correct processes. A
message of a correct sender is available when it is sent. A message of a
faulty sender is available at its first receipt by a correct process.

Each process has one propose timer. L43 ignores an expiry for a round that is
not `round_p`, so the start of a round replaces the timer of the old round.
Each process has a precommit timer for each round, because L34 can schedule
the timer of each round `r ≥ round_p`. `pc p r` gives its state, and
`pcDeadline p r` gives its deadline when it is `on`.

The time variables of a faulty process are not used. -/
structure State (P V : Type) extends toAsync : Async.State P V where
  /-- The global clock. Only `tick` changes it. -/
  now : Nat
  /-- The time when a message became available. Only its values on `sent`
  are used. -/
  sentTime : Msg P V → Nat
  /-- The messages that a process received. -/
  rcvd : P → Set (Msg P V)
  /-- The deadline of the timer of L17, or `OFF`. -/
  proposeTimer : P → Int
  /-- The deadline of the timeout of `WaitForValid` of L10, or `OFF`. -/
  waitTimer : P → Int
  /-- The deadline of the timer of L35. -/
  pcDeadline : P → Nat → Nat
  /-- The time when a process entered a round, or `OFF`. This is a history
  variable. -/
  enteredAt : P → Nat → Int

variable (M : Model P V) (T : Timing)

/-- The process `p` has a proposal of round `r` in the set `E`. -/
def ProposedAmong (E : Set (Msg P V)) (p : P) (r : Nat) : Prop :=
  ∃ v vr, Msg.proposal p r v vr ∈ E

/-- The deadline of the delivery of `m` to each correct process. -/
def DeliveryDeadline (s : State P V) (m : Msg P V) : Nat :=
  (if s.sentTime m ≥ T.GST then s.sentTime m else T.GST) + T.Delta

/-- The messages that can be delivered to `p` now. -/
def Available (s : State P V) (p : P) : Set (Msg P V) :=
  fun m => m ∈ s.sent ∧ m ∉ s.rcvd p ∧ s.now ≥ s.sentTime m

/-- A correct process has not received the message `m` yet. -/
def Pending (s : State P V) (q : P) (m : Msg P V) : Prop :=
  M.Correct q ∧ m ∈ s.sent ∧ m ∉ s.rcvd q

/-- A correct action of `p` can change the state. There is one disjunct for
each correct action. Each disjunct is the guard of the action, and the
condition that the step changes the state. Only `tDecision` can leave the
state unchanged, when `decision_p` is already `v`. -/
def CanCompute (s : State P V) (p : P) : Prop :=
  (¬ ProposedAmong (s.rcvd p) p (s.round p)                              -- tPropose
    ∧ M.proposer (s.round p) = p
    ∧ (s.round p = 0 ∨ (s.valid p).round ≥ (s.round p : Int) - 1
        ∨ (s.now : Int) ≥ s.waitTimer p))
  ∨ (M.proposer (s.round p) = p                                          -- tWaitForValidStep
    ∧ 0 < s.round p
    ∧ ¬ ProposedAmong (s.rcvd p) p (s.round p)
    ∧ (s.now : Int) < s.waitTimer p
    ∧ (s.valid p).round < (s.round p : Int) - 1
    ∧ ∃ (r : Nat) (v : V), r < s.round p ∧ (r : Int) > (s.valid p).round
        ∧ M.SmallIn (s.rcvd p) r (some v))
  ∨ (s.step p = .propose                                                 -- tFreshProposal
    ∧ ∃ v, Spec.ProposalFromProposer M (s.round p) v (-1) ∈ s.rcvd p)
  ∨ (s.step p = .propose                                                 -- tReProposal
    ∧ ∃ (v : V) (vr : Nat), Spec.ProposalFromProposer M (s.round p) v vr ∈ s.rcvd p
        ∧ vr < s.round p ∧ M.SmallIn (s.rcvd p) vr (some v))
  ∨ ((s.round p : Int) > (s.valid p).round                               -- tObservation
    ∧ ∃ v, M.SmallIn (s.rcvd p) (s.round p) (some v))
  ∨ (∃ r, s.pc p r = .off ∧ r ≥ s.round p                                -- tQuorumAny
    ∧ M.LargeAnyIn (Async.PrecommitsOf (s.rcvd p) r) r)
  ∨ (∃ v, s.decision p ≠ some v                                          -- tDecision
    ∧ (∃ r, Spec.ProposalFromProposer M r v (-1) ∈ s.rcvd p)
    ∧ (∃ rp, M.LargeIn (s.rcvd p) rp (some v)))
  ∨ (s.proposeTimer p ≠ OFF ∧ (s.now : Int) ≥ s.proposeTimer p)          -- tOnTimeoutPropose
  ∨ (∃ r, s.pc p r = .on ∧ s.now ≥ s.pcDeadline p r)                     -- tOnTimeoutPrecommit

/-- An event depends on time: a message is not delivered, or a timer that is
set has not expired. -/
def TickUseful (s : State P V) : Prop :=
  (∃ q m, Pending M s q m)
  ∨ ∃ p, M.Correct p
      ∧ ((s.proposeTimer p ≠ OFF ∧ (s.now : Int) < s.proposeTimer p)
        ∨ (s.waitTimer p ≠ OFF ∧ (s.now : Int) < s.waitTimer p)
        ∨ ∃ r, s.pc p r = .on ∧ s.now < s.pcDeadline p r)

/-- The initial state is the state after `StartRound(0)`. The proposer of
round 0 does not wait (L9). Each other process has the propose timer of
round 0 (L17). -/
def Init (s : State P V) : Prop :=
  Async.Init s.toAsync
  ∧ s.now = 0
  ∧ (∀ m, s.sentTime m = 0)
  ∧ (∀ p, M.Correct p → s.rcvd p = ∅)
  ∧ (∀ p, M.Correct p →
      s.proposeTimer p = if M.proposer 0 = p then OFF else (T.TimeoutPropose 0 : Int))
  ∧ (∀ p, M.Correct p → s.waitTimer p = OFF)
  ∧ (∀ p r, M.Correct p → s.pcDeadline p r = 0)
  ∧ (∀ p r, M.Correct p → s.enteredAt p r = if r = 0 then 0 else OFF)

/-- The actions. A parameter of a constructor is a choice of the action. -/
inductive Action (P V : Type) where
  /-- L8, L9 and L11 to L15, with the proposed value `v`. -/
  | tPropose (p : P) (v : V)
  /-- L39 to L41, with the pair `(r, v)` of L41. -/
  | tWaitForValidStep (p : P) (r : Nat) (v : V)
  /-- L18 to L23, on a proposal of the value `v`. -/
  | tFreshProposal (p : P) (v : V)
  /-- L24 to L31, on a proposal of `v` with the valid round `vr`. -/
  | tReProposal (p : P) (v : V) (vr : Nat)
  /-- L32 and L33, for the value `v`. -/
  | tObservation (p : P) (v : V)
  /-- L34 and L35, for round `r`. -/
  | tQuorumAny (p : P) (r : Nat)
  /-- L36 and L37, for the value `v`. -/
  | tDecision (p : P) (v : V)
  /-- L42 to L45. -/
  | tOnTimeoutPropose (p : P)
  /-- L46 to L50, for the timer of round `r`. `w` is the value of L49, or
  `none` if L48 or L47 is false. -/
  | tOnTimeoutPrecommit (p : P) (r : Nat) (w : Option V)
  /-- The first receipt of the message `m` of the faulty process `p`, by the
  correct process `c` (Sec 2). -/
  | tFaultyStep (p : P) (m : Msg P V) (c : P)
  /-- The delivery of the available messages to `p`. -/
  | deliver (p : P)
  /-- The clock advances by one. -/
  | tick

/-- The enabling condition of an action. -/
def enabled : Action P V → State P V → Prop
  | .tPropose p v, s =>
      M.Correct p
      ∧ ¬ ProposedAmong (s.rcvd p) p (s.round p)                -- L5 runs once
      ∧ M.proposer (s.round p) = p                              -- L8
      ∧ (s.round p = 0                                          -- L9
        ∨ (s.valid p).round ≥ (s.round p : Int) - 1             -- L39: the while test is false
        ∨ (s.now : Int) ≥ s.waitTimer p)                        -- L39: timeout.elapsed()
      ∧ ((s.valid p).value = none → M.validate v)               -- L11, L12
      ∧ (∀ w, (s.valid p).value = some w → v = w)               -- L13, L14
  | .tWaitForValidStep p r v, s =>
      M.Correct p
      ∧ M.proposer (s.round p) = p                              -- L8
      ∧ 0 < s.round p                                           -- L9
      ∧ ¬ ProposedAmong (s.rcvd p) p (s.round p)                -- L5 runs once
      ∧ (s.now : Int) < s.waitTimer p                           -- L39: not timeout.elapsed()
      ∧ (s.valid p).round < (s.round p : Int) - 1               -- L39: while
      ∧ r < s.round p                                           -- L40: round_p > r
      ∧ (r : Int) > (s.valid p).round                           -- L40: r > valid_p.round
      ∧ M.SmallIn (s.rcvd p) r (some v)                         -- L40
  | .tFreshProposal p v, s =>
      M.Correct p
      ∧ s.step p = .propose                                     -- L18: while
      ∧ Spec.ProposalFromProposer M (s.round p) v (-1) ∈ s.rcvd p   -- L18: upon
  | .tReProposal p v vr, s =>
      M.Correct p
      ∧ s.step p = .propose                                     -- L24: while
      ∧ Spec.ProposalFromProposer M (s.round p) v vr ∈ s.rcvd p -- L24: upon
      ∧ vr < s.round p                                          -- L24: with
      ∧ M.SmallIn (s.rcvd p) vr (some v)                        -- L24
  | .tObservation p v, s =>
      M.Correct p
      ∧ (s.round p : Int) > (s.valid p).round                   -- L32: with
      ∧ M.SmallIn (s.rcvd p) (s.round p) (some v)               -- L32: upon
  | .tQuorumAny p r, s =>
      M.Correct p
      ∧ s.pc p r = .off                                         -- L34: for the first time
      ∧ r ≥ s.round p                                           -- L34: with
      ∧ M.LargeAnyIn (Async.PrecommitsOf (s.rcvd p) r) r        -- L34
  | .tDecision p v, s =>
      M.Correct p
      ∧ (∃ r, Spec.ProposalFromProposer M r v (-1) ∈ s.rcvd p)  -- L36
      ∧ (∃ rp, M.LargeIn (s.rcvd p) rp (some v))                -- L36
  | .tOnTimeoutPropose p, s =>
      M.Correct p
      ∧ s.proposeTimer p ≠ OFF                                  -- L17: scheduled
      ∧ (s.now : Int) ≥ s.proposeTimer p                        -- L42: the timer expires
  | .tOnTimeoutPrecommit p r w, s =>
      M.Correct p
      ∧ s.pc p r = .on                                          -- L35: scheduled
      ∧ s.now ≥ s.pcDeadline p r                                -- L46: the timer expires
      ∧ (Async.TimeoutTest s.toAsync p r →                      -- L47
          (Async.LearnsAtIn M (Async.PrecommitsOf (s.rcvd p) r) s.toAsync p r →   -- L48
            ∃ v, w = some v ∧ M.SmallIn (Async.PrecommitsOf (s.rcvd p) r) r (some v))
          ∧ (¬ Async.LearnsAtIn M (Async.PrecommitsOf (s.rcvd p) r) s.toAsync p r → w = none))
      ∧ (¬ Async.TimeoutTest s.toAsync p r → w = none)
  | .tFaultyStep p m c, s =>
      M.faulty p ∧ m.sender = p ∧ m.WellFormed                  -- Sec 2: PKI
      ∧ m ∉ s.sent
      ∧ M.Correct c
  | .deliver p, s =>
      M.Correct p ∧ ∃ m, m ∈ Available s p
  | .tick, s =>
      TickUseful M s
      ∧ (∀ p, M.Correct p → ¬ CanCompute M s p)                 -- maximal progress
      ∧ (∀ q m, Pending M s q m → s.now < DeliveryDeadline T s m)

variable [DecidableEq P]

/-- The broadcast of L15, L20, L22, L28, L30 and L44. A broadcast also
delivers the message to the sender (Sec 3). A new message gets the send time
`now`. -/
noncomputable def broadcast (s : State P V) (p : P) (m : Msg P V) : State P V :=
  { s with
    sent := s.sent ∪ {m}
    sentTime := fun x => if x ∈ s.sent then s.sentTime x else s.now
    rcvd := Function.update s.rcvd p (s.rcvd p ∪ {m}) }

/-- L6 to L10, L16 and L17 of `StartRound(r)`, which L50 calls. L11 to L15
are in `tPropose`, and L39 to L41 are in `tWaitForValidStep`. L50 calls it
with `r ≥ 1`, so the test of L9 is true. L10 only sets the deadline of the
wait. -/
noncomputable def startRound (s : State P V) (p : P) (r : Nat) : State P V :=
  { s with
    round := Function.update s.round p r                                  -- L6
    step := Function.update s.step p .propose                             -- L7
    enteredAt := Function.update s.enteredAt p (Function.update (s.enteredAt p) r s.now)
    waitTimer := Function.update s.waitTimer p                            -- L9, L10
      (if M.proposer r = p then (s.now + T.TimeoutPrecommit r : Nat) else OFF)
    proposeTimer := Function.update s.proposeTimer p                      -- L16, L17
      (if M.proposer r = p then OFF else (s.now + T.TimeoutPropose r : Nat)) }

/-- The state after an action. -/
noncomputable def effect : Action P V → State P V → State P V
  | .tPropose p v, s =>
      { broadcast s p (Msg.proposal p (s.round p) v (s.valid p).round) with   -- L15
        waitTimer := Function.update s.waitTimer p OFF }                      -- the wait stops
  | .tWaitForValidStep p r v, s =>
      { s with valid := Function.update s.valid p ⟨r, some v⟩ }               -- L41
  | .tFreshProposal p v, s =>
      { broadcast s p (Msg.precommit p (s.round p)
          (Spec.freshPayload M s.toState p v)) with                           -- L20, L22
        step := Function.update s.step p .precommit }                         -- L23
  | .tReProposal p v vr, s =>
      if Spec.ReAccepts s.toState p v vr then                                 -- L25
        { broadcast s p (Msg.precommit p (s.round p) (some v)) with           -- L28
          valid := if (s.valid p).round ≤ vr                                  -- L26
                   then Function.update s.valid p ⟨vr, some v⟩                -- L27
                   else s.valid
          step := Function.update s.step p .precommit }                       -- L31
      else
        { broadcast s p (Msg.precommit p (s.round p) none) with               -- L30
          step := Function.update s.step p .precommit }                       -- L31
  | .tObservation p v, s =>
      { s with valid := Function.update s.valid p ⟨s.round p, some v⟩ }       -- L33
  | .tQuorumAny p r, s =>
      { s with
        pc := Async.setPc s.pc p r .on                                        -- L35
        pcDeadline := Function.update s.pcDeadline p
          (Function.update (s.pcDeadline p) r (s.now + T.TimeoutPrecommit r)) }
  | .tDecision p v, s =>
      { s with decision := Function.update s.decision p (some v) }            -- L37
  | .tOnTimeoutPropose p, s =>
      if s.step p = .propose then                                             -- L43
        { broadcast s p (Msg.precommit p (s.round p) none) with               -- L44
          step := Function.update s.step p .precommit                         -- L45
          proposeTimer := Function.update s.proposeTimer p OFF }
      else
        { s with proposeTimer := Function.update s.proposeTimer p OFF }
  | .tOnTimeoutPrecommit p r w, s =>
      if Async.TimeoutTest s.toAsync p r then                                 -- L47
        startRound M T                                                        -- L50
          { s with
            valid := match w with                                             -- L48, L49
                     | some v => Function.update s.valid p ⟨r, some v⟩
                     | none => s.valid
            pc := Async.setPc s.pc p r .done }
          p (r + 1)
      else
        { s with pc := Async.setPc s.pc p r .done }
  | .tFaultyStep _ m c, s =>
      { s with
        sent := s.sent ∪ {m}
        sentTime := fun x => if x ∈ s.sent then s.sentTime x else s.now
        rcvd := Function.update s.rcvd c (s.rcvd c ∪ {m}) }
  | .deliver p, s =>
      { s with rcvd := Function.update s.rcvd p (s.rcvd p ∪ Available s p) }
  | .tick, s =>
      { s with now := s.now + 1 }

/-- The next-state relation. -/
def Next (s s' : State P V) : Prop :=
  ∃ a, enabled M T a s ∧ s' = effect M T a s

/-- The reachable states. -/
inductive Reachable : State P V → Prop where
  | init {s} : Init M T s → Reachable s
  | step {s s'} : Reachable s → Next M T s s' → Reachable s'

/-- Each correct process proposes in a round after each round. -/
def EveryCorrectProposesAgain : Prop :=
  ∀ p, M.Correct p → ∀ rMin : Nat, ∃ r, r > rMin ∧ M.proposer r = p

/-- The conditions of the termination theorem. -/
def TerminationConditions : Prop :=
  EveryCorrectProposesAgain M ∧ T.TDeltaPropose > T.TDeltaPrecommit

end FastTendermintLean.PartialSync
