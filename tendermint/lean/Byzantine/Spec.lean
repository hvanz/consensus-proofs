/-
State, actions and safety properties of the `Byzantine` layer.

This module also holds the `simp` lemmas of the state updates.

A proposal of this layer has `sender = some p`, where `p` is the validator
that sent it. `faultyStep` sends only a message whose sender is the faulty
validator, so no proposal in the pool has `sender = none`.

The line numbers in the comments are the pseudo-code lines of Algorithm 1 of
"The latest gossip on BFT consensus".
-/
import Byzantine.Model
import Prelude.Update

namespace TendermintLean.Byzantine

variable {Validator Value : Type}

/-! ## State -/

/-- This structure is the algorithm state of one validator: its round, its
step, its lock and valid records, and its decision. -/
structure LocalState (Value : Type) where
  -- This field is the current round.
  round : Nat
  -- This field is the current step.
  step : Step
  -- This field is the locked value with its round.
  locked : LockState Value
  -- This field is the latest value seen with a polka, with its round.
  valid : LockState Value
  -- This field is the decided value. `none` means that the validator has not
  -- decided.
  decision : Option Value
  deriving DecidableEq, Repr

/-- This definition is the initial local state: round 0, step propose,
unlocked, undecided. -/
def LocalState.init : LocalState Value :=
  { round := 0, step := .propose, locked := .unset, valid := .unset,
    decision := none }

/-- This structure is the global state: the algorithm state of each
validator, and the pool of broadcast messages.

`locals` is total on `Validator`. A faulty validator has an entry, which keeps
its initial value for ever, and no action and no property reads it. -/
structure State (Validator Value : Type) where
  -- This field is the algorithm state of each validator.
  locals : Validator → LocalState Value
  -- This field is the pool: every broadcast message, honest and faulty.
  sent : Set (Message Validator Value)

/-- This definition is the initial state: each validator has the initial
local state, and the pool is empty. -/
def Init (s : State Validator Value) : Prop :=
  (∀ p, s.locals p = LocalState.init) ∧ s.sent = ∅

namespace State

/-- Add the message `m` to the pool, and keep every local state. -/
def broadcast (s : State Validator Value) (m : Message Validator Value) :
    State Validator Value :=
  { s with sent := s.sent ∪ {m} }

@[simp] theorem broadcast_locals (s : State Validator Value)
    (m : Message Validator Value) : (s.broadcast m).locals = s.locals := rfl

@[simp] theorem broadcast_sent (s : State Validator Value)
    (m : Message Validator Value) :
    (s.broadcast m).sent = s.sent ∪ {m} := rfl

variable [DecidableEq Validator]

/-- Replace the local state of one validator. -/
def setLocal (s : State Validator Value) (p : Validator)
    (l : LocalState Value) : State Validator Value :=
  { s with locals := Function.update s.locals p l }

/-- Set the step of one validator, and keep the other fields of its local
state. -/
def setStep (s : State Validator Value) (p : Validator) (st : Step) :
    State Validator Value :=
  s.setLocal p { s.locals p with step := st }

@[simp] theorem setLocal_sent (s : State Validator Value) (p : Validator)
    (l : LocalState Value) : (s.setLocal p l).sent = s.sent := rfl

@[simp] theorem setLocal_locals_apply (s : State Validator Value)
    (p q : Validator) (l : LocalState Value) :
    (s.setLocal p l).locals q = if q = p then l else s.locals q := by
  simp [State.setLocal, Function.update_apply]

@[simp] theorem setStep_sent (s : State Validator Value) (p : Validator)
    (st : Step) : (s.setStep p st).sent = s.sent := rfl

end State

/-! ## Actions

This section defines the 12 actions as one datatype. An action parameter holds
each choice that the next state depends on. They are the proposed value of
`propose`, the proposal of the four proposal actions, the target round of
`skipRound` and the injected message of `faultyStep`. Each action is then
deterministic, so `effect` is a function. -/

/-- This type lists the 12 actions of the layer. The first 11 are the honest
actions, which are the `Operational` actions unchanged. `faultyStep` is the
one added action. -/
inductive Action (Validator Value : Type) where
  -- The proposer of the round proposes the value `v`, lines 14 to 19.
  | propose (p : Validator) (v : Value)
  -- The validator prevotes nil at the propose step, lines 57 to 60.
  | prevoteNil (p : Validator)
  -- The validator prevotes on a proposal with no proof of lock round, lines 22
  -- to 27.
  | onProposalNoPOL (p : Validator) (prop : Proposal Validator Value)
  -- The validator prevotes on a proposal with a proof of lock round, lines 28
  -- to 33.
  | onProposalWithPOL (p : Validator) (prop : Proposal Validator Value)
  -- On a polka for the proposal, the validator at the prevote step locks the
  -- value, sets its valid record and precommits the value, lines 36 to 43.
  | onPrevoteQuorumValueFirstTime (p : Validator)
      (prop : Proposal Validator Value)
  -- On a polka for the proposal, a validator after the prevote step sets only
  -- its valid record, lines 36 to 43.
  | onPrevoteQuorumValueLateUpdate (p : Validator)
      (prop : Proposal Validator Value)
  -- On a nil polka, the validator precommits nil, lines 44 to 46.
  | onPrevoteQuorumNil (p : Validator)
  -- The validator precommits nil at the prevote step, lines 61 to 64.
  | precommitNil (p : Validator)
  -- On a commit for the proposal, the validator decides its value, lines 49 to
  -- 54.
  | onPrecommitQuorumValue (p : Validator) (prop : Proposal Validator Value)
  -- The validator moves to the next round, lines 65 to 67.
  | advanceRound (p : Validator)
  -- The validator skips to a higher round `r`, at which a weak quorum has sent
  -- messages, lines 55 to 56.
  | skipRound (p : Validator) (r : Nat)
  -- A faulty validator injects the message `m` into the pool.
  | faultyStep (p : Validator) (m : Message Validator Value)
  deriving DecidableEq, Repr

/-- This function gives the validator that takes the action. -/
def Action.agent : Action Validator Value → Validator
  | .propose p _ | .prevoteNil p | .onProposalNoPOL p _
  | .onProposalWithPOL p _ | .onPrevoteQuorumValueFirstTime p _
  | .onPrevoteQuorumValueLateUpdate p _ | .onPrevoteQuorumNil p
  | .precommitNil p | .onPrecommitQuorumValue p _ | .advanceRound p
  | .skipRound p _ | .faultyStep p _ => p

/-- This definition states which validator may take the action: an honest
validator for the 11 honest actions, and a faulty validator for `faultyStep`.

Keeping this condition out of `enabled` leaves the honest guards free of the
fault model, so the all-honest operational layer can reuse them unchanged. -/
def legal (F : FaultModel Validator) (a : Action Validator Value) : Prop :=
  match a with
  | .faultyStep p _ => p ∈ F.faulty
  | a => a.agent ∉ F.faulty

/-! ### The prevote value

The two proposal actions compute the value that they prevote with these two
rules. The rules differ in the lock comparison only. -/

/-- This definition gives the prevote of `onProposalNoPOL`, lines 22 to 27.

The validator prevotes the value if the value is valid, and the validator is
unlocked or locked on the same value. Otherwise it prevotes nil. -/
def voteForFresh [DecidableEq Value] (valid : Value → Bool)
    (l : LocalState Value) (v : Value) : Option Value :=
  if valid v ∧ (l.locked.round = none ∨ l.locked.value = some v) then
    some v
  else
    none

/-- This definition gives the prevote of `onProposalWithPOL`, lines 28 to 33.

The validator prevotes the value if the value is valid, and the validator is
locked at or below the proof of lock round `vr`, or locked on the same value.
Otherwise it prevotes nil. `RoundLe` holds of an unset lock, so an unlocked
validator prevotes a valid value. -/
def voteForPOL [DecidableEq Value] (valid : Value → Bool)
    (l : LocalState Value) (v : Value) (vr : Nat) : Option Value :=
  if valid v ∧ (l.locked.RoundLe vr ∨ l.locked.value = some v) then
    some v
  else
    none

/-! ### Guards -/

/-- This definition gives the guard of each action.

Two conditions have the same form as in `Operational.enabled`. A proof of lock
round below the current round is `∃ vr ∈ prop.polRound, vr < round`. The
condition that the valid round is below the current round is `RoundLt`, which
holds of the unset record. -/
def enabled [ctx : Context Validator Value] (F : FaultModel Validator) :
    Action Validator Value → State Validator Value → Prop
  | .propose p v, s =>
      (s.locals p).step = .propose
      ∧ ctx.proposer (s.locals p).round = p
      ∧ (¬ ∃ m ∈ proposalsAt s.sent (s.locals p).round, m.sender = some p)
      ∧ (match (s.locals p).valid.value with
         | some w => v = w
         | none => ctx.valid v)
  | .prevoteNil p, s =>
      (s.locals p).step = .propose
  | .onProposalNoPOL p prop, s =>
      (s.locals p).step = .propose
      ∧ prop ∈ proposalsFromProposerAt s.sent (s.locals p).round
      ∧ prop.polRound = none
  | .onProposalWithPOL p prop, s =>
      (s.locals p).step = .propose
      ∧ prop ∈ proposalsFromProposerAt s.sent (s.locals p).round
      ∧ ∃ vr ∈ prop.polRound, vr < (s.locals p).round
          ∧ ExistsPrevoteQuorum F s.sent (some prop.value) vr
  | .onPrevoteQuorumValueFirstTime p prop, s =>
      (s.locals p).step = .prevote
      ∧ prop ∈ proposalsFromProposerAt s.sent (s.locals p).round
      ∧ ExistsPrevoteQuorum F s.sent (some prop.value) (s.locals p).round
      ∧ ctx.valid prop.value
  | .onPrevoteQuorumValueLateUpdate p prop, s =>
      ((s.locals p).step = .precommit ∨ (s.locals p).step = .decided)
      ∧ (s.locals p).valid.RoundLt (s.locals p).round
      ∧ prop ∈ proposalsFromProposerAt s.sent (s.locals p).round
      ∧ ExistsPrevoteQuorum F s.sent (some prop.value) (s.locals p).round
      ∧ ctx.valid prop.value
  | .onPrevoteQuorumNil p, s =>
      (s.locals p).step = .prevote
      ∧ ExistsPrevoteQuorum F s.sent none (s.locals p).round
  | .precommitNil p, s =>
      (s.locals p).step = .prevote
  | .onPrecommitQuorumValue p prop, s =>
      (s.locals p).decision = none
      ∧ prop ∈ proposalsFromProposerAt s.sent prop.round
      ∧ ExistsPrecommitQuorum F s.sent (some prop.value) prop.round
      ∧ ctx.valid prop.value
  | .advanceRound p, s =>
      (s.locals p).step ≠ .decided
  | .skipRound p r, s =>
      (s.locals p).step ≠ .decided
      ∧ ExistsWeakQuorumAt F s.sent r
      ∧ r > (s.locals p).round
  | .faultyStep p m, _ =>
      m.sender = some p

/-! ### Effects -/

/-- This function gives the next state of each action. An action changes only
the fields that it names, so the other fields keep their values by
construction. -/
def effect [ctx : Context Validator Value] [DecidableEq Validator]
    [DecidableEq Value] :
    Action Validator Value → State Validator Value → State Validator Value
  | .propose p v, s =>
      s.broadcast
        (proposalMsg p (s.locals p).round v (s.locals p).valid.round)
  | .prevoteNil p, s =>
      (s.broadcast (prevoteMsg p (s.locals p).round none)).setStep p .prevote
  | .onProposalNoPOL p prop, s =>
      (s.broadcast
          (prevoteMsg p (s.locals p).round
            (voteForFresh ctx.valid (s.locals p) prop.value))).setStep p .prevote
  | .onProposalWithPOL p prop, s =>
      (s.broadcast
          (prevoteMsg p (s.locals p).round
            (voteForPOL ctx.valid (s.locals p) prop.value
              (prop.polRound.getD 0)))).setStep p .prevote
  | .onPrevoteQuorumValueFirstTime p prop, s =>
      (s.broadcast
          (precommitMsg p (s.locals p).round (some prop.value))).setLocal p
        { s.locals p with
          step := .precommit,
          locked := ⟨some prop.value, some (s.locals p).round⟩,
          valid := ⟨some prop.value, some (s.locals p).round⟩ }
  | .onPrevoteQuorumValueLateUpdate p prop, s =>
      s.setLocal p
        { s.locals p with
          valid := ⟨some prop.value, some (s.locals p).round⟩ }
  | .onPrevoteQuorumNil p, s =>
      (s.broadcast (precommitMsg p (s.locals p).round none)).setStep p
        .precommit
  | .precommitNil p, s =>
      (s.broadcast (precommitMsg p (s.locals p).round none)).setStep p
        .precommit
  | .onPrecommitQuorumValue p prop, s =>
      s.setLocal p
        { s.locals p with decision := some prop.value, step := .decided }
  | .advanceRound p, s =>
      s.setLocal p
        { s.locals p with round := (s.locals p).round + 1, step := .propose }
  | .skipRound p r, s =>
      s.setLocal p { s.locals p with round := r, step := .propose }
  | .faultyStep _ m, s =>
      s.broadcast m

/-! ## Next-state relation and reachability -/

section Dynamics

variable [ctx : Context Validator Value] [DecidableEq Validator]
  [DecidableEq Value]

/-- This definition is the next-state relation: a legal, enabled action takes
`s` to `s'`. -/
def Next (F : FaultModel Validator) (s s' : State Validator Value) : Prop :=
  ∃ a, legal F a ∧ enabled F a s ∧ s' = effect a s

/-- This definition gives the reachable states: the initial states, and each
state that a sequence of legal, enabled actions reaches from one of them.

A step that keeps the state adds no reachable state. Safety therefore needs no
behaviors and no temporal operators. -/
inductive Reachable (F : FaultModel Validator) :
    State Validator Value → Prop where
  -- An initial state is reachable.
  | init {s : State Validator Value} (h : Init s) : Reachable F s
  -- A legal, enabled action leads to a reachable state.
  | step {s : State Validator Value} {a : Action Validator Value}
      (hs : Reachable F s) (hl : legal F a) (he : enabled F a s) :
      Reachable F (effect a s)

end Dynamics

/-! ## Safety properties

The two properties are scoped to the honest validators, the only ones whose
decision is meaningful. -/

section Safety

variable [ctx : Context Validator Value] [DecidableEq Validator]
  [DecidableEq Value]

/-- This definition is the Agreement property: two honest validators that have
decided agree. -/
def Agreement (F : FaultModel Validator) (s : State Validator Value) : Prop :=
  ∀ p ∈ F.Honest, ∀ q ∈ F.Honest,
    (s.locals p).decision ≠ none → (s.locals q).decision ≠ none →
      (s.locals p).decision = (s.locals q).decision

/-- This definition is the Validity property: an honest decision is
application-valid. -/
def Validity (F : FaultModel Validator) (s : State Validator Value) : Prop :=
  ∀ p ∈ F.Honest, ∀ v, (s.locals p).decision = some v → ctx.valid v

/-- This definition lists the two statements to prove, in reachability form.
`Refinement/ByzantineAgreement.lean` proves `Agreement` by refinement onto
the `Operational` layer. `Validity` is not proved. -/
def SafetyGoals (F : FaultModel Validator) : Prop :=
  (∀ s : State Validator Value, Reachable F s → Agreement F s)
  ∧ (∀ s : State Validator Value, Reachable F s → Validity F s)

end Safety

end TendermintLean.Byzantine
