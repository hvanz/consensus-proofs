/-
State, actions and safety properties of the `Voting` layer.

The layer is deliberately more nondeterministic than the layers below it. A
validator votes at any round without "being in" it, and any validator
proposes any value at any round. Refinement needs the abstract layer to admit
every concrete behaviour, so Agreement over this larger set of behaviours is
stronger and transfers down.
-/
import Voting.Model
import Prelude.Update

namespace TendermintLean.Voting

open TendermintLean.Abstract

variable {Validator Value : Type}

/-! ## State -/

/-- This structure holds the global state: the message pool, and the lock and
the decision of each validator.

There is no round, no step, no valid record and no proposer. A validator's
progress is read off `sent`. -/
structure State (Validator Value : Type) where
  -- This field is the pool: every broadcast proposal, prevote and precommit.
  sent : Set (Message Validator Value)
  -- This field is the locked value of each validator, with its round.
  locked : Validator → LockState Value
  -- This field is the decided value of each validator. `none` means that the
  -- validator has not decided.
  decision : Validator → Option Value

/-- This definition is the initial state: the pool is empty, and no validator
is locked or decided. -/
def Init (s : State Validator Value) : Prop :=
  s.sent = ∅ ∧ (∀ p, s.locked p = LockState.unset) ∧ (∀ p, s.decision p = none)

namespace State

/-- This definition adds the message `m` to the pool. -/
def broadcast (s : State Validator Value) (m : Message Validator Value) :
    State Validator Value :=
  { s with sent := s.sent ∪ {m} }

variable [DecidableEq Validator]

/-- This definition sets the lock record of validator `p` to `l`. -/
def setLocked (s : State Validator Value) (p : Validator)
    (l : LockState Value) : State Validator Value :=
  { s with locked := Function.update s.locked p l }

/-- This definition sets the decision of validator `p` to `v`. -/
def setDecision (s : State Validator Value) (p : Validator)
    (v : Option Value) : State Validator Value :=
  { s with decision := Function.update s.decision p v }

end State

/-! ## Actions

The 6 actions form one datatype. Each value that the next state depends on is
an action parameter, so `effect` is a function. The existential `vr` of the
proof of lock disjunct stays inside the guard, because the next state does not
depend on it. -/

/-- This datatype lists the 6 actions of the layer. -/
inductive Action (Validator Value : Type) where
  -- This constructor proposes `v` at round `r`, with the polka round `vr`. It
  -- has no agent, because the layer has no proposer.
  | propose (r : Nat) (v : Value) (vr : Option Nat)
  -- This constructor sends the prevote of `p` for nil at round `r`.
  | prevoteNil (p : Validator) (r : Nat)
  -- This constructor sends the prevote of `p` for `v` at round `r`.
  | prevoteValue (p : Validator) (r : Nat) (v : Value)
  -- This constructor sends the precommit of `p` for nil at round `r`.
  | precommitNil (p : Validator) (r : Nat)
  -- This constructor sends the precommit of `p` for `v` at round `r`, and locks
  -- `p` on `v`.
  | precommitValue (p : Validator) (r : Nat) (v : Value)
  -- This constructor makes `p` decide `v`.
  | decide (p : Validator) (v : Value)
  deriving DecidableEq, Repr

/-- This definition states who can take an action. The agent of an action must
be a validator. `propose` has no agent, so it needs no validator. -/
def legal (M : Model Validator Value) : Action Validator Value → Prop
  | .propose _ _ _ => True
  | .prevoteNil p _ | .prevoteValue p _ _ | .precommitNil p _
  | .precommitValue p _ _ | .decide p _ => p ∈ M.validators

/-- This definition gives the guard of each action.

The three disjuncts of `prevoteValue` are the lock rule:

* the validator is not locked,
* the validator is locked on the value, or
* a proof of lock for the value is at a lower round, at or above the lock
  round.

The third disjunct is there for liveness, and it is the reason that
Agreement needs the lock chain argument. -/
def enabled (M : Model Validator Value) :
    Action Validator Value → State Validator Value → Prop
  | .propose _ _ _, _ => True
  | .prevoteNil p r, s =>
      NoPrevoteAtOrAboveRound s.sent p r
      ∧ NoPrecommitAtOrAboveRound s.sent p r
  | .prevoteValue p r v, s =>
      NoPrevoteAtOrAboveRound s.sent p r
      ∧ NoPrecommitAtOrAboveRound s.sent p r
      ∧ M.valid v
      ∧ ExistsProposal s.sent v r
      ∧ ((s.locked p).round = none
         ∨ (s.locked p).value = some v
         ∨ ∃ vr, vr < r ∧ ExistsPrevoteQuorum M s.sent (some v) vr
             ∧ (s.locked p).RoundLe vr)
  | .precommitNil p r, s =>
      NoPrecommitAtOrAboveRound s.sent p r
      ∧ NoHigherRoundPrevote s.sent p r
  | .precommitValue p r v, s =>
      NoPrecommitAtOrAboveRound s.sent p r
      ∧ NoHigherRoundPrevote s.sent p r
      ∧ M.valid v
      ∧ ExistsPrevoteQuorum M s.sent (some v) r
  | .decide p v, s =>
      s.decision p = none
      ∧ M.valid v
      ∧ ∃ r, ExistsPrecommitQuorum M s.sent (some v) r

/-- This definition gives the next state of each action. An action changes
only the fields that it writes.

`precommitValue` is the one action that writes two fields: a validator locks a
value when it precommits that value. This connects the lock chain to the
precommit quorums. -/
def effect [DecidableEq Validator] :
    Action Validator Value → State Validator Value → State Validator Value
  | .propose r v vr, s => s.broadcast (proposalMsg r v vr)
  | .prevoteNil p r, s => s.broadcast (prevoteMsg p r none)
  | .prevoteValue p r v, s => s.broadcast (prevoteMsg p r (some v))
  | .precommitNil p r, s => s.broadcast (precommitMsg p r none)
  | .precommitValue p r v, s =>
      (s.broadcast (precommitMsg p r (some v))).setLocked p ⟨some v, some r⟩
  | .decide p v, s => s.setDecision p (some v)

/-! ## Next-state relation and reachability -/

section Dynamics

variable [DecidableEq Validator]

/-- This definition is one step of the layer: a legal, enabled action and its
effect. -/
def Next (M : Model Validator Value) (s s' : State Validator Value) : Prop :=
  ∃ a, legal M a ∧ enabled M a s ∧ s' = effect a s

/-- This definition gives the reachable states: each initial state, and each
state that a legal, enabled action makes from a reachable state.

A step that keeps the state adds no reachable state. Safety therefore needs no
behaviours and no temporal operators. -/
inductive Reachable (M : Model Validator Value) :
    State Validator Value → Prop where
  -- An initial state is reachable.
  | init {s : State Validator Value} (h : Init s) : Reachable M s
  -- A legal, enabled action leads to a reachable state.
  | step {s : State Validator Value} {a : Action Validator Value}
      (hs : Reachable M s) (hl : legal M a) (he : enabled M a s) :
      Reachable M (effect a s)

end Dynamics

/-! ## Safety properties -/

section Safety

variable [DecidableEq Validator]

/-- This property is Agreement: two validators that have decided agree. -/
def Agreement (M : Model Validator Value) (s : State Validator Value) : Prop :=
  ∀ p ∈ M.validators, ∀ q ∈ M.validators,
    s.decision p ≠ none → s.decision q ≠ none → s.decision p = s.decision q

/-- This property is Validity: a decided value is application-valid. -/
def Validity (M : Model Validator Value) (s : State Validator Value) : Prop :=
  ∀ p ∈ M.validators, ∀ v, s.decision p = some v → M.valid v

end Safety

end TendermintLean.Voting
