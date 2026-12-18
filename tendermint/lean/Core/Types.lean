/-
The types that every layer of the refinement chain shares: the step, the two
vote kinds, the lock record and the message language.

`Voting` and `Operational` hold proposals with `sender = none`, because these
layers do not record who sent a proposal. `Byzantine` and each layer that
refines it hold proposals with `sender = some p`. Two functions build the two
kinds: `Abstract.proposalMsg`, in `Voting/Model.lean`, and
`Byzantine.proposalMsg`, at the end of this file.

Rounds have one encoding at every layer.

* A round that always exists is a `Nat`. `polkaDescent` is a course-of-values
  induction on the polka round, and `Nat.strongRecOn` applies with no measure.
* A round that can be absent is an `Option Nat`, for `polRound` and for the
  round of a lock record. `none` stands for no round, so the proofs do no
  arithmetic on a special round value.
-/
import Prelude.Set

namespace TendermintLean

/-- This type is the step of a validator within a round. -/
inductive Step where
  | propose
  | prevote
  | precommit
  | decided
  deriving DecidableEq, Repr, Inhabited

/-- This type lists the two kinds of vote: a prevote and a precommit. -/
inductive VoteKind where
  | prevote
  | precommit
  deriving DecidableEq, Repr, Inhabited

variable {Validator Value : Type}

/-- This structure is a lock record: a value, and the round at which the
validator set it. The locked value and the valid value of a validator are lock
records.

The unset record is `⟨none, none⟩`. -/
structure LockState (Value : Type) where
  -- This field is the value. `none` means that no value is set.
  value : Option Value
  -- This field is the round. `none` means that no round is set.
  round : Option Nat
  deriving DecidableEq, Repr

namespace LockState

/-- This definition is the unset record: no value and no round. -/
def unset : LockState Value := ⟨none, none⟩

/-- The round of the record is at most `r`. The predicate also holds when the
round is unset. -/
def RoundLe (l : LockState Value) (r : Nat) : Prop := ∀ lr ∈ l.round, lr ≤ r

/-- The round of the record is at least `r`. The predicate fails when the
round is unset. -/
def RoundGe (l : LockState Value) (r : Nat) : Prop := ∃ lr ∈ l.round, r ≤ lr

/-- The round of the record is below `r`. The predicate also holds when the
round is unset. -/
def RoundLt (l : LockState Value) (r : Nat) : Prop := ∀ lr ∈ l.round, lr < r

/-- `RoundLe` is decidable, so the prevote value of `onProposalWithPOL` is
computable. -/
instance instDecidableRoundLe (l : LockState Value) (r : Nat) :
    Decidable (l.RoundLe r) :=
  decidable_of_iff (l.round.all (fun lr => decide (lr ≤ r)) = true) (by
    cases h : l.round <;> simp [LockState.RoundLe, h])

end LockState

/-- This structure is a proposal message, with an optional sender.

A proposal of `Voting` and `Operational` has `sender = none`, because these
layers do not record who sent a proposal. A proposal of `Byzantine` and of each
layer that refines it has `sender = some p`, where `p` is the validator that
sent it. That validator can be faulty. -/
structure Proposal (Validator Value : Type) where
  -- This field is the proposer. `none` means that the layer names no proposer.
  sender : Option Validator
  -- This field is the round of the proposal.
  round : Nat
  -- This field is the proposed value.
  value : Value
  -- This field is the round of the polka that the proposal cites, `vr` in the
  -- paper. `none` means that the proposal cites no polka.
  polRound : Option Nat
  deriving DecidableEq, Repr

/-- This structure is a vote: a prevote or a precommit. The two kinds differ
in the field `kind` only. -/
structure Vote (Validator Value : Type) where
  -- This field records which of the two vote types this is.
  kind : VoteKind
  -- This field is the validator that sent the vote.
  sender : Validator
  -- This field is the round of the vote.
  round : Nat
  -- This field is the value that the vote is for. `none` is a vote for nil.
  valueID : Option Value
  deriving DecidableEq, Repr

/-- This type is the message language: a message is a proposal or a vote. -/
inductive Message (Validator Value : Type) where
  -- This constructor is a proposal.
  | prop (p : Proposal Validator Value)
  -- This constructor is a prevote or a precommit.
  | vote (v : Vote Validator Value)
  deriving DecidableEq, Repr

namespace Message

/-- This function gives the sender of a message. A vote always has one. A
proposal of `Voting` and `Operational` has none. -/
def sender : Message Validator Value → Option Validator
  | .prop p => p.sender
  | .vote v => some v.sender

/-- This function gives the round of a message, for a proposal and for a
vote. -/
def round : Message Validator Value → Nat
  | .prop p => p.round
  | .vote v => v.round

end Message

/-- This definition builds the prevote of `p` at round `r` for `v`. -/
def prevoteMsg (p : Validator) (r : Nat) (v : Option Value) :
    Message Validator Value :=
  .vote ⟨.prevote, p, r, v⟩

/-- This definition builds the precommit of `p` at round `r` for `v`. -/
def precommitMsg (p : Validator) (r : Nat) (v : Option Value) :
    Message Validator Value :=
  .vote ⟨.precommit, p, r, v⟩

/-- This definition builds the proposal of `p` at round `r` for `v`, with the
polka round `vr`. The sender is the proposer `p`. `Byzantine` and each layer
that refines it use this function. -/
def Byzantine.proposalMsg {Validator Value : Type} (p : Validator) (r : Nat)
    (v : Value) (vr : Option Nat) : Message Validator Value :=
  .prop ⟨some p, r, v, vr⟩

end TendermintLean
