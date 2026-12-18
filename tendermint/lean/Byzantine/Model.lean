/-
The model of the `Byzantine` layer.

This module holds the constants that the application supplies, and the fault
model with its quorum axioms. It also defines the pool projections and the
quorum predicates that the guards read. The message types are in
`Core/Types.lean`, which every layer shares.
-/
import Core.Types
import Prelude.Set

namespace TendermintLean.Byzantine

/-- This class holds the constants that the application supplies.

* `valid` is the validity predicate of the application. It returns `Bool`, so
  it is decidable.
* `proposer` gives the designated proposer of each round.
* `validNonEmpty` states that at least one value is valid.

No field states that there is a validator, because
`FaultModel.honestNonEmpty` implies it.

`DecidableEq Validator` and `DecidableEq Value` are ordinary instance binders
of the definitions that need them: the first for `Function.update` on the
per-validator state, the second to keep `effect` computable. Carrying them as
class fields would make the generated projections semireducible instances. -/
class Context (Validator Value : Type) where
  valid : Value → Bool
  proposer : Nat → Validator
  validNonEmpty : ∃ v : Value, valid v

/-- This structure defines the adversary: the faulty validators, the
Byzantine quorums and the weak quorums, with their assumptions as proof
fields.

`faulty` is a prophecy constant. The honest algorithm never reads it; only
`legal` and the safety properties do. No executable code depends on this
structure, which is why it is separate from `Context`.

The field types say that a faulty validator is a validator, and that a quorum
is a set of validators. So no proof field states these facts. -/
structure FaultModel (Validator : Type) where
  -- This field is the set of faulty validators, at most `f` of them.
  faulty : Set Validator
  -- This field is the set of Byzantine quorums, the `2f+1` analogue, with no
  -- cardinality.
  byzQuorum : Set (Set Validator)
  -- This field is the set of weak quorums, the `f+1` analogue, with no
  -- cardinality.
  weakQuorum : Set (Set Validator)
  -- At least one validator is honest.
  honestNonEmpty : ∃ p : Validator, p ∉ faulty
  -- Any two Byzantine quorums share an honest validator. The lock chain
  -- argument needs this axiom.
  byzQuorumIntersection :
    ∀ Q₁ ∈ byzQuorum, ∀ Q₂ ∈ byzQuorum, ∃ p, p ∈ Q₁ ∧ p ∈ Q₂ ∧ p ∉ faulty
  -- Every weak quorum holds an honest validator. `skipRound` uses it.
  weakQuorumHasHonest : ∀ W ∈ weakQuorum, ∃ p ∈ W, p ∉ faulty

/-- This definition is the set of honest validators: the validators that are
not faulty. -/
def FaultModel.Honest {Validator : Type} (F : FaultModel Validator) :
    Set Validator :=
  {p | p ∉ F.faulty}

section Pool

variable {Validator Value : Type}

/-- This definition is the set of proposals in the pool `sent`. -/
def sentProposals (sent : Set (Message Validator Value)) :
    Set (Proposal Validator Value) :=
  {p | Message.prop p ∈ sent}

/-- This definition is the set of votes of kind `k` in the pool. -/
def sentVotes (sent : Set (Message Validator Value)) (k : VoteKind) :
    Set (Vote Validator Value) :=
  {v | Message.vote v ∈ sent ∧ v.kind = k}

/-- This definition is the set of votes of kind `k` in the pool that carry a
value, not nil. This module does not use it. The refinement uses it. -/
def sentVotesNonNilValue (sent : Set (Message Validator Value)) (k : VoteKind) :
    Set (Vote Validator Value) :=
  {v ∈ sentVotes sent k | v.valueID.isSome}

/-- This definition is the set of proposals of round `r` in the pool. -/
def proposalsAt (sent : Set (Message Validator Value)) (r : Nat) :
    Set (Proposal Validator Value) :=
  {p ∈ sentProposals sent | p.round = r}

/-- This definition is the set of proposals of round `r` whose sender is the
designated proposer of `r`. That proposer may
be faulty. -/
def proposalsFromProposerAt [ctx : Context Validator Value]
    (sent : Set (Message Validator Value)) (r : Nat) :
    Set (Proposal Validator Value) :=
  {p ∈ proposalsAt sent r | p.sender = some (ctx.proposer r)}

/-- This definition is the set of votes of kind `k` for `v` at round `r` in
the pool. `v = none` selects the nil votes. -/
def votesAt (sent : Set (Message Validator Value)) (k : VoteKind)
    (v : Option Value) (r : Nat) : Set (Vote Validator Value) :=
  {m ∈ sentVotes sent k | m.round = r ∧ m.valueID = v}

/-- This definition is the set of validators that sent a vote of kind `k` for
`v` at round `r`: the senders of `votesAt sent k v r`. -/
def voteSendersFor (sent : Set (Message Validator Value)) (k : VoteKind)
    (v : Option Value) (r : Nat) : Set Validator :=
  {q | ∃ m ∈ votesAt sent k v r, m.sender = q}

/-- This definition is the set of validators that sent a proposal at round
`r`. -/
def proposalSendersAt (sent : Set (Message Validator Value)) (r : Nat) :
    Set Validator :=
  {q | ∃ m ∈ proposalsAt sent r, m.sender = some q}

/-- This definition is the set of validators that sent a vote of kind `k` at
round `r`, for any value or for nil. -/
def voteSendersAt (sent : Set (Message Validator Value)) (k : VoteKind)
    (r : Nat) : Set Validator :=
  {q | ∃ m ∈ sentVotes sent k, m.round = r ∧ m.sender = q}

/-- This definition is the set of validators that sent a message of any kind
at round `r`: a proposal, a prevote or a precommit. -/
def sendersOfAnyMessageAt (sent : Set (Message Validator Value)) (r : Nat) :
    Set Validator :=
  proposalSendersAt sent r ∪ voteSendersAt sent .prevote r ∪
    voteSendersAt sent .precommit r

end Pool

section Quorums

variable {Validator Value : Type} (F : FaultModel Validator)
  (sent : Set (Message Validator Value))

/-- This definition states that there is a polka for `v` at round `r`: each
validator of some Byzantine quorum prevoted `v` at `r`.

Only an honest sub-quorum of a polka is trusted, but the quorum itself may
hold faulty senders. -/
def ExistsPrevoteQuorum (v : Option Value) (r : Nat) : Prop :=
  ∃ Q ∈ F.byzQuorum, Q ⊆ voteSendersFor sent .prevote v r

/-- This definition states that there is a commit for `v` at round `r`: each
validator of some Byzantine quorum precommitted `v` at `r`. -/
def ExistsPrecommitQuorum (v : Option Value) (r : Nat) : Prop :=
  ∃ Q ∈ F.byzQuorum, Q ⊆ voteSendersFor sent .precommit v r

/-- This definition states that each validator of some Byzantine quorum
prevoted at round `r`, for any value or for nil. This module does not use
it. The operational and partial synchrony layers use it for
timeouts. -/
def ExistsAnyPrevoteQuorum (r : Nat) : Prop :=
  ∃ Q ∈ F.byzQuorum, Q ⊆ voteSendersAt sent .prevote r

/-- This definition states that each validator of some Byzantine quorum
precommitted at round `r`, for any value or for nil. This module does not use
it. -/
def ExistsAnyPrecommitQuorum (r : Nat) : Prop :=
  ∃ Q ∈ F.byzQuorum, Q ⊆ voteSendersAt sent .precommit r

/-- This definition states that each validator of some weak quorum sent a
message at round `r`. The guard of `skipRound` reads it. -/
def ExistsWeakQuorumAt (r : Nat) : Prop :=
  ∃ W ∈ F.weakQuorum, W ⊆ sendersOfAnyMessageAt sent r

end Quorums

/-- This definition is the set of valid values: the values that `getValue()`
of pseudo-code line 18 may return. -/
def getValue (Validator Value : Type) [ctx : Context Validator Value] :
    Set Value :=
  {v | ctx.valid v}

end TendermintLean.Byzantine
