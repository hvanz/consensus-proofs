/-
Constants, assumptions, pool projections and quorum predicates of the two
abstract layers, and the proposal constructor that they use.

The `Voting` and `Operational` layers use the same four constants, the same
two assumptions on quorums, and the same pool projections. One Lean copy
therefore serves both, and the refinement between them keeps one `Model`
rather than converting between two identical ones. For that reason the
declarations are in namespace `TendermintLean.Abstract`, although the file is
in the directory of the Voting layer, which is their first user.
-/
import Core.Types
import Prelude.Set

namespace TendermintLean.Abstract

/-- This definition builds a proposal at round `r` for `v`, with the polka
round `vr`. A proposal of the abstract layers has no sender. -/
def proposalMsg {Validator Value : Type} (r : Nat) (v : Value)
    (vr : Option Nat) : Message Validator Value :=
  .prop ⟨none, r, v, vr⟩

/-- This structure holds the constants of the abstract layers, with their
assumptions as proof fields.

The validator scope is a value, `validators`, so that a refinement can set
it. The refinement from `Byzantine` sets it to the honest validators. The
state of each validator stays total on `Validator`. No guard and no property
reads an entry outside `validators`.

`quorumSub` and `quorumIntersection` are the only facts that the proofs use
about a quorum. The proofs use no cardinality, no count of faulty validators,
and no `n = 3f+1`. -/
structure Model (Validator Value : Type) where
  -- This field is the set of validators.
  validators : Set Validator
  -- This field tells which values the application accepts as valid.
  valid : Value → Bool
  -- This field is the set of quorums.
  quorum : Set (Set Validator)
  -- The set of validators is not empty.
  validatorsNonEmpty : validators.Nonempty
  -- The application accepts at least one value.
  validNonEmpty : ∃ v : Value, valid v
  -- Every quorum is a set of validators.
  quorumSub : ∀ Q ∈ quorum, Q ⊆ validators
  -- Any two quorums share a validator. The lock chain argument needs this
  -- assumption, and no other.
  quorumIntersection : ∀ Q₁ ∈ quorum, ∀ Q₂ ∈ quorum, (Q₁ ∩ Q₂).Nonempty

section Pool

variable {Validator Value : Type}

/-- This definition is the set of proposals in the pool. -/
def sentProposals (sent : Set (Message Validator Value)) : Set (Proposal Validator Value) :=
  {p | Message.prop p ∈ sent}

/-- This definition is the set of votes of kind `k` in the pool. -/
def sentVotes (sent : Set (Message Validator Value)) (k : VoteKind) :
    Set (Vote Validator Value) :=
  {v | Message.vote v ∈ sent ∧ v.kind = k}

/-- Some validator proposed `v` at round `r`. -/
def ExistsProposal (sent : Set (Message Validator Value)) (v : Value) (r : Nat) :
    Prop :=
  ∃ m ∈ sentProposals sent, m.round = r ∧ m.value = v

/-- This definition is the set of proposals in the pool at round `r`. The
Operational layer reads it. The Voting layer reads `ExistsProposal` instead. -/
def proposalsAt (sent : Set (Message Validator Value)) (r : Nat) :
    Set (Proposal Validator Value) :=
  {p ∈ sentProposals sent | p.round = r}

/-- Some message was sent at round `r`. It is the guard of the Operational
`skipRound`. -/
def ExistsMessageAt (sent : Set (Message Validator Value)) (r : Nat) : Prop :=
  ∃ m ∈ sent, m.round = r

/-- This definition is the set of votes of kind `k` for `v` at round `r` in the
pool. -/
def votesAt (sent : Set (Message Validator Value)) (k : VoteKind)
    (v : Option Value) (r : Nat) : Set (Vote Validator Value) :=
  {m ∈ sentVotes sent k | m.round = r ∧ m.valueID = v}

/-- This definition is the set of validators that sent a vote of kind `k` for
`v` at round `r`. -/
def voteSendersFor (sent : Set (Message Validator Value)) (k : VoteKind)
    (v : Option Value) (r : Nat) : Set Validator :=
  {q | ∃ m ∈ votesAt sent k v r, m.sender = q}

/-! ### One vote per round per validator

The three guards below read the votes that a validator sent. With them, the
abstract layer keeps the vote order of Tendermint and needs no round
counter. -/

/-- Validator `p` sent no prevote at round `r` or above. -/
def NoPrevoteAtOrAboveRound (sent : Set (Message Validator Value))
    (p : Validator) (r : Nat) : Prop :=
  ¬ ∃ m ∈ sentVotes sent .prevote, m.sender = p ∧ r ≤ m.round

/-- Validator `p` sent no prevote above round `r`. -/
def NoHigherRoundPrevote (sent : Set (Message Validator Value))
    (p : Validator) (r : Nat) : Prop :=
  ¬ ∃ m ∈ sentVotes sent .prevote, m.sender = p ∧ r < m.round

/-- Validator `p` sent no precommit at round `r` or above. -/
def NoPrecommitAtOrAboveRound (sent : Set (Message Validator Value))
    (p : Validator) (r : Nat) : Prop :=
  ¬ ∃ m ∈ sentVotes sent .precommit, m.sender = p ∧ r ≤ m.round

end Pool

section Quorums

variable {Validator Value : Type} (M : Model Validator Value)
  (sent : Set (Message Validator Value))

/-- A quorum prevoted `v` at round `r`. This is a polka for `v` at round
`r`. -/
def ExistsPrevoteQuorum (v : Option Value) (r : Nat) : Prop :=
  ∃ Q ∈ M.quorum, Q ⊆ voteSendersFor sent .prevote v r

/-- A quorum precommitted `v` at round `r`. This is a commit for `v` at round
`r`. -/
def ExistsPrecommitQuorum (v : Option Value) (r : Nat) : Prop :=
  ∃ Q ∈ M.quorum, Q ⊆ voteSendersFor sent .precommit v r

end Quorums

section Pool

variable {Validator Value : Type} {sent sent₁ sent₂ : Set (Message Validator Value)}

/-! ### Reading a pool that has one more message

The pool only grows, and every action adds at most one message. The two
membership rules below are what every preservation proof uses to read the new
pool. -/

/-- A vote is in the enlarged pool exactly when it was there already, or it is
the added message. -/
theorem mem_sentVotes_union_singleton {m : Message Validator Value}
    {k : VoteKind} {x : Vote Validator Value} :
    x ∈ sentVotes (sent ∪ {m}) k ↔
      x ∈ sentVotes sent k ∨ (Message.vote x = m ∧ x.kind = k) := by
  simp only [sentVotes, Set.mem_ofPred_eq, Set.union_singleton,
    Set.mem_insert_iff]
  grind

/-- A proposal is in the enlarged pool exactly when it was there already, or it
is the added message. -/
theorem mem_sentProposals_union_singleton {m : Message Validator Value}
    {x : Proposal Validator Value} :
    x ∈ sentProposals (sent ∪ {m}) ↔
      x ∈ sentProposals sent ∨ Message.prop x = m := by
  simp only [sentProposals, Set.mem_ofPred_eq, Set.union_singleton,
    Set.mem_insert_iff]
  grind

/-- A vote for one value at one round is in the enlarged pool exactly when it
was there already, or it is the added message. -/
theorem mem_votesAt_union_singleton {m : Message Validator Value}
    {k : VoteKind} {v : Option Value} {r : Nat} {x : Vote Validator Value} :
    x ∈ votesAt (sent ∪ {m}) k v r ↔
      x ∈ votesAt sent k v r ∨
        (Message.vote x = m ∧ x.kind = k ∧ x.round = r ∧ x.valueID = v) := by
  simp only [votesAt, Set.mem_ofPred_eq, mem_sentVotes_union_singleton]
  grind

/-- A proposal leaves the votes of each kind untouched. -/
@[simp] theorem sentVotes_union_prop (p : Proposal Validator Value) (k : VoteKind) :
    sentVotes (sent ∪ {Message.prop p}) k = sentVotes (Validator := Validator) sent k := by
  ext x
  rw [mem_sentVotes_union_singleton]
  simp

/-- A proposal leaves the votes for one value at one round untouched. -/
@[simp] theorem votesAt_union_prop (p : Proposal Validator Value) (k : VoteKind)
    (v : Option Value) (r : Nat) :
    votesAt (sent ∪ {Message.prop p}) k v r =
      votesAt (Validator := Validator) sent k v r := by
  ext x
  rw [mem_votesAt_union_singleton]
  simp

/-- A proposal leaves the vote senders untouched. -/
@[simp] theorem voteSendersFor_union_prop (p : Proposal Validator Value) (k : VoteKind)
    (v : Option Value) (r : Nat) :
    voteSendersFor (sent ∪ {Message.prop p}) k v r =
      voteSendersFor (Validator := Validator) sent k v r := by
  unfold voteSendersFor
  rw [votesAt_union_prop]

/-! ### Monotonicity in the pool

Once a polka or a commit forms, it stays, because the pool only grows. Every
field of the preservation theorem uses this fact. -/

/-- The votes of a kind grow with the pool. -/
theorem sentVotes_mono (h : sent₁ ⊆ sent₂) (k : VoteKind) :
    sentVotes (Validator := Validator) (Value := Value) sent₁ k ⊆ sentVotes sent₂ k :=
  fun _ hx => ⟨h hx.1, hx.2⟩

/-- The senders of a vote for one value at one round grow with the pool. -/
theorem voteSendersFor_mono (h : sent₁ ⊆ sent₂) (k : VoteKind)
    (v : Option Value) (r : Nat) :
    voteSendersFor (Validator := Validator) sent₁ k v r ⊆ voteSendersFor sent₂ k v r := by
  rintro q ⟨m, ⟨hm, hr, hv⟩, rfl⟩
  exact ⟨m, ⟨sentVotes_mono h k hm, hr, hv⟩, rfl⟩

/-- A polka stays when the pool grows. -/
theorem ExistsPrevoteQuorum.mono {M : Model Validator Value} {v : Option Value}
    {r : Nat} (h : ExistsPrevoteQuorum M sent₁ v r) (hs : sent₁ ⊆ sent₂) :
    ExistsPrevoteQuorum M sent₂ v r :=
  let ⟨Q, hQ, hsub⟩ := h
  ⟨Q, hQ, hsub.trans (voteSendersFor_mono hs _ _ _)⟩

/-- A commit stays when the pool grows. -/
theorem ExistsPrecommitQuorum.mono {M : Model Validator Value}
    {v : Option Value} {r : Nat} (h : ExistsPrecommitQuorum M sent₁ v r)
    (hs : sent₁ ⊆ sent₂) : ExistsPrecommitQuorum M sent₂ v r :=
  let ⟨Q, hQ, hsub⟩ := h
  ⟨Q, hQ, hsub.trans (voteSendersFor_mono hs _ _ _)⟩

end Pool

end TendermintLean.Abstract
