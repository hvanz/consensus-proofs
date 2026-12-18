/-
The invariants of the `Async` layer.

`RcvdSubsetSent` is the invariant that makes this layer refine `Byzantine`. A
validator never holds a message that nobody broadcast, so every guard that
reads `rcvd p` is satisfied at the global pool too. The monotonicity lemmas
below are what turn that subset fact into the guard transfer, and
`Refinement/AsyncToByzantine.lean` consumes them.
-/
import Async.Spec

namespace TendermintLean.Async

open TendermintLean.Byzantine

variable {Validator Value : Type}

/-! ## Pool monotonicity

Every pool projection of `Byzantine.Model` takes the pool as an argument, and
each one grows with it. These lemmas are the reason the `rcvd p` substitution
in seven guards is sound. -/

section Monotone

variable {A B : Set (Message Validator Value)}

/-- The proposals of a pool grow with the pool. -/
theorem sentProposals_mono (h : A ⊆ B) :
    sentProposals A ⊆ sentProposals B := fun _ hp => h hp

/-- The proposals of one round grow with the pool. -/
theorem proposalsAt_mono (h : A ⊆ B) (r : Nat) :
    proposalsAt A r ⊆ proposalsAt B r := fun _ hp => ⟨h hp.1, hp.2⟩

/-- The proposals of the designated proposer of one round grow with the
pool. -/
theorem proposalsFromProposerAt_mono [Context Validator Value] (h : A ⊆ B)
    (r : Nat) :
    proposalsFromProposerAt A r ⊆ proposalsFromProposerAt B r :=
  fun _ hp => ⟨⟨h hp.1.1, hp.1.2⟩, hp.2⟩

/-- The votes of one kind grow with the pool. -/
theorem sentVotes_mono (h : A ⊆ B) (k : VoteKind) :
    sentVotes A k ⊆ sentVotes B k := fun _ hv => ⟨h hv.1, hv.2⟩

/-- The votes for one value at one round grow with the pool. -/
theorem votesAt_mono (h : A ⊆ B) (k : VoteKind) (v : Option Value) (r : Nat) :
    votesAt A k v r ⊆ votesAt B k v r :=
  fun _ hm => ⟨⟨h hm.1.1, hm.1.2⟩, hm.2⟩

/-- The senders of a vote for one value at one round grow with the pool. -/
theorem voteSendersFor_mono (h : A ⊆ B) (k : VoteKind) (v : Option Value)
    (r : Nat) : voteSendersFor A k v r ⊆ voteSendersFor B k v r := by
  rintro q ⟨m, hm, hq⟩
  exact ⟨m, ⟨⟨h hm.1.1, hm.1.2⟩, hm.2⟩, hq⟩

/-- The senders of a proposal at one round grow with the pool. -/
theorem proposalSendersAt_mono (h : A ⊆ B) (r : Nat) :
    proposalSendersAt A r ⊆ proposalSendersAt B r := by
  rintro q ⟨m, hm, hq⟩
  exact ⟨m, proposalsAt_mono h r hm, hq⟩

/-- The senders of a vote of one kind at one round grow with the pool. -/
theorem voteSendersAt_mono (h : A ⊆ B) (k : VoteKind) (r : Nat) :
    voteSendersAt A k r ⊆ voteSendersAt B k r := by
  rintro q ⟨m, hm, hr, hq⟩
  exact ⟨m, ⟨h hm.1, hm.2⟩, hr, hq⟩

/-- The senders of any message at one round grow with the pool. -/
theorem sendersOfAnyMessageAt_mono (h : A ⊆ B) (r : Nat) :
    sendersOfAnyMessageAt A r ⊆ sendersOfAnyMessageAt B r := by
  rintro q ((hq | hq) | hq)
  · exact Or.inl (Or.inl (proposalSendersAt_mono h r hq))
  · exact Or.inl (Or.inr (voteSendersAt_mono h .prevote r hq))
  · exact Or.inr (voteSendersAt_mono h .precommit r hq)

/-! ## Quorum monotonicity

The five quorum predicates are existential over a fixed quorum family, so each
one follows from the matching sender-set lemma above. -/

variable (F : FaultModel Validator)

/-- A polka at a smaller pool is a polka at a larger one. -/
theorem existsPrevoteQuorum_mono (h : A ⊆ B) (v : Option Value) (r : Nat) :
    ExistsPrevoteQuorum F A v r → ExistsPrevoteQuorum F B v r := by
  rintro ⟨Q, hQ, hs⟩
  exact ⟨Q, hQ, Set.subset.trans hs (voteSendersFor_mono h .prevote v r)⟩

/-- A commit at a smaller pool is a commit at a larger one. -/
theorem existsPrecommitQuorum_mono (h : A ⊆ B) (v : Option Value) (r : Nat) :
    ExistsPrecommitQuorum F A v r → ExistsPrecommitQuorum F B v r := by
  rintro ⟨Q, hQ, hs⟩
  exact ⟨Q, hQ, Set.subset.trans hs (voteSendersFor_mono h .precommit v r)⟩

/-- An any-value prevote quorum grows with the pool. -/
theorem existsAnyPrevoteQuorum_mono (h : A ⊆ B) (r : Nat) :
    ExistsAnyPrevoteQuorum F A r → ExistsAnyPrevoteQuorum F B r := by
  rintro ⟨Q, hQ, hs⟩
  exact ⟨Q, hQ, Set.subset.trans hs (voteSendersAt_mono h .prevote r)⟩

/-- An any-value precommit quorum grows with the pool. -/
theorem existsAnyPrecommitQuorum_mono (h : A ⊆ B) (r : Nat) :
    ExistsAnyPrecommitQuorum F A r → ExistsAnyPrecommitQuorum F B r := by
  rintro ⟨Q, hQ, hs⟩
  exact ⟨Q, hQ, Set.subset.trans hs (voteSendersAt_mono h .precommit r)⟩

/-- A weak quorum of senders at one round grows with the pool. -/
theorem existsWeakQuorumAt_mono (h : A ⊆ B) (r : Nat) :
    ExistsWeakQuorumAt F A r → ExistsWeakQuorumAt F B r := by
  rintro ⟨W, hW, hs⟩
  exact ⟨W, hW, Set.subset.trans hs (sendersOfAnyMessageAt_mono h r)⟩

end Monotone

/-! ## State update lemmas -/

namespace State

@[simp] theorem broadcast_rcvd (s : State Validator Value)
    (m : Message Validator Value) : (s.broadcast m).rcvd = s.rcvd := rfl

@[simp] theorem broadcast_locals (s : State Validator Value)
    (m : Message Validator Value) : (s.broadcast m).locals = s.locals := rfl

@[simp] theorem broadcast_sent (s : State Validator Value)
    (m : Message Validator Value) :
    (s.broadcast m).sent = s.sent ∪ {m} := rfl

variable [DecidableEq Validator]

@[simp] theorem setLocal_rcvd (s : State Validator Value) (p : Validator)
    (l : LocalState Value) : (s.setLocal p l).rcvd = s.rcvd := rfl

@[simp] theorem setLocal_sent (s : State Validator Value) (p : Validator)
    (l : LocalState Value) : (s.setLocal p l).sent = s.sent := rfl

@[simp] theorem setLocal_locals_apply (s : State Validator Value)
    (p q : Validator) (l : LocalState Value) :
    (s.setLocal p l).locals q = if q = p then l else s.locals q := by
  simp [State.setLocal, Function.update_apply]

@[simp] theorem setStep_rcvd (s : State Validator Value) (p : Validator)
    (st : Step) : (s.setStep p st).rcvd = s.rcvd := rfl

@[simp] theorem setStep_sent (s : State Validator Value) (p : Validator)
    (st : Step) : (s.setStep p st).sent = s.sent := rfl

@[simp] theorem deliverTo_sent (s : State Validator Value) (p : Validator)
    (ms : Set (Message Validator Value)) :
    (s.deliverTo p ms).sent = s.sent := rfl

@[simp] theorem deliverTo_locals (s : State Validator Value) (p : Validator)
    (ms : Set (Message Validator Value)) :
    (s.deliverTo p ms).locals = s.locals := rfl

@[simp] theorem deliverTo_rcvd_apply (s : State Validator Value)
    (p q : Validator) (ms : Set (Message Validator Value)) :
    (s.deliverTo p ms).rcvd q = if q = p then s.rcvd p ∪ ms else s.rcvd q := by
  simp [State.deliverTo, Function.update_apply]

end State

/-! ## The received pool is a subset of the global pool -/

/-- No validator holds a message that nobody broadcast.

`deliver` is the only action that writes `rcvd`, and its guard is
`ms ⊆ s.sent`. Every other action leaves `rcvd` alone and only adds to
`sent`. The invariant is therefore inductive with no side condition. -/
def RcvdSubsetSent (s : State Validator Value) : Prop :=
  ∀ p, s.rcvd p ⊆ s.sent

section Subset

variable {s : State Validator Value}

/-- The subset invariant holds in each initial state, because every pool is
empty. -/
theorem rcvdSubsetSent_init (h : Init s) : RcvdSubsetSent s := by
  intro p m hm
  rw [h.2.2 p] at hm
  exact absurd hm (Set.notMem_empty m)

variable [ctx : Context Validator Value] [DecidableEq Validator]
  [DecidableEq Value]

/-- Every legal, enabled action keeps the subset invariant. Only `deliver`
reads its guard. -/
theorem rcvdSubsetSent_effect {F : FaultModel Validator}
    {a : Action Validator Value} (hr : RcvdSubsetSent s) (he : enabled F a s) :
    RcvdSubsetSent (effect a s) := by
  cases a with
  | deliver p ms =>
      intro q m hm
      have hd : m ∈ (s.deliverTo p ms).rcvd q := hm
      rw [State.deliverTo_rcvd_apply] at hd
      show m ∈ s.sent
      split at hd
      · rcases hd with h1 | h1
        · exact hr p h1
        · exact he h1
      · exact hr q hd
  | propose p v => exact fun q m hm => Or.inl (hr q hm)
  | prevoteNil p => exact fun q m hm => Or.inl (hr q hm)
  | onProposalNoPOL p prop => exact fun q m hm => Or.inl (hr q hm)
  | onProposalWithPOL p prop => exact fun q m hm => Or.inl (hr q hm)
  | onPrevoteQuorumValueFirstTime p prop =>
      exact fun q m hm => Or.inl (hr q hm)
  | onPrevoteQuorumValueLateUpdate p prop => exact hr
  | onPrevoteQuorumNil p => exact fun q m hm => Or.inl (hr q hm)
  | precommitNil p => exact fun q m hm => Or.inl (hr q hm)
  | onPrecommitQuorumValue p prop => exact hr
  | advanceRound p => exact hr
  | skipRound p r => exact hr
  | faultyStep p m => exact fun q m' hm => Or.inl (hr q hm)

/-- The subset invariant holds in every reachable state. -/
theorem rcvdSubsetSent_of_reachable {F : FaultModel Validator}
    (h : Reachable F s) : RcvdSubsetSent s := by
  induction h with
  | init hi => exact rcvdSubsetSent_init hi
  | step _ _ he ih => exact rcvdSubsetSent_effect ih he

end Subset

end TendermintLean.Async
