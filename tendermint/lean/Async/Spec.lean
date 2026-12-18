/-
The asynchronous network layer: the `Byzantine` layer with a pool of
received messages for each validator.

`Byzantine` lets every honest guard read the global pool `sent`. No real node
can do that. `Async` gives each validator its own pool `rcvd p`, and a
`deliver` action that moves messages into it.

Two guards still read `sent`. The negated conjunct of `propose` reads it
because monotonicity does not lift a negation. An implementation must
discharge that conjunct from an invariant of its own. The `deliver` guard reads `sent`
because that is the pool it draws from. Every other guard reads `rcvd p`.

`Async` refines `Byzantine`. The argument is that `rcvd p` is
a subset of `sent` in every reachable state, and that every guard which reads
`rcvd p` is monotone in the pool. `Async/Invariants.lean` proves both halves,
and `Refinement/AsyncToByzantine.lean` proves the refinement.

This module restates the dynamics only. It reuses `Byzantine`'s local state,
message language, vote rules, pool projections and quorum predicates
unchanged. Each of those already takes the pool as an argument.

`PartialSync` is this layer with a clock.

The line numbers in the comments are the pseudo-code lines of Algorithm 1 of
"The latest gossip on BFT consensus".
-/
import Byzantine.Spec

namespace TendermintLean.Async

open TendermintLean.Byzantine

variable {Validator Value : Type}

/-! ## State -/

/-- The global state consists of the per-validator algorithm state, the global
pool of broadcast messages, and the pool each validator has received.

`rcvd p` is a subset of `sent` in every reachable state, which
`Async/Invariants.lean` states as `RcvdSubsetSent`. A faulty validator
has an `rcvd` entry that stays empty, and no action and no property reads it. -/
structure State (Validator Value : Type) where
  -- This field is the algorithm state of each validator.
  locals : Validator → LocalState Value
  -- This field is the global pool: every broadcast message, honest and faulty.
  sent : Set (Message Validator Value)
  -- This field holds the messages that each validator has received.
  rcvd : Validator → Set (Message Validator Value)

/-- This definition is the initial state. Each validator has the initial
local state, and every pool is empty. -/
def Init (s : State Validator Value) : Prop :=
  (∀ p, s.locals p = LocalState.init) ∧ s.sent = ∅ ∧ (∀ p, s.rcvd p = ∅)

namespace State

variable [DecidableEq Validator]

/-- Replace the local state of one validator. -/
def setLocal (s : State Validator Value) (p : Validator)
    (l : LocalState Value) : State Validator Value :=
  { s with locals := Function.update s.locals p l }

/-- Add one message to the global pool. -/
def broadcast (s : State Validator Value) (m : Message Validator Value) :
    State Validator Value :=
  { s with sent := s.sent ∪ {m} }

/-- Set the step of one validator. -/
def setStep (s : State Validator Value) (p : Validator) (st : Step) :
    State Validator Value :=
  s.setLocal p { s.locals p with step := st }

/-- Add a set of messages to the received pool of one validator. -/
def deliverTo (s : State Validator Value) (p : Validator)
    (ms : Set (Message Validator Value)) : State Validator Value :=
  { s with rcvd := Function.update s.rcvd p (s.rcvd p ∪ ms) }

end State

/-! ## Actions

This section defines the 13 actions of this layer as one datatype. Each value
that the next state depends on is an action parameter: the proposed value of
`propose`, the proposal of the four proposal actions, the target round of
`skipRound`, the injected message of `faultyStep`, and the delivered set of
`deliver`. Each action is then deterministic, so `effect` is a function. -/

/-- This type lists the 13 actions of `Next`. The first 11 are the honest
actions of `Operational`, unchanged apart from the pool each guard reads.
`faultyStep` is the action that `Byzantine` adds, and `deliver` is the network
action that this layer adds.

`Byzantine.Action` derives `DecidableEq` and `Repr`. This one cannot. `Set α` is
`α -> Prop` in this prelude, so the payload of `deliver` is a predicate. A
predicate has no decidable equality and nothing to print. Nothing in the chain
compares two actions or prints one. The runs of `Async/Examples.lean` decide set
membership and validator equality, which the prelude's own instances cover. -/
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
  -- The validator receives the set `ms` of messages. The guard requires `ms` to
  -- be a subset of `sent`. A single message is the singleton case. A
  -- certificate is the general case. See "Why deliver takes a set".
  | deliver (p : Validator) (ms : Set (Message Validator Value))

/-- This function gives the validator that takes the action. -/
def Action.agent : Action Validator Value → Validator
  | .propose p _ | .prevoteNil p | .onProposalNoPOL p _
  | .onProposalWithPOL p _ | .onPrevoteQuorumValueFirstTime p _
  | .onPrevoteQuorumValueLateUpdate p _ | .onPrevoteQuorumNil p
  | .precommitNil p | .onPrecommitQuorumValue p _ | .advanceRound p
  | .skipRound p _ | .faultyStep p _ | .deliver p _ => p

/-- This definition states who may take the action.

Only a faulty validator takes `faultyStep`, and only an honest validator takes
each other action. `deliver` falls under the default arm, so only an honest
validator receives messages. That is sufficient, because no action and no
property reads the received pool of a faulty validator. This check is not a
part of `enabled`, so the honest guards do not read the fault model. The
all-honest `Operational` layer can then use them unchanged. -/
def legal (F : FaultModel Validator) (a : Action Validator Value) : Prop :=
  match a with
  | .faultyStep p _ => p ∈ F.faulty
  | a => a.agent ∉ F.faulty

/-! ### Guards -/

/-- This definition gives the guard of each action.

Two conditions have the same form as in `Byzantine.enabled`. A proposal has a
POL round below the round when `∃ vr ∈ prop.polRound, vr < round`. The valid
record is below the round when `RoundLt` holds, and `RoundLt` holds of the
unset record.

Each guard reads the acting validator's own pool `s.rcvd p` in place of the
global `s.sent`. Two guards are exceptions. The negated conjunct of `propose`
reads `s.sent`. A node that has broadcast a proposal at its round must stay
barred from proposing again, even before its own copy reaches it. See "Why the
propose guard needs an invariant". The `deliver` guard reads `s.sent`, because
that is the pool it draws from. -/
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
      ∧ prop ∈ proposalsFromProposerAt (s.rcvd p) (s.locals p).round
      ∧ prop.polRound = none
  | .onProposalWithPOL p prop, s =>
      (s.locals p).step = .propose
      ∧ prop ∈ proposalsFromProposerAt (s.rcvd p) (s.locals p).round
      ∧ ∃ vr ∈ prop.polRound, vr < (s.locals p).round
          ∧ ExistsPrevoteQuorum F (s.rcvd p) (some prop.value) vr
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
  | .precommitNil p, s =>
      (s.locals p).step = .prevote
  | .onPrecommitQuorumValue p prop, s =>
      (s.locals p).decision = none
      ∧ prop ∈ proposalsFromProposerAt (s.rcvd p) prop.round
      ∧ ExistsPrecommitQuorum F (s.rcvd p) (some prop.value) prop.round
      ∧ ctx.valid prop.value
  | .advanceRound p, s =>
      (s.locals p).step ≠ .decided
  | .skipRound p r, s =>
      (s.locals p).step ≠ .decided
      ∧ ExistsWeakQuorumAt F (s.rcvd p) r
      ∧ r > (s.locals p).round
  | .faultyStep p m, _ =>
      m.sender = some p
  | .deliver _ ms, s =>
      ms ⊆ s.sent

/-! ### Effects -/

/-- This function gives the next state of each action. Each arm changes only
the fields that it names, so every other field keeps its value. -/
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
  | .deliver p ms, s =>
      s.deliverTo p ms

/-! ## Next-state relation and reachability -/

section Dynamics

variable [ctx : Context Validator Value] [DecidableEq Validator]
  [DecidableEq Value]

/-- This definition is the next-state relation: a legal, enabled action takes
`s` to `s'`. -/
def Next (F : FaultModel Validator) (s s' : State Validator Value) : Prop :=
  ∃ a, legal F a ∧ enabled F a s ∧ s' = effect a s

/-- This type gives the reachable states: each initial state, and each state
that a legal, enabled action reaches from a reachable state.

A stuttering step keeps the state, so it adds no reachable state. Safety
therefore needs no behaviors and no temporal operators. -/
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

/-- This property is agreement. Two honest validators that have decided have
the same decision. -/
def Agreement (F : FaultModel Validator) (s : State Validator Value) : Prop :=
  ∀ p ∈ F.Honest, ∀ q ∈ F.Honest,
    (s.locals p).decision ≠ none → (s.locals q).decision ≠ none →
      (s.locals p).decision = (s.locals q).decision

/-- This property is validity. Each honest decision is application-valid. -/
def Validity (F : FaultModel Validator) (s : State Validator Value) : Prop :=
  ∀ p ∈ F.Honest, ∀ v, (s.locals p).decision = some v → ctx.valid v

/-- This definition gives the two statements to prove, in reachability form.
`Refinement/AsyncAgreement.lean` proves the first one by refinement. The second
one stays open. -/
def SafetyGoals (F : FaultModel Validator) : Prop :=
  (∀ s : State Validator Value, Reachable F s → Agreement F s)
  ∧ (∀ s : State Validator Value, Reachable F s → Validity F s)

end Safety

/-! ## Sanity checks

`Async/Examples.lean` holds the runs that cover all 13 actions. These three
checks record the design decisions that the step lemma of
`Refinement/AsyncToByzantine.lean` depends on. No run would catch them. -/

section Checks

variable {Validator Value : Type} [ctx : Context Validator Value]
  [DecidableEq Validator] [DecidableEq Value]

/-- `deliver p ∅` is enabled, and it is a stuttering step. The empty set is a
subset of any pool, so the guard holds; the effect must then change nothing,
because `Refinement/AsyncToByzantine.lean` maps this step onto a `Byzantine`
stuttering step. -/
example (F : Byzantine.FaultModel Validator) (s : State Validator Value)
    (p : Validator) :
    enabled F (Action.deliver p ∅) s ∧ effect (Action.deliver p ∅) s = s := by
  refine ⟨fun _ h => absurd h (Set.notMem_empty _), ?_⟩
  show { s with rcvd := Function.update s.rcvd p (s.rcvd p ∪ ∅) } = s
  have h : Function.update s.rcvd p (s.rcvd p ∪ ∅) = s.rcvd := by
    funext q
    rw [Function.update_apply]
    by_cases hq : q = p
    · rw [ite_eq_left hq, hq]; apply Set.ext; intro x; simp
    · rw [ite_eq_right hq]
  rw [h]

/-- A quorum over one node's received pool is a quorum over the global pool.
This direction is what makes `Async` refine `Byzantine`, and every positive
guard of the layer relies on it. -/
example (F : Byzantine.FaultModel Validator) (s : State Validator Value)
    (p : Validator) (hsub : s.rcvd p ⊆ s.sent) (v : Option Value) (r : Nat) :
    Byzantine.ExistsPrevoteQuorum F (s.rcvd p) v r →
      Byzantine.ExistsPrevoteQuorum F s.sent v r := by
  rintro ⟨Q, hQ, hQs⟩
  refine ⟨Q, hQ, fun q hq => ?_⟩
  obtain ⟨m, hm, hms⟩ := hQs hq
  exact ⟨m, ⟨⟨hsub hm.1.1, hm.1.2⟩, hm.2⟩, hms⟩

/-- The negative conjunct of the `propose` guard reads `sent`, not `rcvd p`.
A node that has broadcast a proposal at its round is barred from proposing
again, even before its own copy reaches it. Over `rcvd p` this guard would
admit two proposals at one round, which `Byzantine.propose` forbids, and
the step lemma of `Refinement/AsyncToByzantine.lean` would not close. -/
example (F : Byzantine.FaultModel Validator) (s : State Validator Value)
    (p : Validator) (v : Value)
    (hmine : Byzantine.proposalMsg p (s.locals p).round v
      (s.locals p).valid.round ∈ s.sent) :
    ¬ enabled F (Action.propose p v) s := by
  rintro ⟨-, -, hno, -⟩
  exact hno ⟨⟨some p, (s.locals p).round, v, (s.locals p).valid.round⟩,
    ⟨hmine, rfl⟩, rfl⟩

end Checks

end TendermintLean.Async
