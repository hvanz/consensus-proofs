/-
The state, the actions and the safety properties of the `Operational` layer.

The layer keeps the per-validator round and step that drive the protocol, and
it is all-honest. It shares the constants, the message language and the pool
projections with the Voting layer, so the refinement between them keeps one
`Model`.

The line numbers in the comments are the pseudo-code lines of Algorithm 1 of
"The latest gossip on BFT consensus".
-/
import Voting.Model
import Prelude.Update

namespace TendermintLean.Operational

open TendermintLean.Abstract

variable {Validator Value : Type}

/-! ## State -/

/-- This structure holds the global state: the three Voting variables, plus
`round`, `step` and `valid`.

The three shared fields keep the Voting names and the Voting types, so the
refinement mapping only drops variables. -/
@[ext] structure State (Validator Value : Type) where
  -- This field is the pool of every broadcast proposal, prevote and precommit.
  sent : Set (Message Validator Value)
  -- This field is the locked value of each validator, with its round.
  locked : Validator → LockState Value
  -- This field is the decided value of each validator. `none` means that the
  -- validator has not decided.
  decision : Validator → Option Value
  -- This field is the current round of each validator.
  round : Validator → Nat
  -- This field is the current step of each validator.
  step : Validator → Step
  -- This field is the latest value that each validator saw with a polka, with
  -- its round.
  valid : Validator → LockState Value

/-- This definition is the initial state. The pool is empty, and each
validator is at round 0 and step propose, with no lock, no valid value and no
decision. -/
def Init (s : State Validator Value) : Prop :=
  s.sent = ∅ ∧ (∀ p, s.locked p = LockState.unset)
    ∧ (∀ p, s.decision p = none) ∧ (∀ p, s.round p = 0)
    ∧ (∀ p, s.step p = .propose) ∧ (∀ p, s.valid p = LockState.unset)

/-! ## The prevote value

The two proposal actions compute their prevote value with these two rules.
The rules differ in the lock comparison only. -/

/-- This definition gives the prevote value of `onProposalNoPOL`, lines 22 to
27. It is `some v` if `v` is valid and the validator is unlocked or locked on
`v`. Otherwise it is `none`. -/
def voteForFresh [DecidableEq Value] (valid : Value → Bool)
    (l : LockState Value) (v : Value) : Option Value :=
  if valid v ∧ (l.round = none ∨ l.value = some v) then some v else none

/-- This definition gives the prevote value of `onProposalWithPOL`, lines 28
to 33. It is `some v` if `v` is valid, and the lock round is at most `vr` or
the lock is on `v`. Otherwise it is `none`. -/
def voteForPOL [DecidableEq Value] (valid : Value → Bool)
    (l : LockState Value) (v : Value) (vr : Nat) : Option Value :=
  if valid v ∧ (l.RoundLe vr ∨ l.value = some v) then some v else none

/-- This theorem reads `voteForFresh` backwards: it returns the proposed value
only, and only under the condition of line 23. -/
theorem voteForFresh_eq_some [DecidableEq Value] {valid : Value → Bool}
    {l : LockState Value} {v w : Value} (h : voteForFresh valid l v = some w) :
    w = v ∧ valid v ∧ (l.round = none ∨ l.value = some v) := by
  unfold voteForFresh at h
  split at h
  · rename_i hc
    exact ⟨(Option.some.inj h).symm, hc.1, hc.2⟩
  · simp at h

/-- This theorem reads `voteForPOL` backwards: it returns the proposed value
only, and only under the condition of line 29. -/
theorem voteForPOL_eq_some [DecidableEq Value] {valid : Value → Bool}
    {l : LockState Value} {v w : Value} {vr : Nat}
    (h : voteForPOL valid l v vr = some w) :
    w = v ∧ valid v ∧ (l.RoundLe vr ∨ l.value = some v) := by
  unfold voteForPOL at h
  split at h
  · rename_i hc
    exact ⟨(Option.some.inj h).symm, hc.1, hc.2⟩
  · simp at h

/-! ## Actions -/

/-- This type lists the 11 actions of the layer. -/
inductive Action (Validator Value : Type) where
  -- The action proposes `v` at round `r`, with valid round `vr`, lines 14 to
  -- 19. It is leaderless, so it has no agent.
  | propose (r : Nat) (v : Value) (vr : Option Nat)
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
  | onPrevoteQuorumValueFirstTime (p : Validator) (prop : Proposal Validator Value)
  -- On a polka for the proposal, a validator after the prevote step sets only
  -- its valid record, lines 36 to 43.
  | onPrevoteQuorumValueLateUpdate (p : Validator) (prop : Proposal Validator Value)
  -- On a nil polka, the validator precommits nil, lines 44 to 46.
  | onPrevoteQuorumNil (p : Validator)
  -- The validator precommits nil at the prevote step, lines 61 to 64.
  | precommitNil (p : Validator)
  -- On a commit for the proposal, the validator decides its value, lines 49 to
  -- 54.
  | onPrecommitQuorumValue (p : Validator) (prop : Proposal Validator Value)
  -- The validator moves to the next round, lines 65 to 67.
  | advanceRound (p : Validator)
  -- The validator skips to a higher round `r`, at which some message was sent,
  -- lines 55 to 56.
  | skipRound (p : Validator) (r : Nat)
  deriving DecidableEq, Repr

/-- This definition gives who may take each action: a validator of the model.
`propose` has no agent, so it needs no validator. -/
def legal (M : Model Validator Value) : Action Validator Value → Prop
  | .propose _ _ _ => True
  | .prevoteNil p | .onProposalNoPOL p _ | .onProposalWithPOL p _
  | .onPrevoteQuorumValueFirstTime p _ | .onPrevoteQuorumValueLateUpdate p _
  | .onPrevoteQuorumNil p | .precommitNil p | .onPrecommitQuorumValue p _
  | .advanceRound p | .skipRound p _ => p ∈ M.validators

/-- This definition gives the guard of each action.

`onProposalWithPOL` asks for `∃ vr ∈ prop.polRound, vr < s.round p`: the
proposal has a proof of lock round, and it is below the current round.
`onPrevoteQuorumValueLateUpdate` asks for `RoundLt` on the valid record. It
holds of the unset record, so a validator with no valid value can set one. -/
def enabled (M : Model Validator Value) :
    Action Validator Value → State Validator Value → Prop
  | .propose _ _ _, _ => True
  | .prevoteNil p, s => s.step p = .propose
  | .onProposalNoPOL p prop, s =>
      s.step p = .propose
      ∧ prop ∈ proposalsAt s.sent (s.round p)
      ∧ prop.polRound = none
  | .onProposalWithPOL p prop, s =>
      s.step p = .propose
      ∧ prop ∈ proposalsAt s.sent (s.round p)
      ∧ ∃ vr ∈ prop.polRound, vr < s.round p
          ∧ ExistsPrevoteQuorum M s.sent (some prop.value) vr
  | .onPrevoteQuorumValueFirstTime p prop, s =>
      s.step p = .prevote
      ∧ prop ∈ proposalsAt s.sent (s.round p)
      ∧ ExistsPrevoteQuorum M s.sent (some prop.value) (s.round p)
      ∧ M.valid prop.value
  | .onPrevoteQuorumValueLateUpdate p prop, s =>
      (s.step p = .precommit ∨ s.step p = .decided)
      ∧ (s.valid p).RoundLt (s.round p)
      ∧ prop ∈ proposalsAt s.sent (s.round p)
      ∧ ExistsPrevoteQuorum M s.sent (some prop.value) (s.round p)
      ∧ M.valid prop.value
  | .onPrevoteQuorumNil p, s =>
      s.step p = .prevote ∧ ExistsPrevoteQuorum M s.sent none (s.round p)
  | .precommitNil p, s => s.step p = .prevote
  | .onPrecommitQuorumValue p prop, s =>
      s.decision p = none
      ∧ prop ∈ proposalsAt s.sent prop.round
      ∧ ExistsPrecommitQuorum M s.sent (some prop.value) prop.round
      ∧ M.valid prop.value
  | .advanceRound p, s => s.step p ≠ .decided
  | .skipRound p r, s =>
      s.step p ≠ .decided ∧ ExistsMessageAt s.sent r ∧ s.round p < r

/-- This definition gives the next state of each action. Each case is a record
update, so a field that the action does not write keeps its value.

`onProposalWithPOL` reads the proof of lock round as `polRound.getD 0`. The
guard of that action forces `polRound = some vr`, so the default is never
read. A total function needs one, and `0` is the smallest round. -/
def effect (M : Model Validator Value) [DecidableEq Validator]
    [DecidableEq Value] :
    Action Validator Value → State Validator Value → State Validator Value
  | .propose r v vr, s => { s with sent := s.sent ∪ {proposalMsg r v vr} }
  | .prevoteNil p, s =>
      { s with sent := s.sent ∪ {prevoteMsg p (s.round p) none},
               step := Function.update s.step p .prevote }
  | .onProposalNoPOL p prop, s =>
      { s with
          sent := s.sent ∪
            {prevoteMsg p (s.round p)
              (voteForFresh M.valid (s.locked p) prop.value)},
          step := Function.update s.step p .prevote }
  | .onProposalWithPOL p prop, s =>
      { s with
          sent := s.sent ∪
            {prevoteMsg p (s.round p)
              (voteForPOL M.valid (s.locked p) prop.value
                (prop.polRound.getD 0))},
          step := Function.update s.step p .prevote }
  | .onPrevoteQuorumValueFirstTime p prop, s =>
      { s with
          sent := s.sent ∪ {precommitMsg p (s.round p) (some prop.value)},
          locked := Function.update s.locked p
            ⟨some prop.value, some (s.round p)⟩,
          valid := Function.update s.valid p
            ⟨some prop.value, some (s.round p)⟩,
          step := Function.update s.step p .precommit }
  | .onPrevoteQuorumValueLateUpdate p prop, s =>
      { s with
          valid := Function.update s.valid p
            ⟨some prop.value, some (s.round p)⟩ }
  | .onPrevoteQuorumNil p, s =>
      { s with sent := s.sent ∪ {precommitMsg p (s.round p) none},
               step := Function.update s.step p .precommit }
  | .precommitNil p, s =>
      { s with sent := s.sent ∪ {precommitMsg p (s.round p) none},
               step := Function.update s.step p .precommit }
  | .onPrecommitQuorumValue p prop, s =>
      { s with decision := Function.update s.decision p (some prop.value),
               step := Function.update s.step p .decided }
  | .advanceRound p, s =>
      { s with round := Function.update s.round p (s.round p + 1),
               step := Function.update s.step p .propose }
  | .skipRound p r, s =>
      { s with round := Function.update s.round p r,
               step := Function.update s.step p .propose }

/-! ## Next-state relation and reachability -/

section Dynamics

variable [DecidableEq Validator] [DecidableEq Value]

/-- This definition is the next-state relation: a legal, enabled action takes
`s` to `s'`. -/
def Next (M : Model Validator Value) (s s' : State Validator Value) : Prop :=
  ∃ a, legal M a ∧ enabled M a s ∧ s' = effect M a s

/-- This type collects the reachable states: each initial state, and each
state that a legal, enabled action gives from a reachable state. -/
inductive Reachable (M : Model Validator Value) :
    State Validator Value → Prop where
  -- An initial state is reachable.
  | init {s : State Validator Value} (h : Init s) : Reachable M s
  -- A legal, enabled action leads to a reachable state.
  | step {s : State Validator Value} {a : Action Validator Value}
      (hs : Reachable M s) (hl : legal M a) (he : enabled M a s) :
      Reachable M (effect M a s)

end Dynamics

/-! ## Safety properties -/

/-- This definition is Agreement: two validators that have decided hold the
same decision. -/
def Agreement (M : Model Validator Value) (s : State Validator Value) : Prop :=
  ∀ p ∈ M.validators, ∀ q ∈ M.validators,
    s.decision p ≠ none → s.decision q ≠ none → s.decision p = s.decision q

/-- This definition is Validity: a validator decides only a valid value. -/
def Validity (M : Model Validator Value) (s : State Validator Value) : Prop :=
  ∀ p ∈ M.validators, ∀ v, s.decision p = some v → M.valid v

end TendermintLean.Operational
