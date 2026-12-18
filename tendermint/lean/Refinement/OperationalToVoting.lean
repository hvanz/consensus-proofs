/-
The refinement proof that `Operational` refines `Voting`.

The chain has no type of behaviours, so the refinement proof is a step lemma:
one reachable state, one legal and enabled action, and an action map whose
`none` is a stuttering step. Reachability then transfers, and Agreement with
it.

The refinement mapping drops `round`, `step` and `valid`. It is the identity on
`sent`, on `locked` and on `decision`, and the two layers share one `Model`,
so no constant conversion appears.
-/
import Operational.Invariants
import Voting.Agreement

namespace TendermintLean.Refinement.OperationalToVoting

open TendermintLean.Abstract TendermintLean.Operational

variable {Validator Value : Type} {M : Model Validator Value}
  {s : State Validator Value}

/-- This definition is the refinement mapping. It drops the three variables the
Voting layer does not have. -/
def proj (s : State Validator Value) : Voting.State Validator Value :=
  ⟨s.sent, s.locked, s.decision⟩

/-- This function gives the Voting action that a prevote message maps to.
A nil prevote is `prevoteNil`; a value prevote is `prevoteValue`. -/
def prevoteAction (p : Validator) (r : Nat) :
    Option Value → Voting.Action Validator Value
  | some w => .prevoteValue p r w
  | none => .prevoteNil p r

/-- Both branches of `prevoteAction` broadcast the same message shape. -/
theorem voting_effect_prevoteAction [DecidableEq Validator] (p : Validator)
    (r : Nat) (x : Option Value) (t : Voting.State Validator Value) :
    Voting.effect (prevoteAction p r x) t = t.broadcast (prevoteMsg p r x) := by
  cases x <;> rfl

/-- This definition is the action map. `none` is a stuttering step.

`onPrevoteQuorumValueLateUpdate`, `advanceRound` and `skipRound` write only
variables that the refinement mapping drops, so they stutter. The two proposal
actions branch on the vote they emit, which is why the map reads the state. -/
def refineAction (M : Model Validator Value) [DecidableEq Value] :
    Action Validator Value → State Validator Value →
      Option (Voting.Action Validator Value)
  | .propose r v vr, _ => some (.propose r v vr)
  | .prevoteNil p, s => some (.prevoteNil p (s.round p))
  | .onProposalNoPOL p prop, s =>
      some (prevoteAction p (s.round p)
        (voteForFresh M.valid (s.locked p) prop.value))
  | .onProposalWithPOL p prop, s =>
      some (prevoteAction p (s.round p)
        (voteForPOL M.valid (s.locked p) prop.value (prop.polRound.getD 0)))
  | .onPrevoteQuorumValueFirstTime p prop, s =>
      some (.precommitValue p (s.round p) prop.value)
  | .onPrevoteQuorumValueLateUpdate _ _, _ => none
  | .onPrevoteQuorumNil p, s => some (.precommitNil p (s.round p))
  | .precommitNil p, s => some (.precommitNil p (s.round p))
  | .onPrecommitQuorumValue p prop, _ => some (.decide p prop.value)
  | .advanceRound _, _ => none
  | .skipRound _ _, _ => none

/-- What one concrete step has to show: either the image does not move, or it
moves by one legal and enabled abstract action. -/
def stepOrStutter (M : Model Validator Value) [DecidableEq Validator]
    [DecidableEq Value] (a : Action Validator Value)
    (s : State Validator Value) : Prop :=
  match refineAction M a s with
  | none => proj (effect M a s) = proj s
  | some b =>
      Voting.legal M b ∧ Voting.enabled M b (proj s)
        ∧ proj (effect M a s) = Voting.effect b (proj s)

/-- The refinement mapping takes an initial state to an initial `Voting`
state. -/
theorem init_proj (h : Init s) : Voting.Init (proj s) :=
  ⟨h.1, h.2.1, h.2.2.1⟩

section Simulation

variable [DecidableEq Validator] [DecidableEq Value]

/-- This theorem is the step lemma.

Only the round and step discipline is needed. Every lock condition that the
abstract guard asks for is already in the `if` of the concrete effect. -/
theorem sim {a : Action Validator Value} (hp : VoteStepProgress s)
    (hl : legal M a) (he : enabled M a s) : stepOrStutter M a s := by
  cases a with
  | propose r v vr => exact ⟨trivial, trivial, rfl⟩
  | prevoteNil p =>
      exact ⟨hl, ⟨noPrevoteAtOrAboveRound_inPropose hp he,
        noPrecommitAtOrAboveRound_inPropose hp he⟩, rfl⟩
  | onProposalNoPOL p prop =>
      obtain ⟨hst, hprop, _⟩ := he
      have hnp := noPrevoteAtOrAboveRound_inPropose hp hst
      have hnpc := noPrecommitAtOrAboveRound_inPropose hp hst
      have hex : ExistsProposal s.sent prop.value (s.round p) :=
        ⟨prop, hprop.1, hprop.2, rfl⟩
      show Voting.legal M (prevoteAction p (s.round p) _)
        ∧ Voting.enabled M (prevoteAction p (s.round p) _) (proj s)
        ∧ proj (effect M (Action.onProposalNoPOL p prop) s)
            = Voting.effect (prevoteAction p (s.round p) _) (proj s)
      rcases hv : voteForFresh M.valid (s.locked p) prop.value with _ | w
      · exact ⟨hl, ⟨hnp, hnpc⟩, by
          rw [voting_effect_prevoteAction]
          simp only [proj, effect, Voting.State.broadcast, hv]⟩
      · obtain ⟨rfl, hval, hlock⟩ := voteForFresh_eq_some hv
        refine ⟨hl, ⟨hnp, hnpc, hval, hex, ?_⟩, ?_⟩
        · rcases hlock with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
        · rw [voting_effect_prevoteAction]
          simp only [proj, effect, Voting.State.broadcast, hv]
  | onProposalWithPOL p prop =>
      obtain ⟨hst, hprop, vr, hvrmem, hvrlt, hpolka⟩ := he
      have hnp := noPrevoteAtOrAboveRound_inPropose hp hst
      have hnpc := noPrecommitAtOrAboveRound_inPropose hp hst
      have hex : ExistsProposal s.sent prop.value (s.round p) :=
        ⟨prop, hprop.1, hprop.2, rfl⟩
      have hgetd : prop.polRound.getD 0 = vr := by
        rw [Option.mem_def] at hvrmem
        rw [hvrmem]
        rfl
      show Voting.legal M (prevoteAction p (s.round p) _)
        ∧ Voting.enabled M (prevoteAction p (s.round p) _) (proj s)
        ∧ proj (effect M (Action.onProposalWithPOL p prop) s)
            = Voting.effect (prevoteAction p (s.round p) _) (proj s)
      rcases hv : voteForPOL M.valid (s.locked p) prop.value
          (prop.polRound.getD 0) with _ | w
      · exact ⟨hl, ⟨hnp, hnpc⟩, by
          rw [voting_effect_prevoteAction]
          simp only [proj, effect, Voting.State.broadcast, hv]⟩
      · obtain ⟨rfl, hval, hlock⟩ := voteForPOL_eq_some hv
        refine ⟨hl, ⟨hnp, hnpc, hval, hex, ?_⟩, ?_⟩
        · rcases hlock with h1 | h2
          · rw [hgetd] at h1
            exact Or.inr (Or.inr ⟨vr, hvrlt, hpolka, h1⟩)
          · exact Or.inr (Or.inl h2)
        · rw [voting_effect_prevoteAction]
          simp only [proj, effect, Voting.State.broadcast, hv]
  | onPrevoteQuorumValueFirstTime p prop =>
      obtain ⟨hst, _, hpolka, hvalid⟩ := he
      exact ⟨hl, ⟨noPrecommitAtOrAboveRound_inPrevote hp hst,
        noHigherRoundPrevote hp, hvalid, hpolka⟩, rfl⟩
  | onPrevoteQuorumValueLateUpdate p prop => exact rfl
  | onPrevoteQuorumNil p =>
      exact ⟨hl, ⟨noPrecommitAtOrAboveRound_inPrevote hp he.1,
        noHigherRoundPrevote hp⟩, rfl⟩
  | precommitNil p =>
      exact ⟨hl, ⟨noPrecommitAtOrAboveRound_inPrevote hp he,
        noHigherRoundPrevote hp⟩, rfl⟩
  | onPrecommitQuorumValue p prop =>
      obtain ⟨hdec, _, hcommit, hvalid⟩ := he
      exact ⟨hl, ⟨hdec, hvalid, prop.round, hcommit⟩, rfl⟩
  | advanceRound p => exact rfl
  | skipRound p r => exact rfl

/-- The refinement proof transfers reachability. -/
theorem reachable_proj (h : Reachable M s) : Voting.Reachable M (proj s) := by
  induction h with
  | init hi => exact .init (init_proj hi)
  | @step t a hs hl he ih =>
      have hstep := sim (voteStepProgress_of_reachable hs) hl he
      unfold stepOrStutter at hstep
      rcases hr : refineAction M a t with _ | b
      · rw [hr] at hstep
        rw [hstep]
        exact ih
      · rw [hr] at hstep
        obtain ⟨hlb, heb, hef⟩ := hstep
        rw [hef]
        exact ih.step hlb heb

/-- This theorem proves Agreement for the `Operational` layer, by transfer.

Agreement mentions `decision` only, and the refinement mapping is the identity
there, so the abstract property unfolds to the concrete one with no restatement.
-/
theorem agreement (h : Reachable M s) : Agreement M s :=
  Voting.agreement (reachable_proj h)

end Simulation

end TendermintLean.Refinement.OperationalToVoting
