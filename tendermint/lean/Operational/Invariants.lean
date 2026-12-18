/-
The invariant of the `Operational` layer that the refinement needs.

`VoteStepProgress` is the round and step discipline: a validator votes only in
its current round, and it has not yet cast the vote of the step it is in. The
Voting guards `NoPrevoteAtOrAboveRound`, `NoHigherRoundPrevote` and
`NoPrecommitAtOrAboveRound` all follow from it, and the refinement needs
exactly these guards.
-/
import Operational.Spec
import Prelude.Compat

namespace TendermintLean.Operational

open TendermintLean.Abstract

variable {Validator Value : Type} {M : Model Validator Value}
  {s : State Validator Value}

/-! ## The round and step discipline -/

/-- This definition checks the votes of one validator, against its round and its
step. -/
def ProgressAt (s : State Validator Value) (p : Validator) : Prop :=
  -- Every vote of `p` sits at or below its current round.
  (∀ k : VoteKind, ∀ m ∈ sentVotes s.sent k, m.sender = p →
      m.round ≤ s.round p)
  -- In step propose, `p` has not prevoted in its current round.
  ∧ (s.step p = .propose →
      ∀ m ∈ sentVotes s.sent .prevote, m.sender = p → m.round < s.round p)
  -- Before step precommit, `p` has not precommitted in its current round.
  ∧ ((s.step p = .propose ∨ s.step p = .prevote) →
      ∀ m ∈ sentVotes s.sent .precommit, m.sender = p → m.round < s.round p)

/-- This definition checks the round and step discipline, for every
validator. -/
def VoteStepProgress (s : State Validator Value) : Prop := ∀ p, ProgressAt s p

/-! ## Preservation -/

section Preservation

/-- An initial state satisfies the discipline. -/
theorem voteStepProgress_init (h : Init s) : VoteStepProgress s := by
  obtain ⟨hsent, _⟩ := h
  have hempty : ∀ (k : VoteKind) (m : Vote Validator Value),
      m ∉ sentVotes s.sent k := by
    intro k m hm
    rw [hsent] at hm
    simp [sentVotes] at hm
  exact fun p => ⟨fun k m hm => absurd hm (hempty k m),
    fun _ m hm => absurd hm (hempty _ m),
    fun _ m hm => absurd hm (hempty _ m)⟩

/-- This theorem proves preservation for an action that adds one vote of its
agent at the agent's current round. The action also moves the agent's step
forward.

Six of the eleven actions have this shape: the three that prevote and the
three that precommit. -/
theorem voteStepProgress_emit [DecidableEq Validator]
    {s s' : State Validator Value} {p : Validator}
    {x : Vote Validator Value} {st : Step} (h : VoteStepProgress s)
    (hsent : s'.sent = s.sent ∪ {Message.vote x})
    (hstep : s'.step = Function.update s.step p st) (hround : s'.round = s.round)
    (hx : x.sender = p) (hxr : x.round = s.round p) (hprop : st ≠ Step.propose)
    (hpre : x.kind = .precommit → st ≠ Step.prevote)
    (hbefore : x.kind = .prevote →
      ∀ m ∈ sentVotes s.sent .precommit, m.sender = p → m.round < s.round p) :
    VoteStepProgress s' := by
  intro q
  obtain ⟨h1, h2, h3⟩ := h q
  have hmem : ∀ (k : VoteKind) (m : Vote Validator Value),
      m ∈ sentVotes s'.sent k ↔
        m ∈ sentVotes s.sent k ∨ (m = x ∧ m.kind = k) := by
    intro k m
    rw [hsent, mem_sentVotes_union_singleton]
    simp
  by_cases hq : q = p
  · have hstq : s'.step q = st := by rw [hstep, Function.update_apply, ite_eq_left hq]
    have hrq : s'.round q = s.round p := by rw [hround, hq]
    refine ⟨?_, ?_, ?_⟩
    · intro k m hm hms
      rcases (hmem k m).1 hm with hm' | ⟨e, _⟩
      · rw [hround]; exact h1 k m hm' hms
      · subst e; rw [hrq, hxr]
    · intro hst
      rw [hstq] at hst
      exact absurd hst hprop
    · intro hst m hm hms
      rcases (hmem .precommit m).1 hm with hm' | ⟨e, hk⟩
      · by_cases hxk : x.kind = VoteKind.prevote
        · rw [hrq]; exact hbefore hxk m hm' (hms.trans hq)
        · have hxk' : x.kind = VoteKind.precommit := by
            cases hkx : x.kind
            · exact absurd hkx hxk
            · rfl
          rcases hst with hst | hst <;> rw [hstq] at hst
          · exact absurd hst hprop
          · exact absurd hst (hpre hxk')
      · subst e
        rcases hst with hst | hst <;> rw [hstq] at hst
        · exact absurd hst hprop
        · exact absurd hst (hpre hk)
  · have hstq : s'.step q = s.step q := by
      rw [hstep, Function.update_apply, ite_eq_right hq]
    have hrq : s'.round q = s.round q := by rw [hround]
    have hold : ∀ (k : VoteKind) (m : Vote Validator Value),
        m ∈ sentVotes s'.sent k → m.sender = q → m ∈ sentVotes s.sent k := by
      intro k m hm hms
      rcases (hmem k m).1 hm with hm' | ⟨e, _⟩
      · exact hm'
      · subst e; exact absurd (hms.symm.trans hx) hq
    refine ⟨?_, ?_, ?_⟩
    · intro k m hm hms; rw [hrq]; exact h1 k m (hold k m hm hms) hms
    · intro hst m hm hms
      rw [hstq] at hst; rw [hrq]
      exact h2 hst m (hold _ m hm hms) hms
    · intro hst m hm hms
      rw [hstq] at hst; rw [hrq]
      exact h3 hst m (hold _ m hm hms) hms

/-- This theorem proves preservation for an action that adds no vote and keeps
the round and the step. `propose` and `onPrevoteQuorumValueLateUpdate` have this
shape. -/
theorem voteStepProgress_noVote {s s' : State Validator Value}
    (h : VoteStepProgress s)
    (hvotes : ∀ k, sentVotes s'.sent k = sentVotes s.sent k)
    (hstep : s'.step = s.step) (hround : s'.round = s.round) :
    VoteStepProgress s' := by
  intro q
  obtain ⟨h1, h2, h3⟩ := h q
  refine ⟨?_, ?_, ?_⟩
  · intro k m hm hms; rw [hvotes] at hm; rw [hround]; exact h1 k m hm hms
  · intro hst m hm hms
    rw [hvotes] at hm; rw [hstep] at hst; rw [hround]
    exact h2 hst m hm hms
  · intro hst m hm hms
    rw [hvotes] at hm; rw [hstep] at hst; rw [hround]
    exact h3 hst m hm hms

/-- This theorem proves preservation for an action that adds no vote, keeps the
round, and moves the agent past step prevote. `onPrecommitQuorumValue` has this
shape. -/
theorem voteStepProgress_settle [DecidableEq Validator]
    {s s' : State Validator Value} {p : Validator}
    {st : Step} (h : VoteStepProgress s)
    (hvotes : ∀ k, sentVotes s'.sent k = sentVotes s.sent k)
    (hstep : s'.step = Function.update s.step p st) (hround : s'.round = s.round)
    (hprop : st ≠ Step.propose) (hpre : st ≠ Step.prevote) :
    VoteStepProgress s' := by
  intro q
  obtain ⟨h1, h2, h3⟩ := h q
  by_cases hq : q = p
  · have hstq : s'.step q = st := by rw [hstep, Function.update_apply, ite_eq_left hq]
    refine ⟨?_, ?_, ?_⟩
    · intro k m hm hms; rw [hvotes] at hm; rw [hround]; exact h1 k m hm hms
    · intro hst; rw [hstq] at hst; exact absurd hst hprop
    · intro hst
      rcases hst with hst | hst <;> rw [hstq] at hst
      · exact absurd hst hprop
      · exact absurd hst hpre
  · have hstq : s'.step q = s.step q := by
      rw [hstep, Function.update_apply, ite_eq_right hq]
    refine ⟨?_, ?_, ?_⟩
    · intro k m hm hms; rw [hvotes] at hm; rw [hround]; exact h1 k m hm hms
    · intro hst m hm hms
      rw [hvotes] at hm; rw [hstq] at hst; rw [hround]
      exact h2 hst m hm hms
    · intro hst m hm hms
      rw [hvotes] at hm; rw [hstq] at hst; rw [hround]
      exact h3 hst m hm hms

/-- This theorem proves preservation for an action that raises the agent's round
and returns it to step propose. `advanceRound` and `skipRound` have this shape.
-/
theorem voteStepProgress_advance [DecidableEq Validator]
    {s s' : State Validator Value} {p : Validator}
    {r : Nat} (h : VoteStepProgress s)
    (hvotes : ∀ k, sentVotes s'.sent k = sentVotes s.sent k)
    (hstep : s'.step = Function.update s.step p Step.propose)
    (hround : s'.round = Function.update s.round p r) (hr : s.round p < r) :
    VoteStepProgress s' := by
  intro q
  obtain ⟨h1, h2, h3⟩ := h q
  by_cases hq : q = p
  · have hrq : s'.round q = r := by rw [hround, Function.update_apply, ite_eq_left hq]
    have hsq : s.round q = s.round p := by rw [hq]
    refine ⟨?_, ?_, ?_⟩
    · intro k m hm hms
      rw [hvotes] at hm; rw [hrq]
      have := h1 k m hm hms; omega
    · intro _ m hm hms
      rw [hvotes] at hm; rw [hrq]
      have := h1 .prevote m hm hms; omega
    · intro _ m hm hms
      rw [hvotes] at hm; rw [hrq]
      have := h1 .precommit m hm hms; omega
  · have hrq : s'.round q = s.round q := by
      rw [hround, Function.update_apply, ite_eq_right hq]
    have hstq : s'.step q = s.step q := by
      rw [hstep, Function.update_apply, ite_eq_right hq]
    refine ⟨?_, ?_, ?_⟩
    · intro k m hm hms; rw [hvotes] at hm; rw [hrq]; exact h1 k m hm hms
    · intro hst m hm hms
      rw [hvotes] at hm; rw [hstq] at hst; rw [hrq]
      exact h2 hst m hm hms
    · intro hst m hm hms
      rw [hvotes] at hm; rw [hstq] at hst; rw [hrq]
      exact h3 hst m hm hms

/-- Every enabled action keeps the discipline. -/
theorem voteStepProgress_effect [DecidableEq Validator] [DecidableEq Value]
    {a : Action Validator Value} (h : VoteStepProgress s) (he : enabled M a s) :
    VoteStepProgress (effect M a s) := by
  cases a with
  | propose r v vr =>
      exact voteStepProgress_noVote h (fun k => sentVotes_union_prop _ k) rfl rfl
  | prevoteNil p =>
      exact voteStepProgress_emit (x := ⟨.prevote, p, s.round p, none⟩)
        (st := .prevote) h rfl rfl rfl rfl rfl (by simp) (by simp)
        (fun _ => (h p).2.2 (Or.inl he))
  | onProposalNoPOL p prop =>
      exact voteStepProgress_emit
        (x := ⟨.prevote, p, s.round p,
          voteForFresh M.valid (s.locked p) prop.value⟩)
        (st := .prevote) h rfl rfl rfl rfl rfl (by simp) (by simp)
        (fun _ => (h p).2.2 (Or.inl he.1))
  | onProposalWithPOL p prop =>
      exact voteStepProgress_emit
        (x := ⟨.prevote, p, s.round p,
          voteForPOL M.valid (s.locked p) prop.value (prop.polRound.getD 0)⟩)
        (st := .prevote) h rfl rfl rfl rfl rfl (by simp) (by simp)
        (fun _ => (h p).2.2 (Or.inl he.1))
  | onPrevoteQuorumValueFirstTime p prop =>
      exact voteStepProgress_emit
        (x := ⟨.precommit, p, s.round p, some prop.value⟩)
        (st := .precommit) h rfl rfl rfl rfl rfl (by simp) (by simp) (by simp)
  | onPrevoteQuorumValueLateUpdate p prop =>
      exact voteStepProgress_noVote h (fun _ => rfl) rfl rfl
  | onPrevoteQuorumNil p =>
      exact voteStepProgress_emit (x := ⟨.precommit, p, s.round p, none⟩)
        (st := .precommit) h rfl rfl rfl rfl rfl (by simp) (by simp) (by simp)
  | precommitNil p =>
      exact voteStepProgress_emit (x := ⟨.precommit, p, s.round p, none⟩)
        (st := .precommit) h rfl rfl rfl rfl rfl (by simp) (by simp) (by simp)
  | onPrecommitQuorumValue p prop =>
      exact voteStepProgress_settle (st := .decided) h (fun _ => rfl) rfl rfl
        (by simp) (by simp)
  | advanceRound p =>
      exact voteStepProgress_advance h (fun _ => rfl) rfl rfl (by omega)
  | skipRound p r =>
      exact voteStepProgress_advance h (fun _ => rfl) rfl rfl he.2.2

/-- The discipline holds in every reachable state. -/
theorem voteStepProgress_of_reachable [DecidableEq Validator]
    [DecidableEq Value] (h : Reachable M s) : VoteStepProgress s := by
  induction h with
  | init hi => exact voteStepProgress_init hi
  | step _ _ he ih => exact voteStepProgress_effect ih he

end Preservation

/-! ## The four Voting guards

The refinement maps each Operational action that sends a vote onto a Voting
action whose guard is one of these. -/

/-- This theorem proves `NoPrevoteAtOrAboveRound` at the current round of
`p`, in step propose. -/
theorem noPrevoteAtOrAboveRound_inPropose (h : VoteStepProgress s)
    {p : Validator} (hst : s.step p = .propose) :
    NoPrevoteAtOrAboveRound s.sent p (s.round p) := by
  rintro ⟨m, hm, hms, hr⟩
  exact absurd ((h p).2.1 hst m hm hms) (by omega)

/-- This theorem proves `NoPrecommitAtOrAboveRound` at the current round of
`p`, in step propose. -/
theorem noPrecommitAtOrAboveRound_inPropose (h : VoteStepProgress s)
    {p : Validator} (hst : s.step p = .propose) :
    NoPrecommitAtOrAboveRound s.sent p (s.round p) := by
  rintro ⟨m, hm, hms, hr⟩
  exact absurd ((h p).2.2 (Or.inl hst) m hm hms) (by omega)

/-- This theorem proves `NoPrecommitAtOrAboveRound` at the current round of
`p`, in step prevote. -/
theorem noPrecommitAtOrAboveRound_inPrevote (h : VoteStepProgress s)
    {p : Validator} (hst : s.step p = .prevote) :
    NoPrecommitAtOrAboveRound s.sent p (s.round p) := by
  rintro ⟨m, hm, hms, hr⟩
  exact absurd ((h p).2.2 (Or.inr hst) m hm hms) (by omega)

/-- This theorem proves `NoHigherRoundPrevote` at the current round of `p`.

It holds in every step, because the first conjunct of the discipline already
bounds every vote of `p` by its current round. -/
theorem noHigherRoundPrevote (h : VoteStepProgress s) {p : Validator} :
    NoHigherRoundPrevote s.sent p (s.round p) := by
  rintro ⟨m, hm, hms, hr⟩
  exact absurd ((h p).1 .prevote m hm hms) (by omega)

end TendermintLean.Operational
