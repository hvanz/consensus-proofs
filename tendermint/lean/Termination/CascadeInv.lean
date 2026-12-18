/-
The global invariants of the cascade, the proof of the round lemma.

These invariants are about the honest proposals, the valid round of a
validator, and the honest precommits. The cascade reads them at the hypothesis
state of the round lemma.
-/
import Termination.LockWindow

namespace TendermintLean.Termination

open TendermintLean.PartialSync TendermintLean.Temporal
open TendermintLean.Byzantine (Context FaultModel)
open TendermintLean.Async (Weighting)

variable {Validator Value : Type} [ctx : Context Validator Value]
  [DecidableEq Validator] [DecidableEq Value]

omit ctx [DecidableEq Validator] [DecidableEq Value] in
theorem roundLeOpt_refl (x : Option Nat) : RoundLeOpt x x := by
  cases x <;> simp [RoundLeOpt]

section Invariants

variable {T : Timing} {F : FaultModel Validator}

/-- An honest validator sends at most one precommit in each round. -/
def PrecommitOncePerRound (F : FaultModel Validator) (s : State Validator Value) : Prop :=
  ∀ c, c ∉ F.faulty → ∀ r v1 v2, precommitMsg c r v1 ∈ sent s →
    precommitMsg c r v2 ∈ sent s → v1 = v2

/-- `PrecommitOncePerRound` holds in each reachable state. -/
theorem precommitOncePerRound_of_reachable {s : State Validator Value}
    (h : Reachable T F s) : PrecommitOncePerRound F s := by
  induction h with
  | @init s hi =>
    intro c _ r v1 _ hm
    have h0 : (s.sentTime (precommitMsg c r v1)).isSome = true := hm
    rw [hi.2.1 _] at h0
    cases h0
  | @step s a hs hl he ih =>
    intro c hc r v1 v2 h1 h2
    have hinv := sentInv_of_reachable hs
    have hfresh : ∀ v, precommitMsg c r v ∈ sent (effect T a s) →
        precommitMsg c r v ∉ sent s →
        (s.locals c).round = r ∧ (s.locals c).step = .prevote := by
      intro v hv hnot
      cases a with
      | onPrevoteQuorumValueFirstTime p _ | onPrevoteQuorumNil p | onTimeoutPrevote p =>
        have heq := (mem_sent_broadcast (p := p) hv).resolve_left hnot
        simp only [precommitMsg, Message.vote.injEq, Vote.mk.injEq, true_and] at heq
        obtain ⟨rfl, rfl, _⟩ := heq
        exact ⟨rfl, he.1⟩
      | propose p _ | onTimeoutPropose p | onProposalNoPOL p _ | onProposalWithPOL p _ =>
        have heq := (mem_sent_broadcast (p := p) hv).resolve_left hnot
        simp [precommitMsg, prevoteMsg, Byzantine.proposalMsg] at heq
      | faultyStep p M c' =>
        have heq := (mem_sent_broadcast (p := c') hv).resolve_left hnot
        have hs' := he.1
        rw [← heq] at hs'
        simp only [precommitMsg, Message.sender, Option.some.injEq] at hs'
        subst hs'
        exact absurd hl hc
      | _ => exact absurd hv hnot
    by_cases ho1 : precommitMsg c r v1 ∈ sent s <;> by_cases ho2 : precommitMsg c r v2 ∈ sent s
    · exact ih c hc r v1 v2 ho1 ho2
    · obtain ⟨hr, hst⟩ := hfresh v2 h2 ho2
      rcases (hinv _ ho1 c rfl hc).2.2 _ rfl rfl hr.symm with h | h <;> rw [hst] at h <;> cases h
    · obtain ⟨hr, hst⟩ := hfresh v1 h1 ho1
      rcases (hinv _ ho2 c rfl hc).2.2 _ rfl rfl hr.symm with h | h <;> rw [hst] at h <;> cases h
    · cases a with
      | onPrevoteQuorumValueFirstTime p _ | onPrevoteQuorumNil p | onTimeoutPrevote p
      | propose p _ | onTimeoutPropose p | onProposalNoPOL p _ | onProposalWithPOL p _ =>
        have e1 := (mem_sent_broadcast (p := p) h1).resolve_left ho1
        have e2 := (mem_sent_broadcast (p := p) h2).resolve_left ho2
        rw [← e2] at e1
        simp only [precommitMsg, Message.vote.injEq, Vote.mk.injEq] at e1
        exact e1.2.2.2
      | faultyStep p M c' =>
        have e1 := (mem_sent_broadcast (p := c') h1).resolve_left ho1
        have e2 := (mem_sent_broadcast (p := c') h2).resolve_left ho2
        rw [← e2] at e1
        simp only [precommitMsg, Message.vote.injEq, Vote.mk.injEq] at e1
        exact e1.2.2.2
      | _ => exact absurd h1 ho1

/-- An honest validator sends at most one proposal in each round. -/
def HonestProposalUnique (F : FaultModel Validator) (s : State Validator Value) : Prop :=
  ∀ q, q ∉ F.faulty → ∀ rr v1 v2 vr1 vr2,
    Byzantine.proposalMsg q rr v1 vr1 ∈ sent s → Byzantine.proposalMsg q rr v2 vr2 ∈ sent s →
    v1 = v2 ∧ vr1 = vr2

/-- `HonestProposalUnique` holds in each reachable state. -/
theorem honestProposalUnique_of_reachable {s : State Validator Value}
    (h : Reachable T F s) : HonestProposalUnique F s := by
  induction h with
  | @init s hi =>
    intro q _ rr v1 _ vr1 _ hm
    have h0 : (s.sentTime (Byzantine.proposalMsg q rr v1 vr1)).isSome = true := hm
    rw [hi.2.1 _] at h0
    cases h0
  | @step s a hs hl he ih =>
    intro q hq rr v1 v2 vr1 vr2 h1 h2
    have hinv := sentInv_of_reachable hs
    have hfresh : ∀ v vr, Byzantine.proposalMsg q rr v vr ∈ sent (effect T a s) →
        Byzantine.proposalMsg q rr v vr ∉ sent s →
        (s.locals q).round = rr ∧
          ¬ ∃ m ∈ Byzantine.proposalsAt (sent s) (s.locals q).round, m.sender = some q := by
      intro v vr hv hnot
      cases a with
      | propose p _ =>
        have heq := (mem_sent_broadcast (p := p) hv).resolve_left hnot
        simp only [Byzantine.proposalMsg, Message.prop.injEq, Proposal.mk.injEq,
          Option.some.injEq] at heq
        obtain ⟨rfl, rfl, _, _⟩ := heq
        exact ⟨rfl, he.2.2.1⟩
      | onPrevoteQuorumValueFirstTime p _ | onPrevoteQuorumNil p | onTimeoutPrevote p
      | onTimeoutPropose p | onProposalNoPOL p _ | onProposalWithPOL p _ =>
        have heq := (mem_sent_broadcast (p := p) hv).resolve_left hnot
        simp [precommitMsg, prevoteMsg, Byzantine.proposalMsg] at heq
      | faultyStep p M c' =>
        have heq := (mem_sent_broadcast (p := c') hv).resolve_left hnot
        have hs' := he.1
        rw [← heq] at hs'
        simp only [Byzantine.proposalMsg, Message.sender, Option.some.injEq] at hs'
        subst hs'
        exact absurd hl hq
      | _ => exact absurd hv hnot
    by_cases ho1 : Byzantine.proposalMsg q rr v1 vr1 ∈ sent s <;>
      by_cases ho2 : Byzantine.proposalMsg q rr v2 vr2 ∈ sent s
    · exact ih q hq rr v1 v2 vr1 vr2 ho1 ho2
    · obtain ⟨hr, hno⟩ := hfresh v2 vr2 h2 ho2
      exact absurd ⟨⟨some q, rr, v1, vr1⟩, ⟨ho1, hr.symm⟩, rfl⟩ hno
    · obtain ⟨hr, hno⟩ := hfresh v1 vr1 h1 ho1
      exact absurd ⟨⟨some q, rr, v2, vr2⟩, ⟨ho2, hr.symm⟩, rfl⟩ hno
    · cases a with
      | propose p _ | onPrevoteQuorumValueFirstTime p _ | onPrevoteQuorumNil p
      | onTimeoutPrevote p | onTimeoutPropose p | onProposalNoPOL p _
      | onProposalWithPOL p _ =>
        have e1 := (mem_sent_broadcast (p := p) h1).resolve_left ho1
        have e2 := (mem_sent_broadcast (p := p) h2).resolve_left ho2
        rw [← e2] at e1
        simp only [Byzantine.proposalMsg, Message.prop.injEq, Proposal.mk.injEq] at e1
        exact ⟨e1.2.2.1, e1.2.2.2⟩
      | faultyStep p M c' =>
        have e1 := (mem_sent_broadcast (p := c') h1).resolve_left ho1
        have e2 := (mem_sent_broadcast (p := c') h2).resolve_left ho2
        rw [← e2] at e1
        simp only [Byzantine.proposalMsg, Message.prop.injEq, Proposal.mk.injEq] at e1
        exact ⟨e1.2.2.1, e1.2.2.2⟩
      | _ => exact absurd h1 ho1

/-- The valid round of a validator is below its round in the step
`propose`. -/
def ValidStrictAtPropose (s : State Validator Value) : Prop :=
  ∀ c, (s.locals c).step = .propose → (s.locals c).valid.RoundLt (s.locals c).round

set_option linter.unnecessarySimpa false in
/-- `ValidStrictAtPropose` holds in each reachable state. -/
theorem validStrictAtPropose_of_reachable {s : State Validator Value}
    (h : Reachable T F s) : ValidStrictAtPropose s := by
  induction h with
  | @init s hi =>
    intro c _
    rw [hi.1 c]
    simp [Byzantine.LocalState.init, LockState.unset, LockState.RoundLt]
  | @step s a hs _ he ih =>
    intro c hst
    by_cases hag : Action.agent a = some c
    · have ihc := ih c
      have hvb := validBelowRound_of_reachable hs c
      agent_split a hag
      all_goals
        simp only [enabled] at he
        (try dsimp only at hst ⊢)
        first
        | exact ihc (by simpa using hst)
        | (simp at hst; done)
        | (rcases he.1 with h | h <;> simp [h] at hst; done)
        | (intro x hx
           have := hvb x hx
           first | omega | (have := he.2.2; omega))
    · rw [effect_locals_of_ne a s hag] at hst ⊢
      exact ih c hst

end Invariants


/-- Only the two actions of `c` that set the valid record change it. -/
theorem effect_valid_of_not_set {T : Timing} (a : Action Validator Value)
    (s : State Validator Value) {c : Validator}
    (h1 : ∀ prop, a ≠ .onPrevoteQuorumValueFirstTime c prop)
    (h2 : ∀ prop, a ≠ .onPrevoteQuorumValueLateUpdate c prop) :
    ((effect T a s).locals c).valid = (s.locals c).valid := by
  by_cases hag : Action.agent a = some c
  · agent_split a hag
    all_goals first
      | rfl
      | exact absurd rfl (h1 _)
      | exact absurd rfl (h2 _)
  · rw [effect_locals_of_ne a s hag]

omit [DecidableEq Validator] [DecidableEq Value] in
/-- A proposal of the proposer of its round, in a pool, is the proposal
message of that proposer. -/
theorem proposalMsg_of_mem {X : Set (Message Validator Value)} {r : Nat}
    {prop : Proposal Validator Value} (h : prop ∈ Byzantine.proposalsFromProposerAt X r) :
    Byzantine.proposalMsg (ctx.proposer r) r prop.value prop.polRound ∈ X := by
  obtain ⟨⟨hm, hr⟩, hs⟩ := h
  have : Byzantine.proposalMsg (ctx.proposer r) r prop.value prop.polRound = .prop prop := by
    cases prop; simp_all [Byzantine.proposalMsg]
  rw [this]
  exact hm

section Valid

variable {T : Timing} {F : FaultModel Validator}

/-- A valid round has a valid value and a polka for it in `rcvd c`. -/
def ValidPrevoteBacked (F : FaultModel Validator) (s : State Validator Value) : Prop :=
  ∀ c k, (s.locals c).valid.round = some k →
    ∃ w, (s.locals c).valid.value = some w ∧ ctx.valid w
      ∧ Byzantine.ExistsPrevoteQuorum F (s.rcvd c) (some w) k

/-- `ValidPrevoteBacked` holds in each reachable state. -/
theorem validPrevoteBacked_of_reachable {s : State Validator Value}
    (h : Reachable T F s) : ValidPrevoteBacked F s := by
  induction h with
  | @init s hi =>
    intro c k hk
    rw [hi.1 c] at hk
    simp [Byzantine.LocalState.init, LockState.unset] at hk
  | @step s a _ _ he ih =>
    intro c k hk
    have hsub := rcvd_subset_effect (T := T) a s c
    by_cases h1 : ∃ prop, a = .onPrevoteQuorumValueFirstTime c prop
    · obtain ⟨prop, rfl⟩ := h1
      simp [effect, State.broadcast, State.setLocal] at hk ⊢
      subst hk
      exact ⟨he.2.2.2, Async.existsPrevoteQuorum_mono F Set.subset_union_left _ _ he.2.2.1⟩
    by_cases h2 : ∃ prop, a = .onPrevoteQuorumValueLateUpdate c prop
    · obtain ⟨prop, rfl⟩ := h2
      simp [effect, State.setLocal] at hk ⊢
      subst hk
      exact ⟨he.2.2.2.2, he.2.2.2.1⟩
    have hv := effect_valid_of_not_set (T := T) a s (fun p hp => h1 ⟨p, hp⟩)
      (fun p hp => h2 ⟨p, hp⟩)
    rw [hv] at hk ⊢
    obtain ⟨w, hw, hvw, hq⟩ := ih c k hk
    exact ⟨w, hw, hvw, Async.existsPrevoteQuorum_mono F hsub _ _ hq⟩

/-- A valid record comes from a sent proposal of the proposer of its round. -/
def ValidValueFromProposal (s : State Validator Value) : Prop :=
  ∀ c k w, (s.locals c).valid.round = some k → (s.locals c).valid.value = some w →
    ∃ vr, Byzantine.proposalMsg (ctx.proposer k) k w vr ∈ sent s

/-- `ValidValueFromProposal` holds in each reachable state. -/
theorem validValueFromProposal_of_reachable {s : State Validator Value}
    (h : Reachable T F s) : ValidValueFromProposal s := by
  induction h with
  | @init s hi =>
    intro c k w hk
    rw [hi.1 c] at hk
    simp [Byzantine.LocalState.init, LockState.unset] at hk
  | @step s a hs _ he ih =>
    intro c k w hk hw
    have hsent := sent_subset_effect (T := T) a s
    by_cases h1 : ∃ prop, a = .onPrevoteQuorumValueFirstTime c prop
    · obtain ⟨prop, rfl⟩ := h1
      simp [effect, State.broadcast, State.setLocal] at hk hw
      subst hk hw
      exact ⟨prop.polRound, hsent (rcvdSubsetSent_of_reachable hs c (proposalMsg_of_mem he.2.1))⟩
    by_cases h2 : ∃ prop, a = .onPrevoteQuorumValueLateUpdate c prop
    · obtain ⟨prop, rfl⟩ := h2
      simp [effect, State.setLocal] at hk hw
      subst hk hw
      exact ⟨prop.polRound, hsent (rcvdSubsetSent_of_reachable hs c
        (proposalMsg_of_mem he.2.2.1))⟩
    have hv := effect_valid_of_not_set (T := T) a s (fun p hp => h1 ⟨p, hp⟩)
      (fun p hp => h2 ⟨p, hp⟩)
    rw [hv] at hk hw
    obtain ⟨vr, hvr⟩ := ih c k w hk hw
    exact ⟨vr, hsent hvr⟩

/-- An honest proposal at round `rr` with the polka round `vr` has `vr` at or
above the valid round of its proposer, or the valid round is at or above
`rr`. -/
def ProposalValidRoundGap (F : FaultModel Validator) (s : State Validator Value) : Prop :=
  ∀ q rr v vr, q ∉ F.faulty → Byzantine.proposalMsg q rr v vr ∈ sent s →
    RoundLeOpt (s.locals q).valid.round vr ∨ ∃ x ∈ (s.locals q).valid.round, rr ≤ x

/-- `ProposalValidRoundGap` holds in each reachable state. -/
theorem proposalValidRoundGap_of_reachable {s : State Validator Value}
    (h : Reachable T F s) : ProposalValidRoundGap F s := by
  induction h with
  | @init s hi =>
    intro q rr v vr _ hm
    have h0 : (s.sentTime (Byzantine.proposalMsg q rr v vr)).isSome = true := hm
    rw [hi.2.1 _] at h0
    cases h0
  | @step s a hs hl he ih =>
    intro q rr v vr hq hm
    have hinv := sentInv_of_reachable hs
    by_cases hold : Byzantine.proposalMsg q rr v vr ∈ sent s
    · have hround := (hinv _ hold q rfl hq).1
      simp only [Byzantine.proposalMsg, Message.round] at hround
      by_cases h1 : ∃ prop, a = .onPrevoteQuorumValueFirstTime q prop
      · obtain ⟨prop, rfl⟩ := h1
        right
        simp [effect, State.broadcast, State.setLocal]
        exact hround
      by_cases h2 : ∃ prop, a = .onPrevoteQuorumValueLateUpdate q prop
      · obtain ⟨prop, rfl⟩ := h2
        right
        simp [effect, State.setLocal]
        exact hround
      rw [effect_valid_of_not_set (T := T) a s (fun p hp => h1 ⟨p, hp⟩)
        (fun p hp => h2 ⟨p, hp⟩)]
      exact ih q rr v vr hq hold
    · cases a with
      | propose p v' =>
        have heq := (mem_sent_broadcast (p := p) hm).resolve_left hold
        simp only [Byzantine.proposalMsg, Message.prop.injEq, Proposal.mk.injEq,
          Option.some.injEq] at heq
        obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
        exact Or.inl (roundLeOpt_refl _)
      | onPrevoteQuorumValueFirstTime p _ | onPrevoteQuorumNil p | onTimeoutPrevote p
      | onTimeoutPropose p | onProposalNoPOL p _ | onProposalWithPOL p _ =>
        have heq := (mem_sent_broadcast (p := p) hm).resolve_left hold
        simp [precommitMsg, prevoteMsg, Byzantine.proposalMsg] at heq
      | faultyStep p M c' =>
        have heq := (mem_sent_broadcast (p := c') hm).resolve_left hold
        have hs' := he.1
        rw [← heq] at hs'
        simp only [Byzantine.proposalMsg, Message.sender, Option.some.injEq] at hs'
        subst hs'
        exact absurd hl hq
      | _ => exact absurd hm hold

end Valid


/-- Only the actions of `q` that clear the propose timer, or that enter a
round, change the propose timer of `q`. -/
theorem effect_proposeTimer {T : Timing} (a : Action Validator Value)
    (s : State Validator Value) {q : Validator} (h0 : a ≠ .onTimeoutPropose q)
    (h1 : ∀ prop, a ≠ .onProposalNoPOL q prop) (h2 : ∀ prop, a ≠ .onProposalWithPOL q prop)
    (h3 : a ≠ .onTimeoutPrecommit q) (h4 : ∀ r, a ≠ .skipRound q r) :
    (effect T a s).timer q .propose = s.timer q .propose := by
  by_cases hag : Action.agent a = some q
  · agent_split a hag
    all_goals first
      | rfl
      | exact absurd rfl h0
      | exact absurd rfl (h1 _)
      | exact absurd rfl (h2 _)
      | exact absurd rfl h3
      | exact absurd rfl (h4 _)
      | simp [Function.update_apply]
  · rw [effect_timer_of_ne a s hag]

section Timers

variable {T : Timing} {F : FaultModel Validator}

/-- A proposal of an honest proposer is justified at its send time. -/
def ProposalJustified (F : FaultModel Validator) (s : State Validator Value) : Prop :=
  ∀ rr v vr tp, ctx.proposer rr ∉ F.faulty →
    s.sentTime (Byzantine.proposalMsg (ctx.proposer rr) rr v vr) = some tp →
    Justified F s rr v tp

/-- `ProposalJustified` holds in each reachable state. -/
theorem proposalJustified_of_reachable {s : State Validator Value}
    (h : Reachable T F s) : ProposalJustified F s := by
  induction h with
  | @init s hi =>
    intro rr v vr tp _ ht
    rw [hi.2.1 _] at ht
    cases ht
  | @step s a hs hl he ih =>
    intro rr v vr tp hq ht
    have hstab : SentTimeStable s (effect T a s) := fun m t hm =>
      sentTime_stable_effect hs hl he hm
    by_cases hold : Byzantine.proposalMsg (ctx.proposer rr) rr v vr ∈ sent s
    · obtain ⟨t0, ht0⟩ : ∃ t0, s.sentTime (Byzantine.proposalMsg (ctx.proposer rr) rr v vr)
          = some t0 := by
        have h0 : (s.sentTime (Byzantine.proposalMsg (ctx.proposer rr) rr v vr)).isSome =
          true := hold
        cases hz : s.sentTime (Byzantine.proposalMsg (ctx.proposer rr) rr v vr) with
        | none => rw [hz] at h0; cases h0
        | some t0 => exact ⟨t0, rfl⟩
      rw [hstab _ _ ht0] at ht
      cases ht
      exact justified_mono hstab (ih rr v vr _ hq ht0)
    have hm : Byzantine.proposalMsg (ctx.proposer rr) rr v vr ∈ sent (effect T a s) := by
      show ((effect T a s).sentTime _).isSome = true
      rw [ht]; rfl
    have htp := sentTime_of_new hold ht
    subst htp
    cases a with
    | propose p v' =>
      have heq := (mem_sent_broadcast (p := p) hm).resolve_left hold
      simp only [Byzantine.proposalMsg, Message.prop.injEq, Proposal.mk.injEq,
        Option.some.injEq] at heq
      obtain ⟨_, hr, hv, hvr⟩ := heq
      subst hr hv hvr
      refine ⟨(s.locals p).valid.round, s.now, ht, Nat.le_refl _, ?_⟩
      cases hk : (s.locals p).valid.round with
      | none => exact Or.inl rfl
      | some k =>
        right
        obtain ⟨w, hw, _, hq'⟩ := validPrevoteBacked_of_reachable hs p k hk
        have hvw : v = w := by
          have := he.2.2.2
          rw [hw] at this
          exact this
        subst hvw
        have hlt := validStrictAtPropose_of_reachable hs p he.1 k hk
        exact ⟨k, rfl, hlt, polkaDated_mono hstab (polkaDated_of_rcvd hs hq')⟩
    | onPrevoteQuorumValueFirstTime p _ | onPrevoteQuorumNil p | onTimeoutPrevote p
    | onTimeoutPropose p | onProposalNoPOL p _ | onProposalWithPOL p _ =>
      have heq := (mem_sent_broadcast (p := p) hm).resolve_left hold
      simp [precommitMsg, prevoteMsg, Byzantine.proposalMsg] at heq
    | faultyStep p M c' =>
      have heq := (mem_sent_broadcast (p := c') hm).resolve_left hold
      have hs' := he.1
      rw [← heq] at hs'
      simp only [Byzantine.proposalMsg, Message.sender, Option.some.injEq] at hs'
      subst hs'
      exact absurd hl hq
    | _ => exact absurd hm hold

/-- The precommit timer of a validator is at or below the clock plus the
precommit timeout of its round. -/
def PrecommitTimerLE (T : Timing) (s : State Validator Value) : Prop :=
  ∀ q t, s.timer q .precommit = some t → t ≤ s.now + T.precommit (s.locals q).round

/-- `PrecommitTimerLE` holds in each reachable state. -/
theorem precommitTimerLE_of_reachable {s : State Validator Value} (h : Reachable T F s) :
    PrecommitTimerLE T s := by
  induction h with
  | @init s hi =>
    intro q t ht
    rw [hi.2.2.2.1 q] at ht
    simp at ht
  | @step s a _ _ _ ih =>
    intro q t ht
    have hnow := now_le_effect (T := T) a s
    by_cases h1 : a = .scheduleTimeoutPrecommit q
    · subst h1
      simp [effect, State.setTimer, State.setTimers] at ht
      subst ht
      simp [effect, State.setTimer, State.setTimers]
    by_cases h2 : a = .onTimeoutPrecommit q
    · subst h2
      simp [effect, State.setEnteredAt, State.setTimers, State.setLocal, resetTimers] at ht
    by_cases h3 : ∃ r, a = .skipRound q r
    · obtain ⟨r, rfl⟩ := h3
      simp [effect, State.setEnteredAt, State.setTimers, State.setLocal, resetTimers] at ht
    have h3' : ∀ r, a ≠ .skipRound q r := fun r hr => h3 ⟨r, hr⟩
    rw [effect_precommitTimer a s h1 h2 h3'] at ht
    rw [effect_round_of_not_enter a s h2 h3']
    have := ih q t ht
    omega

/-- The clock is at or below the deadline of the precommit timer of an honest
validator that has not decided. -/
def PrecommitDeadlineNotPassed (F : FaultModel Validator) (s : State Validator Value) :
    Prop :=
  ∀ q, q ∉ F.faulty → (s.locals q).step ≠ .decided → ∀ t, s.timer q .precommit = some t →
    s.now ≤ t

/-- `PrecommitDeadlineNotPassed` holds in each reachable state. -/
theorem precommitDeadlineNotPassed_of_reachable {s : State Validator Value}
    (h : Reachable T F s) : PrecommitDeadlineNotPassed F s := by
  induction h with
  | @init s hi =>
    intro q _ _ t ht
    rw [hi.2.2.2.1 q] at ht
    simp at ht
  | @step s a hs _ he ih =>
    intro q hq hst t ht
    by_cases htick : a = .tick
    · subst htick
      have hle := ih q hq hst t ht
      show s.now + 1 ≤ t
      apply Nat.lt_of_le_of_ne hle
      intro heq
      apply he.2.1
      exact ⟨q, hq, (canCompute_iff T F q s).1 ⟨.onTimeoutPrecommit q, trivial, rfl, hst, t, ht,
        Nat.le_of_eq heq.symm⟩⟩
    rw [effect_now_of_ne_tick s htick]
    by_cases h1 : a = .scheduleTimeoutPrecommit q
    · subst h1
      simp [effect, State.setTimer, State.setTimers] at ht
      omega
    by_cases h2 : a = .onTimeoutPrecommit q
    · subst h2
      simp [effect, State.setEnteredAt, State.setTimers, State.setLocal, resetTimers] at ht
    by_cases h3 : ∃ r, a = .skipRound q r
    · obtain ⟨r, rfl⟩ := h3
      simp [effect, State.setEnteredAt, State.setTimers, State.setLocal, resetTimers] at ht
    have h3' : ∀ r, a ≠ .skipRound q r := fun r hr => h3 ⟨r, hr⟩
    rw [effect_precommitTimer a s h1 h2 h3'] at ht
    apply ih q hq _ t ht
    intro hd
    apply hst
    by_cases hdec : ∃ prop, a = .onPrecommitQuorumValue q prop
    · obtain ⟨prop, rfl⟩ := hdec
      simp [effect, State.setLocal, State.setDecidedRound]
    · have hadv := localAdvance_effect he q
      unfold LocalAdvance at hadv
      rw [effect_round_of_not_enter a s h2 h3'] at hadv
      have hr := hadv.2 rfl
      rw [hd] at hr
      revert hr
      cases ((effect T a s).locals q).step <;> simp [stepRank]

end Timers


section Entry

variable {T : Timing} {F : FaultModel Validator}

/-- A propose timer is the entry time of the round plus the propose timeout of
the round. -/
def ProposeTimerValue (T : Timing) (s : State Validator Value) : Prop :=
  ∀ q t, s.timer q .propose = some t →
    ∃ e, s.enteredAt q (s.locals q).round = some e ∧ t = e + T.propose (s.locals q).round

/-- `ProposeTimerValue` holds in each reachable state. -/
theorem proposeTimerValue_of_reachable {s : State Validator Value} (h : Reachable T F s) :
    ProposeTimerValue T s := by
  induction h with
  | @init s hi =>
    intro q t ht
    rw [hi.2.2.2.1 q] at ht
    simp at ht
    rw [hi.2.2.2.2.2.1 q, hi.1 q]
    simp [Byzantine.LocalState.init, ht]
  | @step s a _ _ _ ih =>
    intro q t ht
    by_cases h0 : a = .onTimeoutPropose q
    · subst h0
      simp [effect, State.broadcast, State.setStep, State.setLocal, State.setTimer,
        State.setTimers] at ht
    by_cases h1 : ∃ prop, a = .onProposalNoPOL q prop
    · obtain ⟨prop, rfl⟩ := h1
      simp [effect, State.broadcast, State.setStep, State.setLocal, State.setTimer,
        State.setTimers] at ht
    by_cases h2 : ∃ prop, a = .onProposalWithPOL q prop
    · obtain ⟨prop, rfl⟩ := h2
      simp [effect, State.broadcast, State.setStep, State.setLocal, State.setTimer,
        State.setTimers] at ht
    by_cases h3 : a = .onTimeoutPrecommit q
    · subst h3
      simp [effect, State.setEnteredAt, State.setTimers, State.setLocal, resetTimers] at ht ⊢
      omega
    by_cases h4 : ∃ r, a = .skipRound q r
    · obtain ⟨r, rfl⟩ := h4
      simp [effect, State.setEnteredAt, State.setTimers, State.setLocal, resetTimers] at ht ⊢
      omega
    have h4' : ∀ r, a ≠ .skipRound q r := fun r hr => h4 ⟨r, hr⟩
    rw [effect_proposeTimer a s h0 (fun p hp => h1 ⟨p, hp⟩) (fun p hp => h2 ⟨p, hp⟩) h3 h4']
      at ht
    rw [effect_round_of_not_enter a s h3 h4', effect_enteredAt_of_not_enter a s h3 h4']
    exact ih q t ht

/-- An entry time of a round at or below the round of `c` stays. -/
theorem enteredAt_stable {a : Action Validator Value} {s : State Validator Value}
    (he : enabled T F a s) {c : Validator} {rr : Nat} (hrr : rr ≤ (s.locals c).round) :
    (effect T a s).enteredAt c rr = s.enteredAt c rr := by
  by_cases h3 : a = .onTimeoutPrecommit c
  · subst h3
    simp only [effect, State.setEnteredAt, State.setTimers, State.setLocal, Function.update_self]
    rw [Function.update_of_ne (by omega)]
  by_cases h4 : ∃ r, a = .skipRound c r
  · obtain ⟨r, rfl⟩ := h4
    have := he.2.2
    simp only [effect, State.setEnteredAt, State.setTimers, State.setLocal, Function.update_self]
    rw [Function.update_of_ne (by omega)]
  rw [effect_enteredAt_of_not_enter a s h3 fun r hr => h4 ⟨r, hr⟩]

/-- An honest prevote of round `rr` follows the entry of its sender into `rr`,
and follows a proposal of the proposer of `rr` or the propose timeout of
`rr`. -/
def PrevoteNeedsProposalOrTimeout (T : Timing) (F : FaultModel Validator)
    (s : State Validator Value) : Prop :=
  ∀ c rr w tw, c ∉ F.faulty → s.sentTime (prevoteMsg c rr w) = some tw →
    ∃ e, s.enteredAt c rr = some e ∧
      ((∃ v vr tp, s.sentTime (Byzantine.proposalMsg (ctx.proposer rr) rr v vr) = some tp
          ∧ tp ≤ tw)
        ∨ e + T.propose rr ≤ tw)

/-- `PrevoteNeedsProposalOrTimeout` holds in each reachable state. -/
theorem prevoteNeedsProposalOrTimeout_of_reachable {s : State Validator Value}
    (h : Reachable T F s) : PrevoteNeedsProposalOrTimeout T F s := by
  induction h with
  | @init s hi =>
    intro c rr w tw _ ht
    rw [hi.2.1 _] at ht
    cases ht
  | @step s a hs hl he ih =>
    intro c rr w tw hc ht
    have hstab : SentTimeStable s (effect T a s) := fun m t hm =>
      sentTime_stable_effect hs hl he hm
    by_cases hold : prevoteMsg c rr w ∈ sent s
    · obtain ⟨t0, ht0⟩ : ∃ t0, s.sentTime (prevoteMsg c rr w) = some t0 := by
        have h0 : (s.sentTime (prevoteMsg c rr w)).isSome = true := hold
        cases hz : s.sentTime (prevoteMsg c rr w) with
        | none => rw [hz] at h0; cases h0
        | some t0 => exact ⟨t0, rfl⟩
      rw [hstab _ _ ht0] at ht
      cases ht
      have hrr := ((sentInv_of_reachable hs) _ hold c rfl hc).1
      simp only [prevoteMsg, Message.round] at hrr
      obtain ⟨e, he', hor⟩ := ih c rr w _ hc ht0
      refine ⟨e, by rw [enteredAt_stable he hrr]; exact he', ?_⟩
      rcases hor with ⟨v, vr, tp, h1, h2⟩ | h1
      · exact Or.inl ⟨v, vr, tp, hstab _ _ h1, h2⟩
      · exact Or.inr h1
    have hm : prevoteMsg c rr w ∈ sent (effect T a s) := by
      show ((effect T a s).sentTime _).isSome = true
      rw [ht]; rfl
    have htw := sentTime_of_new hold ht
    subst htw
    have hentry : ∃ e, (effect T a s).enteredAt c (s.locals c).round = some e
        ∧ s.enteredAt c (s.locals c).round = some e := by
      obtain ⟨e, he'⟩ := Option.ne_none_iff_exists'.mp (enteredCurrentRound_of_reachable hs c)
      exact ⟨e, by rw [enteredAt_stable he (Nat.le_refl _)]; exact he', he'⟩
    cases a with
    | onTimeoutPropose p =>
      have heq := (mem_sent_broadcast (p := p) hm).resolve_left hold
      simp only [prevoteMsg, Message.vote.injEq, Vote.mk.injEq, true_and] at heq
      obtain ⟨rfl, rfl, _⟩ := heq
      obtain ⟨t, ht', hle⟩ := he.2
      obtain ⟨e, he1, rfl⟩ := proposeTimerValue_of_reachable hs c t ht'
      obtain ⟨e', he2, he3⟩ := hentry
      rw [he1] at he3
      cases he3
      exact ⟨e, he2, Or.inr hle⟩
    | onProposalNoPOL p prop | onProposalWithPOL p prop =>
      have heq := (mem_sent_broadcast (p := p) hm).resolve_left hold
      simp only [prevoteMsg, Message.vote.injEq, Vote.mk.injEq, true_and] at heq
      obtain ⟨rfl, rfl, _⟩ := heq
      obtain ⟨e, he2, _⟩ := hentry
      obtain ⟨tp, h1, h2⟩ := sentTime_of_rcvd hs (proposalMsg_of_mem he.2.1)
      exact ⟨e, he2, Or.inl ⟨prop.value, prop.polRound, tp, hstab _ _ h1, h2⟩⟩
    | propose p _ | onPrevoteQuorumValueFirstTime p _ | onPrevoteQuorumNil p
    | onTimeoutPrevote p =>
      have heq := (mem_sent_broadcast (p := p) hm).resolve_left hold
      simp [precommitMsg, prevoteMsg, Byzantine.proposalMsg] at heq
    | faultyStep p M c' =>
      have heq := (mem_sent_broadcast (p := c') hm).resolve_left hold
      have hs' := he.1
      rw [← heq] at hs'
      simp only [prevoteMsg, Message.sender, Option.some.injEq] at hs'
      subst hs'
      exact absurd hl hc
    | _ => exact absurd hm hold

end Entry


/-! ## The entry window -/

section EntryWindow

variable {T : Timing} {F : FaultModel Validator}

/-- A dated precommit quorum after a step was dated before the step, or the
clock is at or below the date. -/
theorem anyPrecommitDated_back {s : State Validator Value} {a : Action Validator Value}
    (hs : Reachable T F s) (hl : legal F a) (he : enabled T F a s) {lr t : Nat}
    (h : AnyPrecommitDated F (effect T a s) lr t) :
    AnyPrecommitDated F s lr t ∨ s.now ≤ t := by
  obtain ⟨Q, hQ, hx⟩ := h
  by_cases hall : ∀ x ∈ Q, ∃ v tx, s.sentTime (precommitMsg x lr v) = some tx ∧ tx ≤ t
  · exact Or.inl ⟨Q, hQ, hall⟩
  · right
    apply Classical.byContradiction
    intro hlt
    apply hall
    intro x hxQ
    obtain ⟨v, tx, h1, h2⟩ := hx x hxQ
    rcases sentTime_effect_cases hs hl he h1 with h3 | h3
    · exact ⟨v, tx, h3, h2⟩
    · omega

omit [DecidableEq Validator] [DecidableEq Value] in
/-- Before a tick at `t + delta` or later, the members of a dated precommit
quorum are precommit senders in `rcvd c`. -/
theorem delivered_anyPrecommit {s : State Validator Value} (he : enabled T F .tick s)
    {c : Validator} (hc : c ∉ F.faulty) {lr t : Nat} (hgst : T.gst ≤ t)
    (hnow : t + T.delta ≤ s.now) (hd : AnyPrecommitDated F s lr t) :
    ∃ Q ∈ F.byzQuorum, Q ⊆ Byzantine.voteSendersAt (s.rcvd c) .precommit lr := by
  obtain ⟨Q, hQ, hx⟩ := hd
  refine ⟨Q, hQ, fun x hxQ => ?_⟩
  obtain ⟨v, tx, h1, h2⟩ := hx x hxQ
  exact mem_voteSendersAt_precommit (rcvd_of_tick_enabled he hc h1 h2 hgst hnow)

/-- The three clauses of the entry window at `c`, the round `lr` and the date
`t`. -/
def EWClauses (T : Timing) (s : State Validator Value) (c : Validator) (lr t : Nat) :
    Prop :=
  ((s.locals c).step ≠ .decided → (s.locals c).round < lr → s.now ≤ t + T.delta)
  ∧ ((s.locals c).step ≠ .decided → (s.locals c).round = lr →
      s.timer c .precommit = none → s.now ≤ t + T.delta)
  ∧ ((s.locals c).step ≠ .decided → (s.locals c).round = lr →
      ∀ tp, s.timer c .precommit = some tp → tp ≤ t + T.delta + T.precommit lr)

/-- This definition is `EntryWindowCore`. A precommit quorum of round `lr` dated
at `t` after GST bounds the time that each honest validator can spend below
round `lr`, or in round `lr` before it sets its precommit timer. -/
def EntryWindowCore (T : Timing) (W : Weighting Validator) (s : State Validator Value) :
    Prop :=
  ∀ c lr t, c ∉ W.faulty → T.gst ≤ t → AnyPrecommitDated W.toFaultModel s lr t →
    EWClauses T s c lr t

omit ctx [DecidableEq Validator] [DecidableEq Value] in
theorem ew_same {s s' : State Validator Value} {c : Validator} {lr t : Nat}
    (I : EWClauses T s c lr t) (hnow : s'.now = s.now)
    (hr : (s'.locals c).round = (s.locals c).round)
    (hst : (s'.locals c).step ≠ .decided → (s.locals c).step ≠ .decided)
    (htm : s'.timer c .precommit = s.timer c .precommit) : EWClauses T s' c lr t := by
  obtain ⟨I1, I2, I3⟩ := I
  unfold EWClauses
  rw [hnow, hr, htm]
  exact ⟨fun h => I1 (hst h), fun h => I2 (hst h), fun h => I3 (hst h)⟩

omit ctx [DecidableEq Validator] [DecidableEq Value] in
theorem ew_arm {s s' : State Validator Value} {c : Validator} {lr t : Nat}
    (I : EWClauses T s c lr t) (hnow : s'.now = s.now)
    (hr : (s'.locals c).round = (s.locals c).round)
    (hst : (s'.locals c).step = (s.locals c).step) (hst0 : (s.locals c).step ≠ .decided)
    (htm0 : s.timer c .precommit = none)
    (htm : s'.timer c .precommit = some (s.now + T.precommit (s.locals c).round)) :
    EWClauses T s' c lr t := by
  obtain ⟨I1, I2, _⟩ := I
  unfold EWClauses
  rw [hnow, hr, hst, htm]
  refine ⟨I1, fun _ _ h => by simp at h, fun _ h tp htp => ?_⟩
  simp only [Option.some.injEq] at htp
  have := I2 hst0 h htm0
  rw [← htp, h]
  omega

omit ctx [DecidableEq Validator] [DecidableEq Value] in
theorem ew_decide {s' : State Validator Value} {c : Validator} {lr t : Nat}
    (hst : (s'.locals c).step = .decided) : EWClauses T s' c lr t := by
  unfold EWClauses
  rw [hst]
  exact ⟨fun h => absurd rfl h, fun h => absurd rfl h, fun h => absurd rfl h⟩

omit ctx [DecidableEq Validator] [DecidableEq Value] in
theorem ew_enter_round {s s' : State Validator Value} {c : Validator} {lr t : Nat}
    (I : EWClauses T s c lr t) (hnow : s'.now = s.now)
    (hr : (s.locals c).round < (s'.locals c).round) (hst0 : (s.locals c).step ≠ .decided)
    (htm : s'.timer c .precommit = none) : EWClauses T s' c lr t := by
  obtain ⟨I1, _, _⟩ := I
  unfold EWClauses
  rw [hnow, htm]
  exact ⟨fun _ h => I1 hst0 (by omega), fun _ h _ => I1 hst0 (by omega),
    fun _ _ tp htp => by simp at htp⟩

/-- `EntryWindowCore` holds in each reachable state. -/
theorem entryWindowCore_of_reachable {W : Weighting Validator} {s : State Validator Value}
    (h : Reachable T W.toFaultModel s) : EntryWindowCore T W s := by
  induction h with
  | @init s hi =>
    intro c lr t _ _ _
    have hnow : s.now = 0 := hi.2.2.2.2.1
    refine ⟨fun _ _ => by omega, fun _ _ _ => by omega, fun _ _ tp htp => ?_⟩
    rw [hi.2.2.2.1 c] at htp
    simp at htp
  | @step s a hs hl he ih =>
    intro c lr t hc hgst hq'
    have hs' : Reachable T W.toFaultModel (effect T a s) := .step hs hl he
    by_cases hnew : ¬ AnyPrecommitDated W.toFaultModel s lr t
    · have hle : s.now ≤ t := (anyPrecommitDated_back hs hl he hq').resolve_left hnew
      have htick : a ≠ .tick := by
        rintro rfl
        exact hnew hq'
      have hnow' := effect_now_of_ne_tick (T := T) s htick
      refine ⟨fun _ _ => by omega, fun _ _ _ => by omega, fun _ hr tp htp => ?_⟩
      have := precommitTimerLE_of_reachable hs' c tp htp
      rw [hr, hnow'] at this
      omega
    have hq := Classical.not_not.mp hnew
    have I := ih c lr t hc hgst hq
    by_cases htick : a = .tick
    · subst htick
      obtain ⟨I1, I2, I3⟩ := I
      have hno : canCompute T W.toFaultModel c s → False := fun hcc =>
        he.2.1 ⟨c, hc, (canCompute_iff T _ c s).1 hcc⟩
      have hup : s.now ≤ t + T.delta → (t + T.delta ≤ s.now →
          canCompute T W.toFaultModel c s) → s.now + 1 ≤ t + T.delta := by
        intro h1 h2
        apply Nat.lt_of_le_of_ne h1
        intro heq
        exact hno (h2 (Nat.le_of_eq heq.symm))
      refine ⟨fun hd hr => hup (I1 hd hr) fun hn => ?_,
        fun hd hr hto => hup (I2 hd hr hto) fun hn => ?_, I3⟩
      · obtain ⟨Q, hQ, hsub⟩ := delivered_anyPrecommit he hc hgst hn hq
        exact ⟨.skipRound c lr, trivial, rfl, hd,
          ⟨Q, byzQuorum_weak hQ, fun x hx => Or.inr (hsub hx)⟩, hr⟩
      · obtain ⟨Q, hQ, hsub⟩ := delivered_anyPrecommit he hc hgst hn hq
        have hr' : (s.locals c).round = lr := hr
        exact ⟨.scheduleTimeoutPrecommit c, trivial, rfl, hd, hto, Q, hQ,
          by rw [hr']; exact hsub⟩
    have hnow' := effect_now_of_ne_tick (T := T) s htick
    by_cases hfz : ¬ (a.isComputation ∧ a.agent = some c)
    · obtain ⟨h1, h2, _, _, _⟩ := frozen_effect (T := T) hc hl he hfz
      unfold EWClauses
      rw [h1, h2, hnow']
      exact I
    obtain ⟨hca, hag⟩ := Classical.not_not.mp hfz
    cases a with
    | deliver _ | faultyStep _ _ _ | tick => exact hca.elim
    | scheduleTimeoutPrecommit p =>
      simp only [Action.agent, Option.some.injEq] at hag; subst hag
      exact ew_arm I hnow' rfl rfl he.1 he.2.1 (by simp [effect, State.setTimer, State.setTimers])
    | onPrecommitQuorumValue p _ =>
      simp only [Action.agent, Option.some.injEq] at hag; subst hag
      exact ew_decide (by simp [effect, State.setLocal, State.setDecidedRound])
    | onTimeoutPrecommit p =>
      simp only [Action.agent, Option.some.injEq] at hag; subst hag
      exact ew_enter_round I hnow'
        (by simp [effect, State.setEnteredAt, State.setTimers, State.setLocal]) he.1
        (by simp [effect, State.setEnteredAt, State.setTimers, State.setLocal, resetTimers])
    | skipRound p r =>
      simp only [Action.agent, Option.some.injEq] at hag; subst hag
      exact ew_enter_round I hnow'
        (by simpa [effect, State.setEnteredAt, State.setTimers, State.setLocal] using he.2.2)
        he.1 (by simp [effect, State.setEnteredAt, State.setTimers, State.setLocal, resetTimers])
    | propose p v =>
      exact ew_same I hnow' rfl id rfl
    | onPrevoteQuorumValueLateUpdate p prop =>
      simp only [Action.agent, Option.some.injEq] at hag; subst hag
      exact ew_same I hnow' (by simp [effect, State.setLocal])
        (by simp [effect, State.setLocal]) rfl
    | onTimeoutPropose p | onProposalNoPOL p _ | onProposalWithPOL p _
    | onPrevoteQuorumValueFirstTime p _ | onPrevoteQuorumNil p | onTimeoutPrevote p
    | scheduleTimeoutPrevote p =>
      simp only [Action.agent, Option.some.injEq] at hag; subst hag
      exact ew_same I hnow'
        (by simp [effect, State.broadcast, State.setStep, State.setLocal, State.setTimer,
          State.setTimers])
        (fun _ => by rw [he.1]; simp)
        (by simp [effect, State.broadcast, State.setStep, State.setLocal, State.setTimer,
          State.setTimers])

end EntryWindow


/-! ## The decision of a round, and the case split -/

/-- The evidence of a decision at round `r`: a proposal of the proposer of `r`
for a valid value `v`, and a precommit quorum for `v` at `r`, both sent. -/
def DecideEvidence (W : Weighting Validator) (r : Nat) (s : State Validator Value) : Prop :=
  ∃ v, ctx.valid v ∧ (∃ vr, Byzantine.proposalMsg (ctx.proposer r) r v vr ∈ sent s)
    ∧ ∃ Q ∈ W.toFaultModel.byzQuorum, ∀ x ∈ Q, precommitMsg x r (some v) ∈ sent s

/-- The evidence of a decision leads to an honest decision. -/
theorem quorumDecides {T : Timing} {W : Weighting Validator}
    {σ : Nat → State Validator Value} (h : Spec T W σ) {r i : Nat}
    (hd : DecideEvidence W r (σ i)) : ∃ j, i ≤ j ∧ SomeCorrectDecided W (σ j) := by
  obtain ⟨v, hv, ⟨vr, hp⟩, Q, hQ, hx⟩ := hd
  obtain ⟨c, hc⟩ := W.honestNonEmpty
  obtain ⟨j, hij, hsub⟩ := deliver_eventually h hc (X := sent (σ i)) (i := i) (fun _ hm => hm)
  have hcert : Cert W.toFaultModel c ⟨some (ctx.proposer r), r, v, vr⟩ (σ j) := by
    refine ⟨⟨⟨hsub hp, rfl⟩, rfl⟩, ⟨Q, hQ, fun x hxQ => ?_⟩, hv⟩
    exact ⟨⟨.precommit, x, r, some v⟩, ⟨⟨hsub (hx x hxQ), rfl⟩, rfl, rfl⟩, rfl⟩
  obtain ⟨k, hjk, hk⟩ := decide_eventually h hc hcert
  exact ⟨k, Nat.le_trans hij hjk, c, hc, hk⟩

/-- Case A of the round lemma: each proposal of the proposer of `r` has a polka
round at or above the valid round of the proposer. -/
def CaseA (r : Nat) (s : State Validator Value) : Prop :=
  ∀ v vr, Byzantine.proposalMsg (ctx.proposer r) r v vr ∈ sent s →
    RoundLeOpt (s.locals (ctx.proposer r)).valid.round vr

/-- Case B of the round lemma: a polka for a valid value at round `r`, dated
after GST and at or before the entry of `p` into `r`, with its justification. -/
def EarlyPolka (T : Timing) (W : Weighting Validator) (p : Validator) (r : Nat)
    (s : State Validator Value) : Prop :=
  ∃ v t, ctx.valid v ∧ T.gst ≤ t ∧ (∀ e, s.enteredAt p r = some e → t ≤ e)
    ∧ PolkaDated W.toFaultModel s r (some v) t ∧ Justified W.toFaultModel s r v t

/-- The hypothesis of the round lemma gives Case A or Case B. -/
theorem lemma5HypSplit {T : Timing} {W : Weighting Validator} {s : State Validator Value}
    (hs : Reachable T W.toFaultModel s) {p : Validator} {r : Nat}
    (hh : Lemma5Hyp T W p r s) : CaseA r s ∨ EarlyPolka T W p r s := by
  obtain ⟨hgst, _, _, ⟨hent, hrounds, _⟩, hq, _, _⟩ := hh
  by_cases hA : CaseA r s
  · exact Or.inl hA
  right
  obtain ⟨v, vr, hprop, hnot⟩ : ∃ v vr,
      Byzantine.proposalMsg (ctx.proposer r) r v vr ∈ sent s
      ∧ ¬ RoundLeOpt (s.locals (ctx.proposer r)).valid.round vr := by
    apply Classical.byContradiction
    intro hno
    apply hA
    intro v vr hp
    apply Classical.byContradiction
    intro hn
    exact hno ⟨v, vr, hp, hn⟩
  -- The valid round of the proposer is `r`.
  have hgap := proposalValidRoundGap_of_reachable hs (ctx.proposer r) r v vr hq hprop
  obtain ⟨x, hx, hrx⟩ := hgap.resolve_left hnot
  have hxr : r = x := by
    have h1 := validBelowRound_of_reachable hs (ctx.proposer r) x hx
    have h2 := hrounds (ctx.proposer r) hq
    omega
  subst hxr
  obtain ⟨w, hw, hvw, hpq⟩ := validPrevoteBacked_of_reachable hs (ctx.proposer r) r hx
  obtain ⟨vr2, hvr2⟩ := validValueFromProposal_of_reachable hs (ctx.proposer r) r w hx hw
  have hwv : w = v :=
    (honestProposalUnique_of_reachable hs (ctx.proposer r) hq r w v vr2 vr hvr2 hprop).1
  subst hwv
  -- The proposal is justified at its send time.
  obtain ⟨tp, htp⟩ : ∃ tp, s.sentTime (Byzantine.proposalMsg (ctx.proposer r) r w vr) = some tp := by
    have h0 : (s.sentTime (Byzantine.proposalMsg (ctx.proposer r) r w vr)).isSome = true := hprop
    cases hz : s.sentTime (Byzantine.proposalMsg (ctx.proposer r) r w vr) with
    | none => rw [hz] at h0; cases h0
    | some tp => exact ⟨tp, rfl⟩
  have hj := proposalJustified_of_reachable hs r w vr tp hq htp
  have hle := sentTimeLeNow_of_reachable hs _ tp htp
  refine ⟨w, s.now, hvw, Nat.le_of_lt hgst, fun e he => ?_, polkaDated_of_rcvd hs hpq,
    justified_weaken hle hj⟩
  rw [hent] at he
  cases he
  exact Nat.le_refl _

end TendermintLean.Termination
