/-
The timed invariants of `PartialSync`: bounds on the clock, on the timers and
on the send times.

Maximal progress gives most of them. While an honest validator can compute,
`tick` is disabled, so the clock does not pass the deadline of an honest
timer of the current step, or the delivery deadline of a pending message.
-/
import Termination.Quiescence
import Termination.Steps
import Termination.Clock

namespace TendermintLean.Termination

open TendermintLean.PartialSync TendermintLean.Temporal
open TendermintLean.Byzantine (Context FaultModel)
open TendermintLean.Async (Weighting)

variable {Validator Value : Type} [ctx : Context Validator Value]
  [DecidableEq Validator] [DecidableEq Value]

/-- An action changes the round entry times only of its own validator. -/
theorem effect_enteredAt_of_ne {T : Timing} (a : Action Validator Value)
    (s : State Validator Value) {q : Validator} (h : a.agent ≠ some q) :
    (effect T a s).enteredAt q = s.enteredAt q := by
  cases a <;> simp only [Action.agent, ne_eq, Option.some.injEq] at h <;> unfold_effect <;>
    simp [Ne.symm h]

/-- Only `tick` changes the clock. -/
theorem effect_now_of_ne_tick {T : Timing} {a : Action Validator Value}
    (s : State Validator Value) (h : a ≠ .tick) : (effect T a s).now = s.now := by
  cases a <;> first
    | exact absurd rfl h
    | simp [effect, State.broadcast, State.setLocal, State.setStep, State.setTimer,
        State.setTimers, State.setEnteredAt, State.setDecidedRound, State.receiveAvailable]

section Invariants

variable {T : Timing} {F : FaultModel Validator}

/-- A validator in the step `propose` has no prevote timer. -/
def ProposeStepPrevoteOff (s : State Validator Value) : Prop :=
  ∀ q, (s.locals q).step = .propose → s.timer q .prevote = none

/-- `ProposeStepPrevoteOff` holds in each reachable state. -/
theorem proposeStepPrevoteOff_of_reachable {s : State Validator Value}
    (h : Reachable T F s) : ProposeStepPrevoteOff s := by
  induction h with
  | init hi =>
    intro q _
    rw [hi.2.2.2.1 q]
    simp
  | @step s a _ _ he ih =>
    intro q hq
    by_cases hag : Action.agent a = some q
    · have ihq := ih q
      agent_split a hag
      all_goals
        simp only [enabled] at he
        (try dsimp only at hq ⊢)
        simp_all [resetTimers]
    · rw [effect_locals_of_ne a s hag] at hq
      rw [effect_timer_of_ne a s hag]
      exact ih q hq

/-- The clock is at or below the deadline of the prevote timer of an honest
validator in the step `prevote`. -/
def PrevoteDeadlineNotPassed (F : FaultModel Validator) (s : State Validator Value) :
    Prop :=
  ∀ q, q ∉ F.faulty → (s.locals q).step = .prevote → ∀ t, s.timer q .prevote = some t →
    s.now ≤ t

/-- `PrevoteDeadlineNotPassed` holds in each reachable state. -/
theorem prevoteDeadlineNotPassed_of_reachable {s : State Validator Value}
    (h : Reachable T F s) : PrevoteDeadlineNotPassed F s := by
  induction h with
  | init hi =>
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
      exact ⟨q, hq, (canCompute_iff T F q s).1 ⟨.onTimeoutPrevote q, trivial, rfl, hst, t, ht,
        Nat.le_of_eq heq.symm⟩⟩
    rw [effect_now_of_ne_tick s htick]
    by_cases hag : Action.agent a = some q
    · have ihq := ih q hq
      have hoff := proposeStepPrevoteOff_of_reachable hs q
      agent_split a hag
      all_goals
        simp only [enabled] at he
        (try dsimp only at hst ht ⊢)
        (try simp_all) <;> omega
    · rw [effect_locals_of_ne a s hag] at hst
      rw [effect_timer_of_ne a s hag] at ht
      exact ih q hq hst t ht

/-- The clock is at or below the delivery deadline of each pending message of
an honest validator. -/
def GossipDeadline (T : Timing) (F : FaultModel Validator) (s : State Validator Value) :
    Prop :=
  ∀ c m, c ∉ F.faulty → m ∈ sent s → m ∉ s.rcvd c → s.now ≤ deliveryDeadline T s m

/-- `GossipDeadline` holds in each reachable state. -/
theorem gossipDeadline_of_reachable {s : State Validator Value} (h : Reachable T F s) :
    GossipDeadline T F s := by
  induction h with
  | @init s hi =>
    intro c m _ hm
    have h0 : (s.sentTime m).isSome = true := hm
    rw [hi.2.1 m] at h0
    cases h0
  | @step s a hs hl he ih =>
    intro c m hc hm hmr
    by_cases htick : a = .tick
    · subst htick
      have hpend : (c, m) ∈ pendingDeliveries F s := ⟨hc, hm, hmr⟩
      exact he.2.2 _ hpend
    have hnow := effect_now_of_ne_tick (T := T) s htick
    by_cases hold : m ∈ sent s
    · obtain ⟨t0, ht0⟩ : ∃ t0, s.sentTime m = some t0 := by
        have : (s.sentTime m).isSome = true := hold
        cases hx : s.sentTime m with
        | none => rw [hx] at this; cases this
        | some t0 => exact ⟨t0, rfl⟩
      have hst := sentTime_stable_effect hs hl he ht0
      have := ih c m hc hold (fun h => hmr (rcvd_subset_effect a s c h))
      simp only [deliveryDeadline, hst, ht0, Option.getD_some] at this ⊢
      rw [hnow]
      exact this
    · obtain ⟨t1, ht1⟩ : ∃ t1, (effect T a s).sentTime m = some t1 := by
        have : ((effect T a s).sentTime m).isSome = true := hm
        cases hx : (effect T a s).sentTime m with
        | none => rw [hx] at this; cases this
        | some t1 => exact ⟨t1, rfl⟩
      have := sentTime_of_new hold ht1
      simp only [deliveryDeadline, ht1, Option.getD_some]
      rw [hnow]
      split <;> omega

/-- An honest validator sends at most one prevote in each round. -/
def PrevoteOncePerRound (F : FaultModel Validator) (s : State Validator Value) : Prop :=
  ∀ c, c ∉ F.faulty → ∀ r v1 v2, prevoteMsg c r v1 ∈ sent s → prevoteMsg c r v2 ∈ sent s →
    v1 = v2

/-- `PrevoteOncePerRound` holds in each reachable state. -/
theorem prevoteOncePerRound_of_reachable {s : State Validator Value}
    (h : Reachable T F s) : PrevoteOncePerRound F s := by
  induction h with
  | @init s hi =>
    intro c _ r v1 _ hm
    have h0 : (s.sentTime (prevoteMsg c r v1)).isSome = true := hm
    rw [hi.2.1 _] at h0
    cases h0
  | @step s a hs hl he ih =>
    intro c hc r v1 v2 h1 h2
    have hinv := sentInv_of_reachable hs
    -- A new prevote of `c` at `r` is sent only from the step `propose` of round `r`,
    -- when no prevote of `c` at `r` is sent.
    have hfresh : ∀ v, prevoteMsg c r v ∈ sent (effect T a s) → prevoteMsg c r v ∉ sent s →
        (s.locals c).round = r ∧ (s.locals c).step = .propose := by
      intro v hv hnot
      rcases sender_of_mem_sent_effect he hv with hold | hsender
      · exact absurd hold hnot
      · cases a with
        | onTimeoutPropose p | onProposalNoPOL p _ | onProposalWithPOL p _ =>
          rcases mem_sent_broadcast (p := p) hv with hold | heq
          · exact absurd hold hnot
          · simp only [prevoteMsg, Message.vote.injEq, Vote.mk.injEq] at heq
            obtain ⟨_, rfl, rfl, _⟩ := heq
            exact ⟨rfl, he.1⟩
        | propose p _ | onPrevoteQuorumValueFirstTime p _ | onPrevoteQuorumNil p
        | onTimeoutPrevote p =>
          rcases mem_sent_broadcast (p := p) hv with hold | heq
          · exact absurd hold hnot
          · simp [prevoteMsg, Byzantine.proposalMsg, precommitMsg] at heq
        | faultyStep p M c' =>
          simp only [Action.agent, prevoteMsg, Message.sender, Option.some.injEq] at hsender
          subst hsender
          exact absurd hl hc
        | _ => exact absurd hv hnot
    by_cases ho1 : prevoteMsg c r v1 ∈ sent s <;> by_cases ho2 : prevoteMsg c r v2 ∈ sent s
    · exact ih c hc r v1 v2 ho1 ho2
    · obtain ⟨hr, hst⟩ := hfresh v2 h2 ho2
      exact absurd hst ((hinv _ ho1 c rfl hc).2.1 _ rfl rfl hr.symm)
    · obtain ⟨hr, hst⟩ := hfresh v1 h1 ho1
      exact absurd hst ((hinv _ ho2 c rfl hc).2.1 _ rfl rfl hr.symm)
    · -- Both prevotes are new, so both are the one message of the step.
      rcases sender_of_mem_sent_effect he h1 with h | _
      · exact absurd h ho1
      cases a with
      | onTimeoutPropose p | onProposalNoPOL p _ | onProposalWithPOL p _
      | propose p _ | onPrevoteQuorumValueFirstTime p _ | onPrevoteQuorumNil p
      | onTimeoutPrevote p =>
        have e1 := (mem_sent_broadcast (p := p) h1).resolve_left ho1
        have e2 := (mem_sent_broadcast (p := p) h2).resolve_left ho2
        rw [← e2] at e1
        simp only [prevoteMsg, Message.vote.injEq, Vote.mk.injEq] at e1
        exact e1.2.2.2
      | faultyStep p M c' =>
        have e1 := (mem_sent_broadcast (p := c') h1).resolve_left ho1
        have e2 := (mem_sent_broadcast (p := c') h2).resolve_left ho2
        rw [← e2] at e1
        simp only [prevoteMsg, Message.vote.injEq, Vote.mk.injEq] at e1
        exact e1.2.2.2
      | _ => exact absurd h1 ho1

/-- Each round entry time is at or below the clock. -/
def EnteredAtLeNow (s : State Validator Value) : Prop :=
  ∀ c r t, s.enteredAt c r = some t → t ≤ s.now

/-- `EnteredAtLeNow` holds in each reachable state. -/
theorem enteredAtLeNow_of_reachable {s : State Validator Value} (h : Reachable T F s) :
    EnteredAtLeNow s := by
  induction h with
  | @init s hi =>
    intro c r t ht
    rw [hi.2.2.2.2.2.1 c] at ht
    rw [hi.2.2.2.2.1]
    by_cases hr : r = 0 <;> simp_all
  | @step s a _ _ _ ih =>
    intro c r t ht
    have hnow := now_le_effect (T := T) a s
    by_cases hag : Action.agent a = some c
    · have ihc := ih c
      agent_split a hag
      all_goals
        first
        | exact Nat.le_trans (ihc r t ht) hnow
        | (rw [Function.update_apply] at ht
           split at ht
           · cases ht; exact Nat.le_refl _
           · exact Nat.le_trans (ihc r t ht) hnow)
    · rw [effect_enteredAt_of_ne a s hag] at ht
      exact Nat.le_trans (ih c r t ht) hnow

/-- Each validator has an entry time for its round. -/
def EnteredCurrentRound (s : State Validator Value) : Prop :=
  ∀ c, s.enteredAt c (s.locals c).round ≠ none

/-- `EnteredCurrentRound` holds in each reachable state. -/
theorem enteredCurrentRound_of_reachable {s : State Validator Value}
    (h : Reachable T F s) : EnteredCurrentRound s := by
  induction h with
  | init hi =>
    intro c
    rw [hi.2.2.2.2.2.1 c, hi.1 c]
    simp [Byzantine.LocalState.init]
  | @step s a _ _ _ ih =>
    intro c
    by_cases hag : Action.agent a = some c
    · have ihc := ih c
      agent_split a hag
      all_goals simp_all
    · rw [effect_enteredAt_of_ne a s hag, effect_locals_of_ne a s hag]
      exact ih c

end Invariants


/-! ## Dated quorums -/

/-- A quorum of precommits of round `r`, for any values, each sent at or before
`t`. -/
def AnyPrecommitDated (F : FaultModel Validator) (s : State Validator Value) (r t : Nat) :
    Prop :=
  ∃ Q ∈ F.byzQuorum, ∀ x ∈ Q, ∃ v tx, s.sentTime (precommitMsg x r v) = some tx ∧ tx ≤ t

/-- A quorum of prevotes of round `r`, for any values, each sent at or before
`t`. -/
def AnyPrevoteDated (F : FaultModel Validator) (s : State Validator Value) (r t : Nat) :
    Prop :=
  ∃ Q ∈ F.byzQuorum, ∀ x ∈ Q, ∃ v tx, s.sentTime (prevoteMsg x r v) = some tx ∧ tx ≤ t

/-- A quorum of prevotes of round `r` for `v`, each sent at or before `t`. -/
def PolkaDated (F : FaultModel Validator) (s : State Validator Value) (r : Nat)
    (v : Option Value) (t : Nat) : Prop :=
  ∃ Q ∈ F.byzQuorum, ∀ x ∈ Q, ∃ tx, s.sentTime (prevoteMsg x r v) = some tx ∧ tx ≤ t

/-- The send times of `s` stay in `s'`. -/
def SentTimeStable (s s' : State Validator Value) : Prop :=
  ∀ m t, s.sentTime m = some t → s'.sentTime m = some t

omit ctx [DecidableEq Validator] [DecidableEq Value] in
theorem anyPrecommitDated_mono {F : FaultModel Validator} {s s' : State Validator Value}
    (h : SentTimeStable s s') {r t : Nat} (hd : AnyPrecommitDated F s r t) :
    AnyPrecommitDated F s' r t := by
  obtain ⟨Q, hQ, hx⟩ := hd
  exact ⟨Q, hQ, fun x hxQ => (hx x hxQ).elim fun v ⟨tx, h1, h2⟩ => ⟨v, tx, h _ _ h1, h2⟩⟩

omit ctx [DecidableEq Validator] [DecidableEq Value] in
theorem anyPrevoteDated_mono {F : FaultModel Validator} {s s' : State Validator Value}
    (h : SentTimeStable s s') {r t : Nat} (hd : AnyPrevoteDated F s r t) :
    AnyPrevoteDated F s' r t := by
  obtain ⟨Q, hQ, hx⟩ := hd
  exact ⟨Q, hQ, fun x hxQ => (hx x hxQ).elim fun v ⟨tx, h1, h2⟩ => ⟨v, tx, h _ _ h1, h2⟩⟩

omit ctx [DecidableEq Validator] [DecidableEq Value] in
theorem polkaDated_mono {F : FaultModel Validator} {s s' : State Validator Value}
    (h : SentTimeStable s s') {r : Nat} {v : Option Value} {t : Nat}
    (hd : PolkaDated F s r v t) : PolkaDated F s' r v t := by
  obtain ⟨Q, hQ, hx⟩ := hd
  exact ⟨Q, hQ, fun x hxQ => (hx x hxQ).elim fun tx ⟨h1, h2⟩ => ⟨tx, h _ _ h1, h2⟩⟩

/-- A received message of a reachable state has a send time at or below the
clock. -/
theorem sentTime_of_rcvd {T : Timing} {F : FaultModel Validator}
    {s : State Validator Value} (hs : Reachable T F s) {q : Validator}
    {m : Message Validator Value} (hm : m ∈ s.rcvd q) :
    ∃ tx, s.sentTime m = some tx ∧ tx ≤ s.now := by
  have hsent := rcvdSubsetSent_of_reachable hs q hm
  have : (s.sentTime m).isSome = true := hsent
  cases hx : s.sentTime m with
  | none => rw [hx] at this; cases this
  | some tx => exact ⟨tx, rfl, sentTimeLeNow_of_reachable hs m tx hx⟩

/-- A precommit quorum of any values in `rcvd q` is a dated quorum at the
clock. -/
theorem anyPrecommitDated_of_rcvd {T : Timing} {F : FaultModel Validator}
    {s : State Validator Value} (hs : Reachable T F s) {q : Validator} {r : Nat}
    (h : Byzantine.ExistsAnyPrecommitQuorum F (s.rcvd q) r) :
    AnyPrecommitDated F s r s.now := by
  obtain ⟨Q, hQ, hsub⟩ := h
  refine ⟨Q, hQ, fun x hx => ?_⟩
  obtain ⟨v, ⟨hv, hk⟩, hr, hsx⟩ := hsub hx
  have he : precommitMsg x r v.valueID = .vote v := by cases v; simp_all [precommitMsg]
  obtain ⟨tx, h1, h2⟩ := sentTime_of_rcvd hs hv
  exact ⟨v.valueID, tx, by rw [he]; exact h1, h2⟩

/-- A prevote quorum of any values in `rcvd q` is a dated quorum at the
clock. -/
theorem anyPrevoteDated_of_rcvd {T : Timing} {F : FaultModel Validator}
    {s : State Validator Value} (hs : Reachable T F s) {q : Validator} {r : Nat}
    (h : Byzantine.ExistsAnyPrevoteQuorum F (s.rcvd q) r) :
    AnyPrevoteDated F s r s.now := by
  obtain ⟨Q, hQ, hsub⟩ := h
  refine ⟨Q, hQ, fun x hx => ?_⟩
  obtain ⟨v, ⟨hv, hk⟩, hr, hsx⟩ := hsub hx
  have he : prevoteMsg x r v.valueID = .vote v := by cases v; simp_all [prevoteMsg]
  obtain ⟨tx, h1, h2⟩ := sentTime_of_rcvd hs hv
  exact ⟨v.valueID, tx, by rw [he]; exact h1, h2⟩

/-- A polka for `v` in `rcvd q` is a dated polka at the clock. -/
theorem polkaDated_of_rcvd {T : Timing} {F : FaultModel Validator}
    {s : State Validator Value} (hs : Reachable T F s) {q : Validator} {r : Nat}
    {v : Option Value} (h : Byzantine.ExistsPrevoteQuorum F (s.rcvd q) v r) :
    PolkaDated F s r v s.now := by
  obtain ⟨Q, hQ, hsub⟩ := h
  refine ⟨Q, hQ, fun x hx => ?_⟩
  obtain ⟨m, ⟨⟨hm, hk⟩, hr, hv⟩, hsx⟩ := hsub hx
  have he : prevoteMsg x r v = .vote m := by cases m; simp_all [prevoteMsg]
  obtain ⟨tx, h1, h2⟩ := sentTime_of_rcvd hs hm
  exact ⟨tx, by rw [he]; exact h1, h2⟩

/-! ## The frames of the two vote timers -/

/-- Only the actions of `q` that set or clear the precommit timer, or that enter
a round, change the precommit timer of `q`. -/
theorem effect_precommitTimer {T : Timing} (a : Action Validator Value)
    (s : State Validator Value) {q : Validator} (h1 : a ≠ .scheduleTimeoutPrecommit q)
    (h2 : a ≠ .onTimeoutPrecommit q) (h3 : ∀ r, a ≠ .skipRound q r) :
    (effect T a s).timer q .precommit = s.timer q .precommit := by
  by_cases hag : Action.agent a = some q
  · agent_split a hag
    all_goals first
      | rfl
      | exact absurd rfl h1
      | exact absurd rfl h2
      | exact absurd rfl (h3 _)
      | simp [Function.update_apply]
  · rw [effect_timer_of_ne a s hag]

/-- Only the actions of `q` that set or clear the prevote timer, or that enter a
round, change the prevote timer of `q`. -/
theorem effect_prevoteTimer {T : Timing} (a : Action Validator Value)
    (s : State Validator Value) {q : Validator} (h1 : a ≠ .scheduleTimeoutPrevote q)
    (h0 : a ≠ .onTimeoutPrevote q) (h2 : a ≠ .onTimeoutPrecommit q)
    (h3 : ∀ r, a ≠ .skipRound q r) :
    (effect T a s).timer q .prevote = s.timer q .prevote := by
  by_cases hag : Action.agent a = some q
  · agent_split a hag
    all_goals first
      | rfl
      | exact absurd rfl h1
      | exact absurd rfl h0
      | exact absurd rfl h2
      | exact absurd rfl (h3 _)
      | simp [Function.update_apply]
  · rw [effect_timer_of_ne a s hag]

/-! ## Armed timers date their quorums -/

section Armed

variable {T : Timing} {F : FaultModel Validator}

/-- A precommit timer of `q` dates a precommit quorum of the round of `q`: the
quorum was sent at or before the deadline minus the precommit timeout. -/
def PrecommitArmedTimed (T : Timing) (F : FaultModel Validator) (s : State Validator Value) :
    Prop :=
  ∀ q t, s.timer q .precommit = some t →
    ∃ a, a + T.precommit (s.locals q).round ≤ t ∧ AnyPrecommitDated F s (s.locals q).round a

/-- `PrecommitArmedTimed` holds in each reachable state. -/
theorem precommitArmedTimed_of_reachable {s : State Validator Value} (h : Reachable T F s) :
    PrecommitArmedTimed T F s := by
  induction h with
  | @init s hi =>
    intro q t ht
    rw [hi.2.2.2.1 q] at ht
    simp at ht
  | @step s a hs hl he ih =>
    intro q t ht
    have hstab : SentTimeStable s (effect T a s) := fun m t hm =>
      sentTime_stable_effect hs hl he hm
    by_cases h1 : a = .scheduleTimeoutPrecommit q
    · subst h1
      simp [effect, State.setTimer, State.setTimers] at ht
      subst ht
      exact ⟨s.now, Nat.le_refl _, anyPrecommitDated_mono hstab
        (anyPrecommitDated_of_rcvd hs he.2.2)⟩
    by_cases h2 : a = .onTimeoutPrecommit q
    · subst h2
      simp [effect, State.setEnteredAt, State.setTimers, State.setLocal, resetTimers] at ht
    by_cases h3 : ∃ r, a = .skipRound q r
    · obtain ⟨r, rfl⟩ := h3
      simp [effect, State.setEnteredAt, State.setTimers, State.setLocal, resetTimers] at ht
    have h3' : ∀ r, a ≠ .skipRound q r := fun r hr => h3 ⟨r, hr⟩
    rw [effect_precommitTimer a s h1 h2 h3'] at ht
    rw [effect_round_of_not_enter a s h2 h3']
    obtain ⟨a', ha, hd⟩ := ih q t ht
    exact ⟨a', ha, anyPrecommitDated_mono hstab hd⟩

/-- A prevote timer of `q` dates a prevote quorum of the round of `q`: the
quorum was sent at or before the deadline minus the prevote timeout. -/
def PrevoteArmedTimed (T : Timing) (F : FaultModel Validator) (s : State Validator Value) :
    Prop :=
  ∀ q t, s.timer q .prevote = some t →
    ∃ a, a + T.prevote (s.locals q).round ≤ t ∧ AnyPrevoteDated F s (s.locals q).round a

/-- `PrevoteArmedTimed` holds in each reachable state. -/
theorem prevoteArmedTimed_of_reachable {s : State Validator Value} (h : Reachable T F s) :
    PrevoteArmedTimed T F s := by
  induction h with
  | @init s hi =>
    intro q t ht
    rw [hi.2.2.2.1 q] at ht
    simp at ht
  | @step s a hs hl he ih =>
    intro q t ht
    have hstab : SentTimeStable s (effect T a s) := fun m t hm =>
      sentTime_stable_effect hs hl he hm
    by_cases h1 : a = .scheduleTimeoutPrevote q
    · subst h1
      simp [effect, State.setTimer, State.setTimers] at ht
      subst ht
      exact ⟨s.now, Nat.le_refl _, anyPrevoteDated_mono hstab
        (anyPrevoteDated_of_rcvd hs he.2.2)⟩
    by_cases h0 : a = .onTimeoutPrevote q
    · subst h0
      simp [effect, State.broadcast, State.setStep, State.setLocal, State.setTimer,
        State.setTimers] at ht
    by_cases h2 : a = .onTimeoutPrecommit q
    · subst h2
      simp [effect, State.setEnteredAt, State.setTimers, State.setLocal, resetTimers] at ht
    by_cases h3 : ∃ r, a = .skipRound q r
    · obtain ⟨r, rfl⟩ := h3
      simp [effect, State.setEnteredAt, State.setTimers, State.setLocal, resetTimers] at ht
    have h3' : ∀ r, a ≠ .skipRound q r := fun r hr => h3 ⟨r, hr⟩
    rw [effect_prevoteTimer a s h1 h0 h2 h3'] at ht
    rw [effect_round_of_not_enter a s h2 h3']
    obtain ⟨a', ha, hd⟩ := ih q t ht
    exact ⟨a', ha, anyPrevoteDated_mono hstab hd⟩

end Armed


/-- Only the two actions of `p` that enter a round change the entry times of
`p`. -/
theorem effect_enteredAt_of_not_enter {T : Timing} (a : Action Validator Value)
    (s : State Validator Value) {p : Validator} (h1 : a ≠ .onTimeoutPrecommit p)
    (h2 : ∀ r, a ≠ .skipRound p r) : (effect T a s).enteredAt p = s.enteredAt p := by
  by_cases hag : Action.agent a = some p
  · agent_split a hag
    all_goals first
      | rfl
      | exact absurd rfl h1
      | exact absurd rfl (h2 _)
  · rw [effect_enteredAt_of_ne a s hag]

/-- A new message of an honest sender is at the round of its sender. -/
theorem round_of_new_msg {T : Timing} {F : FaultModel Validator} {a : Action Validator Value}
    {s : State Validator Value} (hl : legal F a) (he : enabled T F a s)
    {m : Message Validator Value} (hm : m ∈ sent (effect T a s)) (hnew : m ∉ sent s)
    {x : Validator} (hx : x ∉ F.faulty) (hsx : m.sender = some x) :
    m.round = (s.locals x).round := by
  cases a with
  | propose p _ | onTimeoutPropose p | onProposalNoPOL p _ | onProposalWithPOL p _
  | onPrevoteQuorumValueFirstTime p _ | onPrevoteQuorumNil p | onTimeoutPrevote p =>
    obtain rfl := (mem_sent_broadcast (p := p) hm).resolve_left hnew
    simp only [Byzantine.proposalMsg, prevoteMsg, precommitMsg, Message.sender,
      Option.some.injEq] at hsx
    subst hsx
    rfl
  | faultyStep p M c =>
    obtain rfl := (mem_sent_broadcast (p := c) hm).resolve_left hnew
    rw [he.1] at hsx
    cases hsx
    exact absurd hl hx
  | _ => exact absurd hm hnew

section Crossing

variable {T : Timing} {F : FaultModel Validator}

/-- This definition is `CrossingBacked`. For each round `lr` below a round `r`
that `p` entered at `e`, a precommit quorum of round `lr` was sent at or before
`e` minus the precommit timeout of `lr`. -/
def CrossingBacked (T : Timing) (F : FaultModel Validator) (s : State Validator Value) :
    Prop :=
  ∀ p r lr e, s.enteredAt p r = some e → lr < r →
    ∃ a, a + T.precommit lr ≤ e ∧ AnyPrecommitDated F s lr a

/-- `CrossingBacked` holds in each reachable state. -/
theorem crossingBacked_of_reachable {s : State Validator Value} (h : Reachable T F s) :
    CrossingBacked T F s := by
  induction h with
  | @init s hi =>
    intro p r lr e he hlr
    rw [hi.2.2.2.2.2.1 p] at he
    by_cases hr : r = 0
    · omega
    · simp [hr] at he
  | @step s a hs hl he ih =>
    intro p r lr e hent hlr
    have hstab : SentTimeStable s (effect T a s) := fun m t hm =>
      sentTime_stable_effect hs hl he hm
    -- The bound for each round below the round of `p`, at the clock.
    have hcur : ∀ c lr, lr < (s.locals c).round →
        ∃ a, a + T.precommit lr ≤ s.now ∧ AnyPrecommitDated F s lr a := by
      intro c lr hlt
      obtain ⟨ec, hec⟩ := Option.ne_none_iff_exists'.mp (enteredCurrentRound_of_reachable hs c)
      obtain ⟨a, ha, hd⟩ := ih c _ lr ec hec hlt
      exact ⟨a, Nat.le_trans ha (enteredAtLeNow_of_reachable hs c _ ec hec), hd⟩
    by_cases h1 : a = .onTimeoutPrecommit p
    · subst h1
      simp only [effect, State.setEnteredAt, State.setTimers, State.setLocal,
        Function.update_self] at hent
      rw [Function.update_apply] at hent
      split at hent
      · rename_i hr
        subst hr
        cases hent
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlr with hlt | heq
        · obtain ⟨a, ha, hd⟩ := hcur p lr hlt
          exact ⟨a, ha, anyPrecommitDated_mono hstab hd⟩
        · subst heq
          obtain ⟨t, ht, hle⟩ := he.2
          obtain ⟨a, ha, hd⟩ := precommitArmedTimed_of_reachable hs p t ht
          exact ⟨a, Nat.le_trans ha hle, anyPrecommitDated_mono hstab hd⟩
      · obtain ⟨a, ha, hd⟩ := ih p r lr e hent hlr
        exact ⟨a, ha, anyPrecommitDated_mono hstab hd⟩
    by_cases h2 : ∃ r', a = .skipRound p r'
    · obtain ⟨r', rfl⟩ := h2
      simp only [effect, State.setEnteredAt, State.setTimers, State.setLocal,
        Function.update_self] at hent
      rw [Function.update_apply] at hent
      split at hent
      · rename_i hr
        subst hr
        cases hent
        obtain ⟨W, hW, hWs⟩ := he.2.1
        obtain ⟨c, hcW, hcf⟩ := F.weakQuorumHasHonest W hW
        obtain ⟨m, hm, hms, hmr⟩ := exists_msg_of_mem_sendersOfAnyMessageAt (hWs hcW)
        have hc := ((sentInv_of_reachable hs) m
          (rcvdSubsetSent_of_reachable hs _ hm) c hms hcf).1
        rw [hmr] at hc
        obtain ⟨a, ha, hd⟩ := hcur c lr (by omega)
        exact ⟨a, ha, anyPrecommitDated_mono hstab hd⟩
      · obtain ⟨a, ha, hd⟩ := ih p r lr e hent hlr
        exact ⟨a, ha, anyPrecommitDated_mono hstab hd⟩
    rw [effect_enteredAt_of_not_enter a s h1 (fun r' hr => h2 ⟨r', hr⟩)] at hent
    obtain ⟨a, ha, hd⟩ := ih p r lr e hent hlr
    exact ⟨a, ha, anyPrecommitDated_mono hstab hd⟩

/-- The round of an honest message is at or below its send time. -/
def RoundLeSendTime (F : FaultModel Validator) (s : State Validator Value) : Prop :=
  ∀ m x t, x ∉ F.faulty → m.sender = some x → s.sentTime m = some t → m.round ≤ t

/-- `RoundLeSendTime` holds in each reachable state. -/
theorem roundLeSendTime_of_reachable {s : State Validator Value} (h : Reachable T F s) :
    RoundLeSendTime F s := by
  induction h with
  | @init s hi =>
    intro m x t _ _ ht
    rw [hi.2.1 m] at ht
    cases ht
  | @step s a hs hl he ih =>
    intro m x t hx hsx ht
    by_cases hold : m ∈ sent s
    · obtain ⟨t0, ht0⟩ : ∃ t0, s.sentTime m = some t0 := by
        have : (s.sentTime m).isSome = true := hold
        cases hy : s.sentTime m with
        | none => rw [hy] at this; cases this
        | some t0 => exact ⟨t0, rfl⟩
      rw [sentTime_stable_effect hs hl he ht0] at ht
      cases ht
      exact ih m x _ hx hsx ht0
    · have hm : m ∈ sent (effect T a s) := by
        show ((effect T a s).sentTime m).isSome = true
        rw [ht]; rfl
      rw [round_of_new_msg hl he hm hold hx hsx, sentTime_of_new hold ht]
      exact (roundClock_of_reachable hs x).1

end Crossing


section Backed

variable {T : Timing} {F : FaultModel Validator}

/-- The backing of a precommit for `v` at round `rr` that was sent at or before
`t`: a polka for the valid value `v`, or a polka for nil, or a prevote quorum
of any values that was sent at or before `t` minus the prevote timeout. -/
def Backing (T : Timing) (F : FaultModel Validator) (s : State Validator Value) (rr : Nat)
    (v : Option Value) (t : Nat) : Prop :=
  (∃ w, v = some w ∧ ctx.valid w ∧ PolkaDated F s rr (some w) t)
  ∨ (v = none ∧ PolkaDated F s rr none t)
  ∨ (v = none ∧ ∃ a, a + T.prevote rr ≤ t ∧ AnyPrevoteDated F s rr a)

omit [DecidableEq Validator] [DecidableEq Value] in
theorem backing_mono {s s' : State Validator Value} (h : SentTimeStable s s')
    {rr : Nat} {v : Option Value} {t : Nat} (hb : Backing T F s rr v t) :
    Backing T F s' rr v t := by
  rcases hb with ⟨w, hv, hw, hp⟩ | ⟨hv, hp⟩ | ⟨hv, a, ha, hp⟩
  · exact Or.inl ⟨w, hv, hw, polkaDated_mono h hp⟩
  · exact Or.inr (Or.inl ⟨hv, polkaDated_mono h hp⟩)
  · exact Or.inr (Or.inr ⟨hv, a, ha, anyPrevoteDated_mono h hp⟩)

/-- This definition is `PrecommitBacked`: each honest precommit has a backing at
its send time. -/
def PrecommitBacked (T : Timing) (F : FaultModel Validator) (s : State Validator Value) :
    Prop :=
  ∀ x rr v tx, x ∉ F.faulty → s.sentTime (precommitMsg x rr v) = some tx →
    Backing T F s rr v tx

/-- `PrecommitBacked` holds in each reachable state. -/
theorem precommitBacked_of_reachable {s : State Validator Value} (h : Reachable T F s) :
    PrecommitBacked T F s := by
  induction h with
  | @init s hi =>
    intro x rr v tx _ ht
    rw [hi.2.1 _] at ht
    cases ht
  | @step s a hs hl he ih =>
    intro x rr v tx hx ht
    have hstab : SentTimeStable s (effect T a s) := fun m t hm =>
      sentTime_stable_effect hs hl he hm
    by_cases hold : precommitMsg x rr v ∈ sent s
    · obtain ⟨t0, ht0⟩ : ∃ t0, s.sentTime (precommitMsg x rr v) = some t0 := by
        have : (s.sentTime (precommitMsg x rr v)).isSome = true := hold
        cases hy : s.sentTime (precommitMsg x rr v) with
        | none => rw [hy] at this; cases this
        | some t0 => exact ⟨t0, rfl⟩
      rw [hstab _ _ ht0] at ht
      cases ht
      exact backing_mono hstab (ih x rr v _ hx ht0)
    have hm : precommitMsg x rr v ∈ sent (effect T a s) := by
      show ((effect T a s).sentTime _).isSome = true
      rw [ht]; rfl
    have htx := sentTime_of_new hold ht
    subst htx
    cases a with
    | onPrevoteQuorumValueFirstTime p prop =>
      have heq := (mem_sent_broadcast (p := p) hm).resolve_left hold
      simp only [precommitMsg, Message.vote.injEq, Vote.mk.injEq, true_and] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      exact Or.inl ⟨prop.value, rfl, he.2.2.2,
        polkaDated_mono hstab (polkaDated_of_rcvd hs he.2.2.1)⟩
    | onPrevoteQuorumNil p =>
      have heq := (mem_sent_broadcast (p := p) hm).resolve_left hold
      simp only [precommitMsg, Message.vote.injEq, Vote.mk.injEq, true_and] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      exact Or.inr (Or.inl ⟨rfl, polkaDated_mono hstab (polkaDated_of_rcvd hs he.2)⟩)
    | onTimeoutPrevote p =>
      have heq := (mem_sent_broadcast (p := p) hm).resolve_left hold
      simp only [precommitMsg, Message.vote.injEq, Vote.mk.injEq, true_and] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      obtain ⟨t, ht', hle⟩ := he.2
      obtain ⟨a, ha, hd⟩ := prevoteArmedTimed_of_reachable hs x t ht'
      exact Or.inr (Or.inr ⟨rfl, a, Nat.le_trans ha hle, anyPrevoteDated_mono hstab hd⟩)
    | propose p _ | onTimeoutPropose p | onProposalNoPOL p _ | onProposalWithPOL p _ =>
      have heq := (mem_sent_broadcast (p := p) hm).resolve_left hold
      simp [precommitMsg, prevoteMsg, Byzantine.proposalMsg] at heq
    | faultyStep p M c =>
      have heq := (mem_sent_broadcast (p := c) hm).resolve_left hold
      have hs' := he.1
      rw [← heq] at hs'
      simp only [precommitMsg, Message.sender, Option.some.injEq] at hs'
      subst hs'
      exact absurd hl hx
    | _ => exact absurd hm hold

end Backed

end TendermintLean.Termination
