/-
The region of the cascade: the round origin, the date of the proposal of a
good round, and the facts that hold from the hypothesis state of the round
lemma on.
-/
import Termination.CascadeInv

namespace TendermintLean.Termination

open TendermintLean.PartialSync TendermintLean.Temporal
open TendermintLean.Byzantine (Context FaultModel)
open TendermintLean.Async (Weighting)

variable {Validator Value : Type} [ctx : Context Validator Value]
  [DecidableEq Validator] [DecidableEq Value]

/-! ## Supporting invariants -/

section Support

variable {T : Timing} {F : FaultModel Validator}

/-- A round with an entry time is at or below the round of its validator. -/
def EnteredAtLeRound (s : State Validator Value) : Prop :=
  ∀ c r t, s.enteredAt c r = some t → r ≤ (s.locals c).round

/-- `EnteredAtLeRound` holds in each reachable state. -/
theorem enteredAtLeRound_of_reachable {s : State Validator Value} (h : Reachable T F s) :
    EnteredAtLeRound s := by
  induction h with
  | @init s hi =>
    intro c r t ht
    rw [hi.2.2.2.2.2.1 c] at ht
    rw [hi.1 c]
    by_cases hr : r = 0 <;> simp_all [Byzantine.LocalState.init]
  | @step s a _ _ he ih =>
    intro c r t ht
    have hadv := (localAdvance_effect he c).1
    by_cases h3 : a = .onTimeoutPrecommit c
    · subst h3
      simp only [effect, State.setEnteredAt, State.setTimers, State.setLocal,
        Function.update_self] at ht ⊢
      rw [Function.update_apply] at ht
      split at ht
      · omega
      · have := ih c r t ht; omega
    by_cases h4 : ∃ r', a = .skipRound c r'
    · obtain ⟨r', rfl⟩ := h4
      have := he.2.2
      simp only [effect, State.setEnteredAt, State.setTimers, State.setLocal,
        Function.update_self] at ht ⊢
      rw [Function.update_apply] at ht
      split at ht
      · omega
      · have := ih c r t ht; omega
    rw [effect_enteredAt_of_not_enter a s h3 fun r' hr => h4 ⟨r', hr⟩] at ht
    exact Nat.le_trans (ih c r t ht) hadv

/-- An entry time after a step is the entry time before the step, or the
clock. -/
theorem enteredAt_effect_cases {a : Action Validator Value} (s : State Validator Value)
    (c : Validator) (r : Nat) {t : Nat} (ht : (effect T a s).enteredAt c r = some t) :
    s.enteredAt c r = some t ∨ t = s.now := by
  by_cases h3 : a = .onTimeoutPrecommit c
  · subst h3
    simp only [effect, State.setEnteredAt, State.setTimers, State.setLocal,
      Function.update_self] at ht
    rw [Function.update_apply] at ht
    split at ht
    · cases ht; exact Or.inr rfl
    · exact Or.inl ht
  by_cases h4 : ∃ r', a = .skipRound c r'
  · obtain ⟨r', rfl⟩ := h4
    simp only [effect, State.setEnteredAt, State.setTimers, State.setLocal,
      Function.update_self] at ht
    rw [Function.update_apply] at ht
    split at ht
    · cases ht; exact Or.inr rfl
    · exact Or.inl ht
  rw [effect_enteredAt_of_not_enter a s h3 fun r' hr => h4 ⟨r', hr⟩] at ht
  exact Or.inl ht

/-- Each honest precommit of a round follows a prevote of its sender in that
round. -/
def PrecommitHasPrevote (F : FaultModel Validator) (s : State Validator Value) : Prop :=
  ∀ c r v, c ∉ F.faulty → precommitMsg c r v ∈ sent s → ∃ w, prevoteMsg c r w ∈ sent s

/-- `PrecommitHasPrevote` holds in each reachable state. -/
theorem precommitHasPrevote_of_reachable {s : State Validator Value}
    (h : Reachable T F s) : PrecommitHasPrevote F s := by
  induction h with
  | @init s hi =>
    intro c r v _ hm
    have h0 : (s.sentTime (precommitMsg c r v)).isSome = true := hm
    rw [hi.2.1 _] at h0
    cases h0
  | @step s a hs hl he ih =>
    intro c r v hc hm
    have hsent := sent_subset_effect (T := T) a s
    by_cases hold : precommitMsg c r v ∈ sent s
    · obtain ⟨w, hw⟩ := ih c r v hc hold
      exact ⟨w, hsent hw⟩
    -- A new honest precommit is sent from the step `prevote` of its round.
    have hown : (s.locals c).round = r ∧ (s.locals c).step = .prevote := by
      cases a with
      | onPrevoteQuorumValueFirstTime p _ | onPrevoteQuorumNil p | onTimeoutPrevote p =>
        have heq := (mem_sent_broadcast (p := p) hm).resolve_left hold
        simp only [precommitMsg, Message.vote.injEq, Vote.mk.injEq, true_and] at heq
        obtain ⟨rfl, rfl, _⟩ := heq
        exact ⟨rfl, he.1⟩
      | propose p _ | onTimeoutPropose p | onProposalNoPOL p _ | onProposalWithPOL p _ =>
        have heq := (mem_sent_broadcast (p := p) hm).resolve_left hold
        simp [precommitMsg, prevoteMsg, Byzantine.proposalMsg] at heq
      | faultyStep p M c' =>
        have heq := (mem_sent_broadcast (p := c') hm).resolve_left hold
        have hs' := he.1
        rw [← heq] at hs'
        simp only [precommitMsg, Message.sender, Option.some.injEq] at hs'
        subst hs'
        exact absurd hl hc
      | _ => exact absurd hm hold
    obtain ⟨w, hw⟩ := prevoteSelfEvidence_of_reachable hs c (Or.inl hown.2)
    rw [hown.1] at hw
    exact ⟨w, hsent (rcvdSubsetSent_of_reachable hs c hw)⟩

/-- Each valid value of a validator is valid. -/
def ValidValueValid (s : State Validator Value) : Prop :=
  ∀ c w, (s.locals c).valid.value = some w → ctx.valid w

/-- `ValidValueValid` holds in each reachable state. -/
theorem validValueValid_of_reachable {s : State Validator Value} (h : Reachable T F s) :
    ValidValueValid s := by
  induction h with
  | @init s hi =>
    intro c w hw
    rw [hi.1 c] at hw
    simp [Byzantine.LocalState.init, LockState.unset] at hw
  | @step s a _ _ he ih =>
    intro c w hw
    by_cases h1 : ∃ prop, a = .onPrevoteQuorumValueFirstTime c prop
    · obtain ⟨prop, rfl⟩ := h1
      simp [effect, State.broadcast, State.setLocal] at hw
      subst hw
      exact he.2.2.2
    by_cases h2 : ∃ prop, a = .onPrevoteQuorumValueLateUpdate c prop
    · obtain ⟨prop, rfl⟩ := h2
      simp [effect, State.setLocal] at hw
      subst hw
      exact he.2.2.2.2
    rw [effect_valid_of_not_set (T := T) a s (fun p hp => h1 ⟨p, hp⟩)
      (fun p hp => h2 ⟨p, hp⟩)] at hw
    exact ih c w hw

/-- Each proposal of an honest validator is for a valid value. -/
def HonestProposalValid (F : FaultModel Validator) (s : State Validator Value) : Prop :=
  ∀ q rr v vr, q ∉ F.faulty → Byzantine.proposalMsg q rr v vr ∈ sent s → ctx.valid v

/-- `HonestProposalValid` holds in each reachable state. -/
theorem honestProposalValid_of_reachable {s : State Validator Value}
    (h : Reachable T F s) : HonestProposalValid F s := by
  induction h with
  | @init s hi =>
    intro q rr v vr _ hm
    have h0 : (s.sentTime (Byzantine.proposalMsg q rr v vr)).isSome = true := hm
    rw [hi.2.1 _] at h0
    cases h0
  | @step s a hs hl he ih =>
    intro q rr v vr hq hm
    by_cases hold : Byzantine.proposalMsg q rr v vr ∈ sent s
    · exact ih q rr v vr hq hold
    cases a with
    | propose p v' =>
      have heq := (mem_sent_broadcast (p := p) hm).resolve_left hold
      simp only [Byzantine.proposalMsg, Message.prop.injEq, Proposal.mk.injEq] at heq
      obtain ⟨_, _, rfl, _⟩ := heq
      have hg := he.2.2.2
      cases hw : (s.locals p).valid.value with
      | none => rw [hw] at hg; exact hg
      | some w =>
        rw [hw] at hg
        simp only at hg
        rw [hg]
        exact validValueValid_of_reachable hs p w hw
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

end Support

/-! ## The round origin -/

/-- This definition is `RoundOrigin`. The validator `p` entered round `r > 0` at
`e`, after GST and after GST plus the precommit timeout of `r - 1`, and no
honest validator entered `r` before `e`. -/
def RoundOrigin (T : Timing) (W : Weighting Validator) (p : Validator) (r e : Nat)
    (s : State Validator Value) : Prop :=
  0 < r ∧ s.enteredAt p r = some e ∧ T.gst < e ∧ T.gst + T.precommit (r - 1) ≤ e
    ∧ ∀ c, c ∉ W.faulty → ∀ t ∈ s.enteredAt c r, e ≤ t

omit [DecidableEq Validator] [DecidableEq Value] in
/-- The hypothesis of the round lemma gives the round origin at the clock. -/
theorem roundOrigin_of_lemma5Hyp {T : Timing} {W : Weighting Validator}
    {s : State Validator Value} {p : Validator} {r : Nat} (hh : Lemma5Hyp T W p r s) :
    RoundOrigin T W p r s.now s := by
  obtain ⟨hgst, hlate, hr, ⟨hent, _, hentries⟩, _, _, _⟩ := hh
  exact ⟨hr, hent, hgst, hlate, hentries⟩

/-- The round origin stays true after a step. -/
theorem roundOrigin_step {T : Timing} {W : Weighting Validator}
    {s : State Validator Value} (hs : Reachable T W.toFaultModel s)
    {a : Action Validator Value} (he : enabled T W.toFaultModel a s) {p : Validator}
    {r e : Nat} (ho : RoundOrigin T W p r e s) : RoundOrigin T W p r e (effect T a s) := by
  obtain ⟨hr, hent, hgst, hlate, hentries⟩ := ho
  have hle := enteredAtLeRound_of_reachable hs p r e hent
  refine ⟨hr, by rw [enteredAt_stable he hle]; exact hent, hgst, hlate, fun c hc t ht => ?_⟩
  rcases enteredAt_effect_cases s c r ht with h1 | h1
  · exact hentries c hc t h1
  · rw [h1]
    exact enteredAtLeNow_of_reachable hs p r e hent

/-- A round origin after a step was a round origin before the step, or the step
is the entry of `p` into `r` at `e = now`. -/
theorem roundOrigin_back {T : Timing} {W : Weighting Validator}
    {s : State Validator Value} (hs : Reachable T W.toFaultModel s)
    {a : Action Validator Value} (he : enabled T W.toFaultModel a s) {p : Validator}
    {r e : Nat} (ho : RoundOrigin T W p r e (effect T a s)) :
    RoundOrigin T W p r e s ∨ (e = s.now ∧ a ≠ .tick) := by
  obtain ⟨hr, hent, hgst, hlate, hentries⟩ := ho
  by_cases h0 : s.enteredAt p r = some e
  · left
    refine ⟨hr, h0, hgst, hlate, fun c hc t ht => ?_⟩
    have hle := enteredAtLeRound_of_reachable hs c r t ht
    exact hentries c hc t (by rw [enteredAt_stable he hle]; exact ht)
  · right
    rcases enteredAt_effect_cases s p r hent with h1 | h1
    · exact absurd h1 h0
    · refine ⟨h1, ?_⟩
      rintro rfl
      exact h0 hent


/-! ## The date of the proposal -/

section Proposal

variable {T : Timing} {W : Weighting Validator}

omit ctx [DecidableEq Validator] [DecidableEq Value] in
/-- A sent message has a send time. -/
theorem sentTime_of_sent {s : State Validator Value} {m : Message Validator Value}
    (h : m ∈ sent s) : ∃ t, s.sentTime m = some t := by
  have h0 : (s.sentTime m).isSome = true := h
  cases hz : s.sentTime m with
  | none => rw [hz] at h0; cases h0
  | some t => exact ⟨t, rfl⟩

/-- At a tick from the clock `e + delta`, after the entry of `p` at `e` into a
good round `r`, the proposal of round `r` is sent at or before the clock, or an
honest validator has decided. -/
theorem proposal_at_ceiling {s : State Validator Value} (hs : Reachable T W.toFaultModel s)
    (he : enabled T W.toFaultModel .tick s) {p : Validator} {r e : Nat}
    (ho : RoundOrigin T W p r e s) (hq : ctx.proposer r ∉ W.faulty)
    (hprop : 2 * T.delta < T.propose r) (hnow : s.now = e + T.delta) :
    SomeCorrectDecided W s ∨ ∃ v vr tp,
      s.sentTime (Byzantine.proposalMsg (ctx.proposer r) r v vr) = some tp ∧ tp ≤ s.now := by
  obtain ⟨hr, hent, _, hlate, hentries⟩ := ho
  have hno : ∀ c, c ∉ W.faulty → canCompute T W.toFaultModel c s → False := fun c hc hcc =>
    he.2.1 ⟨c, hc, (canCompute_iff T _ c s).1 hcc⟩
  -- An honest prevote of round `r` follows the proposal.
  have hpv : ∀ m w, m ∉ W.faulty → prevoteMsg m r w ∈ sent s → ∃ v vr tp,
      s.sentTime (Byzantine.proposalMsg (ctx.proposer r) r v vr) = some tp ∧ tp ≤ s.now := by
    intro m w hm hin
    obtain ⟨tw, htw⟩ := sentTime_of_sent hin
    have hle := sentTimeLeNow_of_reachable hs _ tw htw
    obtain ⟨em, hem, hor⟩ := prevoteNeedsProposalOrTimeout_of_reachable hs m r w tw hm htw
    rcases hor with ⟨v, vr, tp, h1, h2⟩ | h1
    · exact ⟨v, vr, tp, h1, by omega⟩
    · have := hentries m hm em hem
      exfalso
      omega
  by_cases hdq : ((s.locals (ctx.proposer r)).decision ≠ none)
  · exact Or.inl ⟨_, hq, hdq⟩
  right
  have hst := decidedStep_of_reachable hs _ (Classical.not_not.mp hdq)
  rcases Nat.lt_trichotomy (s.locals (ctx.proposer r)).round r with hlt | heq | hgt
  · -- The proposer is below `r`: the entry window of `r - 1` stops the tick.
    exfalso
    obtain ⟨a, ha, hd⟩ := crossingBacked_of_reachable hs p r (r - 1) e hent (by omega)
    have hgt : T.gst ≤ e - T.precommit (r - 1) := by omega
    have hd' : AnyPrecommitDated W.toFaultModel s (r - 1) (e - T.precommit (r - 1)) := by
      obtain ⟨Q, hQ, hx⟩ := hd
      exact ⟨Q, hQ, fun x hxQ => (hx x hxQ).elim fun v ⟨tx, h1, h2⟩ =>
        ⟨v, tx, h1, by omega⟩⟩
    obtain ⟨E1, E2, E3⟩ := entryWindowCore_of_reachable hs _ (r - 1) _ hq hgt hd'
    have hpc : 1 ≤ T.precommit (r - 1) := by
      have := T.t0PrecommitPos
      simp only [Timing.precommit]
      omega
    rcases Nat.lt_or_ge (s.locals (ctx.proposer r)).round (r - 1) with h1 | h1
    · have := E1 hst h1
      omega
    · have hr1 : (s.locals (ctx.proposer r)).round = r - 1 := by omega
      cases htm : s.timer (ctx.proposer r) .precommit with
      | none =>
        have := E2 hst hr1 htm
        omega
      | some tp =>
        have := E3 hst hr1 tp htm
        exact hno _ hq ⟨.onTimeoutPrecommit _, trivial, rfl, hst, tp, htm, by omega⟩
  · -- The proposer is at `r`.
    cases hstq : (s.locals (ctx.proposer r)).step with
    | propose =>
      by_cases hown : ∃ m ∈ Byzantine.proposalsAt (sent s) (s.locals (ctx.proposer r)).round,
          m.sender = some (ctx.proposer r)
      · obtain ⟨m, ⟨hm, hmr⟩, hms⟩ := hown
        have hmsg : Byzantine.proposalMsg (ctx.proposer r) r m.value m.polRound = .prop m := by
          cases m; simp_all [Byzantine.proposalMsg]
        obtain ⟨tp, htp⟩ := sentTime_of_sent hm
        refine ⟨m.value, m.polRound, tp, by rw [hmsg]; exact htp, ?_⟩
        exact sentTimeLeNow_of_reachable hs _ tp htp
      · exfalso
        obtain ⟨v, hv⟩ : ∃ v, (match (s.locals (ctx.proposer r)).valid.value with
            | some w => v = w
            | none => ctx.valid v) := by
          cases hw : (s.locals (ctx.proposer r)).valid.value with
          | some w => exact ⟨w, rfl⟩
          | none => exact ctx.validNonEmpty
        exact hno _ hq ⟨.propose (ctx.proposer r) v, trivial, rfl, hstq, by rw [heq], hown, hv⟩
    | prevote | precommit =>
      obtain ⟨w, hw⟩ := prevoteSelfEvidence_of_reachable hs (ctx.proposer r)
        (by rw [hstq]; simp)
      rw [heq] at hw
      exact hpv _ w hq (rcvdSubsetSent_of_reachable hs _ hw)
    | decided => exact absurd hstq hst
  · -- The proposer is above `r`: an honest member of the precommit quorum of `r`.
    obtain ⟨Q, hQ, hx⟩ := roundBacked_of_reachable hs (ctx.proposer r) r hgt
    obtain ⟨m, hmQ, hmf⟩ := exists_honest_of_byz hQ
    obtain ⟨v, hv⟩ := hx m hmQ
    obtain ⟨w, hw⟩ := precommitHasPrevote_of_reachable hs m r v hmf hv
    exact hpv m w hmf hw

/-- This definition is `ProposalDated`. After the clock passes `e + delta`, for
the entry of `p` at `e` into a good round `r`, the proposal of round `r` was sent
at or before `e + delta`, or an honest validator has decided. -/
def ProposalDated (T : Timing) (W : Weighting Validator) (s : State Validator Value) :
    Prop :=
  ∀ p r e, RoundOrigin T W p r e s → ctx.proposer r ∉ W.faulty →
    2 * T.delta < T.propose r → e + T.delta < s.now →
    SomeCorrectDecided W s ∨ ∃ v vr tp,
      s.sentTime (Byzantine.proposalMsg (ctx.proposer r) r v vr) = some tp
      ∧ tp ≤ e + T.delta

/-- `ProposalDated` holds in each reachable state. -/
theorem proposalDated_of_reachable {s : State Validator Value}
    (h : Reachable T W.toFaultModel s) : ProposalDated T W s := by
  induction h with
  | @init s hi =>
    intro p r e _ _ _ hlt
    rw [hi.2.2.2.2.1] at hlt
    omega
  | @step s a hs hl he ih =>
    intro p r e ho hq hprop hlt
    have hstab : SentTimeStable s (effect T a s) := fun m t hm =>
      sentTime_stable_effect hs hl he hm
    -- The conclusion stays true after the step.
    have hmove : (SomeCorrectDecided W s ∨ ∃ v vr tp,
        s.sentTime (Byzantine.proposalMsg (ctx.proposer r) r v vr) = some tp
        ∧ tp ≤ e + T.delta) →
        (SomeCorrectDecided W (effect T a s) ∨ ∃ v vr tp,
        (effect T a s).sentTime (Byzantine.proposalMsg (ctx.proposer r) r v vr) = some tp
        ∧ tp ≤ e + T.delta) := by
      rintro (⟨c, hc, hd⟩ | ⟨v, vr, tp, h1, h2⟩)
      · exact Or.inl ⟨c, hc, by
          show ((effect T a s).locals c).decision ≠ none
          rw [decision_stable_effect he c hd]; exact hd⟩
      · exact Or.inr ⟨v, vr, tp, hstab _ _ h1, h2⟩
    rcases roundOrigin_back hs he ho with ho0 | ⟨he0, htick⟩
    · by_cases hlt0 : e + T.delta < s.now
      · exact hmove (ih p r e ho0 hq hprop hlt0)
      · -- Only a tick from `e + delta` lifts the clock above it.
        have htick : a = .tick := by
          apply Classical.byContradiction
          intro hne
          rw [effect_now_of_ne_tick s hne] at hlt
          exact hlt0 hlt
        subst htick
        have hnow : s.now = e + T.delta := by
          have : (effect T .tick s).now = s.now + 1 := rfl
          omega
        rcases proposal_at_ceiling hs he ho0 hq hprop hnow with h1 | ⟨v, vr, tp, h1, h2⟩
        · exact hmove (Or.inl h1)
        · exact hmove (Or.inr ⟨v, vr, tp, h1, by omega⟩)
    · rw [effect_now_of_ne_tick s htick] at hlt
      omega

end Proposal


/-! ## Locks and nil prevotes -/

section Locks

variable {T : Timing} {F : FaultModel Validator}

omit ctx [DecidableEq Validator] [DecidableEq Value] in
theorem roundLeOpt_trans {x y z : Option Nat} (h1 : RoundLeOpt x y) (h2 : RoundLeOpt y z) :
    RoundLeOpt x z := by
  cases x <;> cases y <;> cases z <;> simp_all [RoundLeOpt]
  omega

/-- The lock round of a validator does not decrease in a step. -/
theorem lockRound_mono {a : Action Validator Value} {s : State Validator Value}
    (hs : Reachable T F s) (he : enabled T F a s) (c : Validator) :
    RoundLeOpt (s.locals c).locked.round ((effect T a s).locals c).locked.round := by
  by_cases h1 : ∃ prop, a = .onPrevoteQuorumValueFirstTime c prop
  · obtain ⟨prop, rfl⟩ := h1
    simp only [effect, State.broadcast, State.setLocal, Function.update_self]
    exact roundLeOpt_of_le (lockedLeValid_of_reachable hs c) (validBelowRound_of_reachable hs c)
  · have : ((effect T a s).locals c).locked = (s.locals c).locked := by
      by_cases hag : Action.agent a = some c
      · agent_split a hag
        all_goals first
          | rfl
          | exact absurd rfl (h1 ⟨_, rfl⟩) |>.elim
          | (exfalso; exact h1 ⟨_, rfl⟩)
      · rw [effect_locals_of_ne a s hag]
    rw [this]
    exact roundLeOpt_refl _

/-- An honest nil prevote at the round of a proposal of an honest proposer comes
from a lock above the polka round of the proposal, or from the propose
timeout. -/
def NilPrevoteRefusedOrTimedOut (T : Timing) (F : FaultModel Validator)
    (s : State Validator Value) : Prop :=
  ∀ c rr v vr tn, c ∉ F.faulty → ctx.proposer rr ∉ F.faulty →
    Byzantine.proposalMsg (ctx.proposer rr) rr v vr ∈ sent s →
    s.sentTime (prevoteMsg c rr none) = some tn →
    ¬ RoundLeOpt (s.locals c).locked.round vr
      ∨ ∃ ec, s.enteredAt c rr = some ec ∧ ec + T.propose rr ≤ tn

/-- `NilPrevoteRefusedOrTimedOut` holds in each reachable state. -/
theorem nilPrevoteRefusedOrTimedOut_of_reachable {s : State Validator Value}
    (h : Reachable T F s) : NilPrevoteRefusedOrTimedOut T F s := by
  induction h with
  | @init s hi =>
    intro c rr v vr tn _ _ _ ht
    rw [hi.2.1 _] at ht
    cases ht
  | @step s a hs hl he ih =>
    intro c rr v vr tn hc hq hp htn
    have hinv := sentInv_of_reachable hs
    have hmove : (¬ RoundLeOpt (s.locals c).locked.round vr
          ∨ ∃ ec, s.enteredAt c rr = some ec ∧ ec + T.propose rr ≤ tn) →
        rr ≤ (s.locals c).round →
        (¬ RoundLeOpt ((effect T a s).locals c).locked.round vr
          ∨ ∃ ec, (effect T a s).enteredAt c rr = some ec ∧ ec + T.propose rr ≤ tn) := by
      rintro (h1 | ⟨ec, h2, h3⟩) hrr
      · exact Or.inl fun h => h1 (roundLeOpt_trans (lockRound_mono hs he c) h)
      · exact Or.inr ⟨ec, by rw [enteredAt_stable he hrr]; exact h2, h3⟩
    by_cases hpold : prevoteMsg c rr none ∈ sent s
    · obtain ⟨tn0, htn0⟩ := sentTime_of_sent hpold
      have := sentTime_stable_effect hs hl he htn0
      rw [htn] at this
      cases this
      have hrr := (hinv _ hpold c rfl hc).1
      simp only [prevoteMsg, Message.round] at hrr
      by_cases hprold : Byzantine.proposalMsg (ctx.proposer rr) rr v vr ∈ sent s
      · exact hmove (ih c rr v vr tn hc hq hprold htn0) hrr
      · -- The proposal is new: the prevote did not follow it.
        obtain ⟨ec, hec, hor⟩ := prevoteNeedsProposalOrTimeout_of_reachable hs c rr none tn hc htn0
        rcases hor with ⟨v', vr', tp, h1, _⟩ | h1
        · exfalso
          have hm' : Byzantine.proposalMsg (ctx.proposer rr) rr v' vr' ∈ sent s := by
            show (s.sentTime _).isSome = true; rw [h1]; rfl
          have hnew : Byzantine.proposalMsg (ctx.proposer rr) rr v vr ∈ sent (effect T a s) := hp
          have huniq := honestProposalUnique_of_reachable (.step hs hl he) (ctx.proposer rr) hq
            rr v v' vr vr' hnew (sent_subset_effect a s hm')
          obtain ⟨rfl, rfl⟩ := huniq
          exact hprold hm'
        · exact hmove (Or.inr ⟨ec, hec, h1⟩) hrr
    · -- The nil prevote is new: it is the step of `c`.
      have hm : prevoteMsg c rr none ∈ sent (effect T a s) := by
        show ((effect T a s).sentTime _).isSome = true; rw [htn]; rfl
      have htn' := sentTime_of_new hpold htn
      subst htn'
      cases a with
      | onTimeoutPropose p =>
        have heq := (mem_sent_broadcast (p := p) hm).resolve_left hpold
        simp only [prevoteMsg, Message.vote.injEq, Vote.mk.injEq, true_and] at heq
        obtain ⟨rfl, rfl, _⟩ := heq
        obtain ⟨t, ht, hle⟩ := he.2
        obtain ⟨ec, hec, rfl⟩ := proposeTimerValue_of_reachable hs c t ht
        exact Or.inr ⟨ec, by rw [enteredAt_stable he (Nat.le_refl _)]; exact hec, hle⟩
      | onProposalNoPOL p prop | onProposalWithPOL p prop =>
        have heq := (mem_sent_broadcast (p := p) hm).resolve_left hpold
        simp only [prevoteMsg, Message.vote.injEq, Vote.mk.injEq, true_and] at heq
        obtain ⟨rfl, rfl, hvote⟩ := heq
        -- The refused proposal is the proposal of the honest proposer.
        have hpold' : Byzantine.proposalMsg (ctx.proposer (s.locals c).round) (s.locals c).round
            v vr ∈ sent s := by
          rcases mem_sent_broadcast (p := c) hp with h1 | h1
          · exact h1
          · simp [Byzantine.proposalMsg, prevoteMsg] at h1
        have hprop := rcvdSubsetSent_of_reachable hs c (proposalMsg_of_mem he.2.1)
        obtain ⟨hpv, hpvr⟩ := honestProposalUnique_of_reachable hs _ hq _ _ _ _ _ hpold' hprop
        have hvalid := honestProposalValid_of_reachable hs _ _ _ _ hq hpold'
        left
        rw [show ((effect T _ s).locals c).locked = (s.locals c).locked by
          simp [effect, State.broadcast, State.setStep, State.setLocal, State.setTimer,
            State.setTimers]]
        first
        | (unfold Byzantine.voteForFresh at hvote
           rw [← hpv] at hvote
           have hnp := he.2.2
           rw [← hpvr] at hnp
           subst hnp
           split at hvote
           · cases hvote
           · rename_i hno
             cases hl0 : (s.locals c).locked.round with
             | none => exact absurd ⟨hvalid, Or.inl hl0⟩ hno
             | some lr => simp [RoundLeOpt])
        | (unfold Byzantine.voteForPOL at hvote
           rw [← hpv] at hvote
           obtain ⟨k, hk0, _, _⟩ := he.2.2
           have hk : prop.polRound = some k := hk0
           rw [hpvr, hk]
           simp only [hk, Option.getD_some] at hvote
           split at hvote
           · cases hvote
           · rename_i hno
             cases hl0 : (s.locals c).locked.round with
             | none =>
               exact absurd ⟨hvalid, Or.inl (by simp [LockState.RoundLe, hl0])⟩ hno
             | some lr =>
               simp only [RoundLeOpt]
               intro hle
               exact hno ⟨hvalid, Or.inl (by simp [LockState.RoundLe, hl0]; omega)⟩)
      | propose p _ | onPrevoteQuorumValueFirstTime p _ | onPrevoteQuorumNil p
      | onTimeoutPrevote p =>
        have heq := (mem_sent_broadcast (p := p) hm).resolve_left hpold
        simp [precommitMsg, prevoteMsg, Byzantine.proposalMsg] at heq
      | faultyStep p M c' =>
        have heq := (mem_sent_broadcast (p := c') hm).resolve_left hpold
        have hs' := he.1
        rw [← heq] at hs'
        simp only [prevoteMsg, Message.sender, Option.some.injEq] at hs'
        subst hs'
        exact absurd hl hc
      | _ => exact absurd hm hpold

end Locks


/-! ## The latches of the region -/

section Latches

variable {T : Timing} {W : Weighting Validator}

/-- The valid round of a validator does not decrease in a step. -/
theorem validRound_mono {F : FaultModel Validator} {a : Action Validator Value}
    {s : State Validator Value} (hs : Reachable T F s) (c : Validator) :
    RoundLeOpt (s.locals c).valid.round ((effect T a s).locals c).valid.round := by
  by_cases h1 : ∃ prop, a = .onPrevoteQuorumValueFirstTime c prop
  · obtain ⟨prop, rfl⟩ := h1
    simp only [effect, State.broadcast, State.setLocal, Function.update_self]
    exact roundLeOpt_of_le (roundLeOpt_refl _) (validBelowRound_of_reachable hs c)
  by_cases h2 : ∃ prop, a = .onPrevoteQuorumValueLateUpdate c prop
  · obtain ⟨prop, rfl⟩ := h2
    simp only [effect, State.setLocal, Function.update_self]
    exact roundLeOpt_of_le (roundLeOpt_refl _) (validBelowRound_of_reachable hs c)
  rw [effect_valid_of_not_set (T := T) a s (fun p hp => h1 ⟨p, hp⟩)
    (fun p hp => h2 ⟨p, hp⟩)]
  exact roundLeOpt_refl _

/-- The lock of `c` is backed by its own precommit, sent at or after `e`. -/
def LockDatedAfterEntry (e : Nat) (c : Validator) (s : State Validator Value) : Prop :=
  ∃ lr w, (s.locals c).locked.round = some lr ∧ (s.locals c).locked.value = some w
    ∧ ∃ tx, s.sentTime (precommitMsg c lr (some w)) = some tx ∧ e ≤ tx

/-- This definition is `LocksDominateOrDated`. Each honest lock is at or below
the valid round of the proposer of `r`, and at or below the polka round of each
proposal of round `r`, or it is for the value of that proposal, or it is dated
at or after `e`. -/
def LocksDominateOrDated (W : Weighting Validator) (r e : Nat) (s : State Validator Value) :
    Prop :=
  (∀ c, c ∉ W.faulty →
    RoundLeOpt (s.locals c).locked.round (s.locals (ctx.proposer r)).valid.round
      ∨ LockDatedAfterEntry e c s)
  ∧ (∀ c, c ∉ W.faulty → ∀ v vr,
      Byzantine.proposalMsg (ctx.proposer r) r v vr ∈ sent s →
      RoundLeOpt (s.locals c).locked.round vr ∨ (s.locals c).locked.value = some v
        ∨ LockDatedAfterEntry e c s)

omit [DecidableEq Validator] [DecidableEq Value] in
/-- The hypothesis of the round lemma in Case A gives `LocksDominateOrDated` at
the clock. -/
theorem locksDominate_init {s : State Validator Value} {p : Validator} {r : Nat}
    (hh : Lemma5Hyp T W p r s) (hA : CaseA r s) : LocksDominateOrDated W r s.now s := by
  obtain ⟨_, _, _, _, _, hlocks, _⟩ := hh
  exact ⟨fun c hc => Or.inl (hlocks c hc),
    fun c hc v vr hp => Or.inl (roundLeOpt_trans (hlocks c hc) (hA v vr hp))⟩

/-- `LocksDominateOrDated` stays true after a step at or after `e`. -/
theorem locksDominate_step {s : State Validator Value} (hs : Reachable T W.toFaultModel s)
    {a : Action Validator Value} (hl : legal W.toFaultModel a)
    (he : enabled T W.toFaultModel a s) {r e : Nat} (hq : ctx.proposer r ∉ W.faulty)
    (hle : e ≤ s.now) (I : LocksDominateOrDated W r e s) :
    LocksDominateOrDated W r e (effect T a s) := by
  obtain ⟨I1, I2⟩ := I
  have hstab : SentTimeStable s (effect T a s) := fun m t hm =>
    sentTime_stable_effect hs hl he hm
  -- A dated lock stays dated.
  have hdated : ∀ c, LockDatedAfterEntry e c s →
      ((effect T a s).locals c).locked = (s.locals c).locked →
      LockDatedAfterEntry e c (effect T a s) := by
    rintro c ⟨lr, w, h1, h2, tx, h3, h4⟩ hlk
    exact ⟨lr, w, by rw [hlk]; exact h1, by rw [hlk]; exact h2, tx, hstab _ _ h3, h4⟩
  -- A new lock is dated now.
  have hfresh : ∀ c prop, a = .onPrevoteQuorumValueFirstTime c prop →
      LockDatedAfterEntry e c (effect T a s) := by
    rintro c prop rfl
    refine ⟨(s.locals c).round, prop.value, by simp [effect, State.broadcast, State.setLocal],
      by simp [effect, State.broadcast, State.setLocal], s.now, ?_, hle⟩
    simp [effect, State.broadcast, State.setLocal]
  have hlk : ∀ c, (¬ ∃ prop, a = .onPrevoteQuorumValueFirstTime c prop) →
      ((effect T a s).locals c).locked = (s.locals c).locked := by
    intro c h1
    by_cases hag : Action.agent a = some c
    · agent_split a hag
      all_goals first
        | rfl
        | (exfalso; exact h1 ⟨_, rfl⟩)
    · rw [effect_locals_of_ne a s hag]
  refine ⟨fun c hc => ?_, fun c hc v vr hp => ?_⟩
  · by_cases h1 : ∃ prop, a = .onPrevoteQuorumValueFirstTime c prop
    · obtain ⟨prop, h1⟩ := h1
      exact Or.inr (hfresh c prop h1)
    rcases I1 c hc with h | h
    · left
      rw [hlk c h1]
      exact roundLeOpt_trans h (validRound_mono hs _)
    · exact Or.inr (hdated c h (hlk c h1))
  · by_cases h1 : ∃ prop, a = .onPrevoteQuorumValueFirstTime c prop
    · obtain ⟨prop, h1⟩ := h1
      exact Or.inr (Or.inr (hfresh c prop h1))
    rw [hlk c h1]
    by_cases hold : Byzantine.proposalMsg (ctx.proposer r) r v vr ∈ sent s
    · rcases I2 c hc v vr hold with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (hdated c h (hlk c h1)))
    · -- A new proposal of round `r`: its polka round is the valid round of the
      -- proposer, which clause one bounds.
      cases a with
      | propose q v' =>
        have heq := (mem_sent_broadcast (p := q) hp).resolve_left hold
        simp only [Byzantine.proposalMsg, Message.prop.injEq, Proposal.mk.injEq,
          Option.some.injEq] at heq
        obtain ⟨hq', _, _, rfl⟩ := heq
        rw [← hq']
        rcases I1 c hc with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (hdated c h (hlk c h1)))
      | onPrevoteQuorumValueFirstTime q _ | onPrevoteQuorumNil q | onTimeoutPrevote q
      | onTimeoutPropose q | onProposalNoPOL q _ | onProposalWithPOL q _ =>
        have heq := (mem_sent_broadcast (p := q) hp).resolve_left hold
        simp [precommitMsg, prevoteMsg, Byzantine.proposalMsg] at heq
      | faultyStep q M c' =>
        exfalso
        have heq := (mem_sent_broadcast (p := c') hp).resolve_left hold
        have hs' := he.1
        rw [← heq] at hs'
        simp only [Byzantine.proposalMsg, Message.sender, Option.some.injEq] at hs'
        rw [hs'] at hq
        exact hq hl
      | _ => exact absurd hp hold


/-- A blocking lock stays after a step from a state with a round origin. -/
theorem blocking_step {s : State Validator Value} (hs : Reachable T W.toFaultModel s)
    {a : Action Validator Value} (hl : legal W.toFaultModel a)
    (he : enabled T W.toFaultModel a s) {p : Validator} {r e : Nat}
    (ho : RoundOrigin T W p r e s) (hb : BlockingLockDuring W p r s) :
    BlockingLockDuring W p r (effect T a s) := by
  obtain ⟨v, w, vr, c, hc, lr, h1, h2, h3, h4, h5, h6⟩ := hb
  have hstab : SentTimeStable s (effect T a s) := fun m t hm =>
    sentTime_stable_effect hs hl he hm
  have hent : (effect T a s).enteredAt p r = s.enteredAt p r :=
    enteredAt_stable he (enteredAtLeRound_of_reachable hs p r e ho.2.1)
  refine ⟨v, w, vr, c, hc, lr, sent_subset_effect a s h1, h2, h3, h4,
    sent_subset_effect a s h5, fun e' he' t ht => ?_⟩
  rw [hent] at he'
  obtain ⟨t0, ht0⟩ := sentTime_of_sent h5
  have := hstab _ _ ht0
  rw [ht] at this
  cases this
  exact h6 e' he' t ht0

/-- This definition is `NilPrevoteBlocks`. An honest nil prevote at round `r`,
dated at or before `e + 2 * delta`, with a proposal of round `r`, gives a
blocking lock. -/
def NilPrevoteBlocks (T : Timing) (W : Weighting Validator) (p : Validator) (r e : Nat)
    (s : State Validator Value) : Prop :=
  ∀ c v vr tn, c ∉ W.faulty → Byzantine.proposalMsg (ctx.proposer r) r v vr ∈ sent s →
    s.sentTime (prevoteMsg c r none) = some tn → tn ≤ e + 2 * T.delta →
    BlockingLockDuring W p r s

/-- At the hypothesis state of the round lemma in Case A, no honest nil prevote
at round `r` is dated at or before `e + 2 * delta`. -/
theorem nilPrevoteBlocks_init {s : State Validator Value} (hs : Reachable T W.toFaultModel s)
    {p : Validator} {r : Nat} (hh : Lemma5Hyp T W p r s) (hA : CaseA r s) :
    NilPrevoteBlocks T W p r s.now s := by
  intro c v vr tn hc hp htn hle
  obtain ⟨_, _, _, ⟨_, _, hentries⟩, hq, hlocks, ⟨hpto, _, _⟩⟩ := hh
  exfalso
  rcases nilPrevoteRefusedOrTimedOut_of_reachable hs c r v vr tn hc hq hp htn with h1 | ⟨ec, h2, h3⟩
  · exact h1 (roundLeOpt_trans (hlocks c hc) (hA v vr hp))
  · have := hentries c hc ec h2
    omega

/-- A refusal of the proposal of an honest proposer gives a lock above its
polka round, for another value. -/
theorem refusal_lock {s : State Validator Value} (hs : Reachable T W.toFaultModel s)
    {c : Validator} (hc : c ∉ W.faulty) {r : Nat} (hq : ctx.proposer r ∉ W.faulty)
    {v : Value} {vr : Option Nat}
    (hp : Byzantine.proposalMsg (ctx.proposer r) r v vr ∈ sent s)
    {a : Action Validator Value} (hl : legal W.toFaultModel a)
    (he : enabled T W.toFaultModel a s)
    (hround : (s.locals c).round = r)
    (hm : prevoteMsg c r none ∈ sent (effect T a s)) (hnew : prevoteMsg c r none ∉ sent s)
    (hnto : a ≠ .onTimeoutPropose c) :
    ¬ RoundLeOpt (s.locals c).locked.round vr ∧ (s.locals c).locked.value ≠ some v := by
  have hvalid := honestProposalValid_of_reachable hs _ _ _ _ hq hp
  cases a with
  | onProposalNoPOL p' prop | onProposalWithPOL p' prop =>
    have heq := (mem_sent_broadcast (p := p') hm).resolve_left hnew
    simp only [prevoteMsg, Message.vote.injEq, Vote.mk.injEq, true_and] at heq
    obtain ⟨rfl, _, hvote⟩ := heq
    have hprop := rcvdSubsetSent_of_reachable hs c (proposalMsg_of_mem he.2.1)
    rw [hround] at hprop
    obtain ⟨hpv, hpvr⟩ := honestProposalUnique_of_reachable hs _ hq _ _ _ _ _ hp hprop
    first
    | (unfold Byzantine.voteForFresh at hvote
       rw [← hpv] at hvote
       have hnp := he.2.2
       rw [← hpvr] at hnp
       subst hnp
       split at hvote
       · cases hvote
       · rename_i hno
         refine ⟨?_, fun h => hno ⟨hvalid, Or.inr h⟩⟩
         cases hl0 : (s.locals c).locked.round with
         | none => exact absurd ⟨hvalid, Or.inl hl0⟩ hno
         | some lr => simp [RoundLeOpt])
    | (unfold Byzantine.voteForPOL at hvote
       rw [← hpv] at hvote
       obtain ⟨k, hk0, _, _⟩ := he.2.2
       have hk : prop.polRound = some k := hk0
       rw [hpvr, hk]
       simp only [hk, Option.getD_some] at hvote
       split at hvote
       · cases hvote
       · rename_i hno
         refine ⟨?_, fun h => hno ⟨hvalid, Or.inr h⟩⟩
         cases hl0 : (s.locals c).locked.round with
         | none =>
           exact absurd ⟨hvalid, Or.inl (by simp [LockState.RoundLe, hl0])⟩ hno
         | some lr =>
           simp only [RoundLeOpt]
           intro hle
           exact hno ⟨hvalid, Or.inl (by simp [LockState.RoundLe, hl0]; omega)⟩)
  | onTimeoutPropose p' =>
    have heq := (mem_sent_broadcast (p := p') hm).resolve_left hnew
    simp only [prevoteMsg, Message.vote.injEq, Vote.mk.injEq, true_and] at heq
    obtain ⟨rfl, _, _⟩ := heq
    exact absurd rfl hnto
  | propose p' _ | onPrevoteQuorumValueFirstTime p' _ | onPrevoteQuorumNil p'
  | onTimeoutPrevote p' =>
    have heq := (mem_sent_broadcast (p := p') hm).resolve_left hnew
    simp [precommitMsg, prevoteMsg, Byzantine.proposalMsg] at heq
  | faultyStep p' M c' =>
    exfalso
    have heq := (mem_sent_broadcast (p := c') hm).resolve_left hnew
    have hs' := he.1
    rw [← heq] at hs'
    simp only [prevoteMsg, Message.sender, Option.some.injEq] at hs'
    subst hs'
    exact hc hl
  | _ => exact absurd hm hnew


/-- One step sends at most one new message. -/
theorem new_msg_unique {s : State Validator Value} {a : Action Validator Value}
    {m1 m2 : Message Validator Value} (h1 : m1 ∈ sent (effect T a s)) (n1 : m1 ∉ sent s)
    (h2 : m2 ∈ sent (effect T a s)) (n2 : m2 ∉ sent s) : m1 = m2 := by
  cases a with
  | propose p _ | onTimeoutPropose p | onProposalNoPOL p _ | onProposalWithPOL p _
  | onPrevoteQuorumValueFirstTime p _ | onPrevoteQuorumNil p | onTimeoutPrevote p =>
    rw [(mem_sent_broadcast (p := p) h1).resolve_left n1,
      (mem_sent_broadcast (p := p) h2).resolve_left n2]
  | faultyStep p M c =>
    rw [(mem_sent_broadcast (p := c) h1).resolve_left n1,
      (mem_sent_broadcast (p := c) h2).resolve_left n2]
  | _ => exact absurd h1 n1

/-- A new honest prevote is sent from the step `propose` of the round of its
sender. -/
theorem propose_of_new_prevote {F : FaultModel Validator} {s : State Validator Value}
    {a : Action Validator Value} (hl : legal F a) (he : enabled T F a s) {c : Validator}
    (hc : c ∉ F.faulty) {r : Nat} {w : Option Value}
    (hm : prevoteMsg c r w ∈ sent (effect T a s)) (hnew : prevoteMsg c r w ∉ sent s) :
    (s.locals c).round = r ∧ (s.locals c).step = .propose := by
  cases a with
  | onTimeoutPropose p' | onProposalNoPOL p' _ | onProposalWithPOL p' _ =>
    have heq := (mem_sent_broadcast (p := p') hm).resolve_left hnew
    simp only [prevoteMsg, Message.vote.injEq, Vote.mk.injEq, true_and] at heq
    obtain ⟨rfl, rfl, _⟩ := heq
    exact ⟨rfl, he.1⟩
  | propose p' _ | onPrevoteQuorumValueFirstTime p' _ | onPrevoteQuorumNil p'
  | onTimeoutPrevote p' =>
    have heq := (mem_sent_broadcast (p := p') hm).resolve_left hnew
    simp [precommitMsg, prevoteMsg, Byzantine.proposalMsg] at heq
  | faultyStep p' M c' =>
    exfalso
    have heq := (mem_sent_broadcast (p := c') hm).resolve_left hnew
    have hs' := he.1
    rw [← heq] at hs'
    simp only [prevoteMsg, Message.sender, Option.some.injEq] at hs'
    subst hs'
    exact hc hl
  | _ => exact absurd hm hnew

/-- `NilPrevoteBlocks` stays true after a step from a state with a round origin
of a good round, where `LocksDominateOrDated` holds. -/
theorem nilPrevoteBlocks_step {s : State Validator Value} (hs : Reachable T W.toFaultModel s)
    {a : Action Validator Value} (hl : legal W.toFaultModel a)
    (he : enabled T W.toFaultModel a s) {p : Validator} {r e : Nat}
    (ho : RoundOrigin T W p r e s) (hq : ctx.proposer r ∉ W.faulty)
    (hprop : 2 * T.delta < T.propose r) (hL : LocksDominateOrDated W r e s)
    (I : NilPrevoteBlocks T W p r e s) : NilPrevoteBlocks T W p r e (effect T a s) := by
  intro c v vr tn hc hp htn hle
  obtain ⟨_, hent, _, _, hentries⟩ := ho
  have hstab : SentTimeStable s (effect T a s) := fun m t hm =>
    sentTime_stable_effect hs hl he hm
  by_cases hpold : prevoteMsg c r none ∈ sent s
  · obtain ⟨tn0, htn0⟩ := sentTime_of_sent hpold
    have := hstab _ _ htn0
    rw [htn] at this
    cases this
    by_cases hprold : Byzantine.proposalMsg (ctx.proposer r) r v vr ∈ sent s
    · exact blocking_step hs hl he ⟨‹_›, hent, ‹_›, ‹_›, hentries⟩
        (I c v vr tn hc hprold htn0 hle)
    · exfalso
      obtain ⟨ec, hec, hor⟩ := prevoteNeedsProposalOrTimeout_of_reachable hs c r none tn hc htn0
      rcases hor with ⟨v', vr', tp, h1, _⟩ | h1
      · have hm' : Byzantine.proposalMsg (ctx.proposer r) r v' vr' ∈ sent s := by
          show (s.sentTime _).isSome = true; rw [h1]; rfl
        obtain ⟨rfl, rfl⟩ := honestProposalUnique_of_reachable (.step hs hl he) _ hq r v v' vr vr'
          hp (sent_subset_effect a s hm')
        exact hprold hm'
      · have := hentries c hc ec hec
        omega
  · have hm : prevoteMsg c r none ∈ sent (effect T a s) := by
      show ((effect T a s).sentTime _).isSome = true; rw [htn]; rfl
    have htn' := sentTime_of_new hpold htn
    subst htn'
    obtain ⟨hround, hstp⟩ := propose_of_new_prevote hl he hc hm hpold
    by_cases hto : a = .onTimeoutPropose c
    · exfalso
      subst hto
      obtain ⟨t, ht, hlet⟩ := he.2
      obtain ⟨ec, hec, rfl⟩ := proposeTimerValue_of_reachable hs c t ht
      rw [hround] at hec
      have := hentries c hc ec hec
      rw [hround] at hlet
      omega
    have hprold : Byzantine.proposalMsg (ctx.proposer r) r v vr ∈ sent s := by
      apply Classical.byContradiction
      intro hn
      have := new_msg_unique (T := T) hp hn hm hpold
      simp [Byzantine.proposalMsg, prevoteMsg] at this
    obtain ⟨hnot, hval⟩ := refusal_lock hs hc hq hprold hl he hround hm hpold hto
    rcases hL.2 c hc v vr hprold with h1 | h1 | ⟨lr, w, hlr, hw, tx, htx, hetx⟩
    · exact absurd h1 hnot
    · exact absurd h1 hval
    · have hlrr : lr < r := by
        have h1 := lockedLeValid_of_reachable hs c
        have h2 := validStrictAtPropose_of_reachable hs c hstp
        rw [hlr] at h1
        rw [← hround]
        cases hv0 : (s.locals c).valid.round with
        | none => rw [hv0] at h1; simp [RoundLeOpt] at h1
        | some x =>
          rw [hv0] at h1
          have := h2 x hv0
          simp only [RoundLeOpt] at h1
          omega
      refine ⟨v, w, vr, c, hc, lr, hp, fun x hx => ?_, hlrr, fun hwv => hval (by rw [hw, hwv]),
        ?_, fun e' he' t ht => ?_⟩
      · rw [hlr] at hnot
        cases hvr : vr with
        | none => rw [hvr] at hx; cases hx
        | some k =>
          rw [hvr] at hx hnot
          cases hx
          simp only [RoundLeOpt] at hnot
          omega
      · show ((effect T a s).sentTime _).isSome = true
        rw [hstab _ _ htx]; rfl
      · rw [enteredAt_stable he (enteredAtLeRound_of_reachable hs p r e hent), hent] at he'
        cases he'
        rw [hstab _ _ htx] at ht
        cases ht
        exact hetx

end Latches

end TendermintLean.Termination
