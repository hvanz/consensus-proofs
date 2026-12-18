/-
The lock window of `PartialSync`: an honest value precommit at round `lr` is
at most one delivery delay after each honest precommit at round `lr` that was
sent at or after GST, unless `lr` is below GST.

This module proves the facts that the window rests on: the justification of
an honest value prevote, an upper bound on the prevote timer, the delivery of
dated messages before a tick, and two quorum intersection lemmas.
-/
import Termination.Timed

namespace TendermintLean.Termination

open TendermintLean.PartialSync TendermintLean.Temporal
open TendermintLean.Byzantine (Context FaultModel)
open TendermintLean.Async (Weighting)

variable {Validator Value : Type} [ctx : Context Validator Value]
  [DecidableEq Validator] [DecidableEq Value]

/-! ## The justification of a value prevote -/

/-- The proposal of round `rr` for `w` by the proposer of round `rr` was sent
at or before `t`. If it has a polka round `k`, then a polka for `w` at round
`k` was sent at or before `t`. -/
def Justified (F : FaultModel Validator) (s : State Validator Value) (rr : Nat) (w : Value)
    (t : Nat) : Prop :=
  ∃ vr : Option Nat, ∃ tp,
    s.sentTime (Byzantine.proposalMsg (ctx.proposer rr) rr w vr) = some tp ∧ tp ≤ t
    ∧ (vr = none ∨ ∃ k, vr = some k ∧ k < rr ∧ PolkaDated F s k (some w) t)

omit [DecidableEq Validator] [DecidableEq Value] in
theorem justified_mono {F : FaultModel Validator} {s s' : State Validator Value}
    (h : SentTimeStable s s') {rr : Nat} {w : Value} {t : Nat}
    (hj : Justified F s rr w t) : Justified F s' rr w t := by
  obtain ⟨vr, tp, h1, h2, h3⟩ := hj
  refine ⟨vr, tp, h _ _ h1, h2, ?_⟩
  rcases h3 with h3 | ⟨k, hk, hlt, hp⟩
  · exact Or.inl h3
  · exact Or.inr ⟨k, hk, hlt, polkaDated_mono h hp⟩

omit [DecidableEq Validator] [DecidableEq Value] in
theorem justified_weaken {F : FaultModel Validator} {s : State Validator Value} {rr : Nat}
    {w : Value} {t t' : Nat} (hle : t ≤ t') (hj : Justified F s rr w t) :
    Justified F s rr w t' := by
  obtain ⟨vr, tp, h1, h2, h3⟩ := hj
  refine ⟨vr, tp, h1, Nat.le_trans h2 hle, ?_⟩
  rcases h3 with h3 | ⟨k, hk, hlt, Q, hQ, hx⟩
  · exact Or.inl h3
  · exact Or.inr ⟨k, hk, hlt, Q, hQ, fun x hxQ =>
      (hx x hxQ).elim fun tx ⟨e1, e2⟩ => ⟨tx, e1, Nat.le_trans e2 hle⟩⟩

section Prevote

variable {T : Timing} {F : FaultModel Validator}

/-- Each honest value prevote is justified at its send time. -/
def PrevoteJustified (F : FaultModel Validator) (s : State Validator Value) : Prop :=
  ∀ y rr w t, y ∉ F.faulty → s.sentTime (prevoteMsg y rr (some w)) = some t →
    Justified F s rr w t

/-- `PrevoteJustified` holds in each reachable state. -/
theorem prevoteJustified_of_reachable {s : State Validator Value} (h : Reachable T F s) :
    PrevoteJustified F s := by
  induction h with
  | @init s hi =>
    intro y rr w t _ ht
    rw [hi.2.1 _] at ht
    cases ht
  | @step s a hs hl he ih =>
    intro y rr w t hy ht
    have hstab : SentTimeStable s (effect T a s) := fun m t hm =>
      sentTime_stable_effect hs hl he hm
    by_cases hold : prevoteMsg y rr (some w) ∈ sent s
    · obtain ⟨t0, ht0⟩ : ∃ t0, s.sentTime (prevoteMsg y rr (some w)) = some t0 := by
        have : (s.sentTime (prevoteMsg y rr (some w))).isSome = true := hold
        cases hx : s.sentTime (prevoteMsg y rr (some w)) with
        | none => rw [hx] at this; cases this
        | some t0 => exact ⟨t0, rfl⟩
      rw [hstab _ _ ht0] at ht
      cases ht
      exact justified_mono hstab (ih y rr w _ hy ht0)
    have hm : prevoteMsg y rr (some w) ∈ sent (effect T a s) := by
      show ((effect T a s).sentTime _).isSome = true
      rw [ht]; rfl
    have htx := sentTime_of_new hold ht
    subst htx
    -- The proposal in `rcvd y`, dated at the clock.
    have hprop : ∀ prop : Proposal Validator Value,
        prop ∈ Byzantine.proposalsFromProposerAt (s.rcvd y) (s.locals y).round →
        prop.value = w →
        ∃ tp, (effect T a s).sentTime
          (Byzantine.proposalMsg (ctx.proposer (s.locals y).round) (s.locals y).round w
            prop.polRound) = some tp ∧ tp ≤ s.now := by
      intro prop hp hv
      obtain ⟨⟨hpr, hround⟩, hsender⟩ := hp
      obtain ⟨tp, h1, h2⟩ := sentTime_of_rcvd hs hpr
      refine ⟨tp, ?_, h2⟩
      have : Byzantine.proposalMsg (ctx.proposer (s.locals y).round) (s.locals y).round w
          prop.polRound = .prop prop := by
        cases prop; simp_all [Byzantine.proposalMsg]
      rw [this]
      exact hstab _ _ h1
    cases a with
    | onProposalNoPOL p prop =>
      have heq := (mem_sent_broadcast (p := p) hm).resolve_left hold
      simp only [prevoteMsg, Message.vote.injEq, Vote.mk.injEq, true_and] at heq
      obtain ⟨rfl, rfl, hv⟩ := heq
      have hw : prop.value = w := by
        unfold Byzantine.voteForFresh at hv
        split at hv <;> simp_all
      obtain ⟨tp, h1, h2⟩ := hprop prop he.2.1 hw
      exact ⟨prop.polRound, tp, h1, h2, Or.inl he.2.2⟩
    | onProposalWithPOL p prop =>
      have heq := (mem_sent_broadcast (p := p) hm).resolve_left hold
      simp only [prevoteMsg, Message.vote.injEq, Vote.mk.injEq, true_and] at heq
      obtain ⟨rfl, rfl, hv⟩ := heq
      have hw : prop.value = w := by
        unfold Byzantine.voteForPOL at hv
        split at hv <;> simp_all
      obtain ⟨tp, h1, h2⟩ := hprop prop he.2.1 hw
      obtain ⟨k, hk, hlt, hq⟩ := he.2.2
      refine ⟨prop.polRound, tp, h1, h2, Or.inr ⟨k, hk, hlt, ?_⟩⟩
      rw [← hw]
      exact polkaDated_mono hstab (polkaDated_of_rcvd hs hq)
    | onTimeoutPropose p =>
      have heq := (mem_sent_broadcast (p := p) hm).resolve_left hold
      simp [prevoteMsg] at heq
    | propose p _ | onPrevoteQuorumValueFirstTime p _ | onPrevoteQuorumNil p
    | onTimeoutPrevote p =>
      have heq := (mem_sent_broadcast (p := p) hm).resolve_left hold
      simp [prevoteMsg, precommitMsg, Byzantine.proposalMsg] at heq
    | faultyStep p M c =>
      have heq := (mem_sent_broadcast (p := c) hm).resolve_left hold
      have hs' := he.1
      rw [← heq] at hs'
      simp only [prevoteMsg, Message.sender, Option.some.injEq] at hs'
      subst hs'
      exact absurd hl hy
    | _ => exact absurd hm hold

/-- The prevote timer of a validator is at or below the clock plus the prevote
timeout of its round. -/
def PrevoteTimerBound (T : Timing) (s : State Validator Value) : Prop :=
  ∀ q t, s.timer q .prevote = some t → t ≤ s.now + T.prevote (s.locals q).round

/-- `PrevoteTimerBound` holds in each reachable state. -/
theorem prevoteTimerBound_of_reachable {s : State Validator Value} (h : Reachable T F s) :
    PrevoteTimerBound T s := by
  induction h with
  | @init s hi =>
    intro q t ht
    rw [hi.2.2.2.1 q] at ht
    simp at ht
  | @step s a _ _ _ ih =>
    intro q t ht
    have hnow := now_le_effect (T := T) a s
    by_cases h1 : a = .scheduleTimeoutPrevote q
    · subst h1
      simp [effect, State.setTimer, State.setTimers] at ht
      subst ht
      simp [effect, State.setTimer, State.setTimers]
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
    have := ih q t ht
    omega

end Prevote

/-! ## Delivery before a tick -/

omit [DecidableEq Validator] [DecidableEq Value] in
/-- In a state where `tick` is enabled, a message to an honest validator that
was sent at or before `t`, with `gst ≤ t` and `t + delta ≤ now`, is
received. -/
theorem rcvd_of_tick_enabled {T : Timing} {F : FaultModel Validator}
    {s : State Validator Value} (he : enabled T F .tick s) {c : Validator}
    (hc : c ∉ F.faulty) {m : Message Validator Value} {st t : Nat}
    (hm : s.sentTime m = some st) (hst : st ≤ t) (hgst : T.gst ≤ t)
    (hnow : t + T.delta ≤ s.now) : m ∈ s.rcvd c := by
  apply Classical.byContradiction
  intro hnr
  have hsent : m ∈ sent s := by
    show (s.sentTime m).isSome = true
    rw [hm]; rfl
  have := he.2.2 (c, m) ⟨hc, hsent, hnr⟩
  simp only [deliveryDeadline, hm, Option.getD_some] at this
  split at this <;> omega

/-! ## Two quorum intersection lemmas -/

/-- Two dated polkas of the same round are for the same value. -/
theorem polkas_agree {T : Timing} {F : FaultModel Validator} {s : State Validator Value}
    (hs : Reachable T F s) {rr : Nat} {v1 v2 : Option Value} {t1 t2 : Nat}
    (h1 : PolkaDated F s rr v1 t1) (h2 : PolkaDated F s rr v2 t2) : v1 = v2 := by
  obtain ⟨Q1, hQ1, hx1⟩ := h1
  obtain ⟨Q2, hQ2, hx2⟩ := h2
  obtain ⟨y, hy1, hy2, hyf⟩ := F.byzQuorumIntersection Q1 hQ1 Q2 hQ2
  obtain ⟨_, e1, _⟩ := hx1 y hy1
  obtain ⟨_, e2, _⟩ := hx2 y hy2
  exact prevoteOncePerRound_of_reachable hs y hyf rr v1 v2
    (show (s.sentTime _).isSome = true by rw [e1]; rfl)
    (show (s.sentTime _).isSome = true by rw [e2]; rfl)

/-- A polka for `v` and a dated prevote quorum of the same round share an
honest member, whose prevote is for `v` and is dated by the quorum. -/
theorem polka_meets_quorum {T : Timing} {F : FaultModel Validator}
    {s : State Validator Value} (hs : Reachable T F s) {rr : Nat} {v : Option Value}
    {t1 t2 : Nat} (h1 : PolkaDated F s rr v t1) (h2 : AnyPrevoteDated F s rr t2) :
    ∃ y, y ∉ F.faulty ∧ ∃ ty, s.sentTime (prevoteMsg y rr v) = some ty ∧ ty ≤ t2 := by
  obtain ⟨Q1, hQ1, hx1⟩ := h1
  obtain ⟨Q2, hQ2, hx2⟩ := h2
  obtain ⟨y, hy1, hy2, hyf⟩ := F.byzQuorumIntersection Q1 hQ1 Q2 hQ2
  obtain ⟨_, e1, _⟩ := hx1 y hy1
  obtain ⟨v', ty, e2, hle⟩ := hx2 y hy2
  have : v = v' := prevoteOncePerRound_of_reachable hs y hyf rr v v'
    (show (s.sentTime _).isSome = true by rw [e1]; rfl)
    (show (s.sentTime _).isSome = true by rw [e2]; rfl)
  subst this
  exact ⟨y, hyf, ty, e2, hle⟩


/-! ## Dated evidence before a tick -/

section Delivered

variable {T : Timing} {F : FaultModel Validator} {s : State Validator Value}
  {c : Validator} {rr t : Nat}

omit [DecidableEq Validator] [DecidableEq Value] in
/-- Before a tick at `t + delta` or later, the members of a dated prevote quorum
are prevote senders in `rcvd c`. -/
theorem delivered_anyPrevote (he : enabled T F .tick s) (hc : c ∉ F.faulty)
    (hgst : T.gst ≤ t) (hnow : t + T.delta ≤ s.now) (hd : AnyPrevoteDated F s rr t) :
    ∃ Q ∈ F.byzQuorum, Q ⊆ Byzantine.voteSendersAt (s.rcvd c) .prevote rr := by
  obtain ⟨Q, hQ, hx⟩ := hd
  refine ⟨Q, hQ, fun x hxQ => ?_⟩
  obtain ⟨v, tx, h1, h2⟩ := hx x hxQ
  exact mem_voteSendersAt_prevote (rcvd_of_tick_enabled he hc h1 h2 hgst hnow)

omit [DecidableEq Validator] [DecidableEq Value] in
/-- Before a tick at `t + delta` or later, a dated polka is a polka in
`rcvd c`. -/
theorem delivered_polka (he : enabled T F .tick s) (hc : c ∉ F.faulty)
    (hgst : T.gst ≤ t) (hnow : t + T.delta ≤ s.now) {v : Option Value}
    (hd : PolkaDated F s rr v t) : Byzantine.ExistsPrevoteQuorum F (s.rcvd c) v rr := by
  obtain ⟨Q, hQ, hx⟩ := hd
  refine ⟨Q, hQ, fun x hxQ => ?_⟩
  obtain ⟨tx, h1, h2⟩ := hx x hxQ
  exact ⟨⟨.prevote, x, rr, v⟩, ⟨⟨rcvd_of_tick_enabled he hc h1 h2 hgst hnow, rfl⟩, rfl, rfl⟩,
    rfl⟩

omit [DecidableEq Validator] [DecidableEq Value] in
/-- Before a tick at `t + delta` or later, a justification is a proposal in
`rcvd c`, with its polka in `rcvd c` if it has a polka round. -/
theorem delivered_justified (he : enabled T F .tick s) (hc : c ∉ F.faulty)
    (hgst : T.gst ≤ t) (hnow : t + T.delta ≤ s.now) {w : Value}
    (hj : Justified F s rr w t) :
    ∃ prop ∈ Byzantine.proposalsFromProposerAt (s.rcvd c) rr, prop.value = w
      ∧ (prop.polRound = none ∨ ∃ k, prop.polRound = some k ∧ k < rr
          ∧ Byzantine.ExistsPrevoteQuorum F (s.rcvd c) (some w) k) := by
  obtain ⟨vr, tp, h1, h2, h3⟩ := hj
  refine ⟨⟨some (ctx.proposer rr), rr, w, vr⟩,
    ⟨⟨rcvd_of_tick_enabled he hc h1 h2 hgst hnow, rfl⟩, rfl⟩, rfl, ?_⟩
  rcases h3 with h3 | ⟨k, hk, hlt, hp⟩
  · exact Or.inl h3
  · exact Or.inr ⟨k, hk, hlt, delivered_polka he hc hgst hnow hp⟩

end Delivered

omit ctx [DecidableEq Validator] [DecidableEq Value] in
/-- A Byzantine quorum of a weighting is a weak quorum. -/
theorem byzQuorum_weak {W : Weighting Validator} {Q : Set Validator}
    (h : Q ∈ W.toFaultModel.byzQuorum) : Q ∈ W.toFaultModel.weakQuorum := by
  show W.total < 3 * wsum W.weights Q
  have : 2 * W.total < 3 * wsum W.weights Q := h
  omega

/-- A send time after a step is a send time before the step, or the clock. -/
theorem sentTime_effect_cases {T : Timing} {F : FaultModel Validator}
    {s : State Validator Value} (hs : Reachable T F s) {a : Action Validator Value}
    (hl : legal F a) (he : enabled T F a s) {m : Message Validator Value} {x : Nat}
    (hm : (effect T a s).sentTime m = some x) : s.sentTime m = some x ∨ x = s.now := by
  by_cases hold : m ∈ sent s
  · obtain ⟨t0, ht0⟩ : ∃ t0, s.sentTime m = some t0 := by
      have : (s.sentTime m).isSome = true := hold
      cases hy : s.sentTime m with
      | none => rw [hy] at this; cases this
      | some t0 => exact ⟨t0, rfl⟩
    rw [sentTime_stable_effect hs hl he ht0] at hm
    cases hm
    exact Or.inl ht0
  · exact Or.inr (sentTime_of_new hold hm)


/-! ## The premises over one step -/

section Back

variable {T : Timing} {F : FaultModel Validator} {s : State Validator Value}
  {a : Action Validator Value}

/-- A dated prevote quorum after a step was dated before the step, or the
clock is at or below the date. -/
theorem anyPrevoteDated_back (hs : Reachable T F s) (hl : legal F a)
    (he : enabled T F a s) {rr t : Nat} (h : AnyPrevoteDated F (effect T a s) rr t) :
    AnyPrevoteDated F s rr t ∨ s.now ≤ t := by
  obtain ⟨Q, hQ, hx⟩ := h
  by_cases hall : ∀ x ∈ Q, ∃ v tx, s.sentTime (prevoteMsg x rr v) = some tx ∧ tx ≤ t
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

/-- A dated polka after a step was dated before the step, or the clock is at
or below the date. -/
theorem polkaDated_back (hs : Reachable T F s) (hl : legal F a)
    (he : enabled T F a s) {rr t : Nat} {v : Option Value}
    (h : PolkaDated F (effect T a s) rr v t) : PolkaDated F s rr v t ∨ s.now ≤ t := by
  obtain ⟨Q, hQ, hx⟩ := h
  by_cases hall : ∀ x ∈ Q, ∃ tx, s.sentTime (prevoteMsg x rr v) = some tx ∧ tx ≤ t
  · exact Or.inl ⟨Q, hQ, hall⟩
  · right
    apply Classical.byContradiction
    intro hlt
    apply hall
    intro x hxQ
    obtain ⟨tx, h1, h2⟩ := hx x hxQ
    rcases sentTime_effect_cases hs hl he h1 with h3 | h3
    · exact ⟨tx, h3, h2⟩
    · omega

/-- A justification after a step was a justification before the step, or the
clock is at or below the date. -/
theorem justified_back (hs : Reachable T F s) (hl : legal F a)
    (he : enabled T F a s) {rr t : Nat} {w : Value}
    (h : Justified F (effect T a s) rr w t) : Justified F s rr w t ∨ s.now ≤ t := by
  obtain ⟨vr, tp, h1, h2, h3⟩ := h
  rcases sentTime_effect_cases hs hl he h1 with h4 | h4
  · rcases h3 with h3 | ⟨k, hk, hlt, hp⟩
    · exact Or.inl ⟨vr, tp, h4, h2, Or.inl h3⟩
    · rcases polkaDated_back hs hl he hp with h5 | h5
      · exact Or.inl ⟨vr, tp, h4, h2, Or.inr ⟨k, hk, hlt, h5⟩⟩
      · exact Or.inr h5
  · exact Or.inr (by omega)

end Back

/-! ## The ceiling of the lock window -/

/-- This definition is `LockWindowCore` at the validator `c`, the round `rr`,
the value `w` and the date `t`. It has five clauses about the time that `c` can
spend below round `rr`, or in the steps `propose` and `prevote` of round
`rr`. -/
def LWClauses (T : Timing) (F : FaultModel Validator) (s : State Validator Value)
    (c : Validator) (rr : Nat) (w : Value) (t : Nat) : Prop :=
  ((s.locals c).step ≠ .decided → (s.locals c).round < rr → s.now ≤ t + T.delta)
  ∧ ((s.locals c).round = rr → (s.locals c).step = .propose → s.now ≤ t + T.delta)
  ∧ ((s.locals c).round = rr → (s.locals c).step = .prevote →
      s.timer c .prevote = none → s.now ≤ t + T.delta)
  ∧ ((s.locals c).round = rr → (s.locals c).step = .prevote →
      ∀ tp, s.timer c .prevote = some tp → tp ≤ t + T.delta + T.prevote rr)
  ∧ ((s.locals c).round = rr → (s.locals c).step = .prevote → ctx.valid w →
      PolkaDated F s rr (some w) t → s.now ≤ t + T.delta)

/-- This definition is `LockWindowCore`. Dated evidence at round `rr` after GST
bounds the time that each honest validator can spend before it leaves the
steps that the evidence enables it to leave. -/
def LockWindowCore (T : Timing) (W : Weighting Validator) (s : State Validator Value) :
    Prop :=
  ∀ c rr w t, c ∉ W.faulty → T.gst ≤ t → AnyPrevoteDated W.toFaultModel s rr t →
    Justified W.toFaultModel s rr w t → LWClauses T W.toFaultModel s c rr w t



section Transfer

variable {T : Timing} {F : FaultModel Validator} {s s' : State Validator Value}
  {c : Validator} {rr : Nat} {w : Value} {t : Nat}

omit [DecidableEq Validator] [DecidableEq Value] in
/-- The clauses stay when the round, the step, the prevote timer of `c` and the
clock stay. -/
theorem lw_same (I : LWClauses T F s c rr w t) (hnow : s'.now = s.now)
    (hr : (s'.locals c).round = (s.locals c).round) (hst : (s'.locals c).step = (s.locals c).step)
    (htm : s'.timer c .prevote = s.timer c .prevote)
    (hP5 : PolkaDated F s' rr (some w) t → PolkaDated F s rr (some w) t ∨ s.now ≤ t) :
    LWClauses T F s' c rr w t := by
  obtain ⟨I1, I2, I3, I4, I5⟩ := I
  unfold LWClauses
  rw [hnow, hr, hst, htm]
  refine ⟨I1, I2, I3, I4, fun h1 h2 h3 hp => ?_⟩
  rcases hP5 hp with hp | hp
  · exact I5 h1 h2 h3 hp
  · omega

omit [DecidableEq Validator] [DecidableEq Value] in
/-- The clauses stay when `c` moves from `propose` to `prevote` in its round,
with no prevote timer. -/
theorem lw_enter_prevote (I : LWClauses T F s c rr w t) (hnow : s'.now = s.now)
    (hr : (s'.locals c).round = (s.locals c).round) (hst0 : (s.locals c).step = .propose)
    (hst : (s'.locals c).step = .prevote) (htm : s'.timer c .prevote = none) :
    LWClauses T F s' c rr w t := by
  obtain ⟨I1, I2, I3, I4, I5⟩ := I
  unfold LWClauses
  rw [hnow, hr, hst, htm]
  refine ⟨fun _ h => I1 (by rw [hst0]; simp) h, fun _ h => by simp at h,
    fun h _ _ => I2 h hst0, fun _ _ tp htp => by simp at htp, fun h _ _ _ => I2 h hst0⟩

omit [DecidableEq Validator] [DecidableEq Value] in
/-- The clauses stay when `c` sets its prevote timer to the clock plus the
prevote timeout of its round. -/
theorem lw_arm_prevote (I : LWClauses T F s c rr w t) (hnow : s'.now = s.now)
    (hr : (s'.locals c).round = (s.locals c).round) (hst : (s'.locals c).step = (s.locals c).step)
    (hst0 : (s.locals c).step = .prevote) (htm0 : s.timer c .prevote = none)
    (htm : s'.timer c .prevote = some (s.now + T.prevote (s.locals c).round))
    (hP5 : PolkaDated F s' rr (some w) t → PolkaDated F s rr (some w) t ∨ s.now ≤ t) :
    LWClauses T F s' c rr w t := by
  obtain ⟨I1, I2, I3, I4, I5⟩ := I
  unfold LWClauses
  rw [hnow, hr, hst, htm]
  refine ⟨I1, I2, fun _ _ h => by simp at h, fun h _ tp htp => ?_, fun h1 h2 h3 hp => ?_⟩
  · simp only [Option.some.injEq] at htp
    have := I3 h hst0 htm0
    rw [← htp, h]
    omega
  · rcases hP5 hp with hp | hp
    · exact I5 h1 h2 h3 hp
    · omega

omit [DecidableEq Validator] [DecidableEq Value] in
/-- The clauses stay when `c` leaves the steps `propose` and `prevote` in its
round. -/
theorem lw_leave (I : LWClauses T F s c rr w t) (hnow : s'.now = s.now)
    (hr : (s'.locals c).round = (s.locals c).round)
    (hst : (s'.locals c).step = .precommit ∨ (s'.locals c).step = .decided)
    (hdec : (s'.locals c).step ≠ .decided → (s.locals c).step ≠ .decided) :
    LWClauses T F s' c rr w t := by
  obtain ⟨I1, I2, I3, I4, I5⟩ := I
  unfold LWClauses
  rw [hnow, hr]
  refine ⟨fun h1 h2 => I1 (hdec h1) h2, fun _ h => ?_, fun _ h => ?_, fun _ h => ?_,
    fun _ h => ?_⟩ <;> rcases hst with hst | hst <;> rw [hst] at h <;> cases h

omit [DecidableEq Validator] [DecidableEq Value] in
/-- The clauses stay when `c` enters a higher round in the step `propose`, from a
step other than `decided`. -/
theorem lw_enter_round (I : LWClauses T F s c rr w t) (hnow : s'.now = s.now)
    (hr : (s.locals c).round < (s'.locals c).round) (hst0 : (s.locals c).step ≠ .decided)
    (hst : (s'.locals c).step = .propose) :
    LWClauses T F s' c rr w t := by
  obtain ⟨I1, _, _, _, _⟩ := I
  unfold LWClauses
  rw [hnow, hst]
  refine ⟨fun _ h => I1 hst0 (by omega), fun h _ => I1 hst0 (by omega),
    (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩

end Transfer

/-- `LockWindowCore` holds in each reachable state. -/
theorem lockWindowCore_of_reachable {T : Timing} {W : Weighting Validator}
    {s : State Validator Value} (h : Reachable T W.toFaultModel s) : LockWindowCore T W s := by
  induction h with
  | @init s hi =>
    intro c rr w t _ _ _ _
    have hnow : s.now = 0 := hi.2.2.2.2.1
    refine ⟨fun _ _ => by omega, fun _ _ => by omega, fun _ _ _ => by omega,
      fun _ _ tp htp => ?_, fun _ _ _ _ => by omega⟩
    rw [hi.2.2.2.1 c] at htp
    simp at htp
  | @step s a hs hl he ih =>
    intro c rr w t hc hgst hq' hj'
    have hs' : Reachable T W.toFaultModel (effect T a s) := .step hs hl he
    -- A premise that is new gives `now ≤ t`.
    by_cases hnew : ¬ (AnyPrevoteDated W.toFaultModel s rr t ∧ Justified W.toFaultModel s rr w t)
    · have hold := hnew
      have hle : s.now ≤ t := by
        rcases anyPrevoteDated_back hs hl he hq' with h1 | h1
        · rcases justified_back hs hl he hj' with h2 | h2
          · exact absurd ⟨h1, h2⟩ hold
          · exact h2
        · exact h1
      have htick : a ≠ .tick := by
        rintro rfl
        exact hold ⟨hq', hj'⟩
      have hnow' := effect_now_of_ne_tick (T := T) s htick
      refine ⟨fun _ _ => by omega, fun _ _ => by omega, fun _ _ _ => by omega,
        fun hr _ tp htp => ?_, fun _ _ _ _ => by omega⟩
      have := prevoteTimerBound_of_reachable hs' c tp htp
      rw [hr, hnow'] at this
      omega
    obtain ⟨hq, hj⟩ := Classical.not_not.mp hnew
    obtain ⟨I1, I2, I3, I4, I5⟩ := ih c rr w t hc hgst hq hj
    -- The fifth premise after the step.
    have hP5 : PolkaDated W.toFaultModel (effect T a s) rr (some w) t →
        PolkaDated W.toFaultModel s rr (some w) t ∨ s.now ≤ t :=
      polkaDated_back hs hl he
    by_cases htick : a = .tick
    · subst htick
      have hno : canCompute T W.toFaultModel c s → False := fun hcc =>
        he.2.1 ⟨c, hc, (canCompute_iff T _ c s).1 hcc⟩
      have hup : s.now ≤ t + T.delta → (t + T.delta ≤ s.now →
          canCompute T W.toFaultModel c s) → s.now + 1 ≤ t + T.delta := by
        intro h1 h2
        apply Nat.lt_of_le_of_ne h1
        intro heq
        exact hno (h2 (Nat.le_of_eq heq.symm))
      refine ⟨fun hd hr => hup (I1 hd hr) fun hn => ?_, fun hr hst => hup (I2 hr hst) fun hn => ?_,
        fun hr hst hto => hup (I3 hr hst hto) fun hn => ?_, I4,
        fun hr hst hv hp => hup (I5 hr hst hv hp) fun hn => ?_⟩
      · obtain ⟨Q, hQ, hsub⟩ := delivered_anyPrevote he hc hgst hn hq
        exact ⟨.skipRound c rr, trivial, rfl, hd,
          ⟨Q, byzQuorum_weak hQ, fun x hx => Or.inl (Or.inr (hsub hx))⟩, hr⟩
      · obtain ⟨prop, hprop, hpv, hpol⟩ := delivered_justified he hc hgst hn hj
        rw [← hr] at hprop
        rcases hpol with hpol | ⟨k, hk, hlt, hpq⟩
        · exact ⟨.onProposalNoPOL c prop, trivial, rfl, hst, hprop, hpol⟩
        · have hr' : (s.locals c).round = rr := hr
          refine ⟨.onProposalWithPOL c prop, trivial, rfl, hst, hprop, k, hk,
            by rw [hr']; exact hlt, ?_⟩
          rw [hpv]; exact hpq
      · obtain ⟨Q, hQ, hsub⟩ := delivered_anyPrevote he hc hgst hn hq
        have hr' : (s.locals c).round = rr := hr
        exact ⟨.scheduleTimeoutPrevote c, trivial, rfl, hst, hto, Q, hQ, by rw [hr']; exact hsub⟩
      · obtain ⟨prop, hprop, hpv, _⟩ := delivered_justified he hc hgst hn hj
        have hpq := delivered_polka he hc hgst hn hp
        rw [← hr] at hprop hpq
        refine ⟨.onPrevoteQuorumValueFirstTime c prop, trivial, rfl, hst, hprop, ?_, ?_⟩
        · rw [hpv]; exact hpq
        · rw [hpv]; exact hv
    have hnow' := effect_now_of_ne_tick (T := T) s htick
    by_cases hfz : ¬ (a.isComputation ∧ a.agent = some c)
    · -- The step does not move `c`.
      have hcomp := hfz
      obtain ⟨h1, h2, _, _, _⟩ := frozen_effect (T := T) hc hl he hcomp
      unfold LWClauses
      rw [h1, h2, hnow']
      refine ⟨I1, I2, I3, I4, fun hr hst hv hp => ?_⟩
      rcases hP5 hp with hp | hp
      · exact I5 hr hst hv hp
      · omega
    obtain ⟨hca, hag⟩ := Classical.not_not.mp hfz
    have I : LWClauses T W.toFaultModel s c rr w t := ⟨I1, I2, I3, I4, I5⟩
    have hoff := proposeStepPrevoteOff_of_reachable hs c
    cases a with
    | deliver _ | faultyStep _ _ _ | tick => exact hca.elim
    | propose p v =>
      exact lw_same I hnow' rfl rfl rfl hP5
    | scheduleTimeoutPrecommit p =>
      simp only [Action.agent, Option.some.injEq] at hag; subst hag
      exact lw_same I hnow' rfl rfl (by simp [effect, State.setTimer, State.setTimers]) hP5
    | onPrevoteQuorumValueLateUpdate p prop =>
      simp only [Action.agent, Option.some.injEq] at hag; subst hag
      exact lw_same I hnow' (by simp [effect, State.setLocal]) (by simp [effect, State.setLocal])
        rfl hP5
    | onTimeoutPropose p | onProposalNoPOL p _ | onProposalWithPOL p _ =>
      simp only [Action.agent, Option.some.injEq] at hag; subst hag
      exact lw_enter_prevote I hnow'
        (by simp [effect, State.broadcast, State.setStep, State.setLocal, State.setTimer,
          State.setTimers])
        he.1
        (by simp [effect, State.broadcast, State.setStep, State.setLocal, State.setTimer,
          State.setTimers])
        (by simp [effect, State.broadcast, State.setStep, State.setLocal, State.setTimer,
          State.setTimers, hoff he.1])
    | scheduleTimeoutPrevote p =>
      simp only [Action.agent, Option.some.injEq] at hag; subst hag
      exact lw_arm_prevote I hnow' rfl rfl he.1 he.2.1
        (by simp [effect, State.setTimer, State.setTimers]) hP5
    | onPrevoteQuorumValueFirstTime p _ | onPrevoteQuorumNil p | onTimeoutPrevote p =>
      simp only [Action.agent, Option.some.injEq] at hag; subst hag
      exact lw_leave I hnow'
        (by simp [effect, State.broadcast, State.setStep, State.setLocal, State.setTimer,
          State.setTimers])
        (Or.inl (by simp [effect, State.broadcast, State.setStep, State.setLocal,
          State.setTimer, State.setTimers]))
        (fun _ => by rw [he.1]; simp)
    | onPrecommitQuorumValue p _ =>
      simp only [Action.agent, Option.some.injEq] at hag; subst hag
      exact lw_leave I hnow' (by simp [effect, State.setLocal, State.setDecidedRound])
        (Or.inr (by simp [effect, State.setLocal, State.setDecidedRound]))
        (fun h => absurd (by simp [effect, State.setLocal, State.setDecidedRound]) h)
    | onTimeoutPrecommit p =>
      simp only [Action.agent, Option.some.injEq] at hag; subst hag
      exact lw_enter_round I hnow'
        (by simp [effect, State.setEnteredAt, State.setTimers, State.setLocal]) he.1
        (by simp [effect, State.setEnteredAt, State.setTimers, State.setLocal])
    | skipRound p r =>
      simp only [Action.agent, Option.some.injEq] at hag; subst hag
      exact lw_enter_round I hnow'
        (by simpa [effect, State.setEnteredAt, State.setTimers, State.setLocal] using he.2.2)
        he.1 (by simp [effect, State.setEnteredAt, State.setTimers, State.setLocal])


/-! ## The lock window -/

section Window

variable {T : Timing} {W : Weighting Validator}

omit ctx [DecidableEq Validator] [DecidableEq Value] in
/-- A Byzantine quorum has an honest member. -/
theorem exists_honest_of_byz {F : FaultModel Validator} {Q : Set Validator}
    (hQ : Q ∈ F.byzQuorum) : ∃ y, y ∈ Q ∧ y ∉ F.faulty := by
  obtain ⟨y, hy, _, hyf⟩ := F.byzQuorumIntersection Q hQ Q hQ
  exact ⟨y, hy, hyf⟩

/-- A dated polka for `w` is justified at its date. -/
theorem justified_of_polka {F : FaultModel Validator} {s : State Validator Value}
    {T : Timing} (hs : Reachable T F s) {rr : Nat} {w : Value} {t : Nat}
    (hp : PolkaDated F s rr (some w) t) : Justified F s rr w t := by
  obtain ⟨Q, hQ, hx⟩ := hp
  obtain ⟨y, hy, hyf⟩ := exists_honest_of_byz hQ
  obtain ⟨ty, h1, h2⟩ := hx y hy
  exact justified_weaken h2 (prevoteJustified_of_reachable hs y rr w ty hyf h1)

omit ctx [DecidableEq Validator] [DecidableEq Value] in
/-- A dated polka is a dated prevote quorum. -/
theorem anyPrevoteDated_of_polka {F : FaultModel Validator} {s : State Validator Value}
    {rr : Nat} {v : Option Value} {t : Nat} (hp : PolkaDated F s rr v t) :
    AnyPrevoteDated F s rr t := by
  obtain ⟨Q, hQ, hx⟩ := hp
  exact ⟨Q, hQ, fun x hxQ => (hx x hxQ).elim fun tx h => ⟨v, tx, h⟩⟩

/-- This definition is `LateLockDelivery`. An honest value precommit at round
`lr` is at most `delta` after each honest precommit at round `lr` that was sent
at or after GST, unless `lr` is below GST. -/
def LateLockDelivery (T : Timing) (W : Weighting Validator) (s : State Validator Value) :
    Prop :=
  ∀ c lr w x v sc sx, c ∉ W.faulty → x ∉ W.faulty →
    s.sentTime (precommitMsg c lr (some w)) = some sc →
    s.sentTime (precommitMsg x lr v) = some sx → T.gst ≤ sx →
    sc ≤ sx + T.delta ∨ lr < T.gst

/-- The bound of `LateLockDelivery` for a value precommit of `c` that is sent
now, from a reachable state where `c` can send it. -/
theorem lateLock_fresh {s : State Validator Value} (hs : Reachable T W.toFaultModel s)
    {c x : Validator} (hc : c ∉ W.faulty) (hx : x ∉ W.faulty)
    {prop : Proposal Validator Value}
    (he : enabled T W.toFaultModel (.onPrevoteQuorumValueFirstTime c prop) s)
    {v : Option Value} {sx : Nat}
    (hsx : s.sentTime (precommitMsg x (s.locals c).round v) = some sx) (hgst : T.gst ≤ sx) :
    s.now ≤ sx + T.delta ∨ (s.locals c).round < T.gst := by
  have hpolka := polkaDated_of_rcvd hs he.2.2.1
  have hlw := lockWindowCore_of_reachable hs
  rcases precommitBacked_of_reachable hs x _ v sx hx hsx with
    ⟨w', rfl, _, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, a, ha, hq⟩
  · -- A value precommit of `x`: its polka is for the value of `c`.
    have := polkas_agree hs hpolka hp
    simp only [Option.some.injEq] at this
    subst this
    obtain ⟨_, _, _, _, I5⟩ := hlw c _ prop.value sx hc hgst (anyPrevoteDated_of_polka hp)
      (justified_of_polka hs hp)
    exact Or.inl (I5 rfl he.1 he.2.2.2 hp)
  · -- A nil polka at the round of the value polka of `c` is impossible.
    exact absurd (polkas_agree hs hpolka hp) (by simp)
  · -- An expired prevote timer of `x`.
    by_cases hga : T.gst ≤ a
    · obtain ⟨y, hyf, ty, hty, hle⟩ := polka_meets_quorum hs hpolka hq
      have hj := justified_weaken hle
        (prevoteJustified_of_reachable hs y _ prop.value ty hyf hty)
      obtain ⟨_, _, I3, I4, _⟩ := hlw c _ prop.value a hc hga hq hj
      cases htm : s.timer c .prevote with
      | none =>
        have := I3 rfl he.1 htm
        exact Or.inl (by omega)
      | some tp =>
        have h4 := I4 rfl he.1 tp htm
        have h5 := prevoteDeadlineNotPassed_of_reachable hs c hc he.1 tp htm
        exact Or.inl (by omega)
    · obtain ⟨Q, hQ, hxq⟩ := hq
      obtain ⟨y, hy, hyf⟩ := exists_honest_of_byz hQ
      obtain ⟨v', ty, hty, hle⟩ := hxq y hy
      have := roundLeSendTime_of_reachable hs _ y ty hyf rfl hty
      exact Or.inr (by simp only [Message.round, prevoteMsg] at this; omega)

/-- `LateLockDelivery` holds in each reachable state. -/
theorem lateLockDelivery_of_reachable {s : State Validator Value}
    (h : Reachable T W.toFaultModel s) : LateLockDelivery T W s := by
  induction h with
  | @init s hi =>
    intro c lr w _ _ _ _ _ _ _ hc _
    rw [hi.2.1 _] at hc
    cases hc
  | @step s a hs hl he ih =>
    intro c lr w x v sc sx hc hx hsc hsx hgst
    have hxcase := sentTime_effect_cases hs hl he hsx
    by_cases hold : precommitMsg c lr (some w) ∈ sent s
    · obtain ⟨y, hy⟩ : ∃ y, s.sentTime (precommitMsg c lr (some w)) = some y := by
        have h0 : (s.sentTime (precommitMsg c lr (some w))).isSome = true := hold
        cases hz : s.sentTime (precommitMsg c lr (some w)) with
        | none => rw [hz] at h0; cases h0
        | some y => exact ⟨y, rfl⟩
      have hyc := sentTime_stable_effect hs hl he hy
      rw [hsc] at hyc
      cases hyc
      rcases hxcase with hsx0 | hsx0
      · exact ih c lr w x v _ sx hc hx hy hsx0 hgst
      · have := sentTimeLeNow_of_reachable hs _ _ hy
        exact Or.inl (by omega)
    · -- The value precommit of `c` is new: it is the step of `c`.
      have hm : precommitMsg c lr (some w) ∈ sent (effect T a s) := by
        show ((effect T a s).sentTime _).isSome = true
        rw [hsc]; rfl
      have hsc0 := sentTime_of_new hold hsc
      subst hsc0
      cases a with
      | onPrevoteQuorumValueFirstTime p prop =>
        have heq := (mem_sent_broadcast (p := p) hm).resolve_left hold
        simp only [precommitMsg, Message.vote.injEq, Vote.mk.injEq, true_and] at heq
        obtain ⟨rfl, rfl, _⟩ := heq
        rcases hxcase with hsx0 | hsx0
        · exact lateLock_fresh hs hc hx he hsx0 hgst
        · exact Or.inl (by omega)
      | onPrevoteQuorumNil p | onTimeoutPrevote p =>
        have heq := (mem_sent_broadcast (p := p) hm).resolve_left hold
        simp [precommitMsg] at heq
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

/-- This definition is `LateValueLockGap`. An honest value precommit at a round
`lr` below a round `r` that `p` entered at `e` is sent at or before `e` plus
`delta` minus the precommit timeout of `lr`, unless `lr` is below GST. -/
def LateValueLockGap (T : Timing) (W : Weighting Validator) (s : State Validator Value) :
    Prop :=
  ∀ c w lr p r e sc, c ∉ W.faulty → lr < r → s.enteredAt p r = some e → T.gst < e →
    s.sentTime (precommitMsg c lr (some w)) = some sc →
    sc + T.precommit lr ≤ e + T.delta ∨ lr < T.gst

/-- `LateValueLockGap` holds in each reachable state. -/
theorem lateValueLockGap_of_reachable {s : State Validator Value}
    (h : Reachable T W.toFaultModel s) : LateValueLockGap T W s := by
  intro c w lr p r e sc hc hlr he _ hsc
  obtain ⟨a, ha, Q, hQ, hx⟩ := crossingBacked_of_reachable h p r lr e he hlr
  obtain ⟨y, hy, hyf⟩ := exists_honest_of_byz hQ
  obtain ⟨v, ty, hty, hle⟩ := hx y hy
  by_cases hg : T.gst ≤ ty
  · rcases lateLockDelivery_of_reachable h c lr w y v sc ty hc hyf hsc hty hg with h1 | h1
    · exact Or.inl (by omega)
    · exact Or.inr h1
  · have := roundLeSendTime_of_reachable h _ y ty hyf rfl hty
    exact Or.inr (by simp only [Message.round, precommitMsg] at this; omega)

/-- This definition is `LateValueLockWindow`. An honest value precommit at a
round `lr` below a round `r`, sent at or after the entry of `p` into `r` after
GST, means that the precommit timeout of `lr` is at most `delta`, or that `lr` is
below GST. -/
def LateValueLockWindow (T : Timing) (W : Weighting Validator) (s : State Validator Value) :
    Prop :=
  ∀ c w lr p r e sc, c ∉ W.faulty → lr < r → s.enteredAt p r = some e → T.gst < e →
    s.sentTime (precommitMsg c lr (some w)) = some sc → e ≤ sc →
    T.precommit lr ≤ T.delta ∨ lr < T.gst

/-- `LateValueLockWindow` holds in each reachable state. -/
theorem lateValueLockWindow_of_reachable {s : State Validator Value}
    (h : Reachable T W.toFaultModel s) : LateValueLockWindow T W s := by
  intro c w lr p r e sc hc hlr he hg hsc hle
  rcases lateValueLockGap_of_reachable h c w lr p r e sc hc hlr he hg hsc with h1 | h1
  · exact Or.inl (by omega)
  · exact Or.inr h1

end Window

end TendermintLean.Termination
