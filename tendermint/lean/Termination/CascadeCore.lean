/-
The core of the cascade: the dates of the honest votes of a good round, and
the joint induction of the clauses P, N and Q.
-/
import Termination.CascadeRegion

namespace TendermintLean.Termination

open TendermintLean.PartialSync TendermintLean.Temporal
open TendermintLean.Byzantine (Context FaultModel)
open TendermintLean.Async (Weighting)

variable {Validator Value : Type} [ctx : Context Validator Value]
  [DecidableEq Validator] [DecidableEq Value]

section Dates

variable {T : Timing} {W : Weighting Validator}

/-- An honest validator below a good round `r` that has not decided keeps the
clock at or below `e + delta`. -/
theorem below_round_bound {s : State Validator Value} (hs : Reachable T W.toFaultModel s)
    {p : Validator} {r e : Nat} (ho : RoundOrigin T W p r e s) {c : Validator}
    (hc : c ∉ W.faulty) (hst : (s.locals c).step ≠ .decided)
    (hlt : (s.locals c).round < r) :
    s.now ≤ e + T.delta
      ∧ ∀ tp, (s.locals c).round = r - 1 → s.timer c .precommit = some tp →
          tp ≤ e + T.delta := by
  obtain ⟨hr, hent, _, hlate, _⟩ := ho
  obtain ⟨a, ha, hd⟩ := crossingBacked_of_reachable hs p r (r - 1) e hent (by omega)
  have hgt : T.gst ≤ e - T.precommit (r - 1) := by omega
  have hd' : AnyPrecommitDated W.toFaultModel s (r - 1) (e - T.precommit (r - 1)) := by
    obtain ⟨Q, hQ, hx⟩ := hd
    exact ⟨Q, hQ, fun x hxQ => (hx x hxQ).elim fun v ⟨tx, h1, h2⟩ =>
      ⟨v, tx, h1, by omega⟩⟩
  obtain ⟨E1, E2, E3⟩ := entryWindowCore_of_reachable hs c (r - 1) _ hc hgt hd'
  have hpc : 1 ≤ T.precommit (r - 1) := by
    have := T.t0PrecommitPos
    simp only [Timing.precommit]
    omega
  refine ⟨?_, fun tp hr1 htp => ?_⟩
  · rcases Nat.lt_or_ge (s.locals c).round (r - 1) with h1 | h1
    · have := E1 hst h1
      omega
    · have hr1 : (s.locals c).round = r - 1 := by omega
      cases htm : s.timer c .precommit with
      | none =>
        have := E2 hst hr1 htm
        omega
      | some tp =>
        have := E3 hst hr1 tp htm
        have := precommitDeadlineNotPassed_of_reachable hs c hc hst tp htm
        omega
  · have := E3 hst hr1 tp htp
    omega

/-- At a tick at or after `e + delta`, no honest validator that has not decided is
below a good round `r`. -/
theorem below_round_at_tick {s : State Validator Value} (hs : Reachable T W.toFaultModel s)
    (he : enabled T W.toFaultModel .tick s) {p : Validator} {r e : Nat}
    (ho : RoundOrigin T W p r e s) {c : Validator} (hc : c ∉ W.faulty)
    (hst : (s.locals c).step ≠ .decided) (hlt : (s.locals c).round < r)
    (hnow : e + T.delta ≤ s.now) : False := by
  obtain ⟨h1, h2⟩ := below_round_bound hs ho hc hst hlt
  have hr : 0 < r := ho.1
  rcases Nat.lt_or_ge (s.locals c).round (r - 1) with h3 | h3
  · -- The clock is strictly below `e + delta` there.
    obtain ⟨_, hent, _, hlate, _⟩ := ho
    obtain ⟨a, ha, hd⟩ := crossingBacked_of_reachable hs p r (r - 1) e hent (by omega)
    have hd' : AnyPrecommitDated W.toFaultModel s (r - 1) (e - T.precommit (r - 1)) := by
      obtain ⟨Q, hQ, hx⟩ := hd
      exact ⟨Q, hQ, fun x hxQ => (hx x hxQ).elim fun v ⟨tx, e1, e2⟩ =>
        ⟨v, tx, e1, by omega⟩⟩
    obtain ⟨E1, _, _⟩ := entryWindowCore_of_reachable hs c (r - 1) _ hc (by omega) hd'
    have hpc : 1 ≤ T.precommit (r - 1) := by
      have := T.t0PrecommitPos
      simp only [Timing.precommit]
      omega
    have := E1 hst h3
    omega
  · have hr1 : (s.locals c).round = r - 1 := by omega
    obtain ⟨_, hent, _, hlate, _⟩ := ho
    obtain ⟨a, ha, hd⟩ := crossingBacked_of_reachable hs p r (r - 1) e hent (by omega)
    have hd' : AnyPrecommitDated W.toFaultModel s (r - 1) (e - T.precommit (r - 1)) := by
      obtain ⟨Q, hQ, hx⟩ := hd
      exact ⟨Q, hQ, fun x hxQ => (hx x hxQ).elim fun v ⟨tx, e1, e2⟩ =>
        ⟨v, tx, e1, by omega⟩⟩
    obtain ⟨_, E2, _⟩ := entryWindowCore_of_reachable hs c (r - 1) _ hc (by omega) hd'
    have hpc : 1 ≤ T.precommit (r - 1) := by
      have := T.t0PrecommitPos
      simp only [Timing.precommit]
      omega
    cases htm : s.timer c .precommit with
    | none =>
      have := E2 hst hr1 htm
      omega
    | some tp =>
      have := h2 tp hr1 htm
      exact he.2.1 ⟨c, hc, (canCompute_iff T _ c s).1
        ⟨.onTimeoutPrecommit c, trivial, rfl, hst, tp, htm, by omega⟩⟩

end Dates


section Exit

variable {T : Timing} {W : Weighting Validator}

/-- A justified proposal of round `r`, dated at `t` after GST, makes an honest
validator in the step `propose` of round `r` able to compute before a tick at
`t + delta` or later. -/
theorem propose_exit_at_tick {s : State Validator Value} (he : enabled T W.toFaultModel .tick s)
    {c : Validator} (hc : c ∉ W.faulty) {r : Nat} (hr : (s.locals c).round = r)
    (hst : (s.locals c).step = .propose) {v : Value} {t : Nat} (hgst : T.gst ≤ t)
    (hnow : t + T.delta ≤ s.now) (hj : Justified W.toFaultModel s r v t) : False := by
  obtain ⟨prop, hprop, _, hpol⟩ := delivered_justified he hc hgst hnow hj
  rw [← hr] at hprop
  apply he.2.1
  refine ⟨c, hc, (canCompute_iff T _ c s).1 ?_⟩
  rcases hpol with hpol | ⟨k, hk, hlt, hpq⟩
  · exact ⟨.onProposalNoPOL c prop, trivial, rfl, hst, hprop, hpol⟩
  · refine ⟨.onProposalWithPOL c prop, trivial, rfl, hst, hprop, k, hk, by rw [hr]; exact hlt,
      ?_⟩
    rw [‹prop.value = v›]
    exact hpq

/-- This definition is `ProposeExitByDeadline`. After the entry of `p` at `e`
into a good round `r`, no honest validator is in the step `propose` of round `r`
after `e + 2 * delta`, unless an honest validator has decided. -/
def ProposeExitByDeadline (T : Timing) (W : Weighting Validator) (s : State Validator Value) :
    Prop :=
  ∀ p r e c, RoundOrigin T W p r e s → ctx.proposer r ∉ W.faulty →
    2 * T.delta < T.propose r → c ∉ W.faulty → (s.locals c).round = r →
    (s.locals c).step = .propose → SomeCorrectDecided W s ∨ s.now ≤ e + 2 * T.delta

/-- `ProposeExitByDeadline` holds in each reachable state. -/
theorem proposeExitByDeadline_of_reachable {s : State Validator Value}
    (h : Reachable T W.toFaultModel s) : ProposeExitByDeadline T W s := by
  induction h with
  | @init s hi =>
    intro p r e c ho _ _ _ _ _
    right
    rw [hi.2.2.2.2.1]
    exact Nat.zero_le _
  | @step s a hs hl he ih =>
    intro p r e c ho hq hprop hc hr hst
    have hdec : SomeCorrectDecided W s → SomeCorrectDecided W (effect T a s) := by
      rintro ⟨d, hd, hdd⟩
      exact ⟨d, hd, by
        show ((effect T a s).locals d).decision ≠ none
        rw [decision_stable_effect he d hdd]; exact hdd⟩
    rcases roundOrigin_back hs he ho with ho0 | ⟨he0, htick⟩
    · -- Was `c` already in the step `propose` of round `r`?
      by_cases hold : (s.locals c).round = r ∧ (s.locals c).step = .propose
      · rcases ih p r e c ho0 hq hprop hc hold.1 hold.2 with h1 | h1
        · exact Or.inl (hdec h1)
        · by_cases htick : a = .tick
          · subst htick
            by_cases hlt : s.now < e + 2 * T.delta
            · exact Or.inr (by show s.now + 1 ≤ _; omega)
            · -- The tick at the deadline is impossible.
              have hnow : s.now = e + 2 * T.delta := by omega
              rcases proposalDated_of_reachable hs p r e ho0 hq hprop
                (by have := T.deltaPos; omega) with hd | ⟨v, vr, tp, htp, hle⟩
              · exact Or.inl (hdec hd)
              · exfalso
                have hj := justified_weaken hle
                  (proposalJustified_of_reachable hs r v vr tp hq htp)
                exact propose_exit_at_tick he hc hold.1 hold.2 (by have := ho0.2.2.1; omega)
                  (by omega) hj
          · exact Or.inr (by rw [effect_now_of_ne_tick s htick]; exact h1)
      · -- `c` entered the step `propose` of round `r` at this step, from below `r`.
        by_cases hdc : (s.locals c).decision = none
        · have hstd := decidedStep_of_reachable hs c hdc
          have htick : a ≠ .tick := by
            rintro rfl
            exact hold ⟨hr, hst⟩
          have hadv := localAdvance_effect he c
          unfold LocalAdvance at hadv
          have hlt : (s.locals c).round < r := by
            rcases Nat.lt_or_ge (s.locals c).round r with h1 | h1
            · exact h1
            · exfalso
              have heq : ((effect T a s).locals c).round = (s.locals c).round := by omega
              have hrank := hadv.2 heq
              rw [hst] at hrank
              apply hold
              refine ⟨by omega, ?_⟩
              revert hrank
              cases (s.locals c).step <;> simp [stepRank]
          have := (below_round_bound hs ho0 hc hstd hlt).1
          exact Or.inr (by rw [effect_now_of_ne_tick s htick]; omega)
        · exact Or.inl (hdec ⟨c, hc, hdc⟩)
    · exact Or.inr (by rw [effect_now_of_ne_tick s htick]; omega)


/-- This definition is `NilPrevoteInWindow`. After the entry of `p` at `e` into a
good round `r`, each honest nil prevote at round `r` is dated at or before
`e + 2 * delta`, unless an honest validator has decided. -/
def NilPrevoteInWindow (T : Timing) (W : Weighting Validator) (s : State Validator Value) :
    Prop :=
  ∀ p r e c tn, RoundOrigin T W p r e s → ctx.proposer r ∉ W.faulty →
    2 * T.delta < T.propose r → c ∉ W.faulty → s.sentTime (prevoteMsg c r none) = some tn →
    SomeCorrectDecided W s ∨ tn ≤ e + 2 * T.delta

/-- `NilPrevoteInWindow` holds in each reachable state. -/
theorem nilPrevoteInWindow_of_reachable {s : State Validator Value}
    (h : Reachable T W.toFaultModel s) : NilPrevoteInWindow T W s := by
  induction h with
  | @init s hi =>
    intro p r e c tn _ _ _ _ ht
    rw [hi.2.1 _] at ht
    cases ht
  | @step s a hs hl he ih =>
    intro p r e c tn ho hq hprop hc htn
    have hdec : SomeCorrectDecided W s → SomeCorrectDecided W (effect T a s) := by
      rintro ⟨d, hd, hdd⟩
      exact ⟨d, hd, by
        show ((effect T a s).locals d).decision ≠ none
        rw [decision_stable_effect he d hdd]; exact hdd⟩
    rcases roundOrigin_back hs he ho with ho0 | ⟨he0, htick⟩
    · by_cases hold : prevoteMsg c r none ∈ sent s
      · obtain ⟨tn0, htn0⟩ := sentTime_of_sent hold
        have := sentTime_stable_effect hs hl he htn0
        rw [htn] at this
        cases this
        rcases ih p r e c _ ho0 hq hprop hc htn0 with h1 | h1
        · exact Or.inl (hdec h1)
        · exact Or.inr h1
      · have hm : prevoteMsg c r none ∈ sent (effect T a s) := by
          show ((effect T a s).sentTime _).isSome = true; rw [htn]; rfl
        have htn' := sentTime_of_new hold htn
        subst htn'
        obtain ⟨hr, hst⟩ := propose_of_new_prevote hl he hc hm hold
        rcases proposeExitByDeadline_of_reachable hs p r e c ho0 hq hprop hc hr hst with h1 | h1
        · exact Or.inl (hdec h1)
        · exact Or.inr h1
    · have := sentTimeLeNow_of_reachable (.step hs hl he) _ tn htn
      rw [effect_now_of_ne_tick s htick] at this
      exact Or.inr (by omega)

end Exit

section Entry

variable {T : Timing} {F : FaultModel Validator}

/-- Each honest message is sent at or after the entry of its sender into the
round of the message. -/
def VoteAfterEntry (F : FaultModel Validator) (s : State Validator Value) : Prop :=
  ∀ m c t, c ∉ F.faulty → m.sender = some c → s.sentTime m = some t →
    ∃ ec, s.enteredAt c m.round = some ec ∧ ec ≤ t

/-- `VoteAfterEntry` holds in each reachable state. -/
theorem voteAfterEntry_of_reachable {s : State Validator Value} (h : Reachable T F s) :
    VoteAfterEntry F s := by
  induction h with
  | @init s hi =>
    intro m c t _ _ ht
    rw [hi.2.1 m] at ht
    cases ht
  | @step s a hs hl he ih =>
    intro m c t hc hsc ht
    by_cases hold : m ∈ sent s
    · obtain ⟨t0, ht0⟩ := sentTime_of_sent hold
      have := sentTime_stable_effect hs hl he ht0
      rw [ht] at this
      cases this
      obtain ⟨ec, hec, hle⟩ := ih m c _ hc hsc ht0
      have hrr := ((sentInv_of_reachable hs) m hold c hsc hc).1
      exact ⟨ec, by rw [enteredAt_stable he hrr]; exact hec, hle⟩
    · have hm : m ∈ sent (effect T a s) := by
        show ((effect T a s).sentTime m).isSome = true; rw [ht]; rfl
      have hround := round_of_new_msg hl he hm hold hc hsc
      have htt := sentTime_of_new hold ht
      subst htt
      obtain ⟨ec, hec⟩ := Option.ne_none_iff_exists'.mp (enteredCurrentRound_of_reachable hs c)
      rw [hround]
      exact ⟨ec, by rw [enteredAt_stable he (Nat.le_refl _)]; exact hec,
        enteredAtLeNow_of_reachable hs c _ ec hec⟩

end Entry


/-! ## The escape and the region -/

/-- A precommit quorum for `v` at round `r`. -/
def PrecommitQuorumFor (W : Weighting Validator) (r : Nat) (v : Value)
    (s : State Validator Value) : Prop :=
  ∃ Q ∈ W.toFaultModel.byzQuorum, ∀ x ∈ Q, precommitMsg x r (some v) ∈ sent s

/-- The escape of the cascade: a decision, a blocking lock, or a precommit
quorum for `v` at round `r`. -/
def CascadeEscape (W : Weighting Validator) (p : Validator) (r : Nat) (v : Value)
    (s : State Validator Value) : Prop :=
  SomeCorrectDecided W s ∨ BlockingLockDuring W p r s ∨ PrecommitQuorumFor W r v s

/-- The facts of the region of a good round `r`, entered first by `p` at `e`. -/
structure Region (T : Timing) (W : Weighting Validator) (p : Validator) (r e : Nat)
    (s : State Validator Value) : Prop where
  origin : RoundOrigin T W p r e s
  proposer : ctx.proposer r ∉ W.faulty
  propose : 2 * T.delta < T.propose r
  prevote : 2 * T.delta < T.prevote r
  precommit : 2 * T.delta < T.precommit r
  locks : LocksDominateOrDated W r e s
  nil : NilPrevoteBlocks T W p r e s

section Helpers

variable {T : Timing} {W : Weighting Validator}

/-- The escape stays after a step. -/
theorem escape_step {s : State Validator Value} (hs : Reachable T W.toFaultModel s)
    {a : Action Validator Value} (hl : legal W.toFaultModel a)
    (he : enabled T W.toFaultModel a s) {p : Validator} {r e : Nat}
    (ho : RoundOrigin T W p r e s) {v : Value} (h : CascadeEscape W p r v s) :
    CascadeEscape W p r v (effect T a s) := by
  rcases h with ⟨d, hd, hdd⟩ | hb | ⟨Q, hQ, hx⟩
  · exact Or.inl ⟨d, hd, by
      show ((effect T a s).locals d).decision ≠ none
      rw [decision_stable_effect he d hdd]; exact hdd⟩
  · exact Or.inr (Or.inl (blocking_step hs hl he ho hb))
  · exact Or.inr (Or.inr ⟨Q, hQ, fun x hxQ => sent_subset_effect a s (hx x hxQ)⟩)

/-- Each honest vote at a good round `r` is dated at or after `e`. -/
theorem vote_after_origin {s : State Validator Value} (hs : Reachable T W.toFaultModel s)
    {p : Validator} {r e : Nat} (ho : RoundOrigin T W p r e s) {m : Message Validator Value}
    {c : Validator} (hc : c ∉ W.faulty) (hsc : m.sender = some c) (hr : m.round = r)
    {t : Nat} (ht : s.sentTime m = some t) : e ≤ t := by
  obtain ⟨ec, hec, hle⟩ := voteAfterEntry_of_reachable hs m c t hc hsc ht
  rw [hr] at hec
  exact Nat.le_trans (ho.2.2.2.2 c hc ec hec) hle

/-- An honest nil prevote at a good round `r`, with a proposal of round `r` in
the sent messages, gives a decision or a blocking lock. -/
theorem nil_prevote_escape {s : State Validator Value} (hs : Reachable T W.toFaultModel s)
    {p : Validator} {r e : Nat} (R : Region T W p r e s) {c : Validator} (hc : c ∉ W.faulty)
    {tn : Nat} (htn : s.sentTime (prevoteMsg c r none) = some tn) {v : Value}
    {vr : Option Nat} (hp : Byzantine.proposalMsg (ctx.proposer r) r v vr ∈ sent s) :
    CascadeEscape W p r v s := by
  rcases nilPrevoteInWindow_of_reachable hs p r e c tn R.origin R.proposer R.propose hc htn with
    h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (R.nil c v vr tn hc hp htn h))

/-- An honest prevote for a value at round `r` is for the value of the proposal
of the honest proposer of `r`. -/
theorem unique_value_prevote {s : State Validator Value} (hs : Reachable T W.toFaultModel s)
    {r : Nat} (hq : ctx.proposer r ∉ W.faulty) {c : Validator} (hc : c ∉ W.faulty)
    {v' : Value} {tv : Nat} (htv : s.sentTime (prevoteMsg c r (some v')) = some tv)
    {v : Value} {vr : Option Nat}
    (hp : Byzantine.proposalMsg (ctx.proposer r) r v vr ∈ sent s) : v' = v := by
  obtain ⟨vr', tp, htp, _, _⟩ := prevoteJustified_of_reachable hs c r v' tv hc htv
  have hm : Byzantine.proposalMsg (ctx.proposer r) r v' vr' ∈ sent s := by
    show (s.sentTime _).isSome = true; rw [htp]; rfl
  exact (honestProposalUnique_of_reachable hs _ hq r v' v vr' vr hm hp).1

omit [DecidableEq Validator] [DecidableEq Value] in
/-- If each honest validator precommitted `v` at round `r` or the escape holds,
then the escape holds. -/
theorem quorum_assembly {s : State Validator Value} {p : Validator} {r : Nat} {v : Value}
    (h : ∀ c, c ∉ W.faulty → precommitMsg c r (some v) ∈ sent s ∨ CascadeEscape W p r v s) :
    CascadeEscape W p r v s := by
  obtain ⟨Q, hQ, hQh⟩ := W.quorumAvailable
  by_cases hesc : ∃ c, c ∉ W.faulty ∧ CascadeEscape W p r v s
  · obtain ⟨_, _, h1⟩ := hesc
    exact h1
  · exact Or.inr (Or.inr ⟨Q, hQ, fun x hx =>
      (h x (hQh hx)).resolve_right fun h1 => hesc ⟨x, hQh hx, h1⟩⟩)

omit [DecidableEq Validator] [DecidableEq Value] in
/-- If each honest validator prevoted `v` at round `r` by `t` or the escape holds,
then a polka for `v` dated at `t` exists or the escape holds. -/
theorem polka_assembly {s : State Validator Value} {p : Validator} {r : Nat} {v : Value}
    {t : Nat}
    (h : ∀ c, c ∉ W.faulty → (∃ tv, s.sentTime (prevoteMsg c r (some v)) = some tv ∧ tv ≤ t)
      ∨ CascadeEscape W p r v s) :
    PolkaDated W.toFaultModel s r (some v) t ∨ CascadeEscape W p r v s := by
  obtain ⟨Q, hQ, hQh⟩ := W.quorumAvailable
  by_cases hesc : ∃ c, c ∉ W.faulty ∧ CascadeEscape W p r v s
  · obtain ⟨_, _, h1⟩ := hesc
    exact Or.inr h1
  · exact Or.inl ⟨Q, hQ, fun x hx =>
      (h x (hQh hx)).resolve_right fun h1 => hesc ⟨x, hQh hx, h1⟩⟩

end Helpers


/-! ## The three clauses -/

/-- This definition is `CascadeCore`. Clause P: a justified proposal of round `r`
for `v`, dated at `t` at or after GST and `e`, makes each honest validator prevote
`v` by `t + delta`. Clause N: no honest validator precommits nil at round `r`.
Clause Q: a polka for `v` dated at `t` makes each honest validator precommit `v`.
Each clause can also end in the escape. -/
def CascadeCore (T : Timing) (W : Weighting Validator) (p : Validator) (r e : Nat)
    (s : State Validator Value) : Prop :=
  ∀ c v t, c ∉ W.faulty → ctx.valid v →
    (T.gst ≤ t → e ≤ t → Justified W.toFaultModel s r v t → t + T.delta < s.now →
      (∃ tv, s.sentTime (prevoteMsg c r (some v)) = some tv ∧ tv ≤ t + T.delta)
        ∨ CascadeEscape W p r v s)
    ∧ (T.gst ≤ t → e ≤ t → Justified W.toFaultModel s r v t →
      precommitMsg c r none ∉ sent s ∨ CascadeEscape W p r v s)
    ∧ (T.gst ≤ t → PolkaDated W.toFaultModel s r (some v) t → t + T.delta < s.now →
      precommitMsg c r (some v) ∈ sent s ∨ CascadeEscape W p r v s)

section Readings

variable {T : Timing} {W : Weighting Validator}

/-- An honest prevote quorum at round `r`, dated at `tq` at or after GST and `e`,
with the clock a whole prevote timeout above `tq`, gives the escape. -/
theorem arming_escape {s : State Validator Value} (hs : Reachable T W.toFaultModel s)
    {p : Validator} {r e : Nat} (R : Region T W p r e s) (I : CascadeCore T W p r e s)
    {v : Value} (hv : ctx.valid v) {vr : Option Nat}
    (hp : Byzantine.proposalMsg (ctx.proposer r) r v vr ∈ sent s) {tq : Nat}
    (hgq : T.gst ≤ tq) (heq : e ≤ tq) (hq : AnyPrevoteDated W.toFaultModel s r tq)
    (hnow : tq + T.prevote r ≤ s.now) : CascadeEscape W p r v s := by
  have hpr := R.prevote
  obtain ⟨Q, hQ, hx⟩ := hq
  obtain ⟨y, hy, hyf⟩ := exists_honest_of_byz hQ
  obtain ⟨w, ty, hty, hle⟩ := hx y hy
  cases w with
  | none => exact nil_prevote_escape hs R hyf hty hp
  | some v' =>
    have hvv := unique_value_prevote hs R.proposer hyf hty hp
    subst hvv
    have hj := justified_weaken hle (prevoteJustified_of_reachable hs y r v' ty hyf hty)
    rcases polka_assembly (t := tq + T.delta) (p := p) fun c hc =>
        (I c v' tq hc hv).1 hgq heq hj (by omega) with hpolka | hesc
    · exact quorum_assembly fun c hc =>
        (I c v' (tq + T.delta) hc hv).2.2 (by omega) hpolka (by omega)
    · exact hesc

/-- An honest nil precommit at round `r`, with a proposal of round `r` for the
valid value `v`, gives the escape. -/
theorem nil_precommit_escape {s : State Validator Value} (hs : Reachable T W.toFaultModel s)
    {p : Validator} {r e : Nat} (R : Region T W p r e s) (I : CascadeCore T W p r e s)
    {c : Validator} (hc : c ∉ W.faulty) (hn : precommitMsg c r none ∈ sent s) {v : Value}
    (hv : ctx.valid v) {vr : Option Nat}
    (hp : Byzantine.proposalMsg (ctx.proposer r) r v vr ∈ sent s) :
    CascadeEscape W p r v s := by
  obtain ⟨tc, htc⟩ := sentTime_of_sent hn
  rcases precommitBacked_of_reachable hs c r none tc hc htc with
    ⟨w, hw, _, _⟩ | ⟨_, Q, hQ, hx⟩ | ⟨_, a, ha, hq⟩
  · cases hw
  · obtain ⟨y, hy, hyf⟩ := exists_honest_of_byz hQ
    obtain ⟨ty, hty, _⟩ := hx y hy
    exact nil_prevote_escape hs R hyf hty hp
  · obtain ⟨Q, hQ, hx⟩ := hq
    obtain ⟨y, hy, hyf⟩ := exists_honest_of_byz hQ
    obtain ⟨w, ty, hty, hle⟩ := hx y hy
    have he' := vote_after_origin hs R.origin hyf rfl rfl hty
    have hle' := sentTimeLeNow_of_reachable hs _ tc htc
    exact arming_escape hs R I hv hp (by have := R.origin.2.2.1; omega) (by omega)
      ⟨Q, hQ, hx⟩ (by omega)

/-- An honest validator above round `r`, with a proposal of round `r` for the
valid value `v`, gives the escape. -/
theorem first_to_leave {s : State Validator Value} (hs : Reachable T W.toFaultModel s)
    {p : Validator} {r e : Nat} (R : Region T W p r e s) (I : CascadeCore T W p r e s)
    {c : Validator} (_hc : c ∉ W.faulty) (hgt : r < (s.locals c).round) {v : Value}
    (hv : ctx.valid v) {vr : Option Nat}
    (hp : Byzantine.proposalMsg (ctx.proposer r) r v vr ∈ sent s) :
    CascadeEscape W p r v s := by
  have hpc := R.precommit
  obtain ⟨ec, hec⟩ := Option.ne_none_iff_exists'.mp (enteredCurrentRound_of_reachable hs c)
  have hecn := enteredAtLeNow_of_reachable hs c _ ec hec
  obtain ⟨a, ha, Q, hQ, hx⟩ := crossingBacked_of_reachable hs c _ r ec hec hgt
  obtain ⟨h, hh, hhf⟩ := exists_honest_of_byz hQ
  obtain ⟨w, th, hth, hle⟩ := hx h hh
  have heh := vote_after_origin hs R.origin hhf rfl rfl hth
  cases w with
  | none =>
    exact nil_precommit_escape hs R I hhf (by show (s.sentTime _).isSome = true; rw [hth]; rfl)
      hv hp
  | some v' =>
    rcases precommitBacked_of_reachable hs h r (some v') th hhf hth with
      ⟨w', hw', _, hpolka⟩ | ⟨hw', _⟩ | ⟨hw', _⟩
    · simp only [Option.some.injEq] at hw'
      subst hw'
      have hj := justified_of_polka hs hpolka
      obtain ⟨vr', tp, htp, _, _⟩ := hj
      have hm : Byzantine.proposalMsg (ctx.proposer r) r v' vr' ∈ sent s := by
        show (s.sentTime _).isSome = true; rw [htp]; rfl
      have := (honestProposalUnique_of_reachable hs _ R.proposer r v' v vr' vr hm hp).1
      subst this
      exact quorum_assembly fun c' hc' =>
        (I c' v' th hc' hv).2.2 (by have := R.origin.2.2.1; omega) hpolka (by omega)
    · cases hw'
    · cases hw'

/-- An honest prevote at a good round `r` puts a proposal of round `r` for a
valid value in the sent messages, or an honest validator has decided. -/
theorem proposal_of_prevote {s : State Validator Value} (hs : Reachable T W.toFaultModel s)
    {p : Validator} {r e : Nat} (R : Region T W p r e s) {c : Validator} (hc : c ∉ W.faulty)
    {w : Option Value} (hw : prevoteMsg c r w ∈ sent s) :
    SomeCorrectDecided W s ∨ ∃ v vr, ctx.valid v
      ∧ Byzantine.proposalMsg (ctx.proposer r) r v vr ∈ sent s := by
  have hpr := R.propose
  obtain ⟨tw, htw⟩ := sentTime_of_sent hw
  have hle := sentTimeLeNow_of_reachable hs _ tw htw
  obtain ⟨ec, hec, hor⟩ := prevoteNeedsProposalOrTimeout_of_reachable hs c r w tw hc htw
  rcases hor with ⟨v, vr, tp, htp, _⟩ | h1
  · have hm : Byzantine.proposalMsg (ctx.proposer r) r v vr ∈ sent s := by
      show (s.sentTime _).isSome = true; rw [htp]; rfl
    exact Or.inr ⟨v, vr, honestProposalValid_of_reachable hs _ _ _ _ R.proposer hm, hm⟩
  · have := R.origin.2.2.2.2 c hc ec hec
    rcases proposalDated_of_reachable hs p r e R.origin R.proposer hpr (by omega) with
      h2 | ⟨v, vr, tp, htp, _⟩
    · exact Or.inl h2
    · have hm : Byzantine.proposalMsg (ctx.proposer r) r v vr ∈ sent s := by
        show (s.sentTime _).isSome = true; rw [htp]; rfl
      exact Or.inr ⟨v, vr, honestProposalValid_of_reachable hs _ _ _ _ R.proposer hm, hm⟩

end Readings


/-! ## The tick cases of the clauses P and Q -/

section Ticks

variable {T : Timing} {W : Weighting Validator}

/-- At a tick at `t + delta`, a justified proposal for `v` dated at `t` makes `c`
prevote `v` by `t + delta`, or gives the escape. -/
theorem clauseP_at_tick {s : State Validator Value} (hs : Reachable T W.toFaultModel s)
    (he : enabled T W.toFaultModel .tick s) {p : Validator} {r e : Nat}
    (R : Region T W p r e s) (I : CascadeCore T W p r e s) {c : Validator} (hc : c ∉ W.faulty)
    {v : Value} (hv : ctx.valid v) {t : Nat} (hg : T.gst ≤ t) (het : e ≤ t)
    (hj : Justified W.toFaultModel s r v t) (hnow : s.now = t + T.delta) :
    (∃ tv, s.sentTime (prevoteMsg c r (some v)) = some tv ∧ tv ≤ t + T.delta)
      ∨ CascadeEscape W p r v s := by
  obtain ⟨vr, tp, htp, _, _⟩ := hj
  have hp : Byzantine.proposalMsg (ctx.proposer r) r v vr ∈ sent s := by
    show (s.sentTime _).isSome = true; rw [htp]; rfl
  by_cases hdc : (s.locals c).decision ≠ none
  · exact Or.inr (Or.inl ⟨c, hc, hdc⟩)
  have hst := decidedStep_of_reachable hs c (Classical.not_not.mp hdc)
  rcases Nat.lt_trichotomy (s.locals c).round r with hlt | heq | hgt
  · exact absurd (below_round_at_tick hs he R.origin hc hst hlt (by omega)) id
  · cases hstc : (s.locals c).step with
    | propose =>
      exact absurd (propose_exit_at_tick he hc heq hstc hg (by omega)
        ⟨vr, tp, htp, ‹_›, ‹_›⟩) id
    | prevote | precommit =>
      obtain ⟨w, hw⟩ := prevoteSelfEvidence_of_reachable hs c (by rw [hstc]; simp)
      rw [heq] at hw
      obtain ⟨tw, htw⟩ := sentTime_of_sent (rcvdSubsetSent_of_reachable hs c hw)
      have hle := sentTimeLeNow_of_reachable hs _ tw htw
      cases w with
      | none => exact Or.inr (nil_prevote_escape hs R hc htw hp)
      | some v' =>
        have := unique_value_prevote hs R.proposer hc htw hp
        subst this
        exact Or.inl ⟨tw, htw, by omega⟩
    | decided => exact absurd hstc hst
  · exact Or.inr (first_to_leave hs R I hc hgt hv hp)

/-- At a tick at `t + delta`, a polka for `v` dated at `t` makes `c` precommit
`v`, or gives the escape. -/
theorem clauseQ_at_tick {s : State Validator Value} (hs : Reachable T W.toFaultModel s)
    (he : enabled T W.toFaultModel .tick s) {p : Validator} {r e : Nat}
    (R : Region T W p r e s) (I : CascadeCore T W p r e s) {c : Validator} (hc : c ∉ W.faulty)
    {v : Value} (hv : ctx.valid v) {t : Nat} (hg : T.gst ≤ t)
    (hpolka : PolkaDated W.toFaultModel s r (some v) t) (hnow : s.now = t + T.delta) :
    precommitMsg c r (some v) ∈ sent s ∨ CascadeEscape W p r v s := by
  have hj := justified_of_polka hs hpolka
  obtain ⟨vr, tp, htp, _, _⟩ := hj
  have hp : Byzantine.proposalMsg (ctx.proposer r) r v vr ∈ sent s := by
    show (s.sentTime _).isSome = true; rw [htp]; rfl
  have het : e ≤ t := by
    obtain ⟨Q, hQ, hx⟩ := hpolka
    obtain ⟨y, hy, hyf⟩ := exists_honest_of_byz hQ
    obtain ⟨ty, hty, hle⟩ := hx y hy
    have := vote_after_origin hs R.origin hyf rfl rfl hty
    omega
  by_cases hdc : (s.locals c).decision ≠ none
  · exact Or.inr (Or.inl ⟨c, hc, hdc⟩)
  have hst := decidedStep_of_reachable hs c (Classical.not_not.mp hdc)
  rcases Nat.lt_trichotomy (s.locals c).round r with hlt | heq | hgt
  · exact absurd (below_round_at_tick hs he R.origin hc hst hlt (by omega)) id
  · cases hstc : (s.locals c).step with
    | propose =>
      exact absurd (propose_exit_at_tick he hc heq hstc hg (by omega)
        (justified_of_polka hs hpolka)) id
    | prevote =>
      exfalso
      obtain ⟨prop, hprop, hpv, _⟩ := delivered_justified he hc hg (by omega)
        (justified_of_polka hs hpolka)
      have hpq := delivered_polka he hc hg (by omega) hpolka
      rw [← heq] at hprop hpq
      apply he.2.1
      refine ⟨c, hc, (canCompute_iff T _ c s).1
        ⟨.onPrevoteQuorumValueFirstTime c prop, trivial, rfl, hstc, hprop, ?_, ?_⟩⟩
      · rw [hpv]; exact hpq
      · rw [hpv]; exact hv
    | precommit =>
      obtain ⟨w, hw⟩ := (selfVoteEvidence_of_reachable hs c).2 hstc
      rw [heq] at hw
      have hws := rcvdSubsetSent_of_reachable hs c hw
      cases w with
      | none => exact Or.inr (nil_precommit_escape hs R I hc hws hv hp)
      | some v' =>
        obtain ⟨tc, htc⟩ := sentTime_of_sent hws
        rcases precommitBacked_of_reachable hs c r (some v') tc hc htc with
          ⟨w', hw', _, hp'⟩ | ⟨hw', _⟩ | ⟨hw', _⟩
        · simp only [Option.some.injEq] at hw'
          subst hw'
          have := polkas_agree hs hp' hpolka
          simp only [Option.some.injEq] at this
          subst this
          exact Or.inl hws
        · cases hw'
        · cases hw'
    | decided => exact absurd hstc hst
  · exact Or.inr (first_to_leave hs R I hc hgt hv hp)

end Ticks


/-! ## The joint induction -/

section Induction

variable {T : Timing} {W : Weighting Validator}

/-- `CascadeCore` holds at the hypothesis state of the round lemma in Case A. -/
theorem cascadeCore_init {s : State Validator Value} (hs : Reachable T W.toFaultModel s)
    {p : Validator} {r : Nat} (hh : Lemma5Hyp T W p r s) (hA : CaseA r s) :
    CascadeCore T W p r s.now s := by
  have ho := roundOrigin_of_lemma5Hyp hh
  have hnb := nilPrevoteBlocks_init hs hh hA
  have hprev : 0 < T.prevote r := by
    have := T.t0PrevotePos
    simp only [Timing.prevote]
    omega
  intro c v t hc hv
  refine ⟨fun _ het _ hlt => by omega, fun _ _ hj => ?_, fun _ hpolka hlt => ?_⟩
  · -- No honest nil precommit at round `r` exists yet.
    obtain ⟨vr, tp, htp, _, _⟩ := hj
    have hp : Byzantine.proposalMsg (ctx.proposer r) r v vr ∈ sent s := by
      show (s.sentTime _).isSome = true; rw [htp]; rfl
    by_cases hn : precommitMsg c r none ∈ sent s
    · right
      obtain ⟨tc, htc⟩ := sentTime_of_sent hn
      have htcn := sentTimeLeNow_of_reachable hs _ tc htc
      rcases precommitBacked_of_reachable hs c r none tc hc htc with
        ⟨w, hw, _, _⟩ | ⟨_, Q, hQ, hx⟩ | ⟨_, a, ha, hq⟩
      · cases hw
      · obtain ⟨y, hy, hyf⟩ := exists_honest_of_byz hQ
        obtain ⟨ty, hty, hle⟩ := hx y hy
        exact Or.inr (Or.inl (hnb y v vr ty hyf hp hty (by omega)))
      · exfalso
        obtain ⟨Q, hQ, hx⟩ := hq
        obtain ⟨y, hy, hyf⟩ := exists_honest_of_byz hQ
        obtain ⟨w, ty, hty, hle⟩ := hx y hy
        have := vote_after_origin hs ho hyf rfl rfl hty
        omega
    · exact Or.inl hn
  · -- No honest prevote at round `r` is dated before the entry.
    exfalso
    obtain ⟨Q, hQ, hx⟩ := hpolka
    obtain ⟨y, hy, hyf⟩ := exists_honest_of_byz hQ
    obtain ⟨ty, hty, hle⟩ := hx y hy
    have := vote_after_origin hs ho hyf rfl rfl hty
    omega


/-- `CascadeCore` stays true after a step from a state with the facts of the
region. -/
theorem cascadeCore_step {s : State Validator Value} (hs : Reachable T W.toFaultModel s)
    {a : Action Validator Value} (hl : legal W.toFaultModel a)
    (he : enabled T W.toFaultModel a s) {p : Validator} {r e : Nat}
    (R : Region T W p r e s) (I : CascadeCore T W p r e s) :
    CascadeCore T W p r e (effect T a s) := by
  have hstab : SentTimeStable s (effect T a s) := fun m t hm =>
    sentTime_stable_effect hs hl he hm
  have hesc : ∀ v, CascadeEscape W p r v s → CascadeEscape W p r v (effect T a s) :=
    fun v h => escape_step hs hl he R.origin h
  intro c v t hc hv
  refine ⟨fun hg het hj' hlt' => ?_, fun hg het hj' => ?_, fun hg hpolka' hlt' => ?_⟩
  · -- Clause P.
    by_cases hjs : Justified W.toFaultModel s r v t
    · by_cases hlt : t + T.delta < s.now
      · rcases (I c v t hc hv).1 hg het hjs hlt with ⟨tv, h1, h2⟩ | h1
        · exact Or.inl ⟨tv, hstab _ _ h1, h2⟩
        · exact Or.inr (hesc v h1)
      · have htick : a = .tick := by
          apply Classical.byContradiction
          intro hne
          rw [effect_now_of_ne_tick s hne] at hlt'
          exact hlt hlt'
        subst htick
        have hnow : s.now = t + T.delta := by
          have : (effect T .tick s).now = s.now + 1 := rfl
          omega
        rcases clauseP_at_tick hs he R I hc hv hg het hjs hnow with ⟨tv, h1, h2⟩ | h1
        · exact Or.inl ⟨tv, hstab _ _ h1, h2⟩
        · exact Or.inr (hesc v h1)
    · exfalso
      rcases justified_back hs hl he hj' with h1 | h1
      · exact hjs h1
      · have htick : a ≠ .tick := by
          rintro rfl
          exact hjs hj'
        rw [effect_now_of_ne_tick s htick] at hlt'
        omega
  · -- Clause N.
    by_cases hn : precommitMsg c r none ∉ sent (effect T a s)
    · exact Or.inl hn
    have hn := Classical.not_not.mp hn
    obtain ⟨vr, tp, htp, _, _⟩ := hj'
    have hp' : Byzantine.proposalMsg (ctx.proposer r) r v vr ∈ sent (effect T a s) := by
      show ((effect T a s).sentTime _).isSome = true; rw [htp]; rfl
    by_cases hnold : precommitMsg c r none ∈ sent s
    · by_cases hpold : Byzantine.proposalMsg (ctx.proposer r) r v vr ∈ sent s
      · exact Or.inr (hesc v (nil_precommit_escape hs R I hc hnold hv hpold))
      · obtain ⟨w, hw⟩ := precommitHasPrevote_of_reachable hs c r none hc hnold
        rcases proposal_of_prevote hs R hc hw with hd | ⟨v'', vr'', _, hm⟩
        · exact Or.inr (hesc v (Or.inl hd))
        · exfalso
          obtain ⟨rfl, rfl⟩ := honestProposalUnique_of_reachable (.step hs hl he) _ R.proposer r
            v'' v vr'' vr (sent_subset_effect a s hm) hp'
          exact hpold hm
    · have hpold : Byzantine.proposalMsg (ctx.proposer r) r v vr ∈ sent s := by
        apply Classical.byContradiction
        intro hno
        have := new_msg_unique (T := T) hp' hno hn hnold
        simp [Byzantine.proposalMsg, precommitMsg] at this
      right
      apply hesc v
      cases a with
      | onPrevoteQuorumNil q =>
        have heq := (mem_sent_broadcast (p := q) hn).resolve_left hnold
        simp only [precommitMsg, Message.vote.injEq, Vote.mk.injEq, true_and] at heq
        obtain ⟨rfl, hr, _⟩ := heq
        obtain ⟨Q, hQ, hsub⟩ := he.2
        obtain ⟨y, hy, hyf⟩ := exists_honest_of_byz hQ
        obtain ⟨m, ⟨⟨hm, hk⟩, hmr, hmv⟩, hms⟩ := hsub hy
        have hmsg : prevoteMsg y r none = .vote m := by
          cases m; simp_all [prevoteMsg]
        obtain ⟨ty, hty⟩ := sentTime_of_sent (rcvdSubsetSent_of_reachable hs c hm)
        rw [← hmsg] at hty
        exact nil_prevote_escape hs R hyf hty hpold
      | onTimeoutPrevote q =>
        have heq := (mem_sent_broadcast (p := q) hn).resolve_left hnold
        simp only [precommitMsg, Message.vote.injEq, Vote.mk.injEq, true_and] at heq
        obtain ⟨rfl, hr, _⟩ := heq
        obtain ⟨tq, htq, hle⟩ := he.2
        obtain ⟨a', ha', hq⟩ := prevoteArmedTimed_of_reachable hs c tq htq
        rw [← hr] at ha' hq
        have hea : e ≤ a' := by
          obtain ⟨Q, hQ, hx⟩ := hq
          obtain ⟨y, hy, hyf⟩ := exists_honest_of_byz hQ
          obtain ⟨w, ty, hty, hle'⟩ := hx y hy
          have := vote_after_origin hs R.origin hyf rfl rfl hty
          omega
        exact arming_escape hs R I hv hpold (by have := R.origin.2.2.1; omega) hea hq
          (by omega)
      | onPrevoteQuorumValueFirstTime q _ =>
        have heq := (mem_sent_broadcast (p := q) hn).resolve_left hnold
        simp [precommitMsg] at heq
      | propose q _ | onTimeoutPropose q | onProposalNoPOL q _ | onProposalWithPOL q _ =>
        have heq := (mem_sent_broadcast (p := q) hn).resolve_left hnold
        simp [precommitMsg, prevoteMsg, Byzantine.proposalMsg] at heq
      | faultyStep q M c' =>
        exfalso
        have heq := (mem_sent_broadcast (p := c') hn).resolve_left hnold
        have hs' := he.1
        rw [← heq] at hs'
        simp only [precommitMsg, Message.sender, Option.some.injEq] at hs'
        subst hs'
        exact hc hl
      | _ => exact absurd hn hnold
  · -- Clause Q.
    by_cases hps : PolkaDated W.toFaultModel s r (some v) t
    · by_cases hlt : t + T.delta < s.now
      · rcases (I c v t hc hv).2.2 hg hps hlt with h1 | h1
        · exact Or.inl (sent_subset_effect a s h1)
        · exact Or.inr (hesc v h1)
      · have htick : a = .tick := by
          apply Classical.byContradiction
          intro hne
          rw [effect_now_of_ne_tick s hne] at hlt'
          exact hlt hlt'
        subst htick
        have hnow : s.now = t + T.delta := by
          have : (effect T .tick s).now = s.now + 1 := rfl
          omega
        rcases clauseQ_at_tick hs he R I hc hv hg hps hnow with h1 | h1
        · exact Or.inl (sent_subset_effect _ s h1)
        · exact Or.inr (hesc v h1)
    · exfalso
      rcases polkaDated_back hs hl he hpolka' with h1 | h1
      · exact hps h1
      · have htick : a ≠ .tick := by
          rintro rfl
          exact hps hpolka'
        rw [effect_now_of_ne_tick s htick] at hlt'
        omega

end Induction

end TendermintLean.Termination
