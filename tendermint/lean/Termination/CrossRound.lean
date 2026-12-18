/-
Lemma 6: a high lock reaches each honest validator.

A high lock is an honest precommit for a value at a round above
`domCeiling`. While an honest validator that has not decided has a valid round
below the round `rr` of the lock, no honest validator is above `rr`, and the
clock is at or below the send time of the lock plus `delta`. After that time,
each honest validator has a valid round at or above `rr`, or has decided.
-/
import Termination.Cascade
import Termination.Composition

namespace TendermintLean.Termination

open TendermintLean.PartialSync TendermintLean.Temporal
open TendermintLean.Byzantine (Context FaultModel)
open TendermintLean.Async (Weighting)

variable {Validator Value : Type} [ctx : Context Validator Value]
  [DecidableEq Validator] [DecidableEq Value]

section Support

variable {T : Timing} {F : FaultModel Validator}

/-- Only the decision step of `c` with a polka changes the lock of `c`. -/
theorem effect_locked_of_not_lock (a : Action Validator Value) (s : State Validator Value)
    {c : Validator} (h1 : ¬ ∃ prop, a = .onPrevoteQuorumValueFirstTime c prop) :
    ((effect T a s).locals c).locked = (s.locals c).locked := by
  by_cases hag : Action.agent a = some c
  · agent_split a hag
    all_goals first
      | rfl
      | (exfalso; exact h1 ⟨_, rfl⟩)
  · rw [effect_locals_of_ne a s hag]

/-- A lock is backed by the own precommit of its validator. -/
def LockBackedByPrecommit (s : State Validator Value) : Prop :=
  ∀ c lr, (s.locals c).locked.round = some lr →
    ∃ w, (s.locals c).locked.value = some w ∧ precommitMsg c lr (some w) ∈ sent s

/-- `LockBackedByPrecommit` holds in each reachable state. -/
theorem lockBackedByPrecommit_of_reachable {s : State Validator Value}
    (h : Reachable T F s) : LockBackedByPrecommit s := by
  induction h with
  | @init s hi =>
    intro c lr hlr
    rw [hi.1 c] at hlr
    simp [Byzantine.LocalState.init, LockState.unset] at hlr
  | @step s a _ _ _ ih =>
    intro c lr hlr
    by_cases h1 : ∃ prop, a = .onPrevoteQuorumValueFirstTime c prop
    · obtain ⟨prop, rfl⟩ := h1
      simp [effect, State.broadcast, State.setLocal] at hlr ⊢
      subst hlr
      show (Function.update s.sentTime _ (some s.now) _).isSome = true
      simp
    · rw [effect_locked_of_not_lock a s h1] at hlr ⊢
      obtain ⟨w, hw, hm⟩ := ih c lr hlr
      exact ⟨w, hw, sent_subset_effect a s hm⟩

/-- An entry time of a round is at or above the round. -/
def EnteredAtGeRound (s : State Validator Value) : Prop :=
  ∀ c r t, s.enteredAt c r = some t → r ≤ t

/-- `EnteredAtGeRound` holds in each reachable state. -/
theorem enteredAtGeRound_of_reachable {s : State Validator Value} (h : Reachable T F s) :
    EnteredAtGeRound s := by
  induction h with
  | @init s hi =>
    intro c r t ht
    rw [hi.2.2.2.2.2.1 c] at ht
    by_cases hr : r = 0 <;> simp_all
  | @step s a hs hl he ih =>
    intro c r t ht
    rcases enteredAt_effect_cases s c r ht with h1 | h1
    · exact ih c r t h1
    · -- A new entry is at the round of its validator, which is at or below the clock.
      subst h1
      have hrnd := (roundClock_of_reachable (.step hs hl he) c).1
      have hle := enteredAtLeRound_of_reachable (.step hs hl he) c r _ ht
      by_cases htick : a = .tick
      · subst htick
        exact ih c r _ ht
      rw [effect_now_of_ne_tick s htick] at hrnd
      omega

end Support

section CatchUp

variable {T : Timing} {W : Weighting Validator}

/-- The precommit timer of an honest validator at the round `rr` of a high lock
expires after the send time of the lock plus `delta`. -/
theorem highLock_timer_gap {s : State Validator Value} (hs : Reachable T W.toFaultModel s)
    {c x : Validator} (hx : x ∉ W.faulty) {rr : Nat} {w : Value} {t : Nat}
    (ht : s.sentTime (precommitMsg x rr (some w)) = some t) (hdc : domCeiling T < rr)
    (hr : (s.locals c).round = rr) {tp : Nat} (htp : s.timer c .precommit = some tp) :
    t + T.delta < tp := by
  obtain ⟨a, ha, Q, hQ, hxq⟩ := precommitArmedTimed_of_reachable hs c tp htp
  rw [hr] at ha hxq
  obtain ⟨y, hy, hyf⟩ := exists_honest_of_byz hQ
  obtain ⟨v', ty, hty, hle⟩ := hxq y hy
  have hry := roundLeSendTime_of_reachable hs _ y ty hyf rfl hty
  simp only [precommitMsg, Message.round] at hry
  have hpc := (timeoutsSufficientBeyond T rr (by unfold domCeiling at hdc; omega)).2.2
  rcases lateLockDelivery_of_reachable hs x rr w y v' t ty hx hyf ht hty
      (by unfold domCeiling at hdc; omega) with h1 | h1
  · omega
  · unfold domCeiling at hdc; omega

/-- The evidence of a high lock makes an honest validator that lags able to
compute before a tick at the send time of the lock plus `delta`. -/
theorem catchUp_at_tick {s : State Validator Value} (hs : Reachable T W.toFaultModel s)
    (he : enabled T W.toFaultModel .tick s) {x : Validator} (hx : x ∉ W.faulty) {rr : Nat}
    {w : Value} {t : Nat} (ht : s.sentTime (precommitMsg x rr (some w)) = some t)
    (hdc : domCeiling T < rr) (hnow : s.now = t + T.delta) {c : Validator}
    (hc : c ∉ W.faulty) (hvl : (s.locals c).valid.RoundLt rr) (hnd : ¬ HasDecided c s)
    (hrc : (s.locals c).round ≤ rr) : False := by
  have hdcn : (s.locals c).decision = none := Classical.byContradiction hnd
  have hst := decidedStep_of_reachable hs c hdcn
  rcases precommitBacked_of_reachable hs x rr (some w) t hx ht with
    ⟨w', hw', hvw, hpolka⟩ | ⟨hw', _⟩ | ⟨hw', _⟩
  · simp only [Option.some.injEq] at hw'
    subst hw'
    have hrt := roundLeSendTime_of_reachable hs _ x t hx rfl ht
    simp only [precommitMsg, Message.round] at hrt
    have hg : T.gst ≤ t := by unfold domCeiling at hdc; omega
    have hj := justified_of_polka hs hpolka
    obtain ⟨prop, hprop, hpv, _⟩ := delivered_justified he hc hg (by omega) hj
    have hpq := delivered_polka he hc hg (by omega) hpolka
    rcases Nat.lt_or_ge (s.locals c).round rr with hlt | hge
    · -- Below `rr`: the skip to `rr` is enabled.
      obtain ⟨Q, hQ, hsub⟩ := hpq
      apply he.2.1
      refine ⟨c, hc, (canCompute_iff T _ c s).1
        ⟨.skipRound c rr, trivial, rfl, hst, ⟨Q, byzQuorum_weak hQ, fun y hy => ?_⟩, hlt⟩⟩
      obtain ⟨m, ⟨⟨hm, hk⟩, hmr, _⟩, hms⟩ := hsub hy
      exact Or.inl (Or.inr ⟨m, ⟨hm, hk⟩, hmr, hms⟩)
    · have heq : (s.locals c).round = rr := by omega
      rw [← heq] at hprop hpq
      apply he.2.1
      refine ⟨c, hc, (canCompute_iff T _ c s).1 ?_⟩
      cases hstc : (s.locals c).step with
      | propose =>
        exact absurd (propose_exit_at_tick he hc heq hstc hg (by omega) hj) id
      | prevote =>
        refine ⟨.onPrevoteQuorumValueFirstTime c prop, trivial, rfl, hstc, hprop, ?_, ?_⟩
        · rw [hpv]; exact hpq
        · rw [hpv]; exact hvw
      | precommit =>
        refine ⟨.onPrevoteQuorumValueLateUpdate c prop, trivial, rfl, Or.inl hstc,
          by rw [heq]; exact hvl, hprop, ?_, ?_⟩
        · rw [hpv]; exact hpq
        · rw [hpv]; exact hvw
      | decided => exact absurd hstc hst
  · cases hw'
  · cases hw'


/-- `ValidCatchUp` holds in each reachable state. -/
theorem validCatchUp_of_reachable {s : State Validator Value}
    (h : Reachable T W.toFaultModel s) : ValidCatchUp T W s := by
  induction h with
  | @init s hi =>
    intro x _ rr w ⟨hm, _, _⟩
    have h0 : (s.sentTime (precommitMsg x rr (some w))).isSome = true := hm
    rw [hi.2.1 _] at h0
    cases h0
  | @step s a hs hl he ih =>
    intro x hx rr w ⟨hm', hdc, c, hc, hvl', hnd'⟩
    -- The lagging validator lagged before the step too.
    have hvl : (s.locals c).valid.RoundLt rr := by
      intro y hy
      have hmono := validRound_mono (T := T) (a := a) hs c
      rw [hy] at hmono
      cases hv' : ((effect T a s).locals c).valid.round with
      | none => rw [hv'] at hmono; simp [RoundLeOpt] at hmono
      | some y' =>
        rw [hv'] at hmono
        have := hvl' y' hv'
        simp only [RoundLeOpt] at hmono
        omega
    have hnd : ¬ HasDecided c s := fun hd => hnd' (by
      show ((effect T a s).locals c).decision ≠ none
      rw [decision_stable_effect he c hd]; exact hd)
    have hpc := (timeoutsSufficientBeyond T rr (by unfold domCeiling at hdc; omega)).2.2
    by_cases hold : precommitMsg x rr (some w) ∈ sent s
    · obtain ⟨t, ht⟩ := sentTime_of_sent hold
      have ht' := sentTime_stable_effect hs hl he ht
      obtain ⟨hround, hclock⟩ := ih x hx rr w ⟨hold, hdc, c, hc, hvl, hnd⟩
      have hclock' := hclock t ht
      refine ⟨fun c' hc' => ?_, fun t' ht'' => ?_⟩
      · -- The round bound: no honest validator leaves `rr` upwards.
        have hr0 := hround c' hc'
        by_cases h1 : a = .onTimeoutPrecommit c'
        · subst h1
          by_cases hreq : (s.locals c').round = rr
          · obtain ⟨tp, htp, hle⟩ := he.2
            have := highLock_timer_gap hs hx ht hdc hreq htp
            omega
          · have : ((effect T (.onTimeoutPrecommit c') s).locals c').round
                = (s.locals c').round + 1 := by
              simp [effect, State.setEnteredAt, State.setTimers, State.setLocal]
            omega
        by_cases h2 : ∃ r', a = .skipRound c' r'
        · obtain ⟨r', rfl⟩ := h2
          have : ((effect T (.skipRound c' r') s).locals c').round = r' := by
            simp [effect, State.setEnteredAt, State.setTimers, State.setLocal]
          rw [this]
          obtain ⟨W', hW, hWs⟩ := he.2.1
          obtain ⟨y, hyW, hyf⟩ := W.toFaultModel.weakQuorumHasHonest W' hW
          obtain ⟨m, hm, hms, hmr⟩ := exists_msg_of_mem_sendersOfAnyMessageAt (hWs hyW)
          have hry := ((sentInv_of_reachable hs) m (rcvdSubsetSent_of_reachable hs _ hm)
            y hms hyf).1
          rw [hmr] at hry
          have := hround y hyf
          omega
        rw [effect_round_of_not_enter a s h1 fun r' hr => h2 ⟨r', hr⟩]
        exact hr0
      · -- The clock bound: a tick at the deadline is disabled.
        rw [ht'] at ht''
        cases ht''
        by_cases htick : a = .tick
        · subst htick
          show s.now + 1 ≤ t + T.delta
          apply Nat.lt_of_le_of_ne hclock'
          intro heq
          exact catchUp_at_tick hs he hx ht hdc heq hc hvl hnd (hround c hc)
        · rw [effect_now_of_ne_tick s htick]
          exact hclock'
    · -- The high lock is new: its sender is at `rr`, and no honest validator is above.
      have hm'' := hm'
      have hnew := sentTime_of_sent hm''
      obtain ⟨t, ht⟩ := hnew
      have htn := sentTime_of_new hold ht
      subst htn
      refine ⟨fun c' hc' => ?_, fun t' ht' => ?_⟩
      · apply Nat.le_of_not_lt
        intro hgt
        have hs' : Reachable T W.toFaultModel (effect T a s) := .step hs hl he
        obtain ⟨ec, hec⟩ := Option.ne_none_iff_exists'.mp
          (enteredCurrentRound_of_reachable hs' c')
        have hecr := enteredAtGeRound_of_reachable hs' c' _ ec hec
        have hecn := enteredAtLeNow_of_reachable hs' c' _ ec hec
        have hnow : (effect T a s).now = s.now := by
          by_cases htick : a = .tick
          · subst htick; exact absurd hm' hold
          · exact effect_now_of_ne_tick s htick
        rcases lateValueLockGap_of_reachable hs' x w rr c' _ ec _ hx hgt hec
            (by unfold domCeiling at hdc; omega) ht with h1 | h1
        · omega
        · unfold domCeiling at hdc; omega
      · rw [ht] at ht'
        cases ht'
        have hnow : (effect T a s).now = s.now := by
          by_cases htick : a = .tick
          · subst htick; exact absurd hm' hold
          · exact effect_now_of_ne_tick s htick
        rw [hnow]
        omega

/-- `HighLockCatchUp` holds in each reachable state. -/
theorem highLockCatchUp_of_reachable {s : State Validator Value}
    (h : Reachable T W.toFaultModel s) : HighLockCatchUp T W s := by
  intro x hx rr w ⟨hm, hdc, t, ht, hlt⟩ e he
  by_cases hval : ∃ y ∈ (s.locals e).valid.round, rr ≤ y
  · exact Or.inl hval
  by_cases hd : HasDecided e s
  · exact Or.inr hd
  exfalso
  have hvl : (s.locals e).valid.RoundLt rr := fun y hy =>
    Nat.lt_of_not_le fun hle => hval ⟨y, hy, hle⟩
  have := (validCatchUp_of_reachable h x hx rr w ⟨hm, hdc, e, he, hvl, hd⟩).2 t ht
  omega

end CatchUp

section Behavior

variable {T : Timing} {W : Weighting Validator} {σ : Nat → State Validator Value}

/-- This theorem is `ValidCatchUpInv`. -/
theorem validCatchUpInv_of_spec (h : Spec T W σ) : ValidCatchUpInv T W σ :=
  fun _ i => validCatchUp_of_reachable (reachable_of_spec h i)

/-- This theorem is `HighLockCatchUpInv`. -/
theorem highLockCatchUpInv_of_spec (h : Spec T W σ) : HighLockCatchUpInv T W σ :=
  fun _ i => highLockCatchUp_of_reachable (reachable_of_spec h i)

end Behavior

end TendermintLean.Termination
