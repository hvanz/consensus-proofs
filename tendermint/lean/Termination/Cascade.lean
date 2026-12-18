/-
The round lemma: after the hypothesis of the round lemma, an honest validator
eventually decides, or a blocking lock occurs.

Case A uses the joint induction of `Termination/CascadeCore.lean` at one index
where the clock is above `e + 3 * delta`. Case B, the early polka, uses three
latches of its own: no honest validator is above `r` before
`e + TimeoutPrecommit r`, no honest validator precommits nil at `r`, and each
honest validator above `r` precommitted the value of the polka at `r`.
-/
import Termination.CascadeCore
import Termination.RoundProgress

namespace TendermintLean.Termination

open TendermintLean.PartialSync TendermintLean.Temporal
open TendermintLean.Byzantine (Context FaultModel)
open TendermintLean.Async (Weighting)

variable {Validator Value : Type} [ctx : Context Validator Value]
  [DecidableEq Validator] [DecidableEq Value]

/-- A fact that holds at index `i` and that each later step keeps holds at each
later index. -/
theorem latch {P : Nat → Prop} {i : Nat} (h0 : P i) (hstep : ∀ k, i ≤ k → P k → P (k + 1)) :
    ∀ k, i ≤ k → P k := by
  intro k hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction n with
  | zero => exact h0
  | succ n ih => exact hstep (i + n) (Nat.le_add_right i n) (ih (Nat.le_add_right i n))

/-! ## The latches of Case B -/

section CaseB

variable {T : Timing} {W : Weighting Validator}

/-- No honest validator is above round `r` before `e + TimeoutPrecommit r`. -/
def AboveAfter (T : Timing) (W : Weighting Validator) (r e : Nat) (s : State Validator Value) :
    Prop :=
  ∀ c, c ∉ W.faulty → r < (s.locals c).round → e + T.precommit r ≤ s.now

omit [DecidableEq Validator] [DecidableEq Value] in
/-- At the hypothesis state of the round lemma, no honest validator is above
round `r`. -/
theorem aboveAfter_init {s : State Validator Value} {p : Validator} {r : Nat}
    (hh : Lemma5Hyp T W p r s) : AboveAfter T W r s.now s := by
  intro c hc hgt
  have := hh.2.2.2.1.2.1 c hc
  omega

/-- `AboveAfter` stays true after a step from a state with a round origin. -/
theorem aboveAfter_step {s : State Validator Value} (hs : Reachable T W.toFaultModel s)
    {a : Action Validator Value} (hl : legal W.toFaultModel a)
    (he : enabled T W.toFaultModel a s) {p : Validator} {r e : Nat}
    (ho : RoundOrigin T W p r e s) (I : AboveAfter T W r e s) :
    AboveAfter T W r e (effect T a s) := by
  intro c hc hgt
  have hnow := now_le_effect (T := T) a s
  by_cases hold : r < (s.locals c).round
  · exact Nat.le_trans (I c hc hold) hnow
  by_cases h1 : a = .onTimeoutPrecommit c
  · subst h1
    have hr : (s.locals c).round = r := by
      have : ((effect T (.onTimeoutPrecommit c) s).locals c).round = (s.locals c).round + 1 := by
        simp [effect, State.setEnteredAt, State.setTimers, State.setLocal]
      omega
    obtain ⟨tp, htp, hle⟩ := he.2
    obtain ⟨a', ha', Q, hQ, hx⟩ := precommitArmedTimed_of_reachable hs c tp htp
    obtain ⟨y, hy, hyf⟩ := exists_honest_of_byz hQ
    obtain ⟨w, ty, hty, hle'⟩ := hx y hy
    rw [hr] at hty ha'
    have := vote_after_origin hs ho hyf rfl rfl hty
    have : (effect T (.onTimeoutPrecommit c) s).now = s.now := rfl
    omega
  by_cases h2 : ∃ r', a = .skipRound c r'
  · obtain ⟨r', rfl⟩ := h2
    have hr' : r < r' := by
      have : ((effect T (.skipRound c r') s).locals c).round = r' := by
        simp [effect, State.setEnteredAt, State.setTimers, State.setLocal]
      omega
    obtain ⟨W', hW, hWs⟩ := he.2.1
    obtain ⟨h, hhW, hhf⟩ := W.toFaultModel.weakQuorumHasHonest W' hW
    obtain ⟨m, hm, hms, hmr⟩ := exists_msg_of_mem_sendersOfAnyMessageAt (hWs hhW)
    have hrh := ((sentInv_of_reachable hs) m (rcvdSubsetSent_of_reachable hs _ hm) h hms hhf).1
    rw [hmr] at hrh
    have := I h hhf (by omega)
    have : (effect T (.skipRound c r') s).now = s.now := rfl
    omega
  · rw [effect_round_of_not_enter a s h1 fun r' hr => h2 ⟨r', hr⟩] at hgt
    exact absurd hgt hold

/-- No honest validator precommits nil at round `r`. -/
def NoNilPrecommit (W : Weighting Validator) (r : Nat) (s : State Validator Value) : Prop :=
  ∀ c, c ∉ W.faulty → precommitMsg c r none ∉ sent s

/-- At the hypothesis state of the round lemma in Case B, no honest validator
precommitted nil at round `r`. -/
theorem noNil_init {s : State Validator Value} (hs : Reachable T W.toFaultModel s)
    {p : Validator} {r : Nat} (hh : Lemma5Hyp T W p r s) {v : Value} {t0 : Nat}
    (hpolka : PolkaDated W.toFaultModel s r (some v) t0) : NoNilPrecommit W r s := by
  have ho := roundOrigin_of_lemma5Hyp hh
  have hprev : 0 < T.prevote r := by
    have := T.t0PrevotePos
    simp only [Timing.prevote]
    omega
  intro c hc hn
  obtain ⟨tc, htc⟩ := sentTime_of_sent hn
  have htcn := sentTimeLeNow_of_reachable hs _ tc htc
  rcases precommitBacked_of_reachable hs c r none tc hc htc with
    ⟨w, hw, _, _⟩ | ⟨_, hp⟩ | ⟨_, a, ha, Q, hQ, hx⟩
  · cases hw
  · exact absurd (polkas_agree hs hp hpolka) (by simp)
  · obtain ⟨y, hy, hyf⟩ := exists_honest_of_byz hQ
    obtain ⟨w, ty, hty, hle⟩ := hx y hy
    have := vote_after_origin hs ho hyf rfl rfl hty
    omega

/-- `NoNilPrecommit` stays true after a step, in Case B. -/
theorem noNil_step {s : State Validator Value} (hs : Reachable T W.toFaultModel s)
    {a : Action Validator Value} (hl : legal W.toFaultModel a)
    (he : enabled T W.toFaultModel a s) {p : Validator} {r e : Nat}
    (ho : RoundOrigin T W p r e s) (hprev : 2 * T.delta < T.prevote r) {v : Value}
    (hv : ctx.valid v) {t0 : Nat} (hg : T.gst ≤ t0) (ht0 : t0 ≤ e)
    (hpolka : PolkaDated W.toFaultModel s r (some v) t0)
    (hj : Justified W.toFaultModel s r v t0) (I : NoNilPrecommit W r s) :
    NoNilPrecommit W r (effect T a s) := by
  intro c hc hn
  by_cases hnold : precommitMsg c r none ∈ sent s
  · exact I c hc hnold
  cases a with
  | onPrevoteQuorumNil q =>
    have heq := (mem_sent_broadcast (p := q) hn).resolve_left hnold
    simp only [precommitMsg, Message.vote.injEq, Vote.mk.injEq, true_and] at heq
    obtain ⟨rfl, hr, _⟩ := heq
    have hnp := polkaDated_of_rcvd hs he.2
    rw [← hr] at hnp
    exact absurd (polkas_agree hs hnp hpolka) (by simp)
  | onTimeoutPrevote q =>
    have heq := (mem_sent_broadcast (p := q) hn).resolve_left hnold
    simp only [precommitMsg, Message.vote.injEq, Vote.mk.injEq, true_and] at heq
    obtain ⟨rfl, hr, _⟩ := heq
    obtain ⟨tq, htq, hle⟩ := he.2
    obtain ⟨a', ha', Q, hQ, hx⟩ := prevoteArmedTimed_of_reachable hs c tq htq
    rw [← hr] at ha' hx
    obtain ⟨y, hy, hyf⟩ := exists_honest_of_byz hQ
    obtain ⟨w, ty, hty, hle'⟩ := hx y hy
    have := vote_after_origin hs ho hyf rfl rfl hty
    obtain ⟨_, _, _, _, I5⟩ := lockWindowCore_of_reachable hs c r v t0 hc hg
      (anyPrevoteDated_of_polka hpolka) hj
    have := I5 hr.symm he.1 hv hpolka
    omega
  | onPrevoteQuorumValueFirstTime q _ =>
    have heq := (mem_sent_broadcast (p := q) hn).resolve_left hnold
    simp [precommitMsg] at heq
  | propose q _ | onTimeoutPropose q | onProposalNoPOL q _ | onProposalWithPOL q _ =>
    have heq := (mem_sent_broadcast (p := q) hn).resolve_left hnold
    simp [precommitMsg, prevoteMsg, Byzantine.proposalMsg] at heq
  | faultyStep q M c' =>
    have heq := (mem_sent_broadcast (p := c') hn).resolve_left hnold
    have hs' := he.1
    rw [← heq] at hs'
    simp only [precommitMsg, Message.sender, Option.some.injEq] at hs'
    subst hs'
    exact hc hl
  | _ => exact hnold hn


/-- Each honest validator above round `r` precommitted `v` at `r`, or an honest
validator has decided. -/
def AbovePrecommitted (W : Weighting Validator) (r : Nat) (v : Value)
    (s : State Validator Value) : Prop :=
  ∀ c, c ∉ W.faulty → r < (s.locals c).round →
    precommitMsg c r (some v) ∈ sent s ∨ SomeCorrectDecided W s

omit [DecidableEq Validator] [DecidableEq Value] in
/-- At the hypothesis state of the round lemma, no honest validator is above
round `r`. -/
theorem abovePrecommitted_init {s : State Validator Value} {p : Validator} {r : Nat}
    (hh : Lemma5Hyp T W p r s) (v : Value) : AbovePrecommitted W r v s := by
  intro c hc hgt
  have := hh.2.2.2.1.2.1 c hc
  omega

/-- `AbovePrecommitted` stays true after a step, in Case B. -/
theorem abovePrecommitted_step {s : State Validator Value} (hs : Reachable T W.toFaultModel s)
    {a : Action Validator Value} (hl : legal W.toFaultModel a)
    (he : enabled T W.toFaultModel a s) {r e : Nat}
    (hpc : 2 * T.delta < T.precommit r) {v : Value} (hv : ctx.valid v) {t0 : Nat}
    (hg : T.gst ≤ t0) (ht0 : t0 ≤ e)
    (hpolka : PolkaDated W.toFaultModel s r (some v) t0)
    (hj : Justified W.toFaultModel s r v t0) (hnn : NoNilPrecommit W r s)
    (hab' : AboveAfter T W r e (effect T a s)) (I : AbovePrecommitted W r v s) :
    AbovePrecommitted W r v (effect T a s) := by
  have hdec : SomeCorrectDecided W s → SomeCorrectDecided W (effect T a s) := by
    rintro ⟨d, hd, hdd⟩
    exact ⟨d, hd, by
      show ((effect T a s).locals d).decision ≠ none
      rw [decision_stable_effect he d hdd]; exact hdd⟩
  intro c hc hgt'
  by_cases hold : r < (s.locals c).round
  · rcases I c hc hold with h1 | h1
    · exact Or.inl (sent_subset_effect a s h1)
    · exact Or.inr (hdec h1)
  -- `c` leaves a round at or below `r` at this step, after `e + TimeoutPrecommit r`.
  have hlate := hab' c hc hgt'
  have hdep : (s.locals c).step ≠ .decided ∧ (effect T a s).now = s.now := by
    by_cases h1 : a = .onTimeoutPrecommit c
    · subst h1
      exact ⟨he.1, rfl⟩
    by_cases h2 : ∃ r', a = .skipRound c r'
    · obtain ⟨r', rfl⟩ := h2
      exact ⟨he.1, rfl⟩
    rw [effect_round_of_not_enter a s h1 fun r' hr => h2 ⟨r', hr⟩] at hgt'
    exact absurd hgt' hold
  obtain ⟨hst, hnow⟩ := hdep
  rw [hnow] at hlate
  obtain ⟨I1, I2, _, _, I5⟩ := lockWindowCore_of_reachable hs c r v t0 hc hg
    (anyPrevoteDated_of_polka hpolka) hj
  rcases Nat.lt_or_ge (s.locals c).round r with hlt | hge
  · have := I1 hst hlt
    omega
  · have heq : (s.locals c).round = r := by omega
    cases hstc : (s.locals c).step with
    | propose =>
      have := I2 heq hstc
      omega
    | prevote =>
      have := I5 heq hstc hv hpolka
      omega
    | precommit =>
      obtain ⟨w, hw⟩ := (selfVoteEvidence_of_reachable hs c).2 hstc
      rw [heq] at hw
      have hws := rcvdSubsetSent_of_reachable hs c hw
      cases w with
      | none => exact absurd hws (hnn c hc)
      | some v' =>
        obtain ⟨tc, htc⟩ := sentTime_of_sent hws
        rcases precommitBacked_of_reachable hs c r (some v') tc hc htc with
          ⟨w', hw', _, hp'⟩ | ⟨hw', _⟩ | ⟨hw', _⟩
        · simp only [Option.some.injEq] at hw'
          subst hw'
          have := polkas_agree hs hp' hpolka
          simp only [Option.some.injEq] at this
          subst this
          exact Or.inl (sent_subset_effect a s hws)
        · cases hw'
        · cases hw'
    | decided => exact absurd hstc hst

end CaseB


/-! ## The conclusions at one state -/

section Conclusions

variable {T : Timing} {W : Weighting Validator}

/-- In Case B, after `e + delta`, the evidence of a decision at round `r`
exists, or an honest validator has decided. -/
theorem caseB_evidence {s : State Validator Value} (hs : Reachable T W.toFaultModel s)
    {r e : Nat} {v : Value} (hv : ctx.valid v) {t0 : Nat} (hg : T.gst ≤ t0) (ht0 : t0 ≤ e)
    (hpolka : PolkaDated W.toFaultModel s r (some v) t0)
    (hj : Justified W.toFaultModel s r v t0) (hnn : NoNilPrecommit W r s)
    (hab : AbovePrecommitted W r v s) (hnow : e + T.delta < s.now) :
    SomeCorrectDecided W s ∨ DecideEvidence W r s := by
  by_cases hd : SomeCorrectDecided W s
  · exact Or.inl hd
  right
  obtain ⟨vr, tp, htp, _, _⟩ := hj
  have hp : Byzantine.proposalMsg (ctx.proposer r) r v vr ∈ sent s := by
    show (s.sentTime _).isSome = true; rw [htp]; rfl
  obtain ⟨Q, hQ, hQh⟩ := W.quorumAvailable
  refine ⟨v, hv, ⟨vr, hp⟩, Q, hQ, fun x hx => ?_⟩
  have hxf : x ∉ W.faulty := hQh hx
  have hdx : (s.locals x).decision = none :=
    Classical.byContradiction fun h => hd ⟨x, hxf, h⟩
  have hst := decidedStep_of_reachable hs x hdx
  obtain ⟨I1, I2, _, _, I5⟩ := lockWindowCore_of_reachable hs x r v t0 hxf hg
    (anyPrevoteDated_of_polka hpolka) ⟨vr, tp, htp, ‹_›, ‹_›⟩
  rcases Nat.lt_trichotomy (s.locals x).round r with hlt | heq | hgt
  · have := I1 hst hlt
    omega
  · cases hstx : (s.locals x).step with
    | propose =>
      have := I2 heq hstx
      omega
    | prevote =>
      have := I5 heq hstx hv hpolka
      omega
    | precommit =>
      obtain ⟨w, hw⟩ := (selfVoteEvidence_of_reachable hs x).2 hstx
      rw [heq] at hw
      have hws := rcvdSubsetSent_of_reachable hs x hw
      cases w with
      | none => exact absurd hws (hnn x hxf)
      | some v' =>
        obtain ⟨tc, htc⟩ := sentTime_of_sent hws
        rcases precommitBacked_of_reachable hs x r (some v') tc hxf htc with
          ⟨w', hw', _, hp'⟩ | ⟨hw', _⟩ | ⟨hw', _⟩
        · simp only [Option.some.injEq] at hw'
          subst hw'
          have := polkas_agree hs hp' hpolka
          simp only [Option.some.injEq] at this
          subst this
          exact hws
        · cases hw'
        · cases hw'
    | decided => exact absurd hstx hst
  · exact (hab x hxf hgt).resolve_right hd

/-- In Case A, after `e + 3 * delta`, an honest validator has decided, a
blocking lock occurred, or the evidence of a decision at round `r` exists. -/
theorem caseA_escape {s : State Validator Value} (hs : Reachable T W.toFaultModel s)
    {p : Validator} {r e : Nat} (R : Region T W p r e s) (I : CascadeCore T W p r e s)
    (hnow : e + 3 * T.delta < s.now) :
    SomeCorrectDecided W s ∨ BlockingLockDuring W p r s ∨ DecideEvidence W r s := by
  have hgst := R.origin.2.2.1
  rcases proposalDated_of_reachable hs p r e R.origin R.proposer R.propose (by omega) with
    hd | ⟨v, vr, tp, htp, hle⟩
  · exact Or.inl hd
  have hp : Byzantine.proposalMsg (ctx.proposer r) r v vr ∈ sent s := by
    show (s.sentTime _).isSome = true; rw [htp]; rfl
  have hv := honestProposalValid_of_reachable hs _ _ _ _ R.proposer hp
  have hj := justified_weaken hle (proposalJustified_of_reachable hs r v vr tp R.proposer htp)
  have hesc : CascadeEscape W p r v s := by
    rcases polka_assembly (t := e + T.delta + T.delta) (p := p) fun c hc =>
        (I c v (e + T.delta) hc hv).1 (by omega) (by omega) hj (by omega) with hpolka | hesc
    · exact quorum_assembly fun c hc =>
        (I c v (e + T.delta + T.delta) hc hv).2.2 (by omega) hpolka (by omega)
    · exact hesc
  rcases hesc with h1 | h1 | ⟨Q, hQ, hx⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr ⟨v, hv, ⟨vr, hp⟩, Q, hQ, hx⟩)

end Conclusions


/-! ## The round lemma -/

section Assembly

variable {T : Timing} {W : Weighting Validator} {σ : Nat → State Validator Value}

/-- A latch over the steps of a behavior that satisfies `Spec`: a fact that holds
at index `i`, and that each `Next` step after `i` keeps, holds at each later
index. A stutter keeps each fact of the state. -/
theorem spec_latch (h : Spec T W σ) {Q : State Validator Value → Prop} {i : Nat}
    (h0 : Q (σ i))
    (hnext : ∀ k, i ≤ k → ∀ a, legal W.toFaultModel a → enabled T W.toFaultModel a (σ k) →
      σ (k + 1) = effect T a (σ k) → Q (σ k) → Q (σ (k + 1))) :
    ∀ k, i ≤ k → Q (σ k) :=
  latch h0 fun k hk hq => by
    rcases h.2.1 k with ⟨a, hl, he, hs⟩ | hs
    · exact hnext k hk a hl he hs hq
    · rw [hs]; exact hq

/-- The send times of an index stay at each later index. -/
theorem sentTime_stable_spec (h : Spec T W σ) {i : Nat} :
    ∀ k, i ≤ k → SentTimeStable (σ i) (σ k) :=
  latch (P := fun k => SentTimeStable (σ i) (σ k)) (fun _ _ hm => hm) fun k _ hst => by
    intro m t hm
    rcases h.2.1 k with ⟨a, hl, he, hs⟩ | hs
    · rw [hs]; exact sentTime_stable_effect (reachable_of_spec h k) hl he (hst m t hm)
    · rw [hs]; exact hst m t hm

/-- This theorem is `Lemma5OrBlockingLock`. -/
theorem lemma5OrBlockingLock_of_spec
    (hfin : ∀ p, p ∉ W.faulty → p ∈ W.weights.map Prod.fst) (h : Spec T W σ) :
    Lemma5OrBlockingLock T W σ := by
  intro p _ r i hh
  apply Classical.byContradiction
  intro hno
  have hnoj : ∀ j, i ≤ j → ¬ SomeCorrectDecided W (σ j) ∧ ¬ BlockingLockDuring W p r (σ j) :=
    fun j hj => ⟨fun hd => hno ⟨j, hj, Or.inl hd⟩, fun hb => hno ⟨j, hj, Or.inr hb⟩⟩
  have hnd : ∀ j, ¬ SomeCorrectDecided W (σ j) := by
    intro j ⟨c, hc, hdc⟩
    rcases Nat.le_total i j with hij | hji
    · exact (hnoj j hij).1 ⟨c, hc, hdc⟩
    · exact (hnoj i (Nat.le_refl i)).1 ⟨c, hc, by
        show ((σ i).locals c).decision ≠ none
        rw [decision_mono h c hji hdc]; exact hdc⟩
  -- The evidence of a decision contradicts the absence of a decision.
  have hev : ∀ k, i ≤ k → ¬ DecideEvidence W r (σ k) := by
    intro k _ hdev
    obtain ⟨j, _, hj⟩ := quorumDecides h hdev
    exact hnd j hj
  have hsi := reachable_of_spec h i
  have ho0 : RoundOrigin T W p r (σ i).now (σ i) := roundOrigin_of_lemma5Hyp hh
  have ho : ∀ k, i ≤ k → RoundOrigin T W p r (σ i).now (σ k) :=
    spec_latch h ho0 fun k _ a _ he hs hq => by
      rw [hs]; exact roundOrigin_step (reachable_of_spec h k) he hq
  have hnowk : ∀ k, i ≤ k → (σ i).now ≤ (σ k).now := fun k hk => now_mono h hk
  have hh' := hh
  obtain ⟨_, _, _, ⟨hent, _, _⟩, hq, _, ⟨hpto, hpvo, hpco⟩⟩ := hh'
  rcases lemma5HypSplit hsi hh with hA | ⟨v, t0, hv, hg, hte, hpolka, hj⟩
  · -- Case A.
    have hL : ∀ k, i ≤ k → LocksDominateOrDated W r (σ i).now (σ k) :=
      spec_latch h (locksDominate_init hh hA) fun k hk a hl he hs hq' => by
        rw [hs]; exact locksDominate_step (reachable_of_spec h k) hl he hq (hnowk k hk) hq'
    have hN : ∀ k, i ≤ k → NilPrevoteBlocks T W p r (σ i).now (σ k) :=
      spec_latch h (nilPrevoteBlocks_init hsi hh hA) fun k hk a hl he hs hq' => by
        rw [hs]
        exact nilPrevoteBlocks_step (reachable_of_spec h k) hl he (ho k hk) hq hpto (hL k hk) hq'
    have R : ∀ k, i ≤ k → Region T W p r (σ i).now (σ k) := fun k hk =>
      ⟨ho k hk, hq, hpto, hpvo, hpco, hL k hk, hN k hk⟩
    have hC : ∀ k, i ≤ k → CascadeCore T W p r (σ i).now (σ k) :=
      spec_latch h (cascadeCore_init hsi hh hA) fun k hk a hl he hs hq' => by
        rw [hs]; exact cascadeCore_step (reachable_of_spec h k) hl he (R k hk) hq'
    obtain ⟨k0, hk0⟩ := clockUnbounded hfin h hnd ((σ i).now + 3 * T.delta)
    have hk := hk0 (i + k0) (Nat.le_add_left k0 i)
    rcases caseA_escape (reachable_of_spec h (i + k0)) (R (i + k0) (Nat.le_add_right i k0))
        (hC (i + k0) (Nat.le_add_right i k0)) hk with h1 | h1 | h1
    · exact hnd _ h1
    · exact (hnoj _ (Nat.le_add_right i k0)).2 h1
    · exact hev _ (Nat.le_add_right i k0) h1
  · -- Case B: the early polka.
    have ht0 : t0 ≤ (σ i).now := hte _ hent
    have hpk : ∀ k, i ≤ k → PolkaDated W.toFaultModel (σ k) r (some v) t0 := fun k hk =>
      polkaDated_mono (sentTime_stable_spec h k hk) hpolka
    have hjk : ∀ k, i ≤ k → Justified W.toFaultModel (σ k) r v t0 := fun k hk =>
      justified_mono (sentTime_stable_spec h k hk) hj
    have hAA : ∀ k, i ≤ k → AboveAfter T W r (σ i).now (σ k) :=
      spec_latch h (aboveAfter_init hh) fun k hk a hl he hs hq' => by
        rw [hs]; exact aboveAfter_step (reachable_of_spec h k) hl he (ho k hk) hq'
    have hNN : ∀ k, i ≤ k → NoNilPrecommit W r (σ k) :=
      spec_latch h (noNil_init hsi hh hpolka) fun k hk a hl he hs hq' => by
        rw [hs]
        exact noNil_step (reachable_of_spec h k) hl he (ho k hk) hpvo hv hg ht0 (hpk k hk)
          (hjk k hk) hq'
    have hAP : ∀ k, i ≤ k → AbovePrecommitted W r v (σ k) :=
      spec_latch h (abovePrecommitted_init hh v) fun k hk a hl he hs hq' => by
        have hab' := hAA (k + 1) (by omega)
        rw [hs] at hab' ⊢
        exact abovePrecommitted_step (reachable_of_spec h k) hl he hpco hv hg ht0 (hpk k hk)
          (hjk k hk) (hNN k hk) hab' hq'
    obtain ⟨k0, hk0⟩ := clockUnbounded hfin h hnd ((σ i).now + T.delta)
    have hk := hk0 (i + k0) (Nat.le_add_left k0 i)
    have hle := Nat.le_add_right i k0
    rcases caseB_evidence (reachable_of_spec h (i + k0)) hv hg ht0 (hpk _ hle) (hjk _ hle)
        (hNN _ hle) (hAP _ hle) hk with h1 | h1
    · exact hnd _ h1
    · exact hev _ hle h1


omit [DecidableEq Validator] [DecidableEq Value] in
/-- A blocking lock at a state with a round origin is a lock after GST below
round `r`. -/
theorem priorLock_of_blocking {s : State Validator Value} {p : Validator} {r e : Nat}
    (ho : RoundOrigin T W p r e s) (hb : BlockingLockDuring W p r s) :
    PostGSTPriorRoundLock T W r s := by
  obtain ⟨_, w, _, c, hc, lr, _, _, hlr, _, hvp, hd⟩ := hb
  obtain ⟨t, ht⟩ := sentTime_of_sent hvp
  have := hd e ho.2.1 t ht
  exact ⟨w, c, hc, lr, hlr, hvp, t, ht, by have := ho.2.2.1; omega⟩

/-- This theorem is `Lemma5OrPriorLock`: the hypothesis of the round lemma leads
to an honest decision or to an honest lock below `r` after GST. -/
theorem lemma5OrPriorLock_of_spec (hfin : ∀ p, p ∉ W.faulty → p ∈ W.weights.map Prod.fst)
    (h : Spec T W σ) {p : Validator} (hp : p ∉ W.faulty) (r : Nat) :
    LeadsTo σ (Lemma5Hyp T W p r)
      (fun s => SomeCorrectDecided W s ∨ PostGSTPriorRoundLock T W r s) := by
  intro i hh
  obtain ⟨j, hij, hj⟩ := lemma5OrBlockingLock_of_spec hfin h p hp r i hh
  have ho : RoundOrigin T W p r (σ i).now (σ j) :=
    spec_latch h (roundOrigin_of_lemma5Hyp hh) (fun k _ a _ he hs hq => by
      rw [hs]; exact roundOrigin_step (reachable_of_spec h k) he hq) j hij
  rcases hj with h1 | h1
  · exact ⟨j, hij, Or.inl h1⟩
  · exact ⟨j, hij, Or.inr (priorLock_of_blocking ho h1)⟩

/-- This theorem is `RecurringResolution`. -/
theorem recurringResolution_of_spec
    (hfin : ∀ p, p ∉ W.faulty → p ∈ W.weights.map Prod.fst) (h : Spec T W σ) :
    RecurringResolution T W σ := by
  intro hinf
  obtain ⟨i, p, hp, r, hh⟩ := hinf.exists
  obtain ⟨j, _, hj⟩ := lemma5OrPriorLock_of_spec hfin h hp r i hh
  rcases hj with h1 | h1
  · exact Or.inl ⟨j, h1⟩
  · exact Or.inr ⟨j, r, h1⟩

end Assembly

end TendermintLean.Termination
