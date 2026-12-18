/-
The quiescent states of `PartialSync`: the invariants that free a validator
that waits, and the deadlock lemma.

A state is quiescent when no honest validator can compute. The deadlock lemma
says this. In a quiescent state where each honest validator holds the sent
messages of a reachable state with the same honest local states, an honest
validator has decided, or can compute, or has a live timer.
-/
import Termination.Base

namespace TendermintLean.Termination

open TendermintLean.PartialSync TendermintLean.Temporal
open TendermintLean.Byzantine (Context FaultModel)
open TendermintLean.Async (Weighting)

variable {Validator Value : Type} [ctx : Context Validator Value]
  [DecidableEq Validator] [DecidableEq Value]

/-! ## Three invariants -/

section Invariants

variable {T : Timing} {F : FaultModel Validator}

/-- A validator with a precommit timer holds a precommit quorum of its round,
for any values. -/
def PrecommitArmedQuorum (F : FaultModel Validator) (s : State Validator Value) : Prop :=
  ∀ q, s.timer q .precommit ≠ none →
    Byzantine.ExistsAnyPrecommitQuorum F (s.rcvd q) (s.locals q).round

/-- `PrecommitArmedQuorum` holds in each reachable state. -/
theorem precommitArmedQuorum_of_reachable {s : State Validator Value}
    (h : Reachable T F s) : PrecommitArmedQuorum F s := by
  induction h with
  | init hi =>
    intro q hq
    rw [hi.2.2.2.1 q] at hq
    simp at hq
  | @step s a _ _ he ih =>
    intro q hq
    have hsub := rcvd_subset_effect (T := T) a s q
    by_cases hag : Action.agent a = some q
    · have ihq := ih q
      agent_split a hag
      all_goals
        simp only [enabled] at he
        (try dsimp only at hq hsub ⊢)
        first
        | exact Async.existsAnyPrecommitQuorum_mono F hsub _ (ihq (by simpa using hq))
        | exact he.2.2
        | simp [resetTimers] at hq
    · rw [effect_locals_of_ne a s hag]
      rw [effect_timer_of_ne a s hag] at hq
      exact Async.existsAnyPrecommitQuorum_mono F hsub _ (ih q hq)

/-- A validator in the step `prevote` or `precommit` holds its own prevote of
its round. -/
def PrevoteSelfEvidence (s : State Validator Value) : Prop :=
  ∀ q, ((s.locals q).step = .prevote ∨ (s.locals q).step = .precommit) →
    ∃ v, prevoteMsg q (s.locals q).round v ∈ s.rcvd q

/-- `PrevoteSelfEvidence` holds in each reachable state. -/
theorem prevoteSelfEvidence_of_reachable {s : State Validator Value}
    (h : Reachable T F s) : PrevoteSelfEvidence s := by
  induction h with
  | init hi =>
    intro q hq
    rw [hi.1 q] at hq
    simp [Byzantine.LocalState.init] at hq
  | @step s a _ _ he ih =>
    intro q hq
    have hsub := rcvd_subset_effect (T := T) a s q
    by_cases hag : Action.agent a = some q
    · have ihq := ih q
      agent_split a hag
      all_goals
        simp only [enabled] at he
        (try dsimp only at hq hsub ⊢)
        first
        | exact ⟨_, Or.inr rfl⟩
        | (obtain ⟨v, hv⟩ := ihq (by simp_all); exact ⟨v, hsub hv⟩)
        | (simp at hq; done)
    · rw [effect_locals_of_ne a s hag] at hq ⊢
      obtain ⟨v, hv⟩ := ih q hq
      exact ⟨v, hsub hv⟩

/-- A precommit quorum for any values at round `r` is in the sent messages. -/
def PrecommitQuorumInSent (F : FaultModel Validator) (s : State Validator Value) (r : Nat) :
    Prop :=
  ∃ Q ∈ F.byzQuorum, ∀ x ∈ Q, ∃ v, precommitMsg x r v ∈ sent s

omit [DecidableEq Validator] [DecidableEq Value] ctx in
/-- A precommit quorum in a set of sent messages is in the sent messages. -/
theorem precommitQuorumInSent_of_any {s : State Validator Value}
    {X : Set (Message Validator Value)} (hX : X ⊆ sent s) {r : Nat}
    (h : Byzantine.ExistsAnyPrecommitQuorum F X r) : PrecommitQuorumInSent F s r := by
  obtain ⟨Q, hQ, hsub⟩ := h
  refine ⟨Q, hQ, fun x hx => ?_⟩
  obtain ⟨v, ⟨hv, hk⟩, hr, hs⟩ := hsub hx
  refine ⟨v.valueID, ?_⟩
  have : precommitMsg x r v.valueID = .vote v := by
    cases v; simp_all [precommitMsg]
  rw [this]
  exact hX hv

omit ctx [DecidableEq Validator] [DecidableEq Value] in
/-- A precommit quorum in the sent messages stays there. -/
theorem precommitQuorumInSent_mono {s s' : State Validator Value}
    (hs : sent s ⊆ sent s') {r : Nat} (h : PrecommitQuorumInSent F s r) :
    PrecommitQuorumInSent F s' r := by
  obtain ⟨Q, hQ, hx⟩ := h
  exact ⟨Q, hQ, fun x hxQ => (hx x hxQ).elim fun v hv => ⟨v, hs hv⟩⟩

/-- Each round below the round of a validator has a precommit quorum in the
sent messages. -/
def RoundBacked (F : FaultModel Validator) (s : State Validator Value) : Prop :=
  ∀ q r, r < (s.locals q).round → PrecommitQuorumInSent F s r

/-- `RoundBacked` holds in each reachable state. -/
theorem roundBacked_of_reachable {s : State Validator Value} (h : Reachable T F s) :
    RoundBacked F s := by
  induction h with
  | init hi =>
    intro q r hr
    rw [hi.1 q] at hr
    simp [Byzantine.LocalState.init] at hr
  | @step s a hs _ he ih =>
    intro q r hr
    have hsent := sent_subset_effect (T := T) a s
    by_cases hto : a = .onTimeoutPrecommit q
    · subst hto
      have hr' : r < (s.locals q).round + 1 := by
        simpa [effect, State.setEnteredAt, State.setTimers, State.setLocal] using hr
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with hlt | heq
      · exact precommitQuorumInSent_mono hsent (ih q r hlt)
      · subst heq
        obtain ⟨t, ht, _⟩ := he.2
        have hq := precommitArmedQuorum_of_reachable hs q (by rw [ht]; simp)
        exact precommitQuorumInSent_mono hsent
          (precommitQuorumInSent_of_any (rcvdSubsetSent_of_reachable hs q) hq)
    by_cases hsk : ∃ r', a = .skipRound q r'
    · obtain ⟨r', rfl⟩ := hsk
      have hr' : r < r' := by
        simpa [effect, State.setEnteredAt, State.setTimers, State.setLocal] using hr
      obtain ⟨W, hW, hWs⟩ := he.2.1
      obtain ⟨c, hcW, hcf⟩ := F.weakQuorumHasHonest W hW
      obtain ⟨m, hm, hms, hmr⟩ := exists_msg_of_mem_sendersOfAnyMessageAt (hWs hcW)
      have hc := ((sentInv_of_reachable hs) m
        (rcvdSubsetSent_of_reachable hs _ hm) c hms hcf).1
      rw [hmr] at hc
      exact precommitQuorumInSent_mono hsent (ih c r (by omega))
    rw [effect_round_of_not_enter a s hto (fun r' h => hsk ⟨r', h⟩)] at hr
    exact precommitQuorumInSent_mono hsent (ih q r hr)

end Invariants


/-! ## The deadlock lemma -/

omit [DecidableEq Validator] [DecidableEq Value] ctx in
/-- A list that has an element with the property `P` has such an element with
the least value of `f`. -/
theorem exists_min_of_list {α : Type} (L : List α) (P : α → Prop) (f : α → Nat)
    (h : ∃ x ∈ L, P x) : ∃ x ∈ L, P x ∧ ∀ y ∈ L, P y → f x ≤ f y := by
  induction L with
  | nil => obtain ⟨x, hx, _⟩ := h; exact nomatch hx
  | cons a as ih =>
    by_cases hrest : ∃ x ∈ as, P x
    · obtain ⟨x, hx, hpx, hmin⟩ := ih hrest
      by_cases hpa : P a ∧ f a < f x
      · refine ⟨a, List.mem_cons_self .., hpa.1, fun y hy hpy => ?_⟩
        cases List.mem_cons.mp hy with
        | inl hya => subst hya; exact Nat.le_refl _
        | inr hyas => exact Nat.le_of_lt (Nat.lt_of_lt_of_le hpa.2 (hmin y hyas hpy))
      · refine ⟨x, List.mem_cons_of_mem a hx, hpx, fun y hy hpy => ?_⟩
        cases List.mem_cons.mp hy with
        | inl hya => subst hya; exact Nat.le_of_not_lt (fun hlt => hpa ⟨hpy, hlt⟩)
        | inr hyas => exact hmin y hyas hpy
    · obtain ⟨x, hx, hpx⟩ := h
      cases List.mem_cons.mp hx with
      | inl hxa =>
        subst hxa
        refine ⟨x, List.mem_cons_self .., hpx, fun y hy hpy => ?_⟩
        cases List.mem_cons.mp hy with
        | inl hya => subst hya; exact Nat.le_refl _
        | inr hyas => exact absurd ⟨y, hyas, hpy⟩ hrest
      | inr hxas => exact absurd ⟨x, hxas, hpx⟩ hrest

omit [DecidableEq Validator] [DecidableEq Value] ctx in
/-- An honest validator with the least round among the honest validators
exists. -/
theorem exists_min_round {W : Weighting Validator}
    (hfin : ∀ p, p ∉ W.faulty → p ∈ W.weights.map Prod.fst) (s : State Validator Value) :
    ∃ c, c ∉ W.faulty ∧ ∀ d, d ∉ W.faulty → (s.locals c).round ≤ (s.locals d).round := by
  obtain ⟨p, hp⟩ := W.honestNonEmpty
  obtain ⟨c, _, hc, hmin⟩ := exists_min_of_list (W.weights.map Prod.fst)
    (fun x => x ∉ W.faulty) (fun x => (s.locals x).round) ⟨p, hfin p hp, hp⟩
  exact ⟨c, hc, fun d hd => hmin d (hfin d hd) hd⟩

omit [DecidableEq Validator] [DecidableEq Value] ctx in
/-- A sender of a prevote of round `r` is a prevote sender of round `r`. -/
theorem mem_voteSendersAt_prevote {X : Set (Message Validator Value)} {q : Validator}
    {r : Nat} {v : Option Value} (h : prevoteMsg q r v ∈ X) :
    q ∈ Byzantine.voteSendersAt X .prevote r :=
  ⟨⟨.prevote, q, r, v⟩, ⟨h, rfl⟩, rfl, rfl⟩

omit [DecidableEq Validator] [DecidableEq Value] ctx in
/-- A sender of a precommit of round `r` is a precommit sender of round `r`. -/
theorem mem_voteSendersAt_precommit {X : Set (Message Validator Value)} {q : Validator}
    {r : Nat} {v : Option Value} (h : precommitMsg q r v ∈ X) :
    q ∈ Byzantine.voteSendersAt X .precommit r :=
  ⟨⟨.precommit, q, r, v⟩, ⟨h, rfl⟩, rfl, rfl⟩

/-- A live timer of `c`: a timer that is set, is after now, and belongs to the
step of `c`. -/
def LiveTimer (s : State Validator Value) (c : Validator) : Prop :=
  ∃ k t, s.timer c k = some t ∧ s.now < t ∧ timerLive s c k

/-- An expired timer of the step of `c` gives a computation step of `c`. -/
theorem canCompute_of_expired {T : Timing} {F : FaultModel Validator}
    {s : State Validator Value} {c : Validator} {k : TimerKind} {t : Nat}
    (ht : s.timer c k = some t) (hle : t ≤ s.now) (hlive : timerLive s c k) :
    canCompute T F c s := by
  cases k with
  | propose => exact ⟨.onTimeoutPropose c, trivial, rfl, hlive, t, ht, hle⟩
  | prevote => exact ⟨.onTimeoutPrevote c, trivial, rfl, hlive, t, ht, hle⟩
  | precommit => exact ⟨.onTimeoutPrecommit c, trivial, rfl, hlive, t, ht, hle⟩

/-- This theorem is the deadlock lemma. Take a reachable state `s` where no
honest validator has decided, and a state `s'` with the same honest local
states and timers, where each honest validator holds the sent messages of
`s`. Then in `s'` an honest validator can compute or has a live timer. -/
theorem deadlock {T : Timing} {W : Weighting Validator}
    (hfin : ∀ p, p ∉ W.faulty → p ∈ W.weights.map Prod.fst)
    {s s' : State Validator Value} (hs : Reachable T W.toFaultModel s)
    (hloc : ∀ c, c ∉ W.faulty → s'.locals c = s.locals c)
    (htim : ∀ c, c ∉ W.faulty → s'.timer c = s.timer c)
    (hrcvd : ∀ c, c ∉ W.faulty → sent s ⊆ s'.rcvd c)
    (hnd : ∀ c, c ∉ W.faulty → (s.locals c).decision = none) :
    ∃ c, c ∉ W.faulty ∧ (canCompute T W.toFaultModel c s' ∨ LiveTimer s' c) := by
  -- A set timer of a step gives a computation step or a live timer.
  have htimer : ∀ c, c ∉ W.faulty → ∀ k t, s.timer c k = some t → timerLive s' c k →
      (s'.now < t → LiveTimer s' c) ∧ (t ≤ s'.now →
        canCompute T W.toFaultModel c s') := by
    intro c hc k t ht hlive
    exact ⟨fun hlt => ⟨k, t, by rw [htim c hc]; exact ht, hlt, hlive⟩,
      fun hle => canCompute_of_expired (by rw [htim c hc]; exact ht) hle hlive⟩
  have hcase : ∀ c, c ∉ W.faulty → ∀ k t, s.timer c k = some t → timerLive s' c k →
      ∃ c, c ∉ W.faulty ∧ (canCompute T W.toFaultModel c s' ∨ LiveTimer s' c) := by
    intro c hc k t ht hlive
    by_cases hlt : s'.now < t
    · exact ⟨c, hc, Or.inr ((htimer c hc k t ht hlive).1 hlt)⟩
    · exact ⟨c, hc, Or.inl ((htimer c hc k t ht hlive).2 (Nat.le_of_not_lt hlt))⟩
  have hstep : ∀ c, c ∉ W.faulty → (s.locals c).step ≠ .decided := fun c hc =>
    decidedStep_of_reachable hs c (hnd c hc)
  -- Case: an honest validator in the step `propose`.
  by_cases hprop : ∃ c, c ∉ W.faulty ∧ (s.locals c).step = .propose
  · obtain ⟨c, hc, hcs⟩ := hprop
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp (proposeTimerArmed_of_reachable hs c hcs)
    exact hcase c hc .propose t ht (by show (s'.locals c).step = .propose; rw [hloc c hc]; exact hcs)
  -- Case: an honest validator in the step `prevote` with a prevote timer.
  by_cases hpv : ∃ c, c ∉ W.faulty ∧ (s.locals c).step = .prevote ∧ s.timer c .prevote ≠ none
  · obtain ⟨c, hc, hcs, hct⟩ := hpv
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hct
    exact hcase c hc .prevote t ht (by show (s'.locals c).step = .prevote; rw [hloc c hc]; exact hcs)
  -- Case: an honest validator with a precommit timer.
  by_cases hpc : ∃ c, c ∉ W.faulty ∧ s.timer c .precommit ≠ none
  · obtain ⟨c, hc, hct⟩ := hpc
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hct
    exact hcase c hc .precommit t ht
      (by show (s'.locals c).step ≠ .decided; rw [hloc c hc]; exact hstep c hc)
  -- No timer is set. Each honest validator is in `prevote` or `precommit`.
  have hpp : ∀ c, c ∉ W.faulty →
      (s.locals c).step = .prevote ∨ (s.locals c).step = .precommit := by
    intro c hc
    have h1 := hstep c hc
    have h2 : (s.locals c).step ≠ .propose := fun h => hprop ⟨c, hc, h⟩
    cases hx : (s.locals c).step <;> simp_all
  have hnopv : ∀ c, c ∉ W.faulty → (s.locals c).step = .prevote → s.timer c .prevote = none :=
    fun c hc hcs => Classical.byContradiction fun hne => hpv ⟨c, hc, hcs, hne⟩
  have hnopc : ∀ c, c ∉ W.faulty → s.timer c .precommit = none :=
    fun c hc => Classical.byContradiction fun hne => hpc ⟨c, hc, hne⟩
  -- The precommit timer of `c` can be set if `c` holds a precommit quorum.
  have hschedpc : ∀ c, c ∉ W.faulty → ∀ r, r = (s.locals c).round →
      Byzantine.ExistsAnyPrecommitQuorum W.toFaultModel (s'.rcvd c) r →
      canCompute T W.toFaultModel c s' := by
    intro c hc r hr hq
    refine ⟨.scheduleTimeoutPrecommit c, trivial, rfl, ?_, ?_, ?_⟩
    · show (s'.locals c).step ≠ .decided; rw [hloc c hc]; exact hstep c hc
    · rw [htim c hc]; exact hnopc c hc
    · show Byzantine.ExistsAnyPrecommitQuorum _ (s'.rcvd c) (s'.locals c).round
      rw [hloc c hc, ← hr]; exact hq
  obtain ⟨c0, hc0, hmin⟩ := exists_min_round hfin s
  -- Case: the honest rounds differ.
  by_cases hdiff : ∃ c, c ∉ W.faulty ∧ (s.locals c0).round < (s.locals c).round
  · obtain ⟨c1, _, hlt⟩ := hdiff
    obtain ⟨Q, hQ, hQs⟩ := roundBacked_of_reachable hs c1 _ hlt
    refine ⟨c0, hc0, Or.inl (hschedpc c0 hc0 _ rfl ⟨Q, hQ, fun x hx => ?_⟩)⟩
    obtain ⟨v, hv⟩ := hQs x hx
    exact mem_voteSendersAt_precommit (hrcvd c0 hc0 hv)
  have heq : ∀ c, c ∉ W.faulty → (s.locals c).round = (s.locals c0).round := fun c hc =>
    Nat.le_antisymm (Nat.le_of_not_lt fun hlt => hdiff ⟨c, hc, hlt⟩) (hmin c hc)
  obtain ⟨Q, hQ, hQh⟩ := W.quorumAvailable
  -- Case: an honest validator in the step `prevote`.
  by_cases hsomepv : ∃ c, c ∉ W.faulty ∧ (s.locals c).step = .prevote
  · obtain ⟨c, hc, hcs⟩ := hsomepv
    refine ⟨c, hc, Or.inl ⟨.scheduleTimeoutPrevote c, trivial, rfl, ?_, ?_, ?_⟩⟩
    · show (s'.locals c).step = .prevote; rw [hloc c hc]; exact hcs
    · rw [htim c hc]; exact hnopv c hc hcs
    · refine ⟨Q, hQ, fun x hx => ?_⟩
      have hxh : x ∉ W.faulty := hQh hx
      obtain ⟨v, hv⟩ := prevoteSelfEvidence_of_reachable hs x (hpp x hxh)
      have hv' := hrcvd c hc (rcvdSubsetSent_of_reachable hs x hv)
      show x ∈ Byzantine.voteSendersAt (s'.rcvd c) .prevote (s'.locals c).round
      rw [hloc c hc, heq c hc, ← heq x hxh]
      exact mem_voteSendersAt_prevote hv'
  -- Each honest validator is in the step `precommit`.
  refine ⟨c0, hc0, Or.inl (hschedpc c0 hc0 _ rfl ⟨Q, hQ, fun x hx => ?_⟩)⟩
  have hxh : x ∉ W.faulty := hQh hx
  have hxs : (s.locals x).step = .precommit :=
    (hpp x hxh).resolve_left fun h => hsomepv ⟨x, hxh, h⟩
  obtain ⟨v, hv⟩ := (selfVoteEvidence_of_reachable hs x).2 hxs
  have hv' := hrcvd c0 hc0 (rcvdSubsetSent_of_reachable hs x hv)
  rw [← heq x hxh]
  exact mem_voteSendersAt_precommit hv'

end TendermintLean.Termination
