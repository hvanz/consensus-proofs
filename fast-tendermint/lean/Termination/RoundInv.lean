/-
The proof that `RoundInv` is an invariant of the timed specification.
-/
import Termination.NonZenoInv

namespace FastTendermintLean.Termination

open Classical FastTendermintLean.PartialSync

variable {P V : Type} [DecidableEq P] (M : Model P V) (T : Timing)

/-! ## The frame of a step that is not a tick -/

/-- The frame of a process `q`: its round does not decrease, it changes its
entry time only when it enters a new round, and a timer of L35 that is set
changes only to `done`. -/
def RFrameQ (s s' : State P V) (q : P) : Prop :=
  s.round q ≤ s'.round q
  ∧ (s'.round q = s.round q →
      s'.enteredAt q (s.round q) = s.enteredAt q (s.round q)
      ∧ (s'.step q = .propose → s.step q = .propose))
  ∧ (s'.round q ≠ s.round q → s'.enteredAt q (s'.round q) = (s.now : Int))
  ∧ ∀ r, s.pc q r ≠ .off →
      s'.pc q r = .done ∨ (s'.pc q r = s.pc q r ∧ s'.pcDeadline q r = s.pcDeadline q r)

/-- The messages in a step that is not a tick: the clock does not change, and a
new message gets the send time `now`. -/
def MsgFrame (s s' : State P V) : Prop :=
  s'.now = s.now ∧ s.sent ⊆ s'.sent
  ∧ (∀ m, m ∈ s.sent → s'.sentTime m = s.sentTime m)
  ∧ (∀ m, m ∈ s'.sent → m ∉ s.sent → s'.sentTime m = s.now)

/-- The frame of a step that is not a tick: the clock does not change, a new
message gets the send time `now`, and each correct process has its frame. -/
def RFrame (s s' : State P V) : Prop :=
  MsgFrame s s' ∧ ∀ q, M.Correct q → RFrameQ s s' q

omit [DecidableEq P] in
private theorem msg_grow {s s' : State P V} (hn : s'.now = s.now)
    (hs : s.sent ⊆ s'.sent)
    (ht : s'.sentTime = fun x => if x ∈ s.sent then s.sentTime x else s.now) :
    MsgFrame s s' := by
  refine ⟨hn, ?_, ?_, ?_⟩
  · exact hs
  · intro m hm; rw [ht]; simp [hm]
  · intro m _ hm; rw [ht]; simp [hm]

omit [DecidableEq P] in
private theorem msg_same {s s' : State P V} (hn : s'.now = s.now) (hs : s'.sent = s.sent)
    (ht : s'.sentTime = s.sentTime) :
    MsgFrame s s' := by
  refine ⟨hn, ?_, ?_, ?_⟩
  · intro m hm; rw [hs]; exact hm
  · intro m _; rw [ht]
  · intro m hm hn; rw [hs] at hm; exact absurd hm hn

omit [DecidableEq P] in
private theorem rq_same {s s' : State P V} (hr : s'.round = s.round)
    (he : s'.enteredAt = s.enteredAt) (hs : s'.step = s.step) (hpc : s'.pc = s.pc)
    (hd : s'.pcDeadline = s.pcDeadline) (q : P) : RFrameQ s s' q := by
  refine ⟨by rw [hr]; exact Nat.le_refl _, fun _ => ?_, fun h => absurd (by rw [hr]) h,
    fun r _ => Or.inr ⟨by rw [hpc], by rw [hd]⟩⟩
  rw [he, hs]
  exact ⟨rfl, id⟩

private theorem rq_step {s s' : State P V} {p : P} (hr : s'.round = s.round)
    (he : s'.enteredAt = s.enteredAt) (hs : s'.step = Function.update s.step p .precommit)
    (hpc : s'.pc = s.pc) (hd : s'.pcDeadline = s.pcDeadline) (q : P) : RFrameQ s s' q := by
  refine ⟨by rw [hr]; exact Nat.le_refl _, fun _ => ?_, fun h => absurd (by rw [hr]) h,
    fun r _ => Or.inr ⟨by rw [hpc], by rw [hd]⟩⟩
  rw [he, hs]
  refine ⟨rfl, fun h => ?_⟩
  by_cases hq : q = p
  · subst hq; simp at h
  · rw [Function.update_of_ne hq] at h; exact h

/-- Each step is a tick, or it satisfies the frame. -/
theorem frameStep {s s' : State P V} (hn : Next M T s s') :
    (enabled M T .tick s ∧ s' = effect M T .tick s) ∨ RFrame M s s' := by
  obtain ⟨a, ha, rfl⟩ := hn
  cases a with
  | tick => exact Or.inl ⟨ha, rfl⟩
  | tPropose p v =>
    exact Or.inr ⟨by refine msg_grow ?_ (fun _ h => Or.inl h) ?_ <;> rfl,
      fun q _ => by refine rq_same ?_ ?_ ?_ ?_ ?_ q <;> rfl⟩
  | tWaitForValidStep p r v =>
    exact Or.inr ⟨by refine msg_same ?_ ?_ ?_ <;> rfl,
      fun q _ => by refine rq_same ?_ ?_ ?_ ?_ ?_ q <;> rfl⟩
  | tObservation p v =>
    exact Or.inr ⟨by refine msg_same ?_ ?_ ?_ <;> rfl,
      fun q _ => by refine rq_same ?_ ?_ ?_ ?_ ?_ q <;> rfl⟩
  | tDecision p v =>
    exact Or.inr ⟨by refine msg_same ?_ ?_ ?_ <;> rfl,
      fun q _ => by refine rq_same ?_ ?_ ?_ ?_ ?_ q <;> rfl⟩
  | deliver p =>
    exact Or.inr ⟨by refine msg_same ?_ ?_ ?_ <;> rfl,
      fun q _ => by refine rq_same ?_ ?_ ?_ ?_ ?_ q <;> rfl⟩
  | tFaultyStep p m c =>
    exact Or.inr ⟨by refine msg_grow ?_ (fun _ h => Or.inl h) ?_ <;> rfl,
      fun q _ => by refine rq_same ?_ ?_ ?_ ?_ ?_ q <;> rfl⟩
  | tFreshProposal p v =>
    exact Or.inr ⟨by refine msg_grow ?_ (fun _ h => Or.inl h) ?_ <;> rfl,
      fun q _ => by refine rq_step (p := p) ?_ ?_ ?_ ?_ ?_ q <;> rfl⟩
  | tReProposal p v vr =>
    by_cases hc : Spec.ReAccepts s.toState p v vr
    · simp only [effect, hc, ↓reduceIte]
      exact Or.inr ⟨by refine msg_grow ?_ (fun _ h => Or.inl h) ?_ <;> rfl,
        fun q _ => by refine rq_step (p := p) ?_ ?_ ?_ ?_ ?_ q <;> rfl⟩
    · simp only [effect, hc, ↓reduceIte]
      exact Or.inr ⟨by refine msg_grow ?_ (fun _ h => Or.inl h) ?_ <;> rfl,
        fun q _ => by refine rq_step (p := p) ?_ ?_ ?_ ?_ ?_ q <;> rfl⟩
  | tOnTimeoutPropose p =>
    by_cases hc : s.step p = .propose
    · simp only [effect, hc, ↓reduceIte]
      exact Or.inr ⟨by refine msg_grow ?_ (fun _ h => Or.inl h) ?_ <;> rfl,
        fun q _ => by refine rq_step (p := p) ?_ ?_ ?_ ?_ ?_ q <;> rfl⟩
    · simp only [effect, hc, ↓reduceIte]
      exact Or.inr ⟨by refine msg_same ?_ ?_ ?_ <;> rfl,
        fun q _ => by refine rq_same ?_ ?_ ?_ ?_ ?_ q <;> rfl⟩
  | tQuorumAny p r =>
    refine Or.inr ⟨by refine msg_same ?_ ?_ ?_ <;> rfl, fun q _ => ?_⟩
    refine ⟨Nat.le_refl _, fun _ => ⟨rfl, id⟩, fun h => absurd rfl h, fun r' hr' => ?_⟩
    right
    by_cases h : q = p ∧ r' = r
    · obtain ⟨rfl, rfl⟩ := h; exact absurd ha.2.1 hr'
    · have hne : q ≠ p ∨ r' ≠ r := by
        by_cases hq : q = p
        · exact Or.inr fun h' => h ⟨hq, h'⟩
        · exact Or.inl hq
      show Async.setPc s.pc p r .on q r' = s.pc q r'
        ∧ Function.update s.pcDeadline p
            (Function.update (s.pcDeadline p) r (s.now + T.TimeoutPrecommit r)) q r'
          = s.pcDeadline q r'
      unfold Async.setPc
      rcases hne with hq | hr
      · simp [hq]
      · by_cases hq : q = p
        · subst hq; simp [hr]
        · simp [hq]
  | tOnTimeoutPrecommit p r w =>
    have hpc : ∀ q r', (fun r' => Async.setPc s.pc p r .done q r') r' = .done
        ∨ Async.setPc s.pc p r .done q r' = s.pc q r' := by
      intro q r'
      unfold Async.setPc
      by_cases hq : q = p
      · subst hq
        by_cases hr : r' = r
        · subst hr; simp
        · simp [hr]
      · simp [hq]
    by_cases ht : Async.TimeoutTest s.toAsync p r
    · have hge : r ≥ s.round p := ht.1
      simp only [effect, ht, ↓reduceIte]
      refine Or.inr ⟨by refine msg_same ?_ ?_ ?_ <;> rfl, fun q _ => ?_⟩
      by_cases hq : q = p
      · subst hq
        refine ⟨?_, fun h => ?_, fun _ => ?_, fun r' _ => ?_⟩
        · show s.round q ≤ Function.update s.round q (r + 1) q
          simp; omega
        · exfalso
          have h : Function.update s.round q (r + 1) q = s.round q := h
          simp at h; omega
        · simp [startRound]
        · exact (hpc q r').elim Or.inl fun h => Or.inr ⟨h, rfl⟩
      · refine ⟨?_, fun _ => ⟨?_, fun h => ?_⟩, fun h => ?_, fun r' _ => ?_⟩
        · show s.round q ≤ Function.update s.round p (r + 1) q
          simp [hq]
        · simp [startRound, hq]
        · simpa [startRound, hq] using h
        · exfalso; apply h
          simp [startRound, hq]
        · exact (hpc q r').elim Or.inl fun h => Or.inr ⟨h, rfl⟩
    · simp only [effect, ht, ↓reduceIte]
      refine Or.inr ⟨by refine msg_same ?_ ?_ ?_ <;> rfl, fun q _ => ?_⟩
      exact ⟨Nat.le_refl _, fun _ => ⟨rfl, id⟩, fun h => absurd rfl h,
        fun r' _ => (hpc q r').elim Or.inl fun h => Or.inr ⟨h, rfl⟩⟩

/-! ## The invariants in a step that is not a tick -/

omit [DecidableEq P] in
/-- A message that is new in the step has the send time `now`, so it is not due
before a time `t` at `now` or before. -/
private theorem dueSame {s s' : State P V} (hf : MsgFrame s s') {t : Nat} (ht : t ≤ s.now) :
    DueBefore T s' s'.sent t = DueBefore T s s.sent t := by
  obtain ⟨hn, hsub, hst, hnew⟩ := hf
  apply Set.ext
  intro m
  constructor
  · rintro ⟨hm', hdd⟩
    by_cases hm : m ∈ s.sent
    · refine ⟨hm, ?_⟩
      have : DeliveryDeadline T s' m = DeliveryDeadline T s m := by
        simp only [DeliveryDeadline, hst m hm]
      omega
    · exfalso
      have h := hnew m hm' hm
      have hd := T.deltaPos
      simp only [DeliveryDeadline, h] at hdd
      split at hdd <;> omega
  · rintro ⟨hm, hdd⟩
    refine ⟨hsub hm, ?_⟩
    have : DeliveryDeadline T s' m = DeliveryDeadline T s m := by
      simp only [DeliveryDeadline, hst m hm]
    omega

omit [DecidableEq P] in
/-- A step that is not a tick keeps `CatchUpInv`. -/
theorem catchUpFrame {s s' : State P V} (hcu : CatchUpInv M T s) (hf : RFrame M s s') :
    CatchUpInv M T s' := by
  intro q r t hq ht hL
  obtain ⟨hmsg, hloc⟩ := hf
  have ht' : t ≤ s.now := by rw [← hmsg.1]; exact ht
  rw [dueSame T hmsg ht'] at hL
  obtain ⟨hr, -, -, hp⟩ := hloc q hq
  rcases hcu q r t hq ht' hL with h | h | ⟨h1, h2⟩
  · left; omega
  · rcases hp r (by rw [h]; intro hh; cases hh) with h' | ⟨h', -⟩
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inl (h'.trans h))
  · rcases hp r (by rw [h1]; intro hh; cases hh) with h' | ⟨h', h''⟩
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr ⟨h'.trans h1, by rw [h'']; exact h2⟩)

omit [DecidableEq P] in
/-- A step that is not a tick keeps `StepBound`. -/
theorem stepBoundFrame {s s' : State P V} (hs : StepBound M T s) (hf : RFrame M s s') :
    StepBound M T s' := by
  intro q hq hst hmax
  obtain ⟨hmsg, hloc⟩ := hf
  rw [hmsg.1]
  obtain ⟨hr, he, hne, -⟩ := hloc q hq
  by_cases heq : s'.round q = s.round q
  · obtain ⟨he1, hs1⟩ := he heq
    have hmax' : ∀ p, M.Correct p → s.round p ≤ s.round q := fun p hp => by
      have := (hloc p hp).1
      have := hmax p hp
      omega
    have := hs q hq (hs1 hst) hmax'
    rw [heq, he1]
    exact this
  · rw [hne heq]
    omega

/-! ## The invariants in a tick -/

/-- A tick keeps `CatchUpInv`. A tick cannot pass a delivery deadline, and L34 can
fire for a process that holds `n - f` precommits. -/
theorem catchUpTick {s : State P V} (ht : TermInv M T s) (hcu : CatchUpInv M T s)
    (he : enabled M T .tick s) : CatchUpInv M T (effect M T .tick s) := by
  obtain ⟨-, hcan, hpend⟩ := he
  intro q r t hq htn hL
  have htn : t ≤ s.now + 1 := htn
  have hL : M.LargeAnyIn (DueBefore T s s.sent t) r := hL
  show s.round q > r ∨ s.pc q r = .done ∨ (s.pc q r = .on ∧ s.pcDeadline q r ≤ t + T.TimeoutPrecommit r)
  by_cases hle : t ≤ s.now
  · exact hcu q r t hq hle hL
  have hsub : DueBefore T s s.sent t ⊆ s.rcvd q := by
    intro m hm
    refine Classical.byContradiction fun hnot => ?_
    have := hpend q m ⟨hq, hm.1, hnot⟩
    have := hm.2
    omega
  have hL' : M.LargeAnyIn (s.rcvd q) r := M.largeAnyIn_mono hsub hL
  by_cases hrd : s.round q > r
  · exact Or.inl hrd
  right
  cases hpc : s.pc q r with
  | off =>
    exfalso
    exact hcan q hq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨r, hpc, by omega, (largeAnyIn_precommitsOf M).mpr hL'⟩))))))
  | on =>
    have := ht.pcDeadlineBound q r hq hpc
    exact Or.inr ⟨rfl, by omega⟩
  | done => exact Or.inl rfl

/-- A tick keeps `StepBound`. A process in the step `propose` has a timer that has
not expired, or it can compute. -/
theorem stepBoundTick {s : State P V} (ht : TermInv M T s) (hc : ClockInv M s)
    (he : enabled M T .tick s) : StepBound M T (effect M T .tick s) := by
  obtain ⟨-, hcan, -⟩ := he
  intro q hq hst hmax
  have hst : s.step q = .propose := hst
  have hmax : ∀ p, M.Correct p → s.round p ≤ s.round q := hmax
  show ((s.now + 1 : Nat) : Int) ≤ s.enteredAt q (s.round q)
    + (T.TimeoutPropose (s.round q) : Int) + (T.TimeoutPrecommit (s.round q) : Int)
  push_cast
  have hcc := hcan q hq
  by_cases hprop : M.proposer (s.round q) = q
  · by_cases hpa : ProposedAmong (s.rcvd q) q (s.round q)
    · exfalso
      obtain ⟨v, vr, hm⟩ := hpa
      have hmS : Msg.proposal q (s.round q) v vr ∈ s.sent := ht.rcvdInSent q hq hm
      have hwf : -1 ≤ vr := ht.sentFieldTypes _ hmS
      have hPFP : ∀ vr', Spec.ProposalFromProposer M (s.round q) v vr'
          = Msg.proposal q (s.round q) v vr' := by
        intro vr'
        unfold Spec.ProposalFromProposer
        rw [hprop]
      by_cases hneg : vr = -1
      · subst hneg
        exact hcc (Or.inr (Or.inr (Or.inl ⟨hst, v, by rw [hPFP]; exact hm⟩)))
      obtain ⟨n, hn⟩ : ∃ n : Nat, vr = n := ⟨vr.toNat, by omega⟩
      subst hn
      have hsmall := hc.proposalBacked q (s.round q) v n hq hmS
      by_cases hlt : n < s.round q
      · exact hcc (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hst, v, n, by rw [hPFP]; exact hm, hlt, hsmall⟩))))
      have h1 := M.smallHasCorrect (S := Model.SendersIn (s.rcvd q) n (some v)) hsmall
      obtain ⟨c, hcs⟩ := M.exists_of_card_pos
        (S := fun q' => Model.SendersIn (s.rcvd q) n (some v) q' ∧ M.Correct q') (by omega)
      have hmc : Msg.precommit c n (some v) ∈ s.rcvd q := hcs.1
      have hcS := ht.rcvdInSent q hq hmc
      have hcr := ht.correctPrecommitRound c n (some v) hcs.2 hcS
      have hcm := hmax c hcs.2
      obtain ⟨vr', hvr, hlt'⟩ := hc.precommitHasProposal c n v hcs.2 hcS
      have heq : n = s.round q := by omega
      subst heq
      rw [hPFP] at hvr
      have := hc.proposalUnique q (s.round q) v (s.round q) v vr' hq hmS hvr
      omega
    · have hnw : (s.now : Int) < s.waitTimer q := by
        refine Classical.byContradiction fun hge => ?_
        exact hcc (Or.inl ⟨hpa, hprop, Or.inr (Or.inr (by omega))⟩)
      have hne : s.waitTimer q ≠ OFF := by unfold OFF; omega
      have := ht.waitTimerExact q hq hne
      omega
  · have hne := hc.proposeStepTimer q hq hst hprop
    have hex := (ht.proposeTimerExact q hq hne).2
    have hnw : (s.now : Int) < s.proposeTimer q := by
      refine Classical.byContradiction fun hge => ?_
      exact hcc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hne, by omega⟩))))))))
    omega

/-! ## The induction -/

omit [DecidableEq P] in
theorem initRoundInv {s : State P V} (h : Init M T s) : RoundInv M T s := by
  obtain ⟨⟨⟨hr, -, -, -, hsent⟩, -⟩, hnow, -, -, -, -, -, hent⟩ := h
  refine ⟨fun q r t _ _ hL => ?_, fun q hq _ _ => ?_⟩
  · exfalso
    have hz : M.card (Model.AnySendersIn (DueBefore T s s.sent t) r) = 0 :=
      M.card_eq_zero fun q' ⟨x, hx⟩ => hsent _ hx.1
    have := M.processesFacts
    unfold Model.LargeAnyIn at hL
    omega
  · rw [hnow, hr q, hent q 0 hq]
    simp
    omega

theorem roundInvStep {s s' : State P V} (ht : TermInv M T s) (hc : ClockInv M s)
    (hr : RoundInv M T s) (ht' : TermInv M T s') (hc' : ClockInv M s') (hn : Next M T s s') :
    RoundInv M T s' := by
  rcases frameStep M T hn with ⟨he, rfl⟩ | hf
  · exact ⟨catchUpTick M T ht hr.catchUpInv he, stepBoundTick M T ht hc he⟩
  · exact ⟨catchUpFrame M T hr.catchUpInv hf, stepBoundFrame M T hr.stepBound hf⟩

/-- `RoundInvThm`: `RoundInv` holds in each reachable state. -/
theorem roundInvThm {s : State P V} (h : Reachable M T s) : RoundInv M T s := by
  induction h with
  | init hi => exact initRoundInv M T hi
  | step hr hn ih =>
    exact roundInvStep M T (termInvThm M T hr) (clockInvThm M T hr) ih
      (termInvThm M T (.step hr hn)) (clockInvThm M T (.step hr hn)) hn

end FastTendermintLean.Termination
