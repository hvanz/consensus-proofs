/-
The frame lemmas of the proof of Lemmas 5 and 6, and the facts of a good
round.
-/
import Termination.Spec
import PartialSync.Refinement

namespace FastTendermintLean.Termination

open FastTendermintLean.PartialSync

open Classical

variable {P V : Type} [DecidableEq P] (M : Model P V) (T : Timing)

/-! ## The constants -/

omit [DecidableEq P] in
/-- `GoodRoundFromGood`: a good round satisfies the conditions of Lemmas 5
and 6. -/
theorem goodRoundFromGood (hc : TerminationConditions M T) {r : Nat} (hg : Good M T r) :
    GoodRound M T r := by
  obtain ⟨h1, h2, h3⟩ := hg
  have hd := hc.2
  have p1 := T.t0PrecommitPos
  have p2 := T.t0ProposePos
  have p3 := T.tDeltaPrecommitPos
  have m1 : r ≤ r * T.TDeltaPrecommit := Nat.le_mul_of_pos_right r p3
  have m2 : r * (T.TDeltaPrecommit + 1) ≤ r * T.TDeltaPropose := Nat.mul_le_mul_left r hd
  rw [Nat.mul_add, Nat.mul_one] at m2
  unfold GoodRound Timing.TimeoutPrecommit Timing.TimeoutPropose
  exact ⟨by omega, h3, by omega, by omega⟩

omit [DecidableEq P] in
private theorem tc_pos (r : Nat) : 1 ≤ T.TimeoutPrecommit r := by
  unfold Timing.TimeoutPrecommit; have := T.t0PrecommitPos; omega

/-! ## The first entry -/

omit [DecidableEq P] in
/-- The list of processes has a process of least entry time among the
processes that satisfy `Q`. -/
private theorem exists_min_entry (L : List P) (Q : P → Prop) (e : P → Int)
    (h : ∃ q ∈ L, Q q) : ∃ q0 ∈ L, Q q0 ∧ ∀ q ∈ L, Q q → e q0 ≤ e q := by
  induction L with
  | nil => obtain ⟨q, hq, _⟩ := h; exact absurd hq (by simp)
  | cons a L ih =>
    by_cases hL : ∃ q ∈ L, Q q
    · obtain ⟨q0, hq0, hQ0, hmin⟩ := ih hL
      by_cases hlt : Q a ∧ e a < e q0
      · refine ⟨a, List.mem_cons_self .., hlt.1, fun q hq hQ => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact Int.le_refl _
        · exact Int.le_trans (Int.le_of_lt hlt.2) (hmin q hq hQ)
      · refine ⟨q0, List.mem_cons_of_mem a hq0, hQ0, fun q hq hQ => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · by_cases hQa : Q q
          · have : ¬ e q < e q0 := fun h' => hlt ⟨hQa, h'⟩
            omega
          · exact absurd hQ hQa
        · exact hmin q hq hQ
    · have hQa : Q a := by
        obtain ⟨q, hq, hQ⟩ := h
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hQ
        · exact absurd ⟨q, hq, hQ⟩ hL
      refine ⟨a, List.mem_cons_self .., hQa, fun q hq hQ => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Int.le_refl _
      · exact absurd ⟨q, hq, hQ⟩ hL

omit [DecidableEq P] in
/-- `First` is the first entry into round `r`. -/
theorem first_spec {s : State P V} {r : Nat} (he : EnteredIn M s r) :
    IsFirst M s r (First M s r) := by
  obtain ⟨q, hq, hne⟩ := he
  obtain ⟨q0, -, ⟨hq0, hne0⟩, hmin⟩ :=
    exists_min_entry M.procs (fun q => M.Correct q ∧ s.enteredAt q r ≠ OFF)
      (fun q => s.enteredAt q r) ⟨q, M.mem_procs q, hq, hne⟩
  have hex : ∃ t, IsFirst M s r t :=
    ⟨s.enteredAt q0 r, ⟨q0, hq0, hne0, rfl⟩,
      fun q' hq' hne' => hmin q' (M.mem_procs q') ⟨hq', hne'⟩⟩
  simp only [First, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

omit [DecidableEq P] in
/-- Two least entry times are equal. -/
theorem isFirst_unique {s : State P V} {r : Nat} {t1 t2 : Int} (h1 : IsFirst M s r t1)
    (h2 : IsFirst M s r t2) : t1 = t2 := by
  obtain ⟨⟨q1, hq1, hne1, e1⟩, m1⟩ := h1
  obtain ⟨⟨q2, hq2, hne2, e2⟩, m2⟩ := h2
  have a1 := m1 q2 hq2 hne2
  have a2 := m2 q1 hq1 hne1
  omega

omit [DecidableEq P] in
/-- `First` depends on the entry times only. -/
theorem first_congr {s s' : State P V} (h : s'.enteredAt = s.enteredAt) (r : Nat) :
    First M s' r = First M s r := by
  unfold First IsFirst
  rw [h]

/-! ## The entry times -/

omit [DecidableEq P] in
/-- `EntryLate`: a correct process enters round `r` at the time `r` or
later. -/
private theorem entryLate' {s : State P V} (h : TermInv M T s) {p : P} {r : Nat}
    (hp : M.Correct p) (he : s.enteredAt p r ≠ OFF) : (r : Int) ≤ s.enteredAt p r := by
  induction r generalizing p with
  | zero =>
    have := (h.tLocalTypeOK.2 p hp).2.2 0
    unfold OFF at he
    omega
  | succ r ih =>
    obtain ⟨q, hq, hne, hle⟩ := h.entryChain p (r + 1) hp (Nat.succ_pos r) he
    have e1 : r + 1 - 1 = r := Nat.add_sub_cancel r 1
    rw [e1] at hne hle
    have := ih hq hne
    have := tc_pos T r
    omega

omit [DecidableEq P] in
/-- A correct process entered each round up to a round that a correct
process entered. -/
private theorem entered_le {s : State P V} (h : TermInv M T s) {r r' : Nat} (hle : r ≤ r')
    (he : ∃ q, M.Correct q ∧ s.enteredAt q r' ≠ OFF) : ∃ q, M.Correct q ∧ s.enteredAt q r ≠ OFF := by
  induction r' with
  | zero =>
    have : r = 0 := by omega
    subst this; exact he
  | succ r' ih =>
    by_cases hr : r = r' + 1
    · subst hr; exact he
    · obtain ⟨q, hq, hne⟩ := he
      obtain ⟨q1, hq1, hne1, -⟩ := h.entryChain q (r' + 1) hq (Nat.succ_pos r') hne
      have e1 : r' + 1 - 1 = r' := Nat.add_sub_cancel r' 1
      rw [e1] at hne1
      exact ih (by omega) ⟨q1, hq1, hne1⟩

omit [DecidableEq P] in
/-- The facts of the first entry into a round. -/
theorem firstFacts {s : State P V} (h : TermInv M T s) {r : Nat} (he : EnteredIn M s r) :
    0 ≤ First M s r ∧ (∃ q, M.Correct q ∧ s.enteredAt q r = First M s r)
      ∧ (∀ q, M.Correct q → s.enteredAt q r ≠ OFF → First M s r ≤ s.enteredAt q r)
      ∧ First M s r ≤ s.now ∧ (r : Int) ≤ First M s r := by
  obtain ⟨⟨q, hq, hne, heq⟩, hmin⟩ := first_spec M he
  have h1 := entryLate' M T h hq hne
  have h2 := (h.entryHistory q hq).2 r |>.1 hne
  refine ⟨by omega, ⟨q, hq, heq⟩, fun q' hq' hne' => hmin q' hq' hne', by omega, by omega⟩

/-- The frame of one process in a step. -/
def QFrame (s s' : State P V) (q : P) : Prop :=
  (∀ r, s'.enteredAt q r ≠ s.enteredAt q r →
      s.enteredAt q r = OFF ∧ s'.enteredAt q r = s.now ∧ s'.round q = r ∧ s.round q < r)
  ∧ (s'.round q ≠ s.round q → ∃ r, s'.round q = r + 1 ∧ s.round q ≤ r ∧ s.pc q r = .on
        ∧ s.pcDeadline q r ≤ s.now ∧ s'.step q = .propose
        ∧ (M.proposer (r + 1) = q →
            s'.waitTimer q = (s.now : Int) + (T.TimeoutPrecommit (r + 1) : Int)))
  ∧ (∀ r, s.pc q r ≠ .off → s'.pc q r ≠ .off ∧ s'.pcDeadline q r = s.pcDeadline q r)
  ∧ (s'.waitTimer q ≠ s.waitTimer q →
      s'.round q ≠ s.round q ∨ ProposedAmong (s'.rcvd q) q (s.round q))
  ∧ (s'.valid q ≠ s.valid q → ∃ v, (s'.valid q).value = some v ∧ 0 ≤ (s'.valid q).round
        ∧ (s.valid q).round ≤ (s'.valid q).round
        ∧ M.SmallIn (s.rcvd q) (s'.valid q).round.toNat (some v)
        ∧ ((s'.round q = s.round q ∧ (s'.step q = .precommit
              ∨ (s.round q : Int) ≤ (s'.valid q).round
              ∨ (M.proposer (s.round q) = q ∧ ¬ ProposedAmong (s.rcvd q) q (s.round q))))
          ∨ ((s'.round q : Int) = (s'.valid q).round + 1
              ∧ (s.round q : Int) ≤ (s'.valid q).round)))

theorem eq_of_update_ne {β : Type} {f : P → β} {p q : P} {x : β}
    (h : Function.update f p x q ≠ f q) : q = p := by
  by_cases hqp : q = p
  · exact hqp
  · exact absurd (Function.update_of_ne hqp x f) h

theorem eq_of_update_ne2 {β : Type} {f : P → Nat → β} {p q : P} {g : Nat → β} {t : Nat}
    (h : Function.update f p g q t ≠ f q t) : q = p := by
  by_cases hqp : q = p
  · exact hqp
  · exact absurd (by rw [Function.update_of_ne hqp]) h

theorem setPc_ne {pc : P → Nat → Async.PcState} {p q : P} {r r' : Nat} {x : Async.PcState}
    (h : ¬ (q = p ∧ r' = r)) : Async.setPc pc p r x q r' = pc q r' := by
  by_cases hqp : q = p
  · have : r' ≠ r := fun h' => h ⟨hqp, h'⟩
    subst hqp
    simp [Async.setPc, this]
  · simp [Async.setPc, hqp]

theorem setPc_self {pc : P → Nat → Async.PcState} {p : P} {r : Nat} {x : Async.PcState} :
    Async.setPc pc p r x p r = x := by
  simp [Async.setPc]

theorem qFrame {s s' : State P V} (ht : TermInv M T s) (hn : Next M T s s') (q : P) :
    QFrame M T s s' q := by
  obtain ⟨a, ha, rfl⟩ := hn
  cases a with
  | tOnTimeoutPrecommit p r w =>
    obtain ⟨hp, hon, hdl, hw1, hw2⟩ := ha
    by_cases htt : Async.TimeoutTest s.toAsync p r
    · obtain ⟨hr, hd⟩ := htt
      have hr1 : s.round p < r + 1 := Nat.lt_succ_of_le hr
      have hoff : s.enteredAt p (r + 1) = OFF :=
        (ht.entryHistory p hp).2 (r + 1) |>.2 hr1
      have hpcq : ∀ t, ¬ (q = p ∧ t = r) → Async.setPc s.pc p r .done q t = s.pc q t :=
        fun t h => setPc_ne h
      have hT : Async.TimeoutTest s.toAsync p r := ⟨hr, hd⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro t hne
        simp only [effect, hT, ↓reduceIte, startRound] at hne ⊢
        have hqp : q = p := eq_of_update_ne2 hne
        subst hqp
        simp only [Function.update_self] at hne ⊢
        have htr : t = r + 1 := by
          by_cases h : t = r + 1
          · exact h
          · exact absurd (Function.update_of_ne h _ _) hne
        subst htr
        simp only [Function.update_self]
        simp [hoff, hr1]
      · intro hne
        simp only [effect, hT, ↓reduceIte, startRound] at hne ⊢
        have hqp : q = p := eq_of_update_ne hne
        subst hqp
        simp only [Function.update_self]
        refine ⟨r, ?_, hr, hon, hdl, ?_, fun h => ?_⟩
        · first | rfl | trivial
        · first | rfl | trivial
        · simp only [h, ↓reduceIte]
          push_cast
          rfl
      · intro t hne
        simp only [effect, hT, ↓reduceIte, startRound]
        by_cases h : q = p ∧ t = r
        · obtain ⟨rfl, rfl⟩ := h
          simp [Async.setPc]
        · rw [hpcq t h]; refine ⟨hne, ?_⟩; first | rfl | trivial
      · intro hne
        simp only [effect, hT, ↓reduceIte, startRound] at hne ⊢
        have hqp : q = p := by
          by_cases hqp : q = p
          · exact hqp
          · exact absurd (by simp [Function.update_of_ne hqp]) hne
        subst hqp
        left
        simp only [Function.update_self]
        omega
      · intro hne
        cases w with
        | none =>
          simp only [effect, hT, ↓reduceIte, startRound] at hne
          exact absurd rfl hne
        | some v' =>
          have hl : Async.LearnsAtIn M (Async.PrecommitsOf (s.rcvd p) r) s.toAsync p r := by
            by_cases hl : Async.LearnsAtIn M (Async.PrecommitsOf (s.rcvd p) r) s.toAsync p r
            · exact hl
            · exact absurd ((hw1 hT).2 hl) (by simp)
          obtain ⟨v2, hv2, hsm⟩ := (hw1 hT).1 hl
          have hv2' : v' = v2 := Option.some.inj hv2
          subst hv2'
          have hqp : q = p := by
            simp only [effect, hT, ↓reduceIte, startRound] at hne
            exact eq_of_update_ne hne
          subst hqp
          simp only [effect, hT, ↓reduceIte, startRound, Function.update_self, Int.toNat_natCast]
          have hlt := hl.1
          refine ⟨v', rfl, Int.natCast_nonneg _, by omega,
            M.smallIn_mono (fun m hm => hm.1) hsm, Or.inr ⟨?_, by omega⟩⟩
          push_cast; rfl
    · simp only [effect, htt, ↓reduceIte]
      refine ⟨fun _ h => absurd rfl h, fun h => absurd rfl h, fun t hne => ?_,
        fun h => absurd rfl h, fun h => absurd rfl h⟩
      by_cases h : q = p ∧ t = r
      · obtain ⟨rfl, rfl⟩ := h
        simp [Async.setPc]
      · have e : Async.setPc s.pc p r .done q t = s.pc q t := setPc_ne h
        refine ⟨?_, ?_⟩
        · change Async.setPc s.pc p r .done q t ≠ _
          rw [e]; exact hne
        · rfl
  | tPropose p v =>
    obtain ⟨hp, hnp, hpr, -, -, -⟩ := ha
    simp only [effect, broadcast]
    refine ⟨fun _ h => absurd rfl h, fun h => absurd rfl h, fun _ h => ⟨h, rfl⟩, fun hne => ?_,
      fun h => absurd rfl h⟩
    have hqp : q = p := eq_of_update_ne (f := s.waitTimer) hne
    subst hqp
    right
    refine ⟨v, (s.valid q).round, ?_⟩
    simp only [Function.update_self]
    exact Or.inr rfl
  | tWaitForValidStep p r v =>
    obtain ⟨hp, hpr, h0, hnp, hlt, hv, hr, hrv, hs⟩ := ha
    simp only [effect]
    refine ⟨fun _ h => absurd rfl h, fun h => absurd rfl h, fun _ h => ⟨h, rfl⟩,
      fun h => absurd rfl h, fun hne => ?_⟩
    have hqp : q = p := eq_of_update_ne (f := s.valid) hne
    subst hqp
    simp only [Function.update_self, Int.toNat_natCast]
    refine ⟨v, rfl, Int.natCast_nonneg _, by omega, hs, Or.inl ⟨trivial, Or.inr (Or.inr ⟨hpr, hnp⟩)⟩⟩
  | tReProposal p v vr =>
    obtain ⟨hp, hst, hm, hvr, hs⟩ := ha
    by_cases hc : Spec.ReAccepts s.toState p v vr
    · by_cases hle : (s.valid p).round ≤ vr
      · simp only [effect, hc, ↓reduceIte, broadcast, hle]
        refine ⟨fun _ h => absurd rfl h, fun h => absurd rfl h, fun _ h => ⟨h, rfl⟩,
          fun h => absurd rfl h, fun hne => ?_⟩
        have hqp : q = p := eq_of_update_ne (f := s.valid) hne
        subst hqp
        simp only [Function.update_self, Int.toNat_natCast]
        exact ⟨v, rfl, Int.natCast_nonneg _, hle, hs, Or.inl ⟨trivial, Or.inl (by simp)⟩⟩
      · simp only [effect, hc, ↓reduceIte, broadcast, hle]
        refine ⟨fun _ h => absurd rfl h, fun h => absurd rfl h, fun _ h => ⟨h, rfl⟩,
          fun h => absurd rfl h, fun h => absurd rfl h⟩
    · simp only [effect, hc, ↓reduceIte, broadcast]
      exact ⟨fun _ h => absurd rfl h, fun h => absurd rfl h, fun _ h => ⟨h, rfl⟩,
          fun h => absurd rfl h, fun h => absurd rfl h⟩
  | tObservation p v =>
    obtain ⟨hp, hv, hs⟩ := ha
    simp only [effect]
    refine ⟨fun _ h => absurd rfl h, fun h => absurd rfl h, fun _ h => ⟨h, rfl⟩,
      fun h => absurd rfl h, fun hne => ?_⟩
    have hqp : q = p := eq_of_update_ne (f := s.valid) hne
    subst hqp
    simp only [Function.update_self, Int.toNat_natCast]
    refine ⟨v, rfl, Int.natCast_nonneg _, by omega, hs, Or.inl ⟨trivial, Or.inr (Or.inl (Int.le_refl _))⟩⟩
  | tQuorumAny p r =>
    obtain ⟨hp, hoff, -, -⟩ := ha
    simp only [effect]
    refine ⟨fun _ h => absurd rfl h, fun h => absurd rfl h, fun t hne => ?_,
      fun h => absurd rfl h, fun h => absurd rfl h⟩
    by_cases h : q = p ∧ t = r
    · obtain ⟨rfl, rfl⟩ := h
      exact absurd hoff hne
    · have e : Async.setPc s.pc p r .on q t = s.pc q t := setPc_ne h
      refine ⟨?_, ?_⟩
      · change Async.setPc s.pc p r .on q t ≠ _
        rw [e]; exact hne
      · by_cases hqp : q = p
        · subst hqp
          have : t ≠ r := fun h' => h ⟨rfl, h'⟩
          simp [this]
        · simp [hqp]
  | _ =>
    simp only [effect, broadcast]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals (try split)
    all_goals (try (intro; simp_all))
    all_goals done
/-! ## The common facts of a step -/

/-- A step is a `tick`, or it does not change the clock. -/
theorem now_next {s s' : State P V} (hn : Next M T s s') :
    s'.now = s.now ∨ (s'.now = s.now + 1 ∧ enabled M T .tick s ∧ s' = effect M T .tick s) := by
  obtain ⟨a, ha, rfl⟩ := hn
  cases a with
  | tick => exact Or.inr ⟨rfl, ha, rfl⟩
  | _ =>
    left
    simp only [effect, broadcast, startRound]
    all_goals (try split)
    all_goals (try rfl)

/-- The facts of a step that is not a `tick`. -/
structure NextFrame (s s' : State P V) : Prop where
  sent_sub : s.sent ⊆ s'.sent
  sentTime_old : ∀ m, m ∈ s.sent → s'.sentTime m = s.sentTime m
  sentTime_new : ∀ m, m ∈ s'.sent → m ∉ s.sent → s'.sentTime m = s.now
  rcvd_sub : ∀ q, s.rcvd q ⊆ s'.rcvd q
  round_ge : ∀ q, s.round q ≤ s'.round q
  step_same : ∀ q, s'.round q = s.round q → s'.step q = .propose → s.step q = .propose

theorem nextFrame {s s' : State P V} (hn : Next M T s s') : NextFrame s s' := by
  refine ⟨sent_mono M T hn, ?_, ?_, rcvd_mono M T hn, ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := hn
    intro m hm
    cases a <;> simp only [effect, broadcast, startRound] <;> (try split) <;> simp_all
  · obtain ⟨a, ha, rfl⟩ := hn
    intro m hm hms
    cases a <;> simp only [effect, broadcast, startRound] at hm ⊢ <;> (try split at hm) <;>
      (try split) <;> simp_all
  · intro q
    obtain ⟨a, ha, rfl⟩ := hn
    cases a with
    | tOnTimeoutPrecommit p r w =>
      by_cases htt : Async.TimeoutTest s.toAsync p r
      · have hr := htt.1
        simp only [effect, htt, ↓reduceIte, startRound, Function.update_apply]
        split <;> rename_i h <;> (try subst h) <;> omega
      · simp only [effect, htt, ↓reduceIte]
        exact Nat.le_refl _
    | _ =>
      simp only [effect, broadcast]
      all_goals (try split)
      all_goals exact Nat.le_refl _
  · intro q
    obtain ⟨a, ha, rfl⟩ := hn
    cases a with
    | tOnTimeoutPrecommit p r w =>
      by_cases htt : Async.TimeoutTest s.toAsync p r
      · have hr := htt.1
        simp only [effect, htt, ↓reduceIte, startRound, Function.update_apply]
        split <;> rename_i h <;> (try subst h) <;> first | omega | exact fun _ h => h
      · simp only [effect, htt, ↓reduceIte]
        exact fun _ h => h
    | _ =>
      simp only [effect, broadcast]
      all_goals (try split)
      all_goals (intro _ h; (try simp only [Function.update_apply] at h); first | exact h |
        (split at h <;> first | exact h | (exfalso; revert h; decide)))

/-! ## The first entry in a step -/

/-- A step does not change the first entry into round `r`. -/
theorem firstStable {s s' : State P V} (ht : TermInv M T s) (_ht' : TermInv M T s')
    (hn : Next M T s s') {r : Nat} (he : EnteredIn M s r) :
    EnteredIn M s' r ∧ First M s' r = First M s r := by
  obtain ⟨⟨q0, hq0, hne0, he0⟩, hmin⟩ := first_spec M he
  have hF := firstFacts M T ht he
  have hsame : ∀ q, s'.enteredAt q r ≠ s.enteredAt q r → s.enteredAt q r = OFF ∧
      s'.enteredAt q r = s.now := fun q h => by
    have := (qFrame M T ht hn q).1 r h
    exact ⟨this.1, this.2.1⟩
  have h0 : s'.enteredAt q0 r = s.enteredAt q0 r := by
    by_cases h : s'.enteredAt q0 r = s.enteredAt q0 r
    · exact h
    · exact absurd (hsame q0 h).1 hne0
  have hfirst : IsFirst M s' r (First M s r) := by
    refine ⟨⟨q0, hq0, by rw [h0]; exact hne0, by rw [h0]; exact he0⟩, fun q hq hne => ?_⟩
    by_cases h : s'.enteredAt q r = s.enteredAt q r
    · rw [h] at hne ⊢; exact hmin q hq hne
    · have := (hsame q h).2
      have := hF.2.2.2.1
      omega
  have he' : EnteredIn M s' r := ⟨q0, hq0, by rw [h0]; exact hne0⟩
  exact ⟨he', isFirst_unique M (first_spec M he') hfirst⟩

/-- The step of the first entry into round `r`: it is not a `tick`, and the
first entry is the time of the step. -/
theorem firstNew {s s' : State P V} (ht : TermInv M T s) (hn : Next M T s s') {r : Nat}
    (he : ¬ EnteredIn M s r) (he' : EnteredIn M s' r) :
    s'.now = s.now ∧ First M s' r = s.now := by
  have hnt : s'.now = s.now := by
    rcases now_next M T hn with h | ⟨-, -, h⟩
    · exact h
    · exfalso; apply he; subst h; exact he'
  have hall : ∀ q, M.Correct q → s'.enteredAt q r ≠ OFF → s'.enteredAt q r = s.now := by
    intro q hq hne
    have h1 : s.enteredAt q r = OFF := by
      by_cases h : s.enteredAt q r = OFF
      · exact h
      · exact absurd ⟨q, hq, h⟩ he
    have h2 : s'.enteredAt q r ≠ s.enteredAt q r := by rw [h1]; exact hne
    exact ((qFrame M T ht hn q).1 r h2).2.1
  obtain ⟨q1, hq1, hne1⟩ := he'
  refine ⟨hnt, isFirst_unique M (first_spec M ⟨q1, hq1, hne1⟩) ⟨⟨q1, hq1, hne1, hall q1 hq1 hne1⟩, ?_⟩⟩
  intro q hq hne
  rw [hall q hq hne]
  exact Int.le_refl _

/-! ## The actions that send a correct message -/

/-- The action that sends a correct proposal: L15. -/
theorem newProposal {s s' : State P V} (hn : Next M T s s') {q : P} {rr : Nat} {v : V} {vr : Int}
    (hq : M.Correct q) (hm : Msg.proposal q rr v vr ∈ s'.sent)
    (hnew : Msg.proposal q rr v vr ∉ s.sent) :
    enabled M T (.tPropose q v) s ∧ s' = effect M T (.tPropose q v) s
      ∧ rr = s.round q ∧ vr = (s.valid q).round := by
  obtain ⟨a, ha, rfl⟩ := hn
  cases a with
  | tPropose p v' =>
    simp only [effect, broadcast] at hm
    rcases hm with hm | hm
    · exact absurd hm hnew
    · have hm : Msg.proposal q rr v vr = Msg.proposal p (s.round p) v' (s.valid p).round := hm
      simp only [Msg.proposal.injEq] at hm
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
      exact ⟨ha, rfl, rfl, rfl⟩
  | tFaultyStep p m0 c =>
    simp only [effect] at hm
    rcases hm with hm | hm
    · exact absurd hm hnew
    · have hm : Msg.proposal q rr v vr = m0 := hm
      subst hm
      have e : q = p := ha.2.1
      rw [e] at hq
      exact absurd ha.1 hq
  | tOnTimeoutPrecommit p r w =>
    by_cases htt : Async.TimeoutTest s.toAsync p r
    · simp only [effect, htt, ↓reduceIte, startRound] at hm; exact absurd hm hnew
    · simp only [effect, htt, ↓reduceIte] at hm; exact absurd hm hnew
  | tReProposal p v' vr' =>
    by_cases hc : Spec.ReAccepts s.toState p v' vr' <;>
    · simp only [effect, hc, ↓reduceIte, broadcast] at hm
      rcases hm with hm | hm
      · exact absurd hm hnew
      · have hm := (show _ = _ from hm); simp at hm
  | tOnTimeoutPropose p =>
    by_cases hc : s.step p = .propose <;>
    · simp only [effect, hc, ↓reduceIte, broadcast] at hm
      first
      | exact absurd hm hnew
      | (rcases hm with hm | hm
         · exact absurd hm hnew
         · have hm := (show _ = _ from hm); simp at hm)
  | tFreshProposal p v' =>
    simp only [effect, broadcast] at hm
    rcases hm with hm | hm
    · exact absurd hm hnew
    · have hm := (show _ = _ from hm); simp at hm
  | _ => simp only [effect] at hm; exact absurd hm hnew

/-- The actions that send a correct precommit: L20 or L22, L28 or L30, L44. -/
theorem newPrecommit {s s' : State P V} (hn : Next M T s s') {q : P} {rr : Nat} {x : Option V}
    (hq : M.Correct q) (hm : Msg.precommit q rr x ∈ s'.sent)
    (hnew : Msg.precommit q rr x ∉ s.sent) :
    rr = s.round q ∧ s.step q = .propose
      ∧ ((∃ v, Spec.ProposalFromProposer M rr v (-1) ∈ s.rcvd q
            ∧ x = Spec.freshPayload M s.toState q v)
        ∨ (∃ (v : V) (vr : Nat), Spec.ProposalFromProposer M rr v (vr : Int) ∈ s.rcvd q
            ∧ vr < rr ∧ M.SmallIn (s.rcvd q) vr (some v)
            ∧ x = if Spec.ReAccepts s.toState q v vr then some v else none)
        ∨ (s.proposeTimer q ≠ OFF ∧ s.proposeTimer q ≤ (s.now : Int) ∧ x = none)) := by
  obtain ⟨a, ha, rfl⟩ := hn
  cases a with
  | tFreshProposal p v =>
    obtain ⟨hp, hst, hpm⟩ := ha
    simp only [effect, broadcast] at hm
    rcases hm with hm | hm
    · exact absurd hm hnew
    · have hm : Msg.precommit q rr x
          = Msg.precommit p (s.round p) (Spec.freshPayload M s.toState p v) := hm
      simp only [Msg.precommit.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      exact ⟨rfl, hst, Or.inl ⟨v, hpm, rfl⟩⟩
  | tReProposal p v vr =>
    obtain ⟨hp, hst, hpm, hvr, hs⟩ := ha
    by_cases hc : Spec.ReAccepts s.toState p v vr
    · simp only [effect, hc, ↓reduceIte, broadcast] at hm
      rcases hm with hm | hm
      · exact absurd hm hnew
      · have hm : Msg.precommit q rr x = Msg.precommit p (s.round p) (some v) := hm
        simp only [Msg.precommit.injEq] at hm
        obtain ⟨rfl, rfl, rfl⟩ := hm
        exact ⟨rfl, hst, Or.inr (Or.inl ⟨v, vr, hpm, hvr, hs, by simp [hc]⟩)⟩
    · simp only [effect, hc, ↓reduceIte, broadcast] at hm
      rcases hm with hm | hm
      · exact absurd hm hnew
      · have hm : Msg.precommit q rr x = Msg.precommit p (s.round p) none := hm
        simp only [Msg.precommit.injEq] at hm
        obtain ⟨rfl, rfl, rfl⟩ := hm
        exact ⟨rfl, hst, Or.inr (Or.inl ⟨v, vr, hpm, hvr, hs, by simp [hc]⟩)⟩
  | tOnTimeoutPropose p =>
    obtain ⟨hp, hne, hge⟩ := ha
    by_cases hc : s.step p = .propose
    · simp only [effect, hc, ↓reduceIte, broadcast] at hm
      rcases hm with hm | hm
      · exact absurd hm hnew
      · have hm : Msg.precommit q rr x = Msg.precommit p (s.round p) none := hm
        simp only [Msg.precommit.injEq] at hm
        obtain ⟨rfl, rfl, rfl⟩ := hm
        exact ⟨rfl, hc, Or.inr (Or.inr ⟨hne, hge, rfl⟩)⟩
    · simp only [effect, hc, ↓reduceIte] at hm; exact absurd hm hnew
  | tPropose p v =>
    simp only [effect, broadcast] at hm
    rcases hm with hm | hm
    · exact absurd hm hnew
    · have hm := (show _ = _ from hm); simp at hm
  | tFaultyStep p m0 c =>
    simp only [effect] at hm
    rcases hm with hm | hm
    · exact absurd hm hnew
    · have hm : Msg.precommit q rr x = m0 := hm
      subst hm
      have e : q = p := ha.2.1
      rw [e] at hq
      exact absurd ha.1 hq
  | tOnTimeoutPrecommit p r w =>
    by_cases htt : Async.TimeoutTest s.toAsync p r
    · simp only [effect, htt, ↓reduceIte, startRound] at hm; exact absurd hm hnew
    · simp only [effect, htt, ↓reduceIte] at hm; exact absurd hm hnew
  | _ => simp only [effect] at hm; exact absurd hm hnew

/-! ## The state facts -/

omit [DecidableEq P] in
/-- A set with `2f + 1` precommits has a correct sender. -/
theorem smallIn_correct {E : Set (Msg P V)} {r : Nat} {x : Option V} (h : M.SmallIn E r x) :
    ∃ q, M.Correct q ∧ Msg.precommit q r x ∈ E := by
  have := M.smallHasCorrect h
  obtain ⟨q, hq⟩ := M.exists_of_card_pos (S := fun q => Model.SendersIn E r x q ∧ M.Correct q)
    (by omega)
  exact ⟨q, hq.2, hq.1⟩

omit [DecidableEq P] in
/-- A set with `n - f` precommits has a correct sender. -/
theorem largeAnyIn_correct {E : Set (Msg P V)} {r : Nat} (h : M.LargeAnyIn E r) :
    ∃ q x, M.Correct q ∧ Msg.precommit q r x ∈ E := by
  have h1 := M.largeHasCorrect h
  have h2 := M.processesFacts
  have h3 := M.faultBound
  have h4 : M.card M.faulty ≤ M.f := h2.1
  obtain ⟨q, hq⟩ := M.exists_of_card_pos (S := fun q => Model.AnySendersIn E r q ∧ M.Correct q)
    (by have := M.resilience; unfold Model.n at *; omega)
  obtain ⟨x, hx⟩ := hq.1
  exact ⟨q, x, hq.2, hx⟩

omit [DecidableEq P] in
/-- After `GST`, a message that is sent at the time `t` or before has its
delivery deadline at `t + Delta` or before. -/
theorem deadlineLE {s : State P V} {m : Msg P V} {t : Int}
    (h1 : (s.sentTime m : Int) ≤ t) (h2 : (T.GST : Int) ≤ t) :
    (DeliveryDeadline T s m : Int) ≤ t + T.Delta := by
  unfold DeliveryDeadline
  split <;> omega

omit [DecidableEq P] in
/-- A `tick` does not pass a delivery deadline. -/
theorem tickDelivered {s : State P V} (h : enabled M T .tick s) {q : P} (hq : M.Correct q)
    {m : Msg P V} (hm : m ∈ s.sent) (hd : DeliveryDeadline T s m ≤ s.now) : m ∈ s.rcvd q := by
  by_cases hr : m ∈ s.rcvd q
  · exact hr
  · exact absurd (h.2.2 q m ⟨hq, hm, hr⟩) (by omega)

omit [DecidableEq P] in
/-- A proposal of round `r` from a correct proposer means a correct entry into
round `r`. -/
theorem hasPropEntered {s : State P V} (h : TermInv M T s) {r : Nat} {v : V} {vr : Int}
    (hc : M.Correct (M.proposer r)) (hm : Spec.ProposalFromProposer M r v vr ∈ s.sent) :
    EnteredIn M s r :=
  entered_le M T h (h.correctProposalRound _ r v _ hc hm)
    ⟨M.proposer r, hc, (h.entryHistory _ hc).1⟩

omit [DecidableEq P] in
/-- A correct process above round `r` means a correct entry into round
`r + 1`. -/
theorem aboveEntered {s : State P V} (h : TermInv M T s) {r : Nat} {q : P} (hq : M.Correct q)
    (hr : r < s.round q) : ∃ q1, M.Correct q1 ∧ s.enteredAt q1 (r + 1) ≠ OFF :=
  entered_le M T h hr ⟨q, hq, (h.entryHistory q hq).1⟩

omit [DecidableEq P] in
/-- An entry into round `r + 1` gives a scheduled timer of round `r`. -/
theorem entryNext {s : State P V} (hed : EntryDeadline M s) {r : Nat} {q : P}
    (hq : M.Correct q) (he : s.enteredAt q (r + 1) ≠ OFF) :
    s.pc q r ≠ .off ∧ (s.pcDeadline q r : Int) ≤ s.enteredAt q (r + 1) := by
  have := hed q (r + 1) hq (Nat.succ_pos r) he
  simpa using this

omit [DecidableEq P] in
/-- Below round `r`, the clock is at or below `F + Delta + 1`. -/
theorem catchUpRound {s : State P V} (hc : RCore M T s) (hed : EntryDeadline M s) {r : Nat}
    (hg : GoodRound M T r) (he : EnteredIn M s r) {q : P} (hq : M.Correct q)
    (hlt : s.round q < r) : (s.now : Int) ≤ First M s r + T.Delta + 1 := by
  obtain ⟨ht, -, hri, hnd⟩ := hc
  have hr0 : 0 < r := by omega
  obtain ⟨⟨p0, hp0, hne0, hF⟩, -⟩ := first_spec M he
  have hff := firstFacts M T ht he
  obtain ⟨hpc, hdl⟩ := hed p0 r hp0 hr0 hne0
  have hq1 := ht.scheduledQuorumEarly p0 (r - 1) hp0 hpc
  obtain ⟨q1, hq1c, hq1e, hq1l⟩ := ht.entryChain p0 r hp0 hr0 hne0
  have hlate := entryLate' M T ht hq1c hq1e
  have htc := tc_pos T (r - 1)
  have hGST : T.GST < r := hg.1
  have hrr : ((r - 1 : Nat) : Int) = (r : Int) - 1 := by omega
  rw [hrr] at hlate
  -- the time `t` of the catch-up bound
  have hS : (0 : Int) ≤ max ((s.pcDeadline p0 (r - 1) : Int) - (T.TimeoutPrecommit (r - 1) : Int))
      (T.GST : Int) := by omega
  obtain ⟨t, ht1⟩ : ∃ t : Nat, (t : Int) = max ((s.pcDeadline p0 (r - 1) : Int) -
      (T.TimeoutPrecommit (r - 1) : Int)) (T.GST : Int) + T.Delta + 1 :=
    ⟨(max ((s.pcDeadline p0 (r - 1) : Int) - (T.TimeoutPrecommit (r - 1) : Int))
      (T.GST : Int)).toNat + T.Delta + 1, by push_cast; rw [Int.toNat_of_nonneg hS]⟩
  have hF1 : (t : Int) + T.TimeoutPrecommit (r - 1) ≤ First M s r + T.Delta + 1 := by omega
  by_cases hcase : (s.now : Int) < t
  · omega
  · have hsub : ∀ m, m ∈ SentBy (s.rcvd p0) s.sentTime
        ((s.pcDeadline p0 (r - 1) : Int) - (T.TimeoutPrecommit (r - 1) : Int)) →
        m ∈ DueBefore T s s.sent t := by
      intro m hm
      refine ⟨ht.rcvdInSent p0 hp0 hm.1, ?_⟩
      have := hm.2
      unfold DeliveryDeadline
      split <;> omega
    have hlarge : M.LargeAnyIn (DueBefore T s s.sent t) (r - 1) := M.largeAnyIn_mono hsub hq1
    have hcu := hri.catchUpInv q (r - 1) t hq (by omega) hlarge
    rcases hcu with h | h | ⟨hon, hdd⟩
    · omega
    · have := ht.pcDoneLeft q (r - 1) hq h
      rcases this with h' | h'
      · exact absurd (hnd q hq) h'
      · omega
    · have := (ht.tTimerNotPassed q hq).2.2 (r - 1) hon
      omega

omit [DecidableEq P] in
/-- Before the proposal of round `r`, no correct process precommits in round
`r` or above, and no correct process is above round `r`. -/
theorem noHighEarly {s : State P V} (hc : RCore M T s) (hed : EntryDeadline M s)
    (hpb : ProposeBy M T s) {r : Nat} (hg : GoodRound M T r) (hnp : NoProposal M s r) :
    (∀ q rr x, M.Correct q → Msg.precommit q rr x ∈ s.sent → rr < r)
      ∧ ∀ q, M.Correct q → s.round q ≤ r := by
  obtain ⟨ht, -, -, -⟩ := hc
  have hTc := hg.2.2.1
  have hTp := hg.2.2.2
  have h1 : ∀ q rr x, M.Correct q → Msg.precommit q rr x ∈ s.sent → rr ≠ r := by
    intro q rr x hq hm hrr
    subst hrr
    have hen := ht.precommitEntered q rr x hq hm
    have he : EnteredIn M s rr := ⟨q, hq, hen⟩
    have hff := firstFacts M T ht he
    have hmin := hff.2.2.1 q hq hen
    have hnow := hpb rr hg he hnp
    have hst := ht.sentTimeBounded _ hm
    rcases ht.precommitAfterProposalOrTimeout q rr x hq hm with ⟨v, vr, hpm, -⟩ | hlate
    · exact hnp v vr hpm
    · omega
  have h2 : ∀ q, M.Correct q → s.round q ≤ r := by
    intro q hq
    by_cases hlt : r < s.round q
    · exfalso
      obtain ⟨q1, hq1, hq1e⟩ := aboveEntered M T ht hq hlt
      have hpc := (entryNext M hed hq1 hq1e).1
      obtain ⟨qc, x, hqc, hmc⟩ := largeAnyIn_correct M (ht.scheduledQuorum q1 r hq1 hpc)
      exact h1 qc r x hqc (ht.rcvdInSent q1 hq1 hmc) rfl
    · omega
  refine ⟨fun q rr x hq hm => ?_, h2⟩
  have := ht.correctPrecommitRound q rr x hq hm
  have := h1 q rr x hq hm
  have := h2 q hq
  omega

omit [DecidableEq P] in
/-- The timer of round `r` of each correct process expires at `tp + Tc` or
later. -/
theorem pcLate {s : State P V} (hc : RCore M T s) (hpf : ProposalFacts M T s) {r : Nat}
    (hg : GoodRound M T r) (he : EnteredIn M s r) {v : V} {vr : Int}
    (hmp : Spec.ProposalFromProposer M r v vr ∈ s.sent) {q : P} (hq : M.Correct q)
    (hpc : s.pc q r ≠ .off) :
    (s.sentTime (Spec.ProposalFromProposer M r v vr) : Int) + T.TimeoutPrecommit r
      ≤ s.pcDeadline q r := by
  obtain ⟨ht, hcl, -, -⟩ := hc
  have hTc := hg.2.2.1
  have hTp := hg.2.2.2
  have hpf1 := (hpf r hg he v vr hmp).2.1
  obtain ⟨mc, x, hmcc, hmc⟩ := largeAnyIn_correct M (ht.scheduledQuorumEarly q r hq hpc)
  have hmc1 := hmc.1
  have hmc2 := hmc.2
  have hsent := ht.rcvdInSent q hq hmc1
  have hge : (s.sentTime (Spec.ProposalFromProposer M r v vr) : Int) ≤ s.sentTime (Msg.precommit mc r x) := by
    rcases ht.precommitAfterProposalOrTimeout mc r x hmcc hsent with ⟨v', vr', hp', hle⟩ | hlate
    · have := hcl.proposalUnique (M.proposer r) r v vr v' vr' hg.2.1 hmp hp'
      obtain ⟨rfl, rfl⟩ := this
      exact_mod_cast hle
    · have hen := ht.precommitEntered mc r x hmcc hsent
      have hff := firstFacts M T ht he
      have hmin := hff.2.2.1 mc hmcc hen
      omega
  omega

omit [DecidableEq P] in
/-- Before `tp + Tc`, no correct process is above round `r`. -/
theorem noHighLate {s : State P V} (hc : RCore M T s) (hed : EntryDeadline M s)
    (hpf : ProposalFacts M T s) {r : Nat} (hg : GoodRound M T r) (he : EnteredIn M s r)
    {v : V} {vr : Int} (hmp : Spec.ProposalFromProposer M r v vr ∈ s.sent)
    (hnow : (s.now : Int) < s.sentTime (Spec.ProposalFromProposer M r v vr) + T.TimeoutPrecommit r) :
    (∀ q, M.Correct q → s.round q ≤ r)
      ∧ ∀ q rr x, M.Correct q → Msg.precommit q rr x ∈ s.sent → rr ≤ r := by
  have ht := hc.1
  have h1 : ∀ q, M.Correct q → s.round q ≤ r := by
    intro q hq
    by_cases hlt : r < s.round q
    · exfalso
      obtain ⟨q1, hq1, hq1e⟩ := aboveEntered M T ht hq hlt
      obtain ⟨hpc, hdl⟩ := entryNext M hed hq1 hq1e
      have := pcLate M T hc hpf hg he hmp hq1 hpc
      have := (ht.entryHistory q1 hq1).2 (r + 1) |>.1 hq1e
      omega
    · omega
  refine ⟨h1, fun q rr x hq hm => ?_⟩
  have := ht.correctPrecommitRound q rr x hq hm
  have := h1 q hq
  omega

end FastTendermintLean.Termination
