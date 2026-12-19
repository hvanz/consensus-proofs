/-
The progress of the rounds: while no correct process decides, a correct
process enters each round.
-/
import Termination.RoundInv

namespace FastTendermintLean.Termination

open Classical FastTendermintLean.PartialSync

variable {P V : Type} [DecidableEq P] (M : Model P V) (T : Timing)

/-! ## Definitions -/

/-- A correct process is in round `r` or above. -/
def SomeAtLeast (r : Nat) (s : State P V) : Prop :=
  ∃ p, M.Correct p ∧ r ≤ s.round p

/-- Each correct process is in round `r` or above. -/
def AllAtLeast (r : Nat) (s : State P V) : Prop :=
  ∀ q, M.Correct q → r ≤ s.round q

/-- Each correct process is above round `r`. -/
def AllAbove (r : Nat) (s : State P V) : Prop :=
  ∀ q, M.Correct q → r < s.round q

/-- `n - f` precommits of round `r` are due before the time `t`. -/
def DueQuorum (r t : Nat) (s : State P V) : Prop :=
  M.LargeAnyIn (DueBefore T s s.sent t) r

/-- Each correct process is above round `r`, or it entered round `r` at the
time `c` or before. -/
def EnteredBy (r c : Nat) (s : State P V) : Prop :=
  ∀ q, M.Correct q → r < s.round q ∨ (s.round q = r ∧ s.enteredAt q r ≤ (c : Int))

/-- Each correct process sent a precommit of round `r`. -/
def AllPrecommitted (r : Nat) (s : State P V) : Prop :=
  ∀ q, M.Correct q → ∃ x, Msg.precommit q r x ∈ s.sent

/-! ## State facts -/

omit [DecidableEq P] in
private theorem exists_correct : ∃ p, M.Correct p := by
  have := M.processesFacts
  exact M.exists_of_card_pos (S := M.Correct) (by omega)

omit [DecidableEq P] in
/-- At a time after the delivery deadline of each message in `sent`, each
message in `sent` is due. -/
private theorem dueAll {s : State P V} (ht : TermInv M T s) :
    ∃ x, ∀ m, m ∈ s.sent → DeliveryDeadline T s m < x := by
  refine ⟨(if s.now ≥ T.GST then s.now else T.GST) + T.Delta + 1, fun m hm => ?_⟩
  have := ht.sentTimeBounded m hm
  unfold DeliveryDeadline
  split <;> split <;> omega

omit [DecidableEq P] in
private theorem dueQuorum_of_sent {s : State P V} (ht : TermInv M T s) {r : Nat}
    (h : M.LargeAnyIn s.sent r) : ∃ t, DueQuorum M T r t s := by
  obtain ⟨x, hx⟩ := dueAll M T ht
  exact ⟨x, M.largeAnyIn_mono (E := s.sent) (E' := DueBefore T s s.sent x)
    (fun m hm => ⟨hm, hx m hm⟩) h⟩

omit [DecidableEq P] in
/-- Step 1 of the argument, at the time bound: each correct process is above
round `r`. -/
theorem catchUpState {s : State P V} (hc : RCore M T s) {r t : Nat} (hd : DueQuorum M T r t s)
    (hn : t + T.TimeoutPrecommit r + 1 ≤ s.now) : AllAbove M r s := by
  obtain ⟨ht, -, hr, hnd⟩ := hc
  intro q hq
  rcases hr.catchUpInv q r t hq (by omega) hd with h | h | ⟨h1, h2⟩
  · exact h
  · rcases ht.pcDoneLeft q r hq h with h' | h'
    · exact absurd (hnd q hq) h'
    · exact h'
  · have := ht.tTimerNotPassed q hq
    have := this.2.2 r h1
    omega

omit [DecidableEq P] in
/-- Step 1 of the argument, at its start: a process in round `r + 1` holds
`n - f` precommits of round `r`. -/
theorem enterQuorum {s : State P V} (hc : RCore M T s) {r : Nat} (h : SomeAtLeast M (r + 1) s) :
    SomeAtLeast M (r + 1 + 1) s ∨ ∃ t, DueQuorum M T r t s := by
  obtain ⟨ht, hcl, -, -⟩ := hc
  obtain ⟨p, hp, hge⟩ := h
  by_cases heq : s.round p = r + 1
  · right
    have h1 := hcl.roundEnteredByTimer p hp (by omega)
    have h2 : s.pc p r ≠ .off := by
      have : s.round p - 1 = r := by omega
      rw [this] at h1
      exact h1
    have h3 := ht.scheduledQuorum p r hp h2
    exact dueQuorum_of_sent M T ht (M.largeAnyIn_mono (ht.rcvdInSent p hp) h3)
  · exact Or.inl ⟨p, hp, by omega⟩

omit [DecidableEq P] in
/-- Step 2 of the argument, at its start. -/
theorem kStart {s : State P V} (hc : RCore M T s) {r : Nat} (h : AllAtLeast M r s) :
    ∃ c, EnteredBy M r c s := by
  obtain ⟨ht, -, -, -⟩ := hc
  refine ⟨s.now, fun q hq => ?_⟩
  by_cases heq : s.round q = r
  · right
    refine ⟨heq, ?_⟩
    have h1 := (ht.entryHistory q hq).1
    rw [heq] at h1
    exact ((ht.entryHistory q hq).2 r).1 h1
  · left
    have := h q hq
    omega

omit [DecidableEq P] in
/-- Step 2 of the argument, at the time bound. -/
theorem kDone {s : State P V} (hc : RCore M T s) {r c : Nat} (he : EnteredBy M r c s)
    (hn : c + T.TimeoutPropose r + T.TimeoutPrecommit r + 1 ≤ s.now) :
    SomeAtLeast M (r + 1) s ∨ AllPrecommitted M r s := by
  obtain ⟨ht, -, hr, -⟩ := hc
  by_cases hs : SomeAtLeast M (r + 1) s
  · exact Or.inl hs
  right
  have hall : ∀ q, M.Correct q → s.round q = r ∧ s.enteredAt q r ≤ (c : Int) := by
    intro q hq
    rcases he q hq with h | h
    · exact absurd ⟨q, hq, h⟩ hs
    · exact h
  intro q hq
  obtain ⟨hrq, hent⟩ := hall q hq
  have hstep : s.step q = .precommit := by
    cases hst : s.step q with
    | precommit => rfl
    | propose =>
      exfalso
      have := hr.stepBound q hq hst (fun p hp => by rw [(hall p hp).1, hrq]; exact Nat.le_refl _)
      rw [hrq] at this
      omega
  obtain ⟨x, hx⟩ := ht.precommitStepSent q hq hstep
  rw [hrq] at hx
  exact ⟨x, hx⟩

omit [DecidableEq P] in
/-- Step 3 of the argument, at its start. -/
theorem pcQuorum {s : State P V} (hc : RCore M T s) {r : Nat} (h : AllPrecommitted M r s) :
    ∃ t, DueQuorum M T r t s := by
  obtain ⟨ht, -, -, -⟩ := hc
  refine dueQuorum_of_sent M T ht ?_
  have hsub : ∀ q, M.Correct q → Model.AnySendersIn s.sent r q := h
  have h1 := M.card_mono (S := M.Correct) (T := Model.AnySendersIn s.sent r) hsub
  have := M.processesFacts
  have := M.faultBound
  unfold Model.LargeAnyIn
  omega

omit [DecidableEq P] in
theorem aboveSome {s : State P V} {r : Nat} (h : AllAbove M r s) : SomeAtLeast M (r + 1) s := by
  obtain ⟨p, hp⟩ := exists_correct M
  exact ⟨p, hp, h p hp⟩

/-! ## Step facts -/

/-- A step of a behavior is a `Next` step or a stutter. -/
private def Steps (σ : Nat → State P V) : Prop :=
  ∀ i, σ (i + 1) = σ i ∨ Next M T (σ i) (σ (i + 1))

omit [DecidableEq P] in
private theorem stable {σ : Nat → State P V} {R : State P V → Prop}
    (hR : ∀ i, R (σ i) → R (σ (i + 1))) {i j : Nat} (hij : i ≤ j) (h : R (σ i)) : R (σ j) := by
  induction hij with
  | refl => exact h
  | step _ ih => exact hR _ ih

private theorem now_mono {s s' : State P V} (hn : Next M T s s') : s.now ≤ s'.now := by
  rcases frameStep M T hn with ⟨-, rfl⟩ | hf
  · exact Nat.le_succ _
  · exact Nat.le_of_eq hf.1.1.symm

private theorem dueStable {s s' : State P V} (hn : Next M T s s') {r t : Nat}
    (h : DueQuorum M T r t s) : DueQuorum M T r t s' := by
  rcases frameStep M T hn with ⟨-, rfl⟩ | hf
  · exact h
  · obtain ⟨-, hsub, hst, -⟩ := hf.1
    refine M.largeAnyIn_mono (E := DueBefore T s s.sent t) (E' := DueBefore T s' s'.sent t)
      (fun m hm' => ⟨hsub hm'.1, ?_⟩) h
    have : DeliveryDeadline T s' m = DeliveryDeadline T s m := by
      simp only [DeliveryDeadline, hst m hm'.1]
    have := hm'.2
    omega

private theorem enteredByStable {s s' : State P V} (hn : Next M T s s') {r c : Nat}
    (h : EnteredBy M r c s) : EnteredBy M r c s' := by
  rcases frameStep M T hn with ⟨-, rfl⟩ | hf
  · exact h
  · intro q hq
    obtain ⟨hle, hent, -, -⟩ := hf.2 q hq
    rcases h q hq with h1 | ⟨h1, h2⟩
    · exact Or.inl (by omega)
    · by_cases heq : s.round q = s'.round q
      · right
        refine ⟨by omega, ?_⟩
        have := (hent heq.symm).1
        rw [h1] at this
        rw [this]
        exact h2
      · exact Or.inl (by omega)

private theorem stable_step {σ : Nat → State P V} {R : State P V → Prop} (hs : Steps M T σ)
    (hR : ∀ s s', Next M T s s' → R s → R s') {i j : Nat} (hij : i ≤ j) (h : R (σ i)) :
    R (σ j) :=
  stable (fun i hi => (hs i).elim (fun e => by rw [e]; exact hi) (fun hn => hR _ _ hn hi)) hij h

/-! ## The temporal proof -/

/-- Steps 1 and 3: after the due time `t` and the timer of round `r`, each
correct process is above round `r`. -/
private theorem catchUpLeads {σ : Nat → State P V} (hs : Steps M T σ)
    (hcore : ∀ i, RCore M T (σ i)) (hclock : ∀ X : Nat, ∃ i, X ≤ (σ i).now)
    {i r t : Nat} (h : DueQuorum M T r t (σ i)) : ∃ j, i ≤ j ∧ AllAbove M r (σ j) := by
  obtain ⟨k, hk⟩ := hclock (t + T.TimeoutPrecommit r + 1)
  refine ⟨i + k, Nat.le_add_right _ _, catchUpState M T (hcore _) (t := t) ?_ ?_⟩
  · exact stable_step M T hs (fun s s' hn => dueStable M T hn) (Nat.le_add_right i k) h
  · exact stable_step M T hs (R := fun s => t + T.TimeoutPrecommit r + 1 ≤ s.now)
      (fun s s' hn h => Nat.le_trans h (now_mono M T hn)) (Nat.le_add_left k i) hk

/-- Step 2: after the entry time `c` and the bound of the step `propose`, each
correct process sent a precommit of round `r`, or a process is above round
`r`. -/
private theorem kLeads {σ : Nat → State P V} (hs : Steps M T σ)
    (hcore : ∀ i, RCore M T (σ i)) (hclock : ∀ X : Nat, ∃ i, X ≤ (σ i).now)
    {i r c : Nat} (h : EnteredBy M r c (σ i)) :
    ∃ j, i ≤ j ∧ (SomeAtLeast M (r + 1) (σ j) ∨ AllPrecommitted M r (σ j)) := by
  obtain ⟨k, hk⟩ := hclock (c + T.TimeoutPropose r + T.TimeoutPrecommit r + 1)
  refine ⟨i + k, Nat.le_add_right _ _, kDone M T (hcore _) (c := c) ?_ ?_⟩
  · exact stable_step M T hs (fun s s' hn => enteredByStable M T hn) (Nat.le_add_right i k) h
  · exact stable_step M T hs
      (R := fun s => c + T.TimeoutPropose r + T.TimeoutPrecommit r + 1 ≤ s.now)
      (fun s s' hn h => Nat.le_trans h (now_mono M T hn)) (Nat.le_add_left k i) hk

/-- A correct process in round `r` leads to a correct process in round
`r + 1`. -/
theorem roundStep {σ : Nat → State P V} (hs : Steps M T σ)
    (hcore : ∀ i, RCore M T (σ i)) (hclock : ∀ X : Nat, ∃ i, X ≤ (σ i).now)
    {i : Nat} (r : Nat) (h : SomeAtLeast M r (σ i)) :
    ∃ j, i ≤ j ∧ SomeAtLeast M (r + 1) (σ j) := by
  have h1 : ∃ j, i ≤ j ∧ (SomeAtLeast M (r + 1) (σ j) ∨ AllAtLeast M r (σ j)) := by
    cases r with
    | zero => exact ⟨i, Nat.le_refl _, Or.inr fun q _ => Nat.zero_le _⟩
    | succ r' =>
      rcases enterQuorum M T (hcore i) h with h' | ⟨t, ht⟩
      · exact ⟨i, Nat.le_refl _, Or.inl h'⟩
      · obtain ⟨j, hij, hj⟩ := catchUpLeads M T hs hcore hclock ht
        exact ⟨j, hij, Or.inr fun q hq => hj q hq⟩
  obtain ⟨j1, hj1, h2 | h2⟩ := h1
  · exact ⟨j1, hj1, h2⟩
  obtain ⟨c, hc⟩ := kStart M T (hcore j1) h2
  obtain ⟨j2, hj2, h3 | h3⟩ := kLeads M T hs hcore hclock hc
  · exact ⟨j2, Nat.le_trans hj1 hj2, h3⟩
  obtain ⟨t, ht⟩ := pcQuorum M T (hcore j2) h3
  obtain ⟨j3, hj3, h4⟩ := catchUpLeads M T hs hcore hclock ht
  exact ⟨j3, Nat.le_trans hj1 (Nat.le_trans hj2 hj3), aboveSome M h4⟩

/-- Each round has a correct process at or above it. -/
theorem roundsReach {σ : Nat → State P V} (hs : Steps M T σ)
    (hcore : ∀ i, RCore M T (σ i)) (hclock : ∀ X : Nat, ∃ i, X ≤ (σ i).now) (r : Nat) :
    ∃ i, SomeAtLeast M r (σ i) := by
  induction r with
  | zero =>
    obtain ⟨p, hp⟩ := exists_correct M
    exact ⟨0, p, hp, Nat.zero_le _⟩
  | succ r ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, -, hj⟩ := roundStep M T hs hcore hclock r hi
    exact ⟨j, hj⟩

/-! ## No round is skipped by all correct processes -/

omit [DecidableEq P] in
/-- An entry into round `s + k` gives an entry into round `s`. -/
theorem enteredDown {s : State P V} (ht : TermInv M T s) (k : Nat) :
    ∀ r, (∃ q, M.Correct q ∧ s.enteredAt q (r + k) ≠ OFF) → SomeEntered M r s := by
  induction k with
  | zero => exact fun r h => h
  | succ k ih =>
    intro r ⟨q, hq, hne⟩
    have h1 := ht.entryChain q (r + (k + 1)) hq (by omega) hne
    obtain ⟨q2, hq2, hne2, -⟩ := h1
    have : r + (k + 1) - 1 = r + k := by omega
    rw [this] at hne2
    exact ih r ⟨q2, hq2, hne2⟩

omit [DecidableEq P] in
theorem someEnteredState {s : State P V} (ht : TermInv M T s) {r : Nat}
    (h : SomeAtLeast M r s) : SomeEntered M r s := by
  obtain ⟨q, hq, hge⟩ := h
  refine enteredDown M T ht (s.round q - r) r ⟨q, hq, ?_⟩
  have : r + (s.round q - r) = s.round q := by omega
  rw [this]
  exact (ht.entryHistory q hq).1

/-- `EnteredReach`: while no correct process decides, a correct process enters
each round. -/
theorem enteredReach {σ : Nat → State P V} (hspec : Spec M T σ) (hcore : ∀ i, RCore M T (σ i))
    (hclock : ∀ X : Nat, ∃ i, X ≤ (σ i).now) (r : Nat) : ∃ i, SomeEntered M r (σ i) := by
  obtain ⟨i, hi⟩ := roundsReach M T (fun i => (hspec.2.1 i).symm) hcore hclock r
  exact ⟨i, someEnteredState M T (hcore i).1 hi⟩

end FastTendermintLean.Termination
