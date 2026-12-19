/-
The step lemmas of the proof of the progress of the clock.

1. Bounds. Each round of a correct process, and each round of a scheduled
   timer, is at most `now`.
2. The measure `Work`. At a fixed clock, no step adds an item of work, and
   each correct step removes an item.
3. The measure `Undelivered`. At a fixed clock, a step that is not a correct
   step adds no process, and `deliver q` removes `q`.
4. Quiescence. If no correct process can compute, an event depends on time.
5. The guards. Each guard of `CanCompute` enables a fair action, and a step
   of the network keeps the guard.
-/
import Termination.NonZenoInv

namespace FastTendermintLean.Termination

open FastTendermintLean.PartialSync

variable {P V : Type} [DecidableEq P] (M : Model P V) (T : Timing)

/-! ## Bounds -/

omit [DecidableEq P] in
/-- A correct process enters round `r` at the time `r` or later. -/
private theorem entryLateP {s : State P V} (h : TermInv M T s) :
    ∀ r, ∀ p, M.Correct p → s.enteredAt p r ≠ OFF → (r : Int) ≤ s.enteredAt p r := by
  intro r
  induction r with
  | zero =>
    intro p hp hne
    have := (h.tLocalTypeOK.2 p hp).2.2 0
    unfold OFF at *
    omega
  | succ r ih =>
    intro p hp hne
    obtain ⟨q, hq, hqne, hle⟩ := h.entryChain p (r + 1) hp (by omega) hne
    rw [Nat.add_sub_cancel] at hqne hle
    have h1 := ih q hq hqne
    have h2 : (1 : Int) ≤ (T.TimeoutPrecommit r : Int) := by
      have := T.t0PrecommitPos
      unfold Timing.TimeoutPrecommit
      omega
    push_cast
    omega

omit [DecidableEq P] in
/-- The round of a correct process is at most `now`. -/
theorem roundBound {s : State P V} (h : TermInv M T s) {q : P} (hq : M.Correct q) :
    s.round q ≤ s.now := by
  obtain ⟨hne, hall⟩ := h.entryHistory q hq
  have h1 := entryLateP M T h (s.round q) q hq hne
  have h2 := (hall (s.round q)).1 hne
  omega

omit [DecidableEq P] in
/-- A correct precommit of round `r` gives `r ≤ now`. -/
theorem precommitBound {s : State P V} (h : TermInv M T s) {q : P} {r : Nat} {x : Option V}
    (hq : M.Correct q) (hm : Msg.precommit q r x ∈ s.sent) : r ≤ s.now := by
  have hne := h.precommitEntered q r x hq hm
  have h1 := entryLateP M T h r q hq hne
  have h2 := ((h.entryHistory q hq).2 r).1 hne
  omega

omit [DecidableEq P] in
private theorem correct_pos : 0 < M.card M.Correct := by
  have := M.processesFacts
  have := M.faultBound
  have : M.card M.faulty ≤ M.f := M.faultBound
  omega

omit [DecidableEq P] in
/-- A large quorum of precommits of round `r` that were sent has a correct
sender, so `r ≤ now`. -/
theorem largeAnyBound {s : State P V} (h : TermInv M T s) {E : Set (Msg P V)}
    (hE : E ⊆ s.sent) {r : Nat} (hl : M.LargeAnyIn E r) : r ≤ s.now := by
  have h1 := M.largeHasCorrect (S := Model.AnySendersIn E r) hl
  have h2 := M.processesFacts
  have h3 : M.card M.faulty ≤ M.f := M.faultBound
  obtain ⟨q, ⟨x, hx⟩, hq⟩ := M.exists_of_card_pos
    (S := fun q => Model.AnySendersIn E r q ∧ M.Correct q) (by omega)
  exact precommitBound M T h hq (hE hx)

omit [DecidableEq P] in
/-- A small quorum of precommits of round `r` that were sent has a correct
sender, so `r ≤ now`. -/
theorem smallBound {s : State P V} (h : TermInv M T s) {E : Set (Msg P V)}
    (hE : E ⊆ s.sent) {r : Nat} {x : Option V} (hl : M.SmallIn E r x) : r ≤ s.now := by
  have h1 := M.smallHasCorrect (S := Model.SendersIn E r x) hl
  obtain ⟨q, hx, hq⟩ := M.exists_of_card_pos
    (S := fun q => Model.SendersIn E r x q ∧ M.Correct q) (by omega)
  exact precommitBound M T h hq (hE hx)

omit [DecidableEq P] in
/-- A timer of round `r` that is not `off` gives `r ≤ now`. -/
theorem pcBound {s : State P V} (h : TermInv M T s) {q : P} {r : Nat} (hq : M.Correct q)
    (hpc : s.pc q r ≠ .off) : r ≤ s.now :=
  largeAnyBound M T h (h.rcvdInSent q hq) (h.scheduledQuorum q r hq hpc)

/-! ## The measure Work -/

omit [DecidableEq P] in
/-- A predicate with a witness in `L` has a positive count. -/
private theorem count_pos_of_mem {α : Type} {L : List α} {S : α → Prop} {a : α} (ha : a ∈ L)
    (hs : S a) : 0 < count L S := by
  induction L with
  | nil => exact absurd ha (List.not_mem_nil)
  | cons b L ih =>
    rw [count_cons]
    cases List.mem_cons.mp ha with
    | inl h => subst h; simp [hs]
    | inr h => have := ih h; omega

omit [DecidableEq P] in
/-- A smaller predicate with a witness of the strict inclusion has a smaller
count. -/
private theorem count_lt_of_strict {α : Type} {L : List α} {S U : α → Prop}
    (h : ∀ a ∈ L, S a → U a) {a0 : α} (hm : a0 ∈ L) (hU : U a0) (hS : ¬ S a0) :
    count L S < count L U := by
  have h1 := count_split L U S
  have h2 : count L (fun a => U a ∧ S a) = count L S :=
    count_congr fun a ha => ⟨fun h' => h'.2, fun h' => ⟨h a ha h', h'⟩⟩
  have h3 : 0 < count L (fun a => U a ∧ ¬ S a) := count_pos_of_mem hm ⟨hU, hS⟩
  omega

/-- The items of work at the clock `c`: a process, a tag in `0..5` and a
round in `0..c`. -/
def WorkItems (c : Nat) : List (P × Nat × Nat) :=
  M.procs.flatMap fun q => (List.range 6).flatMap fun t =>
    (List.range (c + 1)).map fun r => (q, t, r)

omit [DecidableEq P] in
theorem mem_workItems {c : Nat} {q : P} {t r : Nat} :
    (q, t, r) ∈ WorkItems M c ↔ t < 6 ∧ r ≤ c := by
  simp only [WorkItems, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨q', -, t', ht, r', hr, rfl, rfl, rfl⟩
    exact ⟨ht, by omega⟩
  · rintro ⟨ht, hr⟩
    exact ⟨q, M.mem_procs q, t, ht, r, by omega, rfl, rfl, rfl⟩

/-- An item of work is live in `s`. The tags are 0 for the step `propose` of
round `r`, 1 for the proposal of round `r` (L15), 2 for a valid round below
`r` (L27, L33, L41, L49), 3 for the precommit timer of round `r` that is not
scheduled (L35), 4 for the precommit timer of round `r` that did not expire
(L46), and 5 for the propose timer that is live at the clock `c` (L42). -/
def WorkLive (c : Nat) (s : State P V) : P × Nat × Nat → Prop
  | (q, 0, r) => M.Correct q ∧ (s.round q < r ∨ (s.round q = r ∧ s.step q = .propose))
  | (q, 1, r) => M.Correct q
      ∧ (s.round q < r ∨ (s.round q = r ∧ ¬ ProposedAmong (s.rcvd q) q r))
  | (q, 2, r) => M.Correct q ∧ (s.valid q).round < (r : Int)
  | (q, 3, r) => M.Correct q ∧ s.pc q r = .off
  | (q, 4, r) => M.Correct q ∧ s.pc q r ≠ .done
  | (q, 5, r) => M.Correct q ∧ r = 0 ∧ s.proposeTimer q ≠ OFF ∧ s.proposeTimer q ≤ (c : Int)
  | _ => False

/-- The number of live items of work at the clock `c`. -/
noncomputable def Work (c : Nat) (s : State P V) : Nat :=
  count (WorkItems M c) (WorkLive M c s)

/-- A step that adds no item of work at the clock `c`. -/
def MonoFacts (c : Nat) (s s' : State P V) : Prop :=
  ∀ q, M.Correct q →
    s.round q ≤ s'.round q
    ∧ (s'.round q = s.round q → s'.step q = .propose → s.step q = .propose)
    ∧ s.rcvd q ⊆ s'.rcvd q
    ∧ (s.valid q).round ≤ (s'.valid q).round
    ∧ (∀ r, s'.pc q r = .off → s.pc q r = .off)
    ∧ (∀ r, s'.pc q r ≠ .done → s.pc q r ≠ .done)
    ∧ (s'.proposeTimer q ≠ OFF → s'.proposeTimer q ≤ (c : Int) →
        s.proposeTimer q ≠ OFF ∧ s.proposeTimer q ≤ (c : Int))

omit [DecidableEq P] in
theorem workLive_mono {c : Nat} {s s' : State P V} (hm : MonoFacts M c s s') :
    ∀ a, WorkLive M c s' a → WorkLive M c s a := by
  rintro ⟨q, t, r⟩ h
  rcases t with _ | _ | _ | _ | _ | _ | t
  · obtain ⟨hq, h⟩ := h
    obtain ⟨h1, h2, -⟩ := hm q hq
    refine ⟨hq, ?_⟩
    rcases h with h | ⟨h, h'⟩
    · exact Or.inl (by omega)
    · by_cases he : s.round q = s'.round q
      · exact Or.inr ⟨by omega, h2 he.symm h'⟩
      · exact Or.inl (by omega)
  · obtain ⟨hq, h⟩ := h
    obtain ⟨h1, -, h3, -⟩ := hm q hq
    refine ⟨hq, ?_⟩
    rcases h with h | ⟨h, h'⟩
    · exact Or.inl (by omega)
    · by_cases he : s.round q = s'.round q
      · exact Or.inr ⟨by omega, fun ⟨v, vr, hv⟩ => h' ⟨v, vr, h3 hv⟩⟩
      · exact Or.inl (by omega)
  · obtain ⟨hq, h⟩ := h
    obtain ⟨-, -, -, h4, -⟩ := hm q hq
    exact ⟨hq, by omega⟩
  · obtain ⟨hq, h⟩ := h
    exact ⟨hq, (hm q hq).2.2.2.2.1 r h⟩
  · obtain ⟨hq, h⟩ := h
    exact ⟨hq, (hm q hq).2.2.2.2.2.1 r h⟩
  · obtain ⟨hq, h0, h1, h2⟩ := h
    exact ⟨hq, h0, (hm q hq).2.2.2.2.2.2 h1 h2⟩
  · exact h.elim

omit [DecidableEq P] in
theorem work_le {c : Nat} {s s' : State P V} (hm : MonoFacts M c s s') :
    Work M c s' ≤ Work M c s :=
  count_mono fun a _ h => workLive_mono M hm a h

omit [DecidableEq P] in
/-- A step that keeps `MonoFacts` and removes an item of work lowers `Work`. -/
theorem work_lt {c : Nat} {s s' : State P V} (hm : MonoFacts M c s s') {q : P} {t r : Nat}
    (hmem : t < 6 ∧ r ≤ c) (hl : WorkLive M c s (q, t, r)) (hn : ¬ WorkLive M c s' (q, t, r)) :
    Work M c s' < Work M c s :=
  count_lt_of_strict (fun a _ h => workLive_mono M hm a h) ((mem_workItems M).2 hmem) hl hn

/-! ## Correct steps remove an item of work -/

/-- The correct actions: not a faulty step, not `deliver` and not `tick`. -/
def IsCorrectAction : Action P V → Prop
  | .tFaultyStep _ _ _ => False
  | .deliver _ => False
  | .tick => False
  | _ => True

theorem mem_update_self_union {f : P → Set (Msg P V)} {p : P} {X : Set (Msg P V)}
    {m : Msg P V} (hm : m ∈ X) : m ∈ Function.update f p (f p ∪ X) p := by
  rw [Function.update_self]
  exact Or.inr hm

/-- L5 and L11 to L15. -/
private theorem workTPropose {s : State P V} (hi : TermInv M T s) {p : P} {v : V}
    (ha : enabled M T (.tPropose p v) s) :
    Work M s.now (effect M T (.tPropose p v) s) < Work M s.now s := by
  obtain ⟨hp, hnp, -⟩ := ha
  have hm : MonoFacts M s.now s (effect M T (.tPropose p v) s) := fun q hq =>
    ⟨Nat.le_refl _, fun _ h => h, fun m hm => mem_update_union hm, Int.le_refl _,
      fun r h => h, fun r h => h, fun h1 h2 => ⟨h1, h2⟩⟩
  refine work_lt M hm (q := p) (t := 1) (r := s.round p) ⟨by omega, roundBound M T hi hp⟩
    ⟨hp, Or.inr ⟨rfl, hnp⟩⟩ ?_
  rintro ⟨-, h | ⟨-, h⟩⟩
  · exact Nat.lt_irrefl _ h
  · exact h ⟨v, (s.valid p).round, mem_update_self_union rfl⟩

/-- L39 to L41. -/
private theorem workTWaitForValidStep {s : State P V} (hi : TermInv M T s) {p : P} {r : Nat}
    {v : V} (ha : enabled M T (.tWaitForValidStep p r v) s) :
    Work M s.now (effect M T (.tWaitForValidStep p r v) s) < Work M s.now s := by
  obtain ⟨hp, -, -, -, -, -, hr, hrv, -⟩ := ha
  have hm : MonoFacts M s.now s (effect M T (.tWaitForValidStep p r v) s) := by
    intro q hq
    refine ⟨Nat.le_refl _, fun _ h => h, fun m hm => hm, ?_, fun r h => h, fun r h => h,
      fun h1 h2 => ⟨h1, h2⟩⟩
    show (s.valid q).round ≤ (Function.update s.valid p ⟨r, some v⟩ q).round
    by_cases hqp : q = p
    · subst hqp; simp only [Function.update_self]; omega
    · rw [Function.update_of_ne hqp]; omega
  refine work_lt M hm (q := p) (t := 2) (r := r)
    ⟨by omega, Nat.le_trans (Nat.le_of_lt hr) (roundBound M T hi hp)⟩ ⟨hp, hrv⟩ ?_
  rintro ⟨-, h⟩
  change (Function.update s.valid p ⟨r, some v⟩ p).round < (r : Int) at h
  simp only [Function.update_self] at h
  omega

/-- L18 to L31: a step of `p` that sets its step to `precommit`. -/
private theorem workPrecommit {s s' : State P V} (hi : TermInv M T s) {p : P}
    (hp : M.Correct p) (hst : s.step p = .propose) (hround : s'.round = s.round)
    (hstep : s'.step = Function.update s.step p .precommit)
    (hrcvd : ∀ q, s.rcvd q ⊆ s'.rcvd q) (hvalid : ∀ q, (s.valid q).round ≤ (s'.valid q).round)
    (hpc : s'.pc = s.pc) (hpt : s'.proposeTimer = s.proposeTimer) :
    Work M s.now s' < Work M s.now s := by
  have hm : MonoFacts M s.now s s' := by
    intro q hq
    refine ⟨by rw [hround]; exact Nat.le_refl _, fun _ h => ?_, hrcvd q, hvalid q,
      fun r h => by rw [hpc] at h; exact h, fun r h => by rw [hpc] at h; exact h,
      fun h1 h2 => by rw [hpt] at h1 h2; exact ⟨h1, h2⟩⟩
    rw [hstep] at h
    by_cases hqp : q = p
    · subst hqp; simp at h
    · rwa [Function.update_of_ne hqp] at h
  refine work_lt M hm (q := p) (t := 0) (r := s.round p) ⟨by omega, roundBound M T hi hp⟩
    ⟨hp, Or.inr ⟨rfl, hst⟩⟩ ?_
  rintro ⟨-, h | ⟨-, h⟩⟩
  · rw [hround] at h; exact Nat.lt_irrefl _ h
  · rw [hstep] at h; simp at h

/-- L18 to L23. -/
private theorem workTFreshProposal {s : State P V} (hi : TermInv M T s) {p : P} {v : V}
    (ha : enabled M T (.tFreshProposal p v) s) :
    Work M s.now (effect M T (.tFreshProposal p v) s) < Work M s.now s := by
  obtain ⟨hp, hst, -⟩ := ha
  exact workPrecommit M T hi hp hst rfl rfl (fun q m hm => mem_update_union hm)
    (fun q => Int.le_refl _) rfl rfl

/-- L24 to L31. -/
private theorem workTReProposal {s : State P V} (hi : TermInv M T s) {p : P} {v : V} {vr : Nat}
    (ha : enabled M T (.tReProposal p v vr) s) :
    Work M s.now (effect M T (.tReProposal p v vr) s) < Work M s.now s := by
  obtain ⟨hp, hst, -, hvr, -⟩ := ha
  by_cases hca : Spec.ReAccepts s.toState p v vr
  · simp only [effect, hca, ↓reduceIte]
    refine workPrecommit M T hi hp hst rfl rfl (fun q m hm => mem_update_union hm) ?_ rfl rfl
    intro q
    show (s.valid q).round ≤ ((if (s.valid p).round ≤ (vr : Int) then
      Function.update s.valid p ⟨vr, some v⟩ else s.valid) q).round
    split
    · by_cases hqp : q = p
      · subst hqp; simp only [Function.update_self]; omega
      · rw [Function.update_of_ne hqp]; omega
    · omega
  · simp only [effect, hca, ↓reduceIte]
    exact workPrecommit M T hi hp hst rfl rfl (fun q m hm => mem_update_union hm)
      (fun q => Int.le_refl _) rfl rfl

/-- L32 and L33. -/
private theorem workTObservation {s : State P V} (hi : TermInv M T s) {p : P} {v : V}
    (ha : enabled M T (.tObservation p v) s) :
    Work M s.now (effect M T (.tObservation p v) s) < Work M s.now s := by
  obtain ⟨hp, hv, -⟩ := ha
  have hm : MonoFacts M s.now s (effect M T (.tObservation p v) s) := by
    intro q hq
    refine ⟨Nat.le_refl _, fun _ h => h, fun m hm => hm, ?_, fun r h => h, fun r h => h,
      fun h1 h2 => ⟨h1, h2⟩⟩
    show (s.valid q).round ≤ (Function.update s.valid p ⟨s.round p, some v⟩ q).round
    by_cases hqp : q = p
    · subst hqp; simp only [Function.update_self]; omega
    · rw [Function.update_of_ne hqp]; omega
  refine work_lt M hm (q := p) (t := 2) (r := s.round p) ⟨by omega, roundBound M T hi hp⟩
    ⟨hp, hv⟩ ?_
  rintro ⟨-, h⟩
  change (Function.update s.valid p ⟨s.round p, some v⟩ p).round < (s.round p : Int) at h
  simp only [Function.update_self] at h
  omega

/-- L34 and L35. -/
private theorem workTQuorumAny {s : State P V} (hi : TermInv M T s) {p : P} {r : Nat}
    (ha : enabled M T (.tQuorumAny p r) s) :
    Work M s.now (effect M T (.tQuorumAny p r) s) < Work M s.now s := by
  obtain ⟨hp, hoff, -, hl⟩ := ha
  have hm : MonoFacts M s.now s (effect M T (.tQuorumAny p r) s) := by
    intro q hq
    refine ⟨Nat.le_refl _, fun _ h => h, fun m hm => hm, Int.le_refl _, fun r' h => ?_,
      fun r' h => ?_, fun h1 h2 => ⟨h1, h2⟩⟩
    · change Async.setPc s.pc p r .on q r' = .off at h
      by_cases hc : Async.setPc s.pc p r .on q r' = s.pc q r'
      · exact hc ▸ h
      · obtain ⟨rfl, rfl⟩ := Async.setPc_other hc
        simp [Async.setPc] at h
    · change Async.setPc s.pc p r .on q r' ≠ .done at h
      by_cases hc : Async.setPc s.pc p r .on q r' = s.pc q r'
      · exact hc ▸ h
      · obtain ⟨rfl, rfl⟩ := Async.setPc_other hc
        rw [hoff]; decide
  have hr : r ≤ s.now :=
    largeAnyBound M T hi (hi.rcvdInSent p hp) ((largeAnyIn_precommitsOf M).mp hl)
  refine work_lt M hm (q := p) (t := 3) (r := r) ⟨by omega, hr⟩ ⟨hp, hoff⟩ ?_
  rintro ⟨-, h⟩
  change Async.setPc s.pc p r .on p r = .off at h
  simp [Async.setPc] at h

/-- L42 to L45. -/
private theorem workTOnTimeoutPropose {s : State P V} {p : P}
    (ha : enabled M T (.tOnTimeoutPropose p) s) :
    Work M s.now (effect M T (.tOnTimeoutPropose p) s) < Work M s.now s := by
  obtain ⟨hp, hne, hle⟩ := ha
  have key : ∀ s' : State P V, s'.round = s.round →
      (∀ q, s'.step q = .propose → s.step q = .propose) → (∀ q, s.rcvd q ⊆ s'.rcvd q) →
      s'.valid = s.valid → s'.pc = s.pc →
      s'.proposeTimer = Function.update s.proposeTimer p OFF →
      Work M s.now s' < Work M s.now s := by
    intro s' hround hstep hrcvd hvalid hpc hpt
    have hm : MonoFacts M s.now s s' := by
      intro q hq
      refine ⟨by rw [hround]; exact Nat.le_refl _, fun _ h => hstep q h, hrcvd q,
        by rw [hvalid]; exact Int.le_refl _, fun r h => by rw [hpc] at h; exact h,
        fun r h => by rw [hpc] at h; exact h, fun h1 h2 => ?_⟩
      rw [hpt] at h1 h2
      by_cases hqp : q = p
      · subst hqp; simp at h1
      · rw [Function.update_of_ne hqp] at h1 h2; exact ⟨h1, h2⟩
    refine work_lt M hm (q := p) (t := 5) (r := 0) ⟨by omega, Nat.zero_le _⟩
      ⟨hp, rfl, hne, hle⟩ ?_
    rintro ⟨-, -, h, -⟩
    rw [hpt] at h
    simp at h
  by_cases hst : s.step p = .propose
  · simp only [effect, hst, ↓reduceIte]
    refine key _ rfl (fun q h => ?_) (fun q m hm => mem_update_union hm) rfl rfl rfl
    change Function.update s.step p .precommit q = .propose at h
    by_cases hqp : q = p
    · subst hqp; simp at h
    · rwa [Function.update_of_ne hqp] at h
  · simp only [effect, hst, ↓reduceIte]
    exact key _ rfl (fun q h => h) (fun q m hm => hm) rfl rfl rfl

/-- A timer that `setPc` sets to `done`: the old timer is not `off` or `done`
only when it is a timer that `setPc` did not change. -/
private theorem setPc_done_facts {s : State P V} {p : P} {r : Nat} (hon : s.pc p r = .on) :
    (∀ q r', Async.setPc s.pc p r .done q r' = .off → s.pc q r' = .off)
    ∧ (∀ q r', Async.setPc s.pc p r .done q r' ≠ .done → s.pc q r' ≠ .done) := by
  refine ⟨fun q r' h => ?_, fun q r' h => ?_⟩
  · by_cases hc : Async.setPc s.pc p r .done q r' = s.pc q r'
    · exact hc ▸ h
    · obtain ⟨rfl, rfl⟩ := Async.setPc_other hc
      simp [Async.setPc] at h
  · by_cases hc : Async.setPc s.pc p r .done q r' = s.pc q r'
    · exact hc ▸ h
    · obtain ⟨rfl, rfl⟩ := Async.setPc_other hc
      simp [Async.setPc] at h

/-- L46 to L50. -/
private theorem workTOnTimeoutPrecommit {s : State P V} (hi : TermInv M T s) {p : P} {r : Nat}
    {w : Option V} (ha : enabled M T (.tOnTimeoutPrecommit p r w) s) :
    Work M s.now (effect M T (.tOnTimeoutPrecommit p r w) s) < Work M s.now s := by
  obtain ⟨hp, hon, -, hF⟩ := ha
  have hr : r ≤ s.now := pcBound M T hi hp (by rw [hon]; decide)
  have hlive : WorkLive M s.now s (p, 4, r) := ⟨hp, by rw [hon]; decide⟩
  obtain ⟨hs1, hs2⟩ := setPc_done_facts (s := s) hon
  by_cases ht : Async.TimeoutTest s.toAsync p r
  · simp only [effect, ht, ↓reduceIte, startRound]
    have hvalid : ∀ q, (s.valid q).round ≤ ((match w with
        | some v => Function.update s.valid p ⟨r, some v⟩
        | none => s.valid) q).round := by
      intro q
      cases w with
      | none => exact Int.le_refl _
      | some v =>
        have hl : Async.LearnsAtIn M (Async.PrecommitsOf (s.rcvd p) r) s.toAsync p r := by
          by_cases hl : Async.LearnsAtIn M (Async.PrecommitsOf (s.rcvd p) r) s.toAsync p r
          · exact hl
          · have := (hF.1 ht |>.2 hl); cases this
        have hg : (r : Int) > (s.valid p).round := hl.1
        show (s.valid q).round ≤ (Function.update s.valid p ⟨r, some v⟩ q).round
        by_cases hqp : q = p
        · subst hqp; simp only [Function.update_self]; omega
        · rw [Function.update_of_ne hqp]; omega
    have hm : MonoFacts M s.now s (startRound M T
        { s with
          valid := match w with
                   | some v => Function.update s.valid p ⟨r, some v⟩
                   | none => s.valid
          pc := Async.setPc s.pc p r .done } p (r + 1)) := by
      intro q hq
      refine ⟨?_, fun h1 h2 => ?_, fun m hm => hm, hvalid q, fun r' h => hs1 q r' h,
        fun r' h => hs2 q r' h, fun h1 h2 => ?_⟩
      · show s.round q ≤ Function.update s.round p (r + 1) q
        by_cases hqp : q = p
        · subst hqp; simp only [Function.update_self]; have := ht.1; omega
        · rw [Function.update_of_ne hqp]; omega
      · have h1 : Function.update s.round p (r + 1) q = s.round q := h1
        have h2 : Function.update s.step p .propose q = .propose := h2
        by_cases hqp : q = p
        · subst hqp; simp only [Function.update_self] at h1; have := ht.1; omega
        · rw [Function.update_of_ne hqp] at h2; exact h2
      · have h1 : Function.update s.proposeTimer p
            (if M.proposer (r + 1) = p then OFF else ((s.now + T.TimeoutPropose (r + 1) : Nat) : Int))
            q ≠ OFF := h1
        have h2 : Function.update s.proposeTimer p
            (if M.proposer (r + 1) = p then OFF else ((s.now + T.TimeoutPropose (r + 1) : Nat) : Int))
            q ≤ (s.now : Int) := h2
        by_cases hqp : q = p
        · subst hqp
          simp only [Function.update_self] at h1 h2
          have := T.t0ProposePos
          by_cases hpr : M.proposer (r + 1) = q
          · simp only [hpr, ↓reduceIte] at h1
            exact absurd rfl h1
          · simp only [hpr, ↓reduceIte] at h2
            unfold Timing.TimeoutPropose at h2
            omega
        · rw [Function.update_of_ne hqp] at h1 h2; exact ⟨h1, h2⟩
    refine work_lt M hm (q := p) (t := 4) (r := r) ⟨by omega, hr⟩ hlive ?_
    rintro ⟨-, h⟩
    exact h (by simp [Async.setPc])
  · simp only [effect, ht, ↓reduceIte]
    have hm : MonoFacts M s.now s { s with pc := Async.setPc s.pc p r .done } := fun q hq =>
      ⟨Nat.le_refl _, fun _ h => h, fun m hm => hm, Int.le_refl _, fun r' h => hs1 q r' h,
        fun r' h => hs2 q r' h, fun h1 h2 => ⟨h1, h2⟩⟩
    refine work_lt M hm (q := p) (t := 4) (r := r) ⟨by omega, hr⟩ hlive ?_
    rintro ⟨-, h⟩
    exact h (by simp [Async.setPc])

/-- A correct step at the clock `now` lowers `Work`. -/
theorem workCorrect {s : State P V} (hi : TermInv M T s) {a : Action P V} (hc : IsCorrectAction a)
    (ha : enabled M T a s) (hnd : NoDecision M (effect M T a s)) :
    Work M s.now (effect M T a s) < Work M s.now s := by
  cases a with
  | tPropose p v => exact workTPropose M T hi ha
  | tWaitForValidStep p r v => exact workTWaitForValidStep M T hi ha
  | tFreshProposal p v => exact workTFreshProposal M T hi ha
  | tReProposal p v vr => exact workTReProposal M T hi ha
  | tObservation p v => exact workTObservation M T hi ha
  | tQuorumAny p r => exact workTQuorumAny M T hi ha
  | tDecision p v =>
    have := hnd p ha.1
    simp [effect] at this
  | tOnTimeoutPropose p => exact workTOnTimeoutPropose M T ha
  | tOnTimeoutPrecommit p r w => exact workTOnTimeoutPrecommit M T hi ha
  | tFaultyStep p m c => exact hc.elim
  | deliver p => exact hc.elim
  | tick => exact hc.elim

/-! ## Steps of the network -/

/-- The facts of a step that is not a correct step and not a tick, and of a
stutter. The local variables stay the same, a received set only grows, and it
gets no message of its own process. A new message is from a faulty process, and
its send time is `now`. -/
structure NetFrame (s s' : State P V) : Prop where
  round : s'.round = s.round
  step : s'.step = s.step
  valid : s'.valid = s.valid
  decision : s'.decision = s.decision
  pc : s'.pc = s.pc
  proposeTimer : s'.proposeTimer = s.proposeTimer
  waitTimer : s'.waitTimer = s.waitTimer
  pcDeadline : s'.pcDeadline = s.pcDeadline
  now : s'.now = s.now
  rcvd : ∀ q, s.rcvd q ⊆ s'.rcvd q
  own : ∀ p, M.Correct p → ∀ x, x ∈ s'.rcvd p → x.sender = p → x ∈ s.rcvd p
  sent : ∀ x, x ∈ s'.sent → x ∈ s.sent ∨ (¬ M.Correct x.sender ∧ s'.sentTime x = s.now)
  sentTime : ∀ x, x ∈ s.sent → s'.sentTime x = s.sentTime x

omit [DecidableEq P] in
theorem netFrame_refl (s : State P V) : NetFrame M s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ hm => hm, fun _ _ _ hx _ => hx,
    fun _ hx => Or.inl hx, fun _ _ => rfl⟩

/-- The delivery of messages to a correct process. -/
theorem netFrame_deliver {s : State P V} (hi : TermInv M T s) (p : P) :
    NetFrame M s (effect M T (.deliver p) s) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun q m hm => ?_, fun q hq x hx hs => ?_,
    fun x hx => Or.inl hx, fun _ _ => rfl⟩
  · change m ∈ Function.update s.rcvd p (s.rcvd p ∪ Available s p) q
    rw [Function.update_apply]
    split
    · subst_vars; exact Or.inl hm
    · exact hm
  · change x ∈ Function.update s.rcvd p (s.rcvd p ∪ Available s p) q at hx
    by_cases hqp : q = p
    · subst hqp
      rw [Function.update_self] at hx
      rcases hx with hx | hx
      · exact hx
      · exact absurd (hi.ownSentRcvd _ x hq hx.1 hs) hx.2.1
    · rwa [Function.update_of_ne hqp] at hx

open Classical in
/-- The first receipt of the message of a faulty process. -/
theorem netFrame_faulty {s : State P V} {p : P} {m : Msg P V} {c : P}
    (ha : enabled M T (.tFaultyStep p m c) s) : NetFrame M s (effect M T (.tFaultyStep p m c) s) := by
  obtain ⟨hf, hs, -, hn, hc⟩ := ha
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun q x hx => ?_, fun q hq x hx hxs => ?_,
    fun x hx => ?_, fun x hx => ?_⟩
  · change x ∈ Function.update s.rcvd c (s.rcvd c ∪ {m}) q
    rw [Function.update_apply]
    split
    · subst_vars; exact Or.inl hx
    · exact hx
  · change x ∈ Function.update s.rcvd c (s.rcvd c ∪ {m}) q at hx
    by_cases hqc : q = c
    · subst hqc
      rw [Function.update_self] at hx
      rcases hx with hx | hx
      · exact hx
      · have hx : x = m := hx
        subst hx
        exact absurd (by rw [← hxs, hs]; exact hf) hq
    · rwa [Function.update_of_ne hqc] at hx
  · rcases (show x ∈ s.sent ∪ {m} from hx) with hx | hx
    · exact Or.inl hx
    · have hx : x = m := hx
      subst hx
      refine Or.inr ⟨fun h => h (hs ▸ hf), ?_⟩
      show (if x ∈ s.sent then s.sentTime x else s.now) = s.now
      simp [hn]
  · show (if x ∈ s.sent then s.sentTime x else s.now) = s.sentTime x
    simp [hx]

/-- A step from a state of the invariant is a correct step, a step of the
network, or a tick. -/
theorem next_cases {s s' : State P V} (hi : TermInv M T s) (hn : Next M T s s') :
    (∃ a : Action P V, IsCorrectAction a ∧ enabled M T a s ∧ s' = effect M T a s)
    ∨ NetFrame M s s' ∨ s'.now = s.now + 1 := by
  obtain ⟨a, ha, rfl⟩ := hn
  by_cases hc : IsCorrectAction a
  · exact Or.inl ⟨a, hc, ha, rfl⟩
  · right
    cases a with
    | tFaultyStep p m c => exact Or.inl (netFrame_faulty M T ha)
    | deliver p => exact Or.inl (netFrame_deliver M T hi p)
    | tick => exact Or.inr rfl
    | _ => exact absurd trivial hc

omit [DecidableEq P] in
/-- A step of the network adds no item of work. -/
theorem work_net {c : Nat} {s s' : State P V} (hf : NetFrame M s s') :
    Work M c s' ≤ Work M c s := by
  refine work_le M fun q hq => ⟨?_, fun _ h => ?_, hf.rcvd q, ?_, fun r h => ?_, fun r h => ?_,
    fun h1 h2 => ?_⟩
  · rw [hf.round]; exact Nat.le_refl _
  · rw [hf.step] at h; exact h
  · rw [hf.valid]; exact Int.le_refl _
  · rw [hf.pc] at h; exact h
  · rw [hf.pc] at h; exact h
  · rw [hf.proposeTimer] at h1 h2; exact ⟨h1, h2⟩

/-! ## The measure Undelivered -/

/-- A correct process `q` did not receive a message that became available
before the clock `c`, or a message from a correct sender. -/
def UndelP (c : Nat) (s : State P V) (q : P) : Prop :=
  M.Correct q ∧ ∃ m, m ∈ s.sent ∧ m ∉ s.rcvd q ∧ (s.sentTime m < c ∨ M.Correct m.sender)

omit [DecidableEq P] in
/-- A step of the network adds no process to `Undelivered`. A faulty message
becomes available at the clock `c`. -/
theorem undel_net {c : Nat} {s s' : State P V} (hf : NetFrame M s s') (hc : s.now = c) {q : P}
    (h : UndelP M c s' q) : UndelP M c s q := by
  obtain ⟨hq, m, hm, hn, hcond⟩ := h
  rcases hf.sent m hm with hold | ⟨hfaulty, ht⟩
  · refine ⟨hq, m, hold, fun h => hn (hf.rcvd q h), ?_⟩
    rw [hf.sentTime m hold] at hcond
    exact hcond
  · rcases hcond with h | h
    · omega
    · exact absurd h hfaulty

/-- The delivery to `q` removes `q` from `Undelivered`. -/
theorem undel_deliver {c : Nat} {s : State P V} (hi : TermInv M T s) (q : P) :
    ¬ UndelP M c (effect M T (.deliver q) s) q := by
  rintro ⟨-, m, hm, hn, -⟩
  apply hn
  show m ∈ Function.update s.rcvd q (s.rcvd q ∪ Available s q) q
  rw [Function.update_self]
  by_cases hr : m ∈ s.rcvd q
  · exact Or.inl hr
  · exact Or.inr ⟨hm, hr, hi.sentTimeBounded m hm⟩

omit [DecidableEq P] in
/-- A process in `Undelivered` has a message to receive. -/
theorem undel_available {c : Nat} {s : State P V} (hi : TermInv M T s) {q : P}
    (h : UndelP M c s q) : ∃ m, m ∈ Available s q := by
  obtain ⟨-, m, hm, hn, -⟩ := h
  exact ⟨m, hm, hn, hi.sentTimeBounded m hm⟩

/-- The delivery to a process in `Undelivered` is enabled. -/
theorem undel_famEnabled {c : Nat} {s : State P V} (hi : TermInv M T s) {q : P}
    (h : UndelP M c s q) : FamEnabled M T (.deliver q) s := by
  obtain ⟨m, hm⟩ := undel_available M T hi h
  refine ⟨.deliver q, rfl, ⟨h.1, m, hm⟩, fun heq => ?_⟩
  have h2 : m ∈ (effect M T (.deliver q) s).rcvd q := by
    show m ∈ Function.update s.rcvd q (s.rcvd q ∪ Available s q) q
    rw [Function.update_self]
    exact Or.inr hm
  rw [heq] at h2
  exact hm.2.1 h2

/-! ## The guards -/

/-- An enabled correct action changes the state. -/
theorem effect_ne {s : State P V} (hnd : NoDecision M s) {a : Action P V}
    (hc : IsCorrectAction a) (ha : enabled M T a s) : effect M T a s ≠ s := by
  intro h
  cases a with
  | tPropose p v =>
    have h2 : Msg.proposal p (s.round p) v (s.valid p).round ∈ (effect M T (.tPropose p v) s).rcvd p :=
      mem_update_self_union rfl
    rw [h] at h2
    exact ha.2.1 ⟨v, (s.valid p).round, h2⟩
  | tWaitForValidStep p r v =>
    have := congrArg (fun st : State P V => (st.valid p).round) h
    simp only [effect, Function.update_self] at this
    have := ha.2.2.2.2.2.2.2.1
    omega
  | tFreshProposal p v =>
    have := congrArg (fun st : State P V => st.step p) h
    simp only [effect, Function.update_self] at this
    rw [ha.2.1] at this
    cases this
  | tReProposal p v vr =>
    have := congrArg (fun st : State P V => st.step p) h
    by_cases hca : Spec.ReAccepts s.toState p v vr
    · simp only [effect, hca, ↓reduceIte, Function.update_self] at this
      rw [ha.2.1] at this
      cases this
    · simp only [effect, hca, ↓reduceIte, Function.update_self] at this
      rw [ha.2.1] at this
      cases this
  | tObservation p v =>
    have := congrArg (fun st : State P V => (st.valid p).round) h
    simp only [effect, Function.update_self] at this
    have := ha.2.1
    omega
  | tQuorumAny p r =>
    have := congrArg (fun st : State P V => st.pc p r) h
    simp only [effect, Async.setPc, Function.update_self] at this
    rw [ha.2.1] at this
    cases this
  | tDecision p v =>
    have := congrArg (fun st : State P V => st.decision p) h
    simp only [effect, Function.update_self] at this
    rw [hnd p ha.1] at this
    cases this
  | tOnTimeoutPropose p =>
    have := congrArg (fun st : State P V => st.proposeTimer p) h
    by_cases hst : s.step p = .propose
    · simp only [effect, hst, ↓reduceIte, broadcast, Function.update_self] at this
      exact ha.2.1 this.symm
    · simp only [effect, hst, ↓reduceIte, Function.update_self] at this
      exact ha.2.1 this.symm
  | tOnTimeoutPrecommit p r w =>
    have := congrArg (fun st : State P V => st.pc p r) h
    have hon := ha.2.1
    by_cases ht : Async.TimeoutTest s.toAsync p r
    · simp only [effect, ht, ↓reduceIte, startRound, Async.setPc, Function.update_self] at this
      rw [hon] at this
      cases this
    · simp only [effect, ht, ↓reduceIte, Async.setPc, Function.update_self] at this
      rw [hon] at this
      cases this
  | tFaultyStep p m c => exact hc.elim
  | deliver p => exact hc.elim
  | tick => exact hc.elim

omit [DecidableEq P] in
/-- The choice of `w` of L48 and L49 for the expiry of the timer of round `r`. -/
theorem timeoutW (s : State P V) (p : P) (r : Nat) :
    ∃ w : Option V,
      (Async.TimeoutTest s.toAsync p r →
        (Async.LearnsAtIn M (Async.PrecommitsOf (s.rcvd p) r) s.toAsync p r →
          ∃ v, w = some v ∧ M.SmallIn (Async.PrecommitsOf (s.rcvd p) r) r (some v))
        ∧ (¬ Async.LearnsAtIn M (Async.PrecommitsOf (s.rcvd p) r) s.toAsync p r → w = none))
      ∧ (¬ Async.TimeoutTest s.toAsync p r → w = none) := by
  by_cases h : Async.TimeoutTest s.toAsync p r
    ∧ Async.LearnsAtIn M (Async.PrecommitsOf (s.rcvd p) r) s.toAsync p r
  · obtain ⟨v, hv⟩ := h.2.2
    exact ⟨some v, fun _ => ⟨fun _ => ⟨v, rfl, hv⟩, fun hn => absurd h.2 hn⟩,
      fun hn => absurd h.1 hn⟩
  · exact ⟨none, fun ht => ⟨fun hl => absurd ⟨ht, hl⟩ h, fun _ => rfl⟩, fun _ => rfl⟩

omit [DecidableEq P] in
/-- A guard of `CanCompute` enables a correct action of `p`. -/
theorem enabled_of_canCompute {s : State P V} {p : P} (hp : M.Correct p)
    (hc : CanCompute M s p) :
    ∃ a f, familyOf a = some f ∧ f.agent = some p ∧ IsCorrectAction a ∧ enabled M T a s := by
  rcases hc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5, r, v, h6, h7, h8⟩ | ⟨h1, v, h2⟩
    | ⟨h1, v, vr, h2, h3, h4⟩ | ⟨h1, v, h2⟩ | ⟨r, h1, h2, h3⟩ | ⟨v, h1, h2, h3⟩ | ⟨h1, h2⟩
    | ⟨r, h1, h2⟩
  · by_cases hv : (s.valid p).value = none
    · obtain ⟨v, hvv⟩ := M.validNonEmpty
      exact ⟨.tPropose p v, .tPropose p, rfl, rfl, trivial,
        hp, h1, h2, h3, fun _ => hvv, fun w hw => by rw [hv] at hw; cases hw⟩
    · obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hv
      exact ⟨.tPropose p w, .tPropose p, rfl, rfl, trivial,
        hp, h1, h2, h3, fun h => absurd h hv, fun w' hw' => by rw [hw] at hw'; cases hw'; rfl⟩
  · exact ⟨.tWaitForValidStep p r v, .tWaitForValidStep p, rfl, rfl, trivial,
      hp, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · exact ⟨.tFreshProposal p v, .tFreshProposal p, rfl, rfl, trivial, hp, h1, h2⟩
  · exact ⟨.tReProposal p v vr, .tReProposal p, rfl, rfl, trivial, hp, h1, h2, h3, h4⟩
  · exact ⟨.tObservation p v, .tObservation p, rfl, rfl, trivial, hp, h1, h2⟩
  · exact ⟨.tQuorumAny p r, .tQuorumAny p r, rfl, rfl, trivial, hp, h1, h2, h3⟩
  · exact ⟨.tDecision p v, .tDecision p v, rfl, rfl, trivial, hp, h2, h3⟩
  · exact ⟨.tOnTimeoutPropose p, .tOnTimeoutPropose p, rfl, rfl, trivial, hp, h1, h2⟩
  · obtain ⟨w, hw⟩ := timeoutW M s p r
    exact ⟨.tOnTimeoutPrecommit p r w, .tOnTimeoutPrecommit p r, rfl, rfl, trivial, hp, h1, h2, hw⟩

omit [DecidableEq P] in
/-- A step of the network keeps an enabled correct action enabled, up to the
choice `w` of L48. -/
theorem enabled_stable {s s' : State P V} (hf : NetFrame M s s') {a : Action P V}
    (hc : IsCorrectAction a) (ha : enabled M T a s) :
    ∃ a', IsCorrectAction a' ∧ familyOf a' = familyOf a ∧ enabled M T a' s' := by
  cases a with
  | tPropose p v =>
    obtain ⟨hp, hnp, h1, h2, h3, h4⟩ := ha
    refine ⟨.tPropose p v, trivial, rfl, hp, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hf.round]
      rintro ⟨v', vr, hm⟩
      exact hnp ⟨v', vr, hf.own p hp _ hm rfl⟩
    · rw [hf.round]; exact h1
    · rw [hf.round, hf.valid, hf.waitTimer, hf.now]; exact h2
    · rw [hf.valid]; exact h3
    · rw [hf.valid]; exact h4
  | tWaitForValidStep p r v =>
    obtain ⟨hp, h1, h2, hnp, h3, h4, h5, h6, h7⟩ := ha
    refine ⟨.tWaitForValidStep p r v, trivial, rfl, hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hf.round]; exact h1
    · rw [hf.round]; exact h2
    · rw [hf.round]
      rintro ⟨v', vr, hm⟩
      exact hnp ⟨v', vr, hf.own p hp _ hm rfl⟩
    · rw [hf.now, hf.waitTimer]; exact h3
    · rw [hf.valid, hf.round]; exact h4
    · rw [hf.round]; exact h5
    · rw [hf.valid]; exact h6
    · exact M.smallIn_mono (hf.rcvd p) h7
  | tFreshProposal p v =>
    obtain ⟨hp, h1, h2⟩ := ha
    refine ⟨.tFreshProposal p v, trivial, rfl, hp, ?_, ?_⟩
    · rw [hf.step]; exact h1
    · rw [hf.round]; exact hf.rcvd p h2
  | tReProposal p v vr =>
    obtain ⟨hp, h1, h2, h3, h4⟩ := ha
    refine ⟨.tReProposal p v vr, trivial, rfl, hp, ?_, ?_, ?_, ?_⟩
    · rw [hf.step]; exact h1
    · rw [hf.round]; exact hf.rcvd p h2
    · rw [hf.round]; exact h3
    · exact M.smallIn_mono (hf.rcvd p) h4
  | tObservation p v =>
    obtain ⟨hp, h1, h2⟩ := ha
    refine ⟨.tObservation p v, trivial, rfl, hp, ?_, ?_⟩
    · rw [hf.round, hf.valid]; exact h1
    · rw [hf.round]; exact M.smallIn_mono (hf.rcvd p) h2
  | tQuorumAny p r =>
    obtain ⟨hp, h1, h2, h3⟩ := ha
    refine ⟨.tQuorumAny p r, trivial, rfl, hp, ?_, ?_, ?_⟩
    · rw [hf.pc]; exact h1
    · rw [hf.round]; exact h2
    · exact M.largeAnyIn_mono (fun m hm => (⟨hf.rcvd p hm.1, hm.2⟩ : m ∈ Async.PrecommitsOf (s'.rcvd p) r)) h3
  | tDecision p v =>
    obtain ⟨hp, ⟨r, h1⟩, ⟨rp, h2⟩⟩ := ha
    refine ⟨.tDecision p v, trivial, rfl, hp, ?_, ?_⟩
    · exact ⟨r, hf.rcvd p h1⟩
    · exact ⟨rp, M.largeIn_mono (hf.rcvd p) h2⟩
  | tOnTimeoutPropose p =>
    obtain ⟨hp, h1, h2⟩ := ha
    refine ⟨.tOnTimeoutPropose p, trivial, rfl, hp, ?_, ?_⟩
    · rw [hf.proposeTimer]; exact h1
    · rw [hf.proposeTimer, hf.now]; exact h2
  | tOnTimeoutPrecommit p r w =>
    obtain ⟨hp, h1, h2, -⟩ := ha
    obtain ⟨w', hw'⟩ := timeoutW M s' p r
    refine ⟨.tOnTimeoutPrecommit p r w', trivial, rfl, hp, ?_, ?_, hw'⟩
    · rw [hf.pc]; exact h1
    · rw [hf.now, hf.pcDeadline]; exact h2
  | tFaultyStep p m c => exact hc.elim
  | deliver p => exact hc.elim
  | tick => exact hc.elim

/-! ## Quiescence -/

omit [DecidableEq P] in
/-- If no correct process can compute, then an event depends on time: a
message is not delivered, or a timer that is set has not expired. The proof
assumes the opposite. Then each correct process is in the same round `R` and
in the step `precommit`. So `n - f` precommits of round `R` are available, and
L34 can fire for round `R`. -/
theorem quiescentUseful {s : State P V} (hi : TermInv M T s) (hc : ClockInv M s)
    (hnd : NoDecision M s) (hcc : ∀ p, M.Correct p → ¬ CanCompute M s p) : TickUseful M s := by
  refine Classical.byContradiction fun hnu => ?_
  have hrest : ∀ p, M.Correct p → ¬ ((s.proposeTimer p ≠ OFF ∧ (s.now : Int) < s.proposeTimer p)
      ∨ (s.waitTimer p ≠ OFF ∧ (s.now : Int) < s.waitTimer p)
      ∨ ∃ r, s.pc p r = .on ∧ s.now < s.pcDeadline p r) :=
    fun p hp h => hnu (Or.inr ⟨p, hp, h⟩)
  have hrcvd : ∀ q, M.Correct q → ∀ m, m ∈ s.sent → m ∈ s.rcvd q := by
    intro q hq m hm
    refine Classical.byContradiction fun hn => ?_
    exact hnu (Or.inl ⟨q, m, hq, hm, hn⟩)
  have hsub : ∀ q, M.Correct q → s.sent ⊆ s.rcvd q := fun q hq m hm => hrcvd q hq m hm
  have hpt : ∀ q, M.Correct q → s.proposeTimer q = OFF := by
    intro q hq
    refine Classical.byContradiction fun hne => ?_
    have hle : (s.now : Int) ≥ s.proposeTimer q := by
      refine Classical.byContradiction fun hlt => ?_
      exact hrest q hq (Or.inl ⟨hne, by omega⟩)
    exact hcc q hq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hne, hle⟩))))))))
  have hon : ∀ q, M.Correct q → ∀ r, s.pc q r ≠ .on := by
    intro q hq r hon
    have hle : s.now ≥ s.pcDeadline q r := by
      refine Classical.byContradiction fun hlt => ?_
      exact hrest q hq (Or.inr (Or.inr ⟨r, hon, by omega⟩))
    exact hcc q hq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨r, hon, hle⟩)))))))))
  have hwt : ∀ q, M.Correct q → (s.now : Int) ≥ s.waitTimer q := by
    intro q hq
    by_cases hoff : s.waitTimer q = OFF
    · rw [hoff]; unfold OFF; omega
    · refine Classical.byContradiction fun hlt => ?_
      exact hrest q hq (Or.inr (Or.inl ⟨hoff, by omega⟩))
  have hlarge : ∀ q, M.Correct q → ∀ r, s.round q ≤ r → ¬ M.LargeAnyIn s.sent r := by
    intro q hq r hr hl
    have hl' : M.LargeAnyIn (Async.PrecommitsOf (s.rcvd q) r) r :=
      (largeAnyIn_precommitsOf M).mpr (M.largeAnyIn_mono (hsub q hq) hl)
    cases hpcq : s.pc q r with
    | off => exact hcc q hq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hpcq, hr, hl'⟩))))))
    | on => exact hon q hq r hpcq
    | done =>
      rcases hi.pcDoneLeft q r hq hpcq with h | h
      · exact h (hnd q hq)
      · omega
  have hprev : ∀ q, M.Correct q → 0 < s.round q → M.LargeAnyIn s.sent (s.round q - 1) := by
    intro q hq hpos
    exact M.largeAnyIn_mono (hi.rcvdInSent q hq)
      (hi.scheduledQuorum q _ hq (hc.roundEnteredByTimer q hq hpos))
  have hrd : ∀ p q, M.Correct p → M.Correct q → s.round p ≤ s.round q := by
    intro p q hp hq
    by_cases h0 : s.round p = 0
    · omega
    · refine Classical.byContradiction fun hlt => ?_
      exact hlarge q hq (s.round p - 1) (by omega) (hprev p hp (by omega))
  obtain ⟨p0, hp0⟩ := M.exists_of_card_pos (S := M.Correct) (correct_pos M)
  have hall : ∀ q, M.Correct q → s.round q = s.round p0 := fun q hq =>
    Nat.le_antisymm (hrd q p0 hq hp0) (hrd p0 q hp0 hq)
  have hstep : ∀ q, M.Correct q → s.step q = .precommit := by
    intro q hq
    refine Classical.byContradiction fun hne => ?_
    have hst : s.step q = .propose := by
      cases h : s.step q
      · rfl
      · exact absurd h hne
    by_cases hpr : M.proposer (s.round q) = q
    · have hprop : ProposedAmong (s.rcvd q) q (s.round q) := by
        refine Classical.byContradiction fun hnp => ?_
        exact hcc q hq (Or.inl ⟨hnp, hpr, Or.inr (Or.inr (hwt q hq))⟩)
      obtain ⟨v, vr, hm⟩ := hprop
      have hmS := hi.rcvdInSent q hq hm
      have hwf : -1 ≤ vr := hi.sentFieldTypes _ hmS
      have hm' : ∀ vr, Msg.proposal q (s.round q) v vr ∈ s.rcvd q →
          Spec.ProposalFromProposer M (s.round q) v vr ∈ s.rcvd q := by
        intro vr h
        show Msg.proposal (M.proposer (s.round q)) (s.round q) v vr ∈ s.rcvd q
        rw [hpr]; exact h
      by_cases hvr : vr = -1
      · subst hvr
        exact hcc q hq (Or.inr (Or.inr (Or.inl ⟨hst, v, hm' _ hm⟩)))
      · obtain ⟨vr', rfl⟩ : ∃ n : Nat, vr = (n : Int) := ⟨vr.toNat, by omega⟩
        have hsm := hc.proposalBacked q (s.round q) v vr' hq hmS
        by_cases hlt : vr' < s.round q
        · exact hcc q hq (Or.inr (Or.inr (Or.inr (Or.inl ⟨hst, v, vr', hm' _ hm, hlt, hsm⟩))))
        · have hsc := M.smallHasCorrect (S := Model.SendersIn (s.rcvd q) vr' (some v)) hsm
          have hf := M.processesFacts
          obtain ⟨mc, hmc, hmcq⟩ := M.exists_of_card_pos
            (S := fun q' => Model.SendersIn (s.rcvd q) vr' (some v) q' ∧ M.Correct q')
            (by omega)
          have hmcS := hi.rcvdInSent q hq hmc
          have h1 : vr' ≤ s.round mc := hi.correctPrecommitRound mc vr' (some v) hmcq hmcS
          have h2 : s.round mc = s.round q := by rw [hall mc hmcq, hall q hq]
          have hvr' : vr' = s.round q := by omega
          obtain ⟨vr'', hmp, hlt''⟩ := hc.precommitHasProposal mc vr' v hmcq hmcS
          subst hvr'
          have hmp' : Msg.proposal q (s.round q) v vr'' ∈ s.sent := by
            have : Spec.ProposalFromProposer M (s.round q) v vr'' = Msg.proposal q (s.round q) v vr'' := by
              show Msg.proposal (M.proposer (s.round q)) (s.round q) v vr'' = _
              rw [hpr]
            rw [← this]; exact hmp
          have := (hc.proposalUnique q (s.round q) v _ v vr'' hq hmS hmp').2
          omega
    · exact absurd (hc.proposeStepTimer q hq hst hpr) (by rw [hpt q hq]; exact fun h => h rfl)
  have hcard : M.card M.Correct ≤ M.card (Model.AnySendersIn s.sent (s.round p0)) := by
    refine M.card_mono fun q hq => ?_
    obtain ⟨x, hx⟩ := hi.precommitStepSent q hq (hstep q hq)
    rw [hall q hq] at hx
    exact ⟨x, hx⟩
  have hf := M.processesFacts
  have hfb : M.card M.faulty ≤ M.f := M.faultBound
  exact hlarge p0 hp0 (s.round p0) (Nat.le_refl _) (by unfold Model.LargeAnyIn; omega)

omit [DecidableEq P] in
/-- A step of an action in the family of a correct action is a correct
action. -/
theorem isCorrect_of_family {a a0 : Action P V} {f : Family P V} (h0 : IsCorrectAction a0)
    (h1 : familyOf a0 = some f) (h : familyOf a = some f) : IsCorrectAction a := by
  have h2 : familyOf a0 = familyOf a := h1.trans h.symm
  cases a0 <;> cases a <;> first | trivial | exact h0.elim | (simp [familyOf] at h2)

/-- The clock does not go back. -/
theorem effect_now_ge (a : Action P V) (s : State P V) : s.now ≤ (effect M T a s).now := by
  cases a <;> simp only [effect, broadcast, startRound] <;> (try split) <;> (try split) <;>
    first | exact Nat.le_refl _ | exact Nat.le_succ _

/-- If no correct process can compute, and each correct process received each
message that became available before the clock, then `tick` is enabled. A
message that a faulty process sends at the clock gets a delivery deadline after
the clock, because `Delta > 0`. -/
theorem tick_famEnabled {s : State P V} (hi : TermInv M T s) (hc : ClockInv M s)
    (hnd : NoDecision M s) (hcc : ∀ p, M.Correct p → ¬ CanCompute M s p)
    (hun : ∀ q, ¬ UndelP M s.now s q) : FamEnabled M T .tick s := by
  refine ⟨.tick, rfl, ⟨quiescentUseful M T hi hc hnd hcc, hcc, ?_⟩, fun h => ?_⟩
  · rintro q m ⟨hq, hm, hn⟩
    have h1 : ¬ (s.sentTime m < s.now ∨ M.Correct m.sender) := fun h => hun q ⟨hq, m, hm, hn, h⟩
    have h2 := hi.sentTimeBounded m hm
    have h3 := T.deltaPos
    unfold DeliveryDeadline
    split <;> omega
  · have := congrArg State.now h
    change s.now + 1 = s.now at this
    omega

end FastTendermintLean.Termination
