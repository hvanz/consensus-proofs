/-
Invariants of `PartialSync` about the clock, the send times, the timers and the
entry times (design, Section 5.2, item 1).

`TimeInv` holds the facts about time and about the entry times of the processes.
`EntryInv` holds the facts about the messages that a process sends when it enters
an iteration, and about the time of these messages. Both are state invariants of
`PartialSync`. Their proofs read the ghost field `enteredAt` and the stamps of
`PartialSync.effect`.
-/
import Liveness.AsyncInv
import Refinement.PartialSyncToAsync

namespace SimplexLean.Liveness

open PartialSync

variable {Process Tx : Type} [DecidableEq Process] [DecidableEq Tx] {T : Timing}
  {C : Config Process}

/-! ## The send times -/

omit [DecidableEq Process] [DecidableEq Tx] in
/-- A message that is in the pool keeps its send time. -/
theorem stamp_of_mem {s : PartialSync.State Process Tx} {m : Message Process Tx}
    (hm : m ∈ s.sent) : stamp s m = s.sentTime m := by
  unfold stamp
  simp [hm]

omit [DecidableEq Process] [DecidableEq Tx] in
/-- Each stamp is at most the clock, if each send time is at most the clock. -/
theorem stamp_le {s : PartialSync.State Process Tx}
    (hT : ∀ m, m ∈ s.sent → s.sentTime m ≤ s.now) (m : Message Process Tx) :
    stamp s m ≤ s.now := by
  unfold stamp
  by_cases hm : m ∈ s.sent
  · simp only [hm, ite_true]
    exact hT m hm
  · simp only [hm, ite_false]
    exact Nat.le_refl _

/-! ## The invariant of the clock and of the entry times -/

/-- The facts about the clock, the timers and the entry times:
1. each send time is at most the clock;
2. a timer that fired has expired;
3. the expiry of the timer of a process is 3Δ after its entry into its iteration;
4. each iteration is at least 1;
5. an entry is for an iteration h with 1 ≤ h, h at most the iteration of the process,
   and a time at most the clock;
6. a process has an entry for each iteration from 1 to its own;
7. the entry times do not decrease when the iteration increases. -/
structure TimeInv (T : Timing) (C : Config Process)
    (s : PartialSync.State Process Tx) : Prop where
  sentTime_le : ∀ m, m ∈ s.sent → s.sentTime m ≤ s.now
  fired_le : ∀ p, s.timerFired p = true → s.timerExpiry p ≤ s.now
  expiry : ∀ p, ∃ e, s.enteredAt p (s.iteration p) = some e
    ∧ s.timerExpiry p = e + 3 * T.timerDelta
  iter_pos : ∀ p, 1 ≤ s.iteration p
  entered_le : ∀ p h e, s.enteredAt p h = some e →
    1 ≤ h ∧ h ≤ s.iteration p ∧ e ≤ s.now
  entered_ex : ∀ p h, 1 ≤ h → h ≤ s.iteration p → ∃ e, s.enteredAt p h = some e
  entered_mono : ∀ p h h' e e', s.enteredAt p h = some e → s.enteredAt p h' = some e' →
    h ≤ h' → e ≤ e'

omit [DecidableEq Process] [DecidableEq Tx] in
/-- The initial state satisfies the invariant. -/
theorem TimeInv.init {s : PartialSync.State Process Tx} (hi : PartialSync.Init T C s) :
    TimeInv T C s := by
  obtain ⟨ha, hnow, hst, hexp, hent⟩ := hi
  have hit : ∀ p, s.iteration p = 1 := ha.1
  have h1 : ∀ p h e, s.enteredAt p h = some e → h = 1 ∧ e = 0 := by
    intro p h e he
    rw [hent p h] at he
    by_cases hh : h = 1
    · simp only [hh, ite_true] at he
      exact ⟨hh, (Option.some.inj he).symm⟩
    · simp only [hh, ite_false] at he
      cases he
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm
    rw [hst m hm, hnow]
    exact Nat.le_refl _
  · intro p hp
    rw [ha.2.1 p] at hp
    cases hp
  · intro p
    refine ⟨0, ?_, ?_⟩
    · rw [hent, hit]
      simp
    · rw [hexp]
      omega
  · intro p
    rw [hit]
    exact Nat.le_refl _
  · intro p h e he
    obtain ⟨rfl, rfl⟩ := h1 p h e he
    rw [hit, hnow]
    exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  · intro p h h1' h2
    rw [hit] at h2
    have : h = 1 := by omega
    subst this
    exact ⟨0, by rw [hent]; simp⟩
  · intro p h h' e e' he he' _
    obtain ⟨_, rfl⟩ := h1 p h e he
    obtain ⟨_, rfl⟩ := h1 p h' e' he'
    exact Nat.le_refl _

/-- The step `tick` keeps the invariant. -/
theorem TimeInv.tick {s : PartialSync.State Process Tx} (hI : TimeInv T C s) :
    TimeInv T C (effect T C .tick s) := by
  refine ⟨?_, ?_, hI.expiry, hI.iter_pos, ?_, hI.entered_ex, hI.entered_mono⟩
  · intro m hm
    exact Nat.le_trans (hI.sentTime_le m hm) (Nat.le_succ _)
  · intro p hp
    exact Nat.le_trans (hI.fired_le p hp) (Nat.le_succ _)
  · intro p h e he
    obtain ⟨h1, h2, h3⟩ := hI.entered_le p h e he
    exact ⟨h1, h2, Nat.le_trans h3 (Nat.le_succ _)⟩

/-- A step of `Async` other than `nextIteration` keeps the entry times, the expiry
of the timers and the clock. -/
theorem effect_step_frame {s : PartialSync.State Process Tx} {a : Async.Action Process Tx}
    (h : ∀ p c c', a ≠ .nextIteration p c c') :
    (effect T C (.step a) s).now = s.now
    ∧ (effect T C (.step a) s).timerExpiry = s.timerExpiry
    ∧ (effect T C (.step a) s).enteredAt = s.enteredAt := by
  cases a with
  | nextIteration p c c' => exact (h p c c' rfl).elim
  | _ => exact ⟨rfl, rfl, rfl⟩

/-- A step of `Async` other than `nextIteration` keeps the iterations. -/
theorem iteration_effect_of_ne {s : Async.State Process Tx} {a : Async.Action Process Tx}
    (h : ∀ p c c', a ≠ .nextIteration p c c') :
    (Async.effect C a s).iteration = s.iteration := by
  cases a with
  | checkProposal p m0 => rw [Async.effect_checkProposal]
  | fireTimer p => rw [Async.effect_fireTimer]
  | nextIteration p c c' => exact (h p c c' rfl).elim
  | deliver p => rfl
  | faultyStep p m c => rfl
  | input p tx => rfl

/-- The step `nextIteration` changes the iteration of its process only. -/
theorem iteration_effect_next {s : Async.State Process Tx} (p : Process)
    (c c' : List (Block Tx)) :
    (Async.effect C (.nextIteration p c c') s).iteration
      = Function.update s.iteration p (s.iteration p + 1) := by
  rw [Async.effect_nextIteration]

/-- The step `nextIteration` changes the flag of the timer of its process only. -/
theorem timerFired_effect_next {s : Async.State Process Tx} (p : Process)
    (c c' : List (Block Tx)) :
    (Async.effect C (.nextIteration p c c') s).timerFired
      = Function.update s.timerFired p false := by
  rw [Async.effect_nextIteration]

/-- A step of `Async` other than `fireTimer` and `nextIteration` keeps the flags of
the timers. -/
theorem timerFired_effect_of_ne {s : Async.State Process Tx} {a : Async.Action Process Tx}
    (h : ∀ p, a ≠ .fireTimer p) (h' : ∀ p c c', a ≠ .nextIteration p c c') :
    (Async.effect C a s).timerFired = s.timerFired := by
  cases a with
  | checkProposal p m0 => rw [Async.effect_checkProposal]
  | fireTimer p => exact (h p rfl).elim
  | nextIteration p c c' => exact (h' p c c' rfl).elim
  | deliver p => rfl
  | faultyStep p m c => rfl
  | input p tx => rfl

/-- The step `fireTimer` changes the flag of the timer of its process only. -/
theorem timerFired_effect_fire {s : Async.State Process Tx} (p : Process) :
    (Async.effect C (.fireTimer p) s).timerFired = Function.update s.timerFired p true := by
  rw [Async.effect_fireTimer]

/-- A step of `Async` keeps the pending transactions, except `input`. -/
theorem sent_subset_effect_step {s : PartialSync.State Process Tx}
    (a : Async.Action Process Tx) :
    s.sent ⊆ (effect T C (.step a) s).sent := by
  have := Async.sent_subset_effect (C := C) a s.toState
  cases a <;> exact this

/-- A step of `Async` does not change the send time of a message of the pool. -/
theorem sentTime_effect_step {s : PartialSync.State Process Tx} (a : Async.Action Process Tx)
    {m : Message Process Tx} (hm : m ∈ s.sent) :
    (effect T C (.step a) s).sentTime m = s.sentTime m := by
  rw [show (effect T C (.step a) s).sentTime = stamp s by cases a <;> rfl]
  exact stamp_of_mem hm

/-- Each step of `Async` keeps the invariant. -/
theorem TimeInv.step {s : PartialSync.State Process Tx} (hI : TimeInv T C s)
    {a : Async.Action Process Tx} (he : Async.enabledNF C a s.toState)
    (ht : timeGuard s a) : TimeInv T C (effect T C (.step a) s) := by
  by_cases hn : ∃ p c c', a = .nextIteration p c c'
  · obtain ⟨p, c0, c0', rfl⟩ := hn
    have hE : effect T C (.step (.nextIteration p c0 c0')) s =
        { toState := Async.effect C (.nextIteration p c0 c0') s.toState,
          now := s.now,
          sentTime := stamp s,
          timerExpiry := Function.update s.timerExpiry p (s.now + 3 * T.timerDelta),
          enteredAt := Function.update s.enteredAt p
            (Function.update (s.enteredAt p) (s.iteration p + 1) (some s.now)) } := rfl
    rw [hE]
    have hit := iteration_effect_next (C := C) (s := s.toState) p c0 c0'
    have hfl := timerFired_effect_next (C := C) (s := s.toState) p c0 c0'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro m _
      exact stamp_le hI.sentTime_le m
    · intro q hq
      have hq' : Function.update s.timerFired p false q = true := by
        have := congrFun hfl q
        exact this ▸ hq
      have hqp : q ≠ p := by
        rintro rfl
        rw [Function.update_self] at hq'
        cases hq'
      rw [Function.update_of_ne hqp] at hq'
      show Function.update s.timerExpiry p (s.now + 3 * T.timerDelta) q ≤ s.now
      rw [Function.update_of_ne hqp]
      exact hI.fired_le q hq'
    · intro q
      show ∃ e, Function.update s.enteredAt p
          (Function.update (s.enteredAt p) (s.iteration p + 1) (some s.now)) q
            ((Async.effect C (.nextIteration p c0 c0') s.toState).iteration q) = some e ∧ _
      rw [hit]
      by_cases hq : q = p
      · subst hq
        refine ⟨s.now, ?_, ?_⟩
        · simp
        · simp
      · obtain ⟨e, h1, h2⟩ := hI.expiry q
        refine ⟨e, ?_, ?_⟩
        · rw [Function.update_of_ne hq, Function.update_of_ne hq]
          exact h1
        · show Function.update s.timerExpiry p (s.now + 3 * T.timerDelta) q = _
          rw [Function.update_of_ne hq]
          exact h2
    · intro q
      show 1 ≤ (Async.effect C (.nextIteration p c0 c0') s.toState).iteration q
      rw [hit]
      by_cases hq : q = p
      · subst hq
        rw [Function.update_self]
        omega
      · rw [Function.update_of_ne hq]
        exact hI.iter_pos q
    · intro q h e hq
      have hq' : Function.update s.enteredAt p
          (Function.update (s.enteredAt p) (s.iteration p + 1) (some s.now)) q h = some e := hq
      show 1 ≤ h ∧ h ≤ (Async.effect C (.nextIteration p c0 c0') s.toState).iteration q
        ∧ e ≤ s.now
      rw [hit]
      by_cases hqp : q = p
      · subst hqp
        rw [Function.update_self] at hq'
        by_cases hh : h = s.iteration q + 1
        · subst hh
          rw [Function.update_self] at hq'
          have := Option.some.inj hq'
          rw [Function.update_self]
          omega
        · rw [Function.update_of_ne hh] at hq'
          obtain ⟨h1, h2, h3⟩ := hI.entered_le q h e hq'
          rw [Function.update_self]
          omega
      · rw [Function.update_of_ne hqp] at hq'
        obtain ⟨h1, h2, h3⟩ := hI.entered_le q h e hq'
        rw [Function.update_of_ne hqp]
        exact ⟨h1, h2, h3⟩
    · intro q h h1 h2
      have h2' : h ≤ Function.update s.iteration p (s.iteration p + 1) q := by
        have := h2
        change h ≤ (Async.effect C (.nextIteration p c0 c0') s.toState).iteration q at this
        rw [hit] at this
        exact this
      show ∃ e, Function.update s.enteredAt p
          (Function.update (s.enteredAt p) (s.iteration p + 1) (some s.now)) q h = some e
      by_cases hqp : q = p
      · subst hqp
        rw [Function.update_self] at h2' ⊢
        by_cases hh : h = s.iteration q + 1
        · subst hh
          exact ⟨s.now, by rw [Function.update_self]⟩
        · rw [Function.update_of_ne hh]
          exact hI.entered_ex q h h1 (by omega)
      · rw [Function.update_of_ne hqp] at h2' ⊢
        exact hI.entered_ex q h h1 h2'
    · intro q h h' e e' he he' hle
      have he1 : Function.update s.enteredAt p
          (Function.update (s.enteredAt p) (s.iteration p + 1) (some s.now)) q h = some e := he
      have he2 : Function.update s.enteredAt p
          (Function.update (s.enteredAt p) (s.iteration p + 1) (some s.now)) q h' = some e' := he'
      show e ≤ e'
      by_cases hqp : q = p
      · subst hqp
        rw [Function.update_self] at he1 he2
        by_cases hh : h = s.iteration q + 1
        · subst hh
          rw [Function.update_self] at he1
          have he1' := Option.some.inj he1
          by_cases hh' : h' = s.iteration q + 1
          · subst hh'
            rw [Function.update_self] at he2
            have := Option.some.inj he2
            omega
          · rw [Function.update_of_ne hh'] at he2
            obtain ⟨_, h4, _⟩ := hI.entered_le q h' e' he2
            omega
        · rw [Function.update_of_ne hh] at he1
          by_cases hh' : h' = s.iteration q + 1
          · subst hh'
            rw [Function.update_self] at he2
            have := Option.some.inj he2
            obtain ⟨_, _, h5⟩ := hI.entered_le q h e he1
            omega
          · rw [Function.update_of_ne hh'] at he2
            exact hI.entered_mono q h h' e e' he1 he2 hle
      · rw [Function.update_of_ne hqp] at he1 he2
        exact hI.entered_mono q h h' e e' he1 he2 hle
  · have hn' : ∀ p c c', a ≠ .nextIteration p c c' := fun p c c' h => hn ⟨p, c, c', h⟩
    obtain ⟨hnow, hexp, hent⟩ := effect_step_frame (T := T) (C := C) (s := s) hn'
    have hit := iteration_effect_of_ne (C := C) (s := s.toState) hn'
    have hI' : ∀ q, (effect T C (.step a) s).iteration q = s.iteration q := by
      intro q
      have := congrFun hit q
      rw [← Refinement.PartialSyncToAsync.effect_step T C s a] at this
      exact this
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro m _
      rw [hnow, show (effect T C (.step a) s).sentTime = stamp s by cases a <;> rfl]
      exact stamp_le hI.sentTime_le m
    · intro q hq
      rw [hnow, hexp]
      by_cases hf : ∃ p, a = .fireTimer p
      · obtain ⟨p, rfl⟩ := hf
        have hfl := timerFired_effect_fire (C := C) (s := s.toState) p
        have hq' : Function.update s.timerFired p true q = true := by
          have := congrFun hfl q
          rw [← Refinement.PartialSyncToAsync.effect_step T C s (.fireTimer p)] at this
          exact this ▸ hq
        by_cases hqp : q = p
        · subst hqp
          exact ht
        · rw [Function.update_of_ne hqp] at hq'
          exact hI.fired_le q hq'
      · have hf' : ∀ p, a ≠ .fireTimer p := fun p h => hf ⟨p, h⟩
        have hfl := timerFired_effect_of_ne (C := C) (s := s.toState) hf' hn'
        have hq' : s.timerFired q = true := by
          have := congrFun hfl q
          rw [← Refinement.PartialSyncToAsync.effect_step T C s a] at this
          exact this ▸ hq
        exact hI.fired_le q hq'
    · intro q
      obtain ⟨e, h1, h2⟩ := hI.expiry q
      refine ⟨e, ?_, ?_⟩
      · rw [hI' q, hent]
        exact h1
      · rw [hexp]
        exact h2
    · intro q
      rw [hI' q]
      exact hI.iter_pos q
    · intro q h e hq
      rw [hent] at hq
      obtain ⟨h1, h2, h3⟩ := hI.entered_le q h e hq
      rw [hI' q, hnow]
      exact ⟨h1, h2, h3⟩
    · intro q h h1 h2
      rw [hI' q] at h2
      rw [hent]
      exact hI.entered_ex q h h1 h2
    · intro q h h' e e' he he' hle
      rw [hent] at he he'
      exact hI.entered_mono q h h' e e' he he' hle

/-- Each reachable state satisfies the invariant. -/
theorem timeInv_of_reachable {s : PartialSync.State Process Tx}
    (hr : PartialSync.ReachableNF T C s) : TimeInv T C s := by
  induction hr with
  | init hi => exact TimeInv.init hi
  | @step s0 a _ _ he ih =>
    cases a with
    | tick => exact ih.tick
    | step a' => exact ih.step he.1 he.2

end SimplexLean.Liveness
