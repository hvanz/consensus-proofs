/-
Runs of `PartialSync` and the end of a time value (design, Sections 2.8 and 5.2,
item 1).

A run is an infinite sequence of states of the model with no forgery. It starts
in an initial state, and each state is the next state of the previous one. The
liveness claims are about these runs. Each reachable state has a next state,
because the step `deliver p ∅` of an honest process is always enabled. Thus each
finite sequence of steps with no forgery is a part of a run.

The clock `now` grows by 1 at most in each step, and only the step `tick` changes
it. For a time τ below the clock of a state, the run has a last state of the clock
value τ, and the next step is a `tick`. This state is a snapshot of τ. The guard
of `tick` holds in it, so it gives the facts about the deliveries and the steps
of the honest processes (design, Section 5.2, item 1). The time bounds of the
paper are state properties at a snapshot.

"C holds by time τ" is `Run.By`: C holds in each state of the run with τ < `now`
(design, Section 2.8).
-/
import Liveness.EntryInv

namespace SimplexLean.Liveness

open PartialSync

/-! ## Runs -/

/-- A run of `PartialSync` with no forgery: an initial state, a next state for
each state, and no state in which a forgery occurred. -/
structure Run (Process Tx : Type) [DecidableEq Process] [DecidableEq Tx] (T : Timing)
    (C : Config Process) where
  /-- The state with the index `i`. -/
  state : Nat → PartialSync.State Process Tx
  init : PartialSync.Init T C (state 0)
  step : ∀ i, PartialSync.Next T C (state i) (state (i + 1))
  noForgery : ∀ i, (state i).forged = false

variable {Process Tx : Type} [DecidableEq Process] [DecidableEq Tx] {T : Timing}
  {C : Config Process}

instance : CoeFun (Run Process Tx T C) (fun _ => Nat → PartialSync.State Process Tx) :=
  ⟨Run.state⟩

/-! ## The effect of a step on the clock and on the entry times -/

/-- The clock is the same after a step of `Async`. -/
theorem now_effect_step (T : Timing) (C : Config Process) (s : PartialSync.State Process Tx)
    (a : Async.Action Process Tx) : (effect T C (.step a) s).now = s.now := by
  cases a <;> rfl

/-- The step `tick` adds 1 to the clock and changes nothing else. -/
theorem now_effect_tick (T : Timing) (C : Config Process) (s : PartialSync.State Process Tx) :
    (effect T C .tick s).now = s.now + 1 := rfl

/-- A step changes the entry times in one way only: the step `nextIteration p`
records the entry time `now` of p into the iteration after its own. -/
theorem enteredAt_effect_step {s : PartialSync.State Process Tx} (a : Async.Action Process Tx)
    (q : Process) (h : Nat) :
    (effect T C (.step a) s).enteredAt q h = s.enteredAt q h
    ∨ (∃ c c', a = .nextIteration q c c' ∧ h = s.iteration q + 1
        ∧ (effect T C (.step a) s).enteredAt q h = some s.now) := by
  by_cases hn : ∃ p c c', a = .nextIteration p c c'
  · obtain ⟨p, c0, c0', rfl⟩ := hn
    by_cases hqp : q = p
    · subst hqp
      by_cases hh : h = s.iteration q + 1
      · subst hh
        refine Or.inr ⟨c0, c0', rfl, rfl, ?_⟩
        show Function.update s.enteredAt q
          (Function.update (s.enteredAt q) (s.iteration q + 1) (some s.now)) q
            (s.iteration q + 1) = some s.now
        rw [Function.update_self, Function.update_self]
      · refine Or.inl ?_
        show Function.update s.enteredAt q
          (Function.update (s.enteredAt q) (s.iteration q + 1) (some s.now)) q h = _
        rw [Function.update_self, Function.update_of_ne hh]
    · refine Or.inl ?_
      show Function.update s.enteredAt p
        (Function.update (s.enteredAt p) (s.iteration p + 1) (some s.now)) q h = _
      rw [Function.update_of_ne hqp]
  · have hn' : ∀ p c c', a ≠ .nextIteration p c c' := fun p c c' h => hn ⟨p, c, c', h⟩
    obtain ⟨_, _, hent⟩ := effect_step_frame (T := T) (C := C) (s := s) hn'
    exact Or.inl (by rw [hent])

/-- A step of `Async` keeps each entry time. -/
theorem entered_effect_step {s : PartialSync.State Process Tx} (hT : TimeInv T C s)
    (a : Async.Action Process Tx) {q : Process} {h e : Nat} (hq : s.enteredAt q h = some e) :
    (effect T C (.step a) s).enteredAt q h = some e := by
  rcases enteredAt_effect_step (T := T) (C := C) (s := s) a q h with h1 | ⟨c, c', _, hh, _⟩
  · rw [h1]
    exact hq
  · have := (hT.entered_le q h e hq).2.1
    omega

/-- A step of `Async` does not remove a pending transaction. -/
theorem pending_subset_effect_step {s : PartialSync.State Process Tx} (a : Async.Action Process Tx)
    (p : Process) {tx : Tx} (h : tx ∈ s.pending p) :
    tx ∈ (effect T C (.step a) s).pending p := by
  have := Async.pending_subset_effect (C := C) a s.toState p h
  cases a <;> exact this

/-! ## Monotone facts of a step -/

/-- The facts that a step keeps: the clock, the iterations, the views, the pool, the
send times of the messages of the pool, the entry times and the pending
transactions do not decrease. -/
structure Mono (s s' : PartialSync.State Process Tx) : Prop where
  now_le : s.now ≤ s'.now
  iter_le : ∀ p, s.iteration p ≤ s'.iteration p
  view_sub : ∀ p, s.view p ⊆ s'.view p
  sent_sub : s.sent ⊆ s'.sent
  sentTime_eq : ∀ m, m ∈ s.sent → s'.sentTime m = s.sentTime m
  entered : ∀ p h e, s.enteredAt p h = some e → s'.enteredAt p h = some e
  pending_sub : ∀ p tx, tx ∈ s.pending p → tx ∈ s'.pending p

omit [DecidableEq Process] [DecidableEq Tx] in
/-- Each state is `Mono` of itself. -/
theorem Mono.refl (s : PartialSync.State Process Tx) : Mono s s :=
  ⟨Nat.le_refl _, fun _ => Nat.le_refl _, fun _ => Set.subset.refl _, Set.subset.refl _,
    fun _ _ => rfl, fun _ _ _ h => h, fun _ _ h => h⟩

omit [DecidableEq Process] [DecidableEq Tx] in
/-- `Mono` is transitive. -/
theorem Mono.trans {s s' s'' : PartialSync.State Process Tx} (h1 : Mono s s') (h2 : Mono s' s'') :
    Mono s s'' :=
  ⟨Nat.le_trans h1.now_le h2.now_le, fun p => Nat.le_trans (h1.iter_le p) (h2.iter_le p),
    fun p _ hm => h2.view_sub p (h1.view_sub p hm),
    fun _ hm => h2.sent_sub (h1.sent_sub hm),
    fun m hm => by rw [h2.sentTime_eq m (h1.sent_sub hm), h1.sentTime_eq m hm],
    fun p h e he => h2.entered p h e (h1.entered p h e he),
    fun p tx hm => h2.pending_sub p tx (h1.pending_sub p tx hm)⟩

/-- A step of `PartialSync` from a state with the invariant `TimeInv` is `Mono`. -/
theorem Mono.next {s s' : PartialSync.State Process Tx} (hT : TimeInv T C s)
    (hn : PartialSync.NextNF T C s s') : Mono s s' := by
  obtain ⟨a, _, _, rfl⟩ := hn
  cases a with
  | tick =>
    exact ⟨Nat.le_succ _, fun _ => Nat.le_refl _, fun _ => Set.subset.refl _,
      Set.subset.refl _, fun _ _ => rfl, fun _ _ _ h => h, fun _ _ h => h⟩
  | step a' =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [now_effect_step]
      exact Nat.le_refl _
    · intro q
      have := Async.iteration_le_effect (C := C) a' s.toState q
      rw [← Refinement.PartialSyncToAsync.effect_step T C s a'] at this
      exact this
    · intro q
      have := Async.view_subset_effect (C := C) a' s.toState q
      rw [← Refinement.PartialSyncToAsync.effect_step T C s a'] at this
      exact this
    · exact sent_subset_effect_step a'
    · intro m hm
      exact sentTime_effect_step a' hm
    · intro p h e he
      exact entered_effect_step hT a' he
    · intro p tx h
      exact pending_subset_effect_step a' p h

/-! ## Entries by a time -/

/-- The process p entered the iteration h at a time e ≤ t, in the state s. -/
def EnteredBy (s : PartialSync.State Process Tx) (p : Process) (h t : Nat) : Prop :=
  ∃ e, s.enteredAt p h = some e ∧ e ≤ t

omit [DecidableEq Process] [DecidableEq Tx] in
/-- An entry by a time is an entry by a later time. -/
theorem EnteredBy.le {s : PartialSync.State Process Tx} {p : Process} {h t t' : Nat}
    (hs : EnteredBy s p h t) (ht : t ≤ t') : EnteredBy s p h t' := by
  obtain ⟨e, he, het⟩ := hs
  exact ⟨e, he, Nat.le_trans het ht⟩

omit [DecidableEq Process] [DecidableEq Tx] in
/-- A state `Mono` of a state with an entry has this entry. -/
theorem EnteredBy.mono {s s' : PartialSync.State Process Tx} {p : Process} {h t : Nat}
    (hm : Mono s s') (hs : EnteredBy s p h t) : EnteredBy s' p h t := by
  obtain ⟨e, he, het⟩ := hs
  exact ⟨e, hm.entered p h e he, het⟩

/-! ## The states of a run -/

namespace Run

variable (ρ : Run Process Tx T C)

/-- Each step of a run is a step with no forgery. -/
theorem stepNF (i : Nat) : PartialSync.NextNF T C (ρ i) (ρ (i + 1)) :=
  (PartialSync.nextNF_of_next T C (ρ.step i) (ρ.noForgery (i + 1))).1

/-- Each state of a run is reachable. -/
theorem reachable (i : Nat) : PartialSync.ReachableNF T C (ρ i) := by
  induction i with
  | zero => exact PartialSync.ReachableNF.init ρ.init
  | succ i ih =>
    obtain ⟨a, hl, he, hs⟩ := ρ.stepNF i
    show PartialSync.ReachableNF T C (ρ.state (i + 1))
    rw [hs]
    exact PartialSync.ReachableNF.step ih hl he

/-- Each state of a run has the invariant `TimeInv`. -/
theorem timeInv (i : Nat) : TimeInv T C (ρ i) := timeInv_of_reachable (ρ.reachable i)

/-- Each state of a run has the invariant `EntryInv`. -/
theorem entryInv (i : Nat) : EntryInv T C (ρ i) := entryInv_of_reachable (ρ.reachable i)

/-- Each step of a run is a step of `Async`, or a `tick`. -/
theorem step_cases (i : Nat) :
    (∃ a, Async.legal C a ∧ Async.enabledNF C a (ρ i).toState ∧ timeGuard (ρ i) a
      ∧ ρ (i + 1) = effect T C (.step a) (ρ i))
    ∨ (TickGuard T C (ρ i) ∧ ρ (i + 1) = effect T C .tick (ρ i)) := by
  obtain ⟨a, hl, he, hs⟩ := ρ.stepNF i
  cases a with
  | step a' => exact Or.inl ⟨a', hl, he.1, he.2, hs⟩
  | tick => exact Or.inr ⟨he, hs⟩

/-- The next state of a run is `Mono` of its state. -/
theorem mono_succ (i : Nat) : Mono (ρ i) (ρ (i + 1)) := Mono.next (ρ.timeInv i) (ρ.stepNF i)

/-- A later state of a run is `Mono` of an earlier one. -/
theorem mono {i j : Nat} (h : i ≤ j) : Mono (ρ i) (ρ j) := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this
    exact Mono.refl _
  | succ j ih =>
    by_cases hij : i ≤ j
    · exact (ih hij).trans (ρ.mono_succ j)
    · have : i = j + 1 := by omega
      subst this
      exact Mono.refl _

/-! ## The clock -/

/-- The clock is 0 in the first state. -/
theorem now_zero : (ρ 0).now = 0 := ρ.init.2.1

/-- The clock grows by 1 at most in each step. -/
theorem now_step (i : Nat) : (ρ i).now ≤ (ρ (i + 1)).now ∧ (ρ (i + 1)).now ≤ (ρ i).now + 1 := by
  rcases ρ.step_cases i with ⟨a, _, _, _, hs⟩ | ⟨_, hs⟩
  · rw [hs, now_effect_step]
    omega
  · rw [hs, now_effect_tick]
    omega

/-- The clock does not decrease. -/
theorem now_mono {i j : Nat} (h : i ≤ j) : (ρ i).now ≤ (ρ j).now := (ρ.mono h).now_le

/-! ## Snapshots -/

/-- The state `j` is a snapshot of the time τ when its clock is τ, and the clock of
the next state is more than τ. Thus `j` is the last state with the clock τ. -/
def IsSnap (τ j : Nat) : Prop := (ρ j).now = τ ∧ τ < (ρ (j + 1)).now

/-- A time below the clock of a state has a snapshot before this state. -/
theorem snap_exists {τ i : Nat} (h : τ < (ρ i).now) : ∃ j, j < i ∧ ρ.IsSnap τ j := by
  induction i with
  | zero =>
    rw [ρ.now_zero] at h
    omega
  | succ i ih =>
    by_cases hi : τ < (ρ i).now
    · obtain ⟨j, hj, hs⟩ := ih hi
      exact ⟨j, by omega, hs⟩
    · refine ⟨i, Nat.lt_succ_self i, ?_, h⟩
      have := (ρ.now_step i).2
      omega

variable {ρ}

/-- The step after a snapshot is a `tick`, and the guard of `tick` holds in the
snapshot. -/
theorem IsSnap.tick {τ j : Nat} (hs : ρ.IsSnap τ j) :
    TickGuard T C (ρ j) ∧ ρ (j + 1) = effect T C .tick (ρ j) := by
  rcases ρ.step_cases j with ⟨a, _, _, _, hs'⟩ | h
  · exfalso
    have := hs.2
    rw [hs', now_effect_step, hs.1] at this
    omega
  · exact h

/-- The clock of the state after a snapshot of τ is τ + 1. -/
theorem IsSnap.now_succ {τ j : Nat} (hs : ρ.IsSnap τ j) : (ρ (j + 1)).now = τ + 1 := by
  rw [hs.tick.2, now_effect_tick, hs.1]

/-- The entry times in the state after a snapshot are the entry times of the
snapshot. -/
theorem IsSnap.enteredAt_succ {τ j : Nat} (hs : ρ.IsSnap τ j) :
    (ρ (j + 1)).enteredAt = (ρ j).enteredAt := by
  rw [hs.tick.2]
  rfl

/-- A snapshot is before each state with a later clock. -/
theorem IsSnap.lt {τ j i : Nat} (hs : ρ.IsSnap τ j) (h : τ < (ρ i).now) : j < i := by
  by_cases hij : i ≤ j
  · have := ρ.now_mono hij
    have := hs.1
    omega
  · omega

/-- Snapshots of later times are later. -/
theorem IsSnap.le {τ τ' j j' : Nat} (hs : ρ.IsSnap τ j) (hs' : ρ.IsSnap τ' j') (h : τ ≤ τ') :
    j ≤ j' := by
  by_cases hj : j ≤ j'
  · exact hj
  · have h1 := ρ.now_mono (show j' + 1 ≤ j by omega)
    have h2 := hs'.2
    have h3 := hs.1
    omega

/-! ### The facts that the guard of `tick` gives -/

/-- A message of the pool is in the view of each honest process at the end of the
time of its deadline. -/
theorem IsSnap.delivered {τ j : Nat} (hs : ρ.IsSnap τ j) {q : Process} {m : Message Process Tx}
    (hq : C.Honest q) (hm : m ∈ (ρ j).sent)
    (hd : max T.gst ((ρ j).sentTime m + T.delta) ≤ τ) : m ∈ (ρ j).view q := by
  by_cases hv : m ∈ (ρ j).view q
  · exact hv
  · have := hs.tick.1.2 q hq m hm hv
    have h1 := hs.1
    unfold deadline at this
    omega

/-- No honest process can check a proposal of its iteration at the end of a
time. -/
theorem IsSnap.noCheck {τ j : Nat} (hs : ρ.IsSnap τ j) {p : Process} (hp : C.Honest p)
    (chain : List (Block Tx)) (S : Set (Vote Process Tx)) :
    ¬ Async.CheckProposalGuard C (ρ j).toState p
      (.propose (C.Leader ((ρ j).iteration p)) ((ρ j).iteration p) chain S) :=
  fun h => hs.tick.1.1 p hp (Or.inl ⟨chain, S, h⟩)

/-- No honest process can enter the next iteration at the end of a time. -/
theorem IsSnap.noNext {τ j : Nat} (hs : ρ.IsSnap τ j) {p : Process} (hp : C.Honest p)
    (c c' : List (Block Tx)) : ¬ Async.NextIterationGuard C (ρ j).toState p c c' :=
  fun h => hs.tick.1.1 p hp (Or.inr (Or.inr ⟨c, c', h⟩))

/-- The timer of an honest process fired at the end of a time, if its expiry time
is at most this time. -/
theorem IsSnap.timerFired {τ j : Nat} (hs : ρ.IsSnap τ j) {p : Process} (hp : C.Honest p)
    (he : (ρ j).timerExpiry p ≤ τ) : (ρ j).timerFired p = true := by
  cases hf : (ρ j).timerFired p with
  | true => rfl
  | false =>
    exfalso
    have := hs.1
    exact hs.tick.1.1 p hp (Or.inr (Or.inl ⟨hf, by omega⟩))

variable (ρ)

/-! ## Entry times and the end of a time -/

/-- A new entry time is the clock of the state before its step, and this step does
not change the clock. -/
theorem entered_new {i h e : Nat} {p : Process} (hn : (ρ i).enteredAt p h = none)
    (hs : (ρ (i + 1)).enteredAt p h = some e) : e = (ρ i).now ∧ (ρ (i + 1)).now = (ρ i).now := by
  rcases ρ.step_cases i with ⟨a, _, _, _, hs'⟩ | ⟨_, hs'⟩
  · rw [hs'] at hs ⊢
    rw [now_effect_step]
    rcases enteredAt_effect_step (T := T) (C := C) (s := ρ i) a p h with h1 | ⟨c, c', _, _, h2⟩
    · rw [h1, hn] at hs
      cases hs
    · rw [h2] at hs
      exact ⟨(Option.some.inj hs).symm, rfl⟩
  · rw [hs'] at hs
    have : (ρ i).enteredAt p h = some e := hs
    rw [hn] at this
    cases this

/-- An entry time that is at most τ is an entry time of the snapshot of τ. -/
theorem entered_snap {i h e τ j : Nat} {p : Process} (hi : (ρ i).enteredAt p h = some e) (he : e ≤ τ)
    (hs : ρ.IsSnap τ j) : (ρ j).enteredAt p h = some e := by
  induction i with
  | zero => exact (ρ.mono (Nat.zero_le j)).entered _ _ _ hi
  | succ i ih =>
    by_cases hij : i + 1 ≤ j
    · exact (ρ.mono hij).entered _ _ _ hi
    · have hji : j ≤ i := by omega
      cases hno : (ρ i).enteredAt p h with
      | some e' =>
        have h2 := (ρ.mono_succ i).entered p h e' hno
        rw [hi] at h2
        have h3 := Option.some.inj h2
        subst h3
        exact ih hno
      | none =>
        exfalso
        obtain ⟨h1, h2⟩ := ρ.entered_new hno hi
        rcases Nat.eq_or_lt_of_le hji with hji' | hji'
        · subst hji'
          have := hs.2
          have := hs.1
          omega
        · have h3 := ρ.now_mono (show j + 1 ≤ i by omega)
          have := hs.2
          omega

/-! ## Time bounds -/

/-- C holds by time τ: C holds in each state of the run with τ < `now`. -/
def By (τ : Nat) (P : PartialSync.State Process Tx → Prop) : Prop :=
  ∀ i, τ < (ρ i).now → P (ρ i)

/-- The paper form of "p entered h by time t": some state of the run has an entry time
e ≤ t of p into h. -/
def Entered (p : Process) (h t : Nat) : Prop := ∃ i, EnteredBy (ρ i) p h t

/-- The run is non-Zeno: for each time τ, the run has a state with τ < `now`. -/
def NonZeno : Prop := ∀ τ, ∃ i, τ < (ρ i).now

variable {ρ}

/-- A property that holds in the snapshot of τ, and that a later state keeps, holds by
time τ. -/
theorem by_of_snap {τ : Nat} {P : PartialSync.State Process Tx → Prop}
    (hP : ∀ s s', Mono s s' → P s → P s') (h : ∀ j, ρ.IsSnap τ j → P (ρ j)) : ρ.By τ P := by
  intro i hi
  obtain ⟨j, hji, hs⟩ := ρ.snap_exists hi
  exact hP _ _ (ρ.mono (Nat.le_of_lt hji)) (h j hs)

/-- If the run is non-Zeno, a property that holds by time τ holds in some state. -/
theorem eventually_of_by {τ : Nat} {P : PartialSync.State Process Tx → Prop}
    (hnz : ρ.NonZeno) (h : ρ.By τ P) : ∃ i, P (ρ i) := by
  obtain ⟨i, hi⟩ := hnz τ
  exact ⟨i, h i hi⟩

/-- A property that holds by time τ holds by each later time. -/
theorem By.le {τ τ' : Nat} {P : PartialSync.State Process Tx → Prop} (h : ρ.By τ P)
    (hτ : τ ≤ τ') : ρ.By τ' P :=
  fun i hi => h i (Nat.lt_of_le_of_lt hτ hi)

/-- The entry of a process by time t in the paper form is an entry by time t in the
form "by time t". -/
theorem by_of_entered {p : Process} {h t : Nat} (hp : ρ.Entered p h t) :
    ρ.By t (fun s => EnteredBy s p h t) := by
  obtain ⟨i0, e, he, het⟩ := hp
  intro i hi
  obtain ⟨j, hji, hs⟩ := ρ.snap_exists hi
  exact (EnteredBy.mono (ρ.mono (Nat.le_of_lt hji))) ⟨e, ρ.entered_snap he het hs, het⟩

/-- An entry by time t, in the form "by time t", is an entry of the snapshot of a time
τ ≥ t. -/
theorem enteredBy_of_by {p : Process} {h t τ j : Nat}
    (hb : ρ.By t (fun s => EnteredBy s p h t)) (htτ : t ≤ τ) (hs : ρ.IsSnap τ j) :
    EnteredBy (ρ j) p h t := by
  have h1 : t < (ρ (j + 1)).now := by
    have := hs.2
    omega
  obtain ⟨e, he, het⟩ := hb (j + 1) h1
  rw [hs.enteredAt_succ] at he
  exact ⟨e, he, het⟩

end Run

end SimplexLean.Liveness
