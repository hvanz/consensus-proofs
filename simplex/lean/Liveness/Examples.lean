/-
A run of the `PartialSync` level in which the clock passes each time.

The instance has four processes, δ = 1, Δ = 2 and GST = 0. Process 3 is faulty,
and it is the leader of each iteration. Thus, no honest process proposes.

The run repeats a cycle of 18 steps. In cycle c, the clock goes from 6c to
6c + 6, and each honest process enters one new iteration. Process 3 takes no step.

The theorem `nonZeno_run` shows that the non-Zeno hypothesis of the ◇ forms of
Theorems 3, 4a and 5 can hold for n = 4 and δ = 1. Thus, this hypothesis alone does
not make these forms vacuous for these constants. The run has a faulty process and no
honest leader, so it does not meet the other hypotheses of these forms.
-/
import Liveness.Run

namespace SimplexLean.Liveness.Examples

open PartialSync

/-- The instance has four processes. -/
abbrev P := Fin 4

/-- The instance has two transactions. -/
abbrev Tx := Fin 2

/-- This definition is the configuration: four processes, the faulty process 3,
and process 3 as the leader of each iteration. -/
def C : Config P where
  processes := [0, 1, 2, 3]
  processesNodup := by decide
  faulty := [3]
  faultyNodup := by decide
  faultySub := by decide
  faultBound := by decide
  Leader := fun _ => 3

/-- This definition is the timing: δ = 1, Δ = 2 and GST = 0. -/
def Tm : Timing where
  delta := 1
  gst := 0
  timerDelta := 2
  deltaLt := by decide

@[simp] theorem C_processes : C.processes = [0, 1, 2, 3] := rfl
@[simp] theorem C_faulty : C.faulty = [3] := rfl
@[simp] theorem C_Leader (h : Nat) : C.Leader h = 3 := rfl
@[simp] theorem Tm_timerDelta : Tm.timerDelta = 2 := rfl

/-- The honest processes are 0, 1 and 2. -/
theorem honest_iff (q : P) : C.Honest q ↔ q.val < 3 := by
  unfold Config.Honest
  revert q
  decide

theorem ne_leader {p : P} (hp : p.val < 3) (k : Nat) : p ≠ C.Leader k := by
  intro e
  rw [C_Leader] at e
  subst e
  exact absurd hp (by decide)

/-- The honest processes form a quorum. -/
theorem quorum012 : C.IsQuorum [0, 1, 2] := by simp +decide [Config.IsQuorum]

theorem exists_mem_quorum {Q : List P} (hQ : C.IsQuorum Q) : ∃ q, q ∈ Q := by
  have := hQ.2.2
  have h4 : C.processes.length = 4 := rfl
  exact List.exists_mem_of_length_pos (by omega)

theorem mem012 {q : P} (h : q ∈ ([0, 1, 2] : List P)) : q.val < 3 := by
  revert q
  decide

/-- The process with the number n modulo 4. -/
abbrev proc (n : Nat) : P := ⟨n % 4, Nat.mod_lt _ (by decide)⟩

theorem proc_val {n : Nat} (h : n < 4) : (proc n).val = n := Nat.mod_eq_of_lt h

/-- The vote of q for the dummy block of height j. -/
abbrev dv (q : P) (j : Nat) : Message P Tx := .vote ⟨q, j, .dummy j⟩

/-- The chain with the genesis block and the dummy blocks of the heights 1 to k. -/
def dchain : Nat → List (Block Tx)
  | 0 => [.genesis]
  | k + 1 => dchain k ++ [.dummy (dchain k).length]

theorem dchain_length (k : Nat) : (dchain k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [dchain, ih]

/-- The dummy chain is notarized if its dummy blocks have notarizations. -/
theorem notarized_dchain {M : Set (Message P Tx)} {k : Nat}
    (h : ∀ j, 1 ≤ j → j ≤ k → HasNotarization C M j (.dummy j)) :
    NotarizedChain C M (dchain k) := by
  induction k with
  | zero =>
    refine ⟨by unfold IsBlockchain; decide, fun j hj h1 => ?_⟩
    simp [dchain] at hj
    omega
  | succ k ih =>
    have hn : HasNotarization C M (dchain k).length (.dummy (dchain k).length) := by
      rw [dchain_length]
      exact h (k + 1) (by omega) (Nat.le_refl _)
    exact NotarizedChain.append_dummy C (ih fun j h1 h2 => h j h1 (by omega)) hn

/-! ## Low messages -/

/-- A low message is not a proposal, and its votes have a height of n or less. -/
def Low (n : Nat) : Message P Tx → Prop
  | .propose .. => False
  | .vote v => v.h ≤ n
  | .finalize .. => True
  | .notarized _ _ S => ∀ v ∈ S, v.h ≤ n

theorem Low.mono {n m : Nat} (h : n ≤ m) : ∀ {x : Message P Tx}, Low n x → Low m x
  | .propose .., hx => hx
  | .vote _, hx => Nat.le_trans hx h
  | .finalize .., hx => hx
  | .notarized _ _ _, hx => fun v hv => Nat.le_trans (hx v hv) h

theorem low_expand {n : Nat} {M : Set (Message P Tx)} (h : ∀ m ∈ M, Low n m) :
    ∀ x ∈ expand M, Low n x := by
  rintro x (hx | ⟨m, hm, v, hv, rfl⟩)
  · exact h x hx
  · cases m with
    | propose _ _ _ _ => exact False.elim (h _ hm)
    | vote _ => exact absurd hv (Set.notMem_empty v)
    | finalize _ _ => exact absurd hv (Set.notMem_empty v)
    | notarized _ _ S => exact h _ hm v hv

/-- The pool and the views hold low messages only. -/
structure Inv (n : Nat) (s : Async.State P Tx) : Prop where
  sent : ∀ m ∈ s.sent, Low n m
  view : ∀ p, ∀ m ∈ s.view p, Low n m

theorem Inv.mono {n m : Nat} {s : Async.State P Tx} (hnm : n ≤ m) (h : Inv n s) : Inv m s :=
  ⟨fun x hx => (h.sent x hx).mono hnm, fun q x hx => (h.view q x hx).mono hnm⟩

/-- A step that adds the messages X to the pool and, with their votes, to the views. -/
theorem inv_step {n : Nat} {s s' : Async.State P Tx} {X : Set (Message P Tx)}
    (h : Inv n s) (hX : ∀ m ∈ X, Low n m) (hs : ∀ m ∈ s'.sent, m ∈ s.sent ∨ m ∈ X)
    (hv : ∀ q, ∀ m ∈ s'.view q, m ∈ s.view q ∨ m ∈ expand X) : Inv n s' :=
  ⟨fun m hm => (hs m hm).elim (h.sent m) (hX m),
    fun q m hm => (hv q m hm).elim (h.view q m) (low_expand hX m)⟩

theorem inv_fire {n m : Nat} {s : Async.State P Tx} (p : P) (hnm : n ≤ m)
    (hit : s.iteration p ≤ m) (h : Inv n s) : Inv m (Async.effect C (.fireTimer p) s) := by
  rw [Async.effect_fireTimer]
  refine inv_step (X := {Async.timerMsg s p}) (h.mono hnm) (fun x hx => ?_) (fun x hx => hx)
    (fun q x hx => Or.inl hx)
  obtain rfl := Set.mem_singleton_iff.1 hx
  exact hit

theorem inv_deliver {n : Nat} {s : Async.State P Tx} (p : P) (h : Inv n s) :
    Inv n (Async.effect C (.deliver p s.sent) s) :=
  inv_step (X := s.sent) h h.sent (fun _ hm => Or.inl hm)
    fun _ _ hx => (Async.mem_update_union (M := expand s.sent) hx).elim Or.inl
      (fun hx => Or.inr hx.2)

theorem inv_next {n : Nat} {s : Async.State P Tx} {p : P} (hp : p.val < 3)
    (c c' : List (Block Tx)) (h : Inv n s) :
    Inv n (Async.effect C (.nextIteration p c c') s) := by
  rw [Async.effect_nextIteration]
  refine inv_step (X := Async.nextMsgs C s p c c') h ?_ (fun x hx => hx) fun q x hx =>
    Or.inl hx
  rintro x (rfl | ⟨-, rfl⟩ | ⟨hl, -⟩)
  · exact fun v hv => h.view p _ hv.1
  · trivial
  · exact absurd hl (ne_leader hp _)

/-! ## The run -/

/-- The `Async` part of the initial state. L₁ is faulty, so the pool and the
views are empty. -/
def a0 : Async.State P Tx where
  iteration := fun _ => 1
  timerFired := fun _ => false
  checkedProposal := fun _ _ => false
  pending := fun _ => []
  view := fun _ => ∅
  sent := {m | C.Honest (C.Leader 1) ∧ m = initProposal C}
  forged := false

/-- This definition is the initial state. -/
def s0 : PartialSync.State P Tx where
  toState := a0
  now := 0
  sentTime := fun _ => 0
  timerExpiry := fun _ => 6
  enteredAt := fun _ h => if h = 1 then some 0 else none

theorem init_s0 : PartialSync.Init Tm C s0 :=
  ⟨⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩,
    rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- The invariant of the state with the index i. Let c = i / 18 and r = i % 18. -/
structure Good (i : Nat) (s : PartialSync.State P Tx) : Prop where
  /-- The clock is 6c + min r 6. -/
  now : s.now = 6 * (i / 18) + min (i % 18) 6
  /-- The honest process q is in iteration c + 1 before its step 10 + 2q, and in iteration
  c + 2 after it. -/
  iter : ∀ q : P, q.val < 3 → s.iteration q = (i + 7 - 2 * q.val) / 18 + 1
  /-- The timer of q is unfired before its step 6 + q and after its step 10 + 2q. -/
  fired : ∀ q : P, q.val < 3 → (i % 18 ≤ 6 + q.val ∨ 11 + 2 * q.val ≤ i % 18) →
    s.timerFired q = false
  /-- The timer of q expires at 6 times its iteration. -/
  expiry : ∀ q : P, q.val < 3 → s.timerExpiry q = 6 * s.iteration q
  /-- The pool and the views have no proposal, and no vote above the height (i + 11) / 18. -/
  low : Inv ((i + 11) / 18) s.toState
  /-- The pool holds the dummy votes of q up to the height c, and up to c + 1 from the
  step 7 + q. -/
  pool : ∀ q : P, q.val < 3 → ∀ j, 1 ≤ j → j ≤ (i + 11 - q.val) / 18 → dv q j ∈ s.sent
  /-- The view of q holds the pool when r ≤ 6, when r = 10 + 2q and when r > 15 + q. -/
  del : ∀ q : P, q.val < 3 → (i % 18 ≤ 6 ∨ i % 18 = 10 + 2 * q.val ∨ 15 + q.val < i % 18) →
    s.sent ⊆ s.view q

theorem good_init : Good 0 s0 where
  now := by show (0 : Nat) = _; omega
  iter := fun q hq => by have : s0.iteration q = 1 := rfl; omega
  fired := fun _ _ _ => rfl
  expiry := fun _ _ => rfl
  low := ⟨fun _ hm => absurd hm.1 (by simp [Config.Honest]),
    fun _ _ hm => hm.elim⟩
  pool := fun _ _ _ h1 h2 => by omega
  del := fun _ _ _ _ hm => absurd hm.1 (by simp [Config.Honest])

theorem tick_step {i : Nat} {s : PartialSync.State P Tx} (hr : i % 18 < 6) (h : Good i s) :
    TickGuard Tm C s ∧ Good (i + 1) (effect Tm C .tick s) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp hcs
    have hp3 := (honest_iff p).1 hp
    have hi1 := h.iter p hp3
    rcases hcs with ⟨chain, S, hm, -⟩ | ⟨-, he⟩ | ⟨c', c'', ⟨⟨-, hn⟩, hlen, -⟩⟩
    · exact h.low.view p _ hm
    · have := h.expiry p hp3
      have := h.now
      omega
    · obtain ⟨Q, hQ, hv⟩ := hn (s.iteration p) (by omega) (by omega)
      obtain ⟨q, hq⟩ := exists_mem_quorum hQ
      have : s.iteration p ≤ (i + 11) / 18 := h.low.view p _ (hv q hq)
      omega
  · intro q hq m hm hnm
    exact absurd (h.del q ((honest_iff q).1 hq) (Or.inl (by omega)) hm) hnm
  · show s.now + 1 = 6 * ((i + 1) / 18) + min ((i + 1) % 18) 6
    have := h.now
    omega
  · intro q hq
    have := h.iter q hq
    show s.iteration q = _
    omega
  · intro q hq hc
    exact h.fired q hq (by omega)
  · exact h.expiry
  · exact h.low.mono (by omega)
  · intro q hq j h1 h2
    exact h.pool q hq j h1 (by omega)
  · intro q hq hc
    exact h.del q hq (by omega)

theorem fire_step {i : Nat} {s : PartialSync.State P Tx} {p : P} (hp : p.val < 3)
    (hr : i % 18 = 6 + p.val) (h : Good i s) :
    enabledNF Tm C (.step (.fireTimer p)) s
    ∧ Good (i + 1) (effect Tm C (.step (.fireTimer p)) s) := by
  have hit := h.iter p hp
  refine ⟨⟨h.fired p hp (Or.inl (by omega)), ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := h.expiry p hp
    have := h.now
    show s.timerExpiry p ≤ s.now
    omega
  · show s.now = 6 * ((i + 1) / 18) + min ((i + 1) % 18) 6
    have := h.now
    omega
  · intro q hq
    have := h.iter q hq
    show s.iteration q = _
    omega
  · intro q hq hc
    have hne : q ≠ p := fun e => by subst e; omega
    show Function.update s.timerFired p true q = false
    rw [Function.update_of_ne hne]
    exact h.fired q hq (by omega)
  · exact h.expiry
  · exact inv_fire p (by omega) (by omega) h.low
  · intro q hq j h1 h2
    by_cases hj : j ≤ (i + 11 - q.val) / 18
    · exact sent_subset_effect_step (T := Tm) (C := C) (.fireTimer p) (h.pool q hq j h1 hj)
    · have hqp : q = p := Fin.ext (by omega)
      subst hqp
      refine Or.inr (Set.mem_singleton_iff.2 ?_)
      show dv q j = Message.vote ⟨q, s.iteration q, .dummy (s.iteration q)⟩
      have hj' : j = s.iteration q := by omega
      rw [hj']
  · intro q hq hc
    exfalso
    omega

theorem deliver_step {i : Nat} {s : PartialSync.State P Tx} {p : P} (hp : p.val < 3)
    (hr : i % 18 = 9 + 2 * p.val ∨ i % 18 = 15 + p.val) (h : Good i s) :
    Good (i + 1) (effect Tm C (.step (.deliver p s.sent)) s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show s.now = 6 * ((i + 1) / 18) + min ((i + 1) % 18) 6
    have := h.now
    omega
  · intro q hq
    have := h.iter q hq
    show s.iteration q = _
    omega
  · intro q hq hc
    exact h.fired q hq (by omega)
  · exact h.expiry
  · exact inv_deliver p (h.low.mono (by omega))
  · intro q hq j h1 h2
    exact h.pool q hq j h1 (by omega)
  · intro q hq hc
    by_cases hqp : q = p
    · subst hqp
      intro x hx
      show x ∈ Function.update s.view q (s.view q ∪ expand s.sent) q
      rw [Function.update_self]
      exact Or.inr (Or.inl hx)
    · have hne : q.val ≠ p.val := fun e => hqp (Fin.ext e)
      have hd := h.del q hq (by omega)
      intro x hx
      show x ∈ Function.update s.view p (s.view p ∪ expand s.sent) q
      rw [Function.update_of_ne hqp]
      exact hd hx

theorem next_step {i : Nat} {s : PartialSync.State P Tx} {p : P} (hp : p.val < 3)
    (hr : i % 18 = 10 + 2 * p.val) (h : Good i s) :
    enabledNF Tm C (.step (.nextIteration p (dchain (i / 18 + 1)) (dchain (i / 18 + 1)))) s
    ∧ Good (i + 1)
        (effect Tm C (.step (.nextIteration p (dchain (i / 18 + 1)) (dchain (i / 18 + 1)))) s) := by
  have hit := h.iter p hp
  have hiter : (effect Tm C (.step (.nextIteration p (dchain (i / 18 + 1))
      (dchain (i / 18 + 1)))) s).iteration
      = Function.update s.iteration p (s.iteration p + 1) :=
    iteration_effect_next (C := C) (s := s.toState) p _ _
  have hfired : (effect Tm C (.step (.nextIteration p (dchain (i / 18 + 1))
      (dchain (i / 18 + 1)))) s).timerFired = Function.update s.timerFired p false :=
    timerFired_effect_next (C := C) (s := s.toState) p _ _
  refine ⟨⟨⟨notarized_dchain fun j h1 h2 => ⟨[0, 1, 2], quorum012, fun q hq => ?_⟩, ?_,
    fun e => absurd e (ne_leader hp _)⟩, trivial⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hs : dv q j ∈ s.sent := h.pool q (mem012 hq) j h1 (by have := mem012 hq; omega)
    exact h.del p hp (Or.inr (Or.inl hr)) hs
  · show (dchain (i / 18 + 1)).length = s.iteration p + 1
    rw [dchain_length]
    omega
  · show s.now = 6 * ((i + 1) / 18) + min ((i + 1) % 18) 6
    have := h.now
    omega
  · intro q hq
    by_cases hqp : q = p
    · subst hqp
      rw [hiter, Function.update_self]
      omega
    · have hne : q.val ≠ p.val := fun e => hqp (Fin.ext e)
      have := h.iter q hq
      rw [hiter, Function.update_of_ne hqp]
      omega
  · intro q hq hc
    by_cases hqp : q = p
    · subst hqp
      rw [hfired, Function.update_self]
    · have hne : q.val ≠ p.val := fun e => hqp (Fin.ext e)
      rw [hfired, Function.update_of_ne hqp]
      exact h.fired q hq (by omega)
  · intro q hq
    by_cases hqp : q = p
    · subst hqp
      show Function.update s.timerExpiry q (s.now + 3 * Tm.timerDelta) q = _
      rw [hiter, Function.update_self, Function.update_self, Tm_timerDelta]
      have := h.now
      omega
    · show Function.update s.timerExpiry p (s.now + 3 * Tm.timerDelta) q = _
      rw [hiter, Function.update_of_ne hqp, Function.update_of_ne hqp]
      exact h.expiry q hq
  · exact inv_next hp _ _ (h.low.mono (by omega))
  · intro q hq j h1 h2
    exact sent_subset_effect_step (T := Tm) (C := C) (.nextIteration p _ _)
      (h.pool q hq j h1 (by omega))
  · intro q hq hc
    exfalso
    omega

/-- The step with the index i from the state s. The cycle has 18 steps. The steps 0 to 5 are `tick`.
The steps 6 to 8 fire the timers of the processes 0 to 2. The steps 9 to 14 alternate
`deliver` and `nextIteration` for the processes 0 to 2. The steps 15 to 17 are
`deliver` for the processes 0 to 2. Each `deliver` step gives the whole pool of s. -/
def act (i : Nat) (s : PartialSync.State P Tx) : PartialSync.Action P Tx :=
  if i % 18 < 6 then .tick
  else if i % 18 < 9 then .step (.fireTimer (proc (i % 18 - 6)))
  else if i % 18 < 15 then
    (if i % 2 = 1 then .step (.deliver (proc ((i % 18 - 9) / 2)) s.sent)
     else .step (.nextIteration (proc ((i % 18 - 10) / 2)) (dchain (i / 18 + 1))
       (dchain (i / 18 + 1))))
  else .step (.deliver (proc (i % 18 - 15)) s.sent)

theorem step_ok {i : Nat} {s : PartialSync.State P Tx} (h : Good i s) :
    legal C (act i s) ∧ enabledNF Tm C (act i s) s ∧ Good (i + 1) (effect Tm C (act i s) s) := by
  by_cases h1 : i % 18 < 6
  · rw [show act i s = .tick by simp [act, h1]]
    exact ⟨trivial, tick_step h1 h⟩
  by_cases h2 : i % 18 < 9
  · rw [show act i s = .step (.fireTimer (proc (i % 18 - 6))) by simp [act, h1, h2]]
    have := proc_val (n := i % 18 - 6) (by omega)
    obtain ⟨he, hg⟩ := fire_step (p := proc (i % 18 - 6)) (by omega) (by omega) h
    exact ⟨(honest_iff _).2 (by omega), he, hg⟩
  by_cases h3 : i % 18 < 15
  · by_cases h4 : i % 2 = 1
    · rw [show act i s = .step (.deliver (proc ((i % 18 - 9) / 2)) s.sent) by simp [act, h1, h2, h3, h4]]
      have := proc_val (n := (i % 18 - 9) / 2) (by omega)
      exact ⟨(honest_iff _).2 (by omega), ⟨Set.subset.refl _, trivial⟩,
        deliver_step (p := proc ((i % 18 - 9) / 2)) (by omega) (Or.inl (by omega)) h⟩
    · rw [show act i s = .step (.nextIteration (proc ((i % 18 - 10) / 2)) (dchain (i / 18 + 1))
        (dchain (i / 18 + 1))) by simp [act, h1, h2, h3, h4]]
      have := proc_val (n := (i % 18 - 10) / 2) (by omega)
      obtain ⟨he, hg⟩ := next_step (p := proc ((i % 18 - 10) / 2)) (by omega) (by omega) h
      exact ⟨(honest_iff _).2 (by omega), he, hg⟩
  · rw [show act i s = .step (.deliver (proc (i % 18 - 15)) s.sent) by simp [act, h1, h2, h3]]
    have := proc_val (n := i % 18 - 15) (by omega)
    exact ⟨(honest_iff _).2 (by omega), ⟨Set.subset.refl _, trivial⟩,
      deliver_step (p := proc (i % 18 - 15)) (by omega) (Or.inr (by omega)) h⟩

/-- The state with the index i + 1 is the effect of the step with the index i. -/
noncomputable def st : Nat → PartialSync.State P Tx
  | 0 => s0
  | i + 1 => effect Tm C (act i (st i)) (st i)

theorem good_st (i : Nat) : Good i (st i) := by
  induction i with
  | zero => exact good_init
  | succ i ih => exact (step_ok ih).2.2

/-- No forgery occurs in the run. -/
theorem forged_st (i : Nat) : (st i).forged = false := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨hl, he, -⟩ := step_ok (good_st i)
    show (effect Tm C (act i (st i)) (st i)).forged = false
    rw [PartialSync.forged_effect_of_enabledNF Tm C hl he]
    exact ih

/-- For n = 4 and δ = 1, the model has a run in which the clock passes each time. -/
theorem nonZeno_run : ∃ ρ : Run P Tx Tm C, ρ.NonZeno := by
  refine ⟨⟨st, init_s0, fun i => ?_, forged_st⟩, fun τ => ⟨18 * (τ + 1), ?_⟩⟩
  · obtain ⟨hl, he, -⟩ := step_ok (good_st i)
    exact ⟨act i (st i), hl, PartialSync.enabled_of_enabledNF Tm C he, rfl⟩
  · have := (good_st (18 * (τ + 1))).now
    show τ < (st (18 * (τ + 1))).now
    omega

end SimplexLean.Liveness.Examples
