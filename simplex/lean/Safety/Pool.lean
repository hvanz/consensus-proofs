/-
The pool facts and Lemma 1 (design, Sections 4.1 and 5.1, items 1 and 2).

1. Each message of the pool has an honest sender, and a step of this sender put
   it there.
2. Lemma 1, no forgery: each message with an honest sender in the view of an
   honest process is in the pool. A view also holds the votes inside the
   messages that it holds, through `expand`, so this includes the votes inside S.

The proof is one induction over the steps. The guard of `faultyStep` forbids
forgery, and an honest step forwards only votes from its view.
-/
import Safety.Effects

namespace SimplexLean.Async

variable {Process Tx : Type}

/-- The invariant of the pool and of the views:
1. each message of the pool has an honest sender;
2. the sender of a message of the pool has it in its own view;
3. each vote inside a message of the pool, with an honest sender, is in the
   pool;
4. each message with an honest sender in the view of an honest process is in the
   pool. -/
def PoolInv (C : Config Process) (s : State Process Tx) : Prop :=
  (∀ m ∈ s.sent, C.Honest m.sender)
  ∧ (∀ m ∈ s.sent, m ∈ s.view m.sender)
  ∧ (∀ m ∈ s.sent, ∀ v ∈ m.inner, C.Honest v.sender → Message.vote v ∈ s.sent)
  ∧ (∀ p, C.Honest p → ∀ m ∈ s.view p, C.Honest m.sender → m ∈ s.sent)

section Invariant

variable [DecidableEq Process] [DecidableEq Tx] {C : Config Process}
  {s : State Process Tx}

omit [DecidableEq Tx] in
/-- A multicast by the honest process `p` keeps the invariant, if each message of
the multicast has the sender `p`, and each vote inside it with an honest sender
is in the pool. -/
theorem PoolInv.multicast (hI : PoolInv C s) {p : Process} (hp : C.Honest p)
    (M : Set (Message Process Tx)) (hs : ∀ m ∈ M, m.sender = p)
    (hin : ∀ m ∈ M, ∀ v ∈ m.inner, C.Honest v.sender → Message.vote v ∈ s.sent) :
    PoolInv C { s with view := Function.update s.view p (s.view p ∪ expand M),
                       sent := s.sent ∪ M } := by
  obtain ⟨h1, h2, h3, h4⟩ := hI
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm
    rcases hm with hm | hm
    · exact h1 m hm
    · rw [hs m hm]; exact hp
  · intro m hm
    show m ∈ Function.update s.view p (s.view p ∪ expand M) m.sender
    rcases hm with hm | hm
    · by_cases hq : m.sender = p
      · rw [hq, Function.update_self]
        refine Or.inl ?_
        rw [← hq]
        exact h2 m hm
      · rw [Function.update_of_ne hq]
        exact h2 m hm
    · rw [hs m hm, Function.update_self]
      exact Or.inr (Or.inl hm)
  · intro m hm v hv hh
    rcases hm with hm | hm
    · exact Or.inl (h3 m hm v hv hh)
    · exact Or.inl (hin m hm v hv hh)
  · intro q hq x hx hxh
    have hx' : x ∈ Function.update s.view p (s.view p ∪ expand M) q := hx
    show x ∈ s.sent ∪ M
    by_cases hqp : q = p
    · subst hqp
      rw [Function.update_self] at hx'
      rcases hx' with hx' | hx'
      · exact Or.inl (h4 q hq x hx' hxh)
      · rcases hx' with hx' | ⟨m, hm, v, hv, rfl⟩
        · exact Or.inr hx'
        · exact Or.inl (hin m hm v hv hxh)
    · rw [Function.update_of_ne hqp] at hx'
      exact Or.inl (h4 q hq x hx' hxh)

omit [DecidableEq Process] [DecidableEq Tx] in
/-- The initial state satisfies the invariant. -/
theorem PoolInv.init (hi : Init C s) : PoolInv C s := by
  have hv := hi.2.2.2.2.1
  have hsent := hi.2.2.2.2.2
  have hmem : ∀ m, m ∈ s.sent ↔ C.Honest (C.Leader 1) ∧ m = initProposal C := by
    intro m
    rw [hsent]
    exact Iff.rfl
  have hview : ∀ p m, m ∈ s.view p ↔ p = C.Leader 1 ∧ C.Honest p ∧ m = initProposal C := by
    intro p m
    rw [hv p]
    exact Iff.rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨h1, rfl⟩ := (hmem m).mp hm
    exact h1
  · intro m hm
    obtain ⟨h1, rfl⟩ := (hmem m).mp hm
    exact (hview _ _).mpr ⟨rfl, h1, rfl⟩
  · intro m hm v hv
    obtain ⟨_, rfl⟩ := (hmem m).mp hm
    exact absurd hv (Set.notMem_empty v)
  · intro p _ m hm hh
    obtain ⟨hp, h1, rfl⟩ := (hview p m).mp hm
    exact (hmem _).mpr ⟨hp ▸ h1, rfl⟩

/-- Each legal, enabled step keeps the invariant. -/
theorem PoolInv.step (hI : PoolInv C s) {a : Action Process Tx} (hl : legal C a)
    (he : enabled C a s) : PoolInv C (effect C a s) := by
  cases a with
  | checkProposal p m0 =>
    rw [effect_checkProposal]
    obtain ⟨_, _, chain, S, rfl⟩ := he
    refine hI.multicast hl (checkMsgs C p _) ?_ ?_
    · intro m hm
      obtain ⟨hpass, rfl⟩ := hm
      rfl
    · intro m hm v hv
      obtain ⟨hpass, rfl⟩ := hm
      exact absurd hv (Set.notMem_empty v)
  | fireTimer p =>
    rw [effect_fireTimer]
    refine hI.multicast hl {timerMsg s p} ?_ ?_
    · intro m hm
      rw [Set.mem_singleton_iff] at hm
      rw [hm]; rfl
    · intro m hm v hv
      rw [Set.mem_singleton_iff] at hm
      rw [hm] at hv
      exact absurd hv (Set.notMem_empty v)
  | nextIteration p c c' =>
    rw [effect_nextIteration]
    obtain ⟨h1, h2, h3, h4⟩ := hI
    refine PoolInv.multicast ⟨h1, h2, h3, h4⟩ hl (nextMsgs C s p c c') ?_ ?_
    · rintro m (rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩) <;> rfl
    · rintro m (rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩) v hv hh
      · exact h4 p hl (Message.vote v) hv.1 hh
      · exact absurd hv (Set.notMem_empty v)
      · exact h4 p hl (Message.vote v) hv.1 hh
  | deliver p =>
    show PoolInv C { s with view := Function.update s.view p (s.view p ∪ expand s.sent) }
    obtain ⟨h1, h2, h3, h4⟩ := hI
    refine ⟨h1, ?_, h3, ?_⟩
    · intro m hm
      show m ∈ Function.update s.view p (s.view p ∪ expand s.sent) m.sender
      by_cases hq : m.sender = p
      · rw [hq, Function.update_self]
        refine Or.inl ?_
        rw [← hq]
        exact h2 m hm
      · rw [Function.update_of_ne hq]
        exact h2 m hm
    · intro q hq x hx hxh
      have hx' : x ∈ Function.update s.view p (s.view p ∪ expand s.sent) q := hx
      show x ∈ s.sent
      by_cases hqp : q = p
      · subst hqp
        rw [Function.update_self] at hx'
        rcases hx' with hx' | hx'
        · exact h4 q hq x hx' hxh
        · rcases hx' with hx' | ⟨m, hm, v, hv, rfl⟩
          · exact hx'
          · exact h3 m hm v hv hxh
      · rw [Function.update_of_ne hqp] at hx'
        exact h4 q hq x hx' hxh
  | faultyStep p m c =>
    show PoolInv C { s with view := Function.update s.view c (s.view c ∪ expand {m}) }
    obtain ⟨hpf, hc⟩ := hl
    obtain ⟨hmp, hnf⟩ := he
    obtain ⟨h1, h2, h3, h4⟩ := hI
    refine ⟨h1, ?_, h3, ?_⟩
    · intro m' hm
      show m' ∈ Function.update s.view c (s.view c ∪ expand {m}) m'.sender
      by_cases hq : m'.sender = c
      · rw [hq, Function.update_self]
        refine Or.inl ?_
        rw [← hq]
        exact h2 m' hm
      · rw [Function.update_of_ne hq]
        exact h2 m' hm
    · intro q hq x hx hxh
      have hx' : x ∈ Function.update s.view c (s.view c ∪ expand {m}) q := hx
      show x ∈ s.sent
      by_cases hqc : q = c
      · subst hqc
        rw [Function.update_self] at hx'
        rcases hx' with hx' | hx'
        · exact h4 q hq x hx' hxh
        · rcases hx' with hx' | ⟨m', hm', v, hv, rfl⟩
          · rw [Set.mem_singleton_iff] at hx'
            subst hx'
            rw [hmp] at hxh
            exact (hxh hpf).elim
          · rw [Set.mem_singleton_iff] at hm'
            subst hm'
            exact hnf v hv hxh
      · rw [Function.update_of_ne hqc] at hx'
        exact h4 q hq x hx' hxh
  | input p tx =>
    exact hI

/-- Each reachable state satisfies the invariant. -/
theorem poolInv_of_reachable (hr : Reachable C s) : PoolInv C s := by
  induction hr with
  | init hi => exact PoolInv.init hi
  | step _ hl he ih => exact ih.step hl he

/-! ## The pool facts and Lemma 1 -/

/-- Pool fact: each message of the pool has an honest sender. -/
theorem sent_honest (hr : Reachable C s) {m : Message Process Tx} (hm : m ∈ s.sent) :
    C.Honest m.sender :=
  (poolInv_of_reachable hr).1 m hm

/-- Pool fact: the sender of a message of the pool has it in its own view. -/
theorem sent_mem_view (hr : Reachable C s) {m : Message Process Tx} (hm : m ∈ s.sent) :
    m ∈ s.view m.sender :=
  (poolInv_of_reachable hr).2.1 m hm

/-- Pool fact: a message that a step adds to the pool has an honest sender, and
the step is a step of this sender that multicasts: step 3, step 2 when the timer
fires, or step 4. -/
theorem sent_new_by_sender {a : Action Process Tx} (hl : legal C a)
    {m : Message Process Tx} (hm : m ∈ (effect C a s).sent) (hn : m ∉ s.sent) :
    C.Honest m.sender
    ∧ ((∃ m0, a = .checkProposal m.sender m0) ∨ a = .fireTimer m.sender
      ∨ ∃ c c', a = .nextIteration m.sender c c') := by
  cases a with
  | checkProposal p m0 =>
    rw [effect_checkProposal] at hm
    rcases hm with hm | hm
    · exact absurd hm hn
    · cases m0 with
      | propose sdr h chain S =>
        obtain ⟨_, rfl⟩ := hm
        exact ⟨hl, Or.inl ⟨_, rfl⟩⟩
      | vote v => exact hm.elim
      | finalize q h => exact hm.elim
      | notarized q chain S => exact hm.elim
  | fireTimer p =>
    rw [effect_fireTimer] at hm
    rcases hm with hm | hm
    · exact absurd hm hn
    · have hm' : m ∈ ({timerMsg s p} : Set (Message Process Tx)) := hm
      rw [Set.mem_singleton_iff] at hm'
      subst hm'
      exact ⟨hl, Or.inr (Or.inl rfl)⟩
  | nextIteration p c c' =>
    rw [effect_nextIteration] at hm
    rcases hm with hm | hm
    · exact absurd hm hn
    · rcases hm with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨hl, Or.inr (Or.inr ⟨c, c', rfl⟩)⟩
      · exact ⟨hl, Or.inr (Or.inr ⟨c, c', rfl⟩)⟩
      · exact ⟨hl, Or.inr (Or.inr ⟨c, c', rfl⟩)⟩
  | deliver p => exact absurd hm hn
  | faultyStep p m' c => exact absurd hm hn
  | input p tx => exact absurd hm hn

/-- Pool fact, in the form of the design: each message of the pool of a reachable
state is the initial proposal, or a step of its sender put it there. This step
starts in a reachable state, and the message is not in the pool of this state. -/
theorem sent_put_by_sender (hr : Reachable C s) {m : Message Process Tx}
    (hm : m ∈ s.sent) :
    m = initProposal C ∨
      ∃ s0 a, Reachable C s0 ∧ legal C a ∧ enabled C a s0 ∧ m ∉ s0.sent
        ∧ m ∈ (effect C a s0).sent
        ∧ ((∃ m0, a = .checkProposal m.sender m0) ∨ a = .fireTimer m.sender
          ∨ ∃ c c', a = .nextIteration m.sender c c') := by
  induction hr with
  | @init s1 hi =>
    have hmem : m ∈ s1.sent ↔ C.Honest (C.Leader 1) ∧ m = initProposal C := by
      rw [hi.2.2.2.2.2]
      exact Iff.rfl
    exact Or.inl (hmem.mp hm).2
  | @step s0 a hs hl he ih =>
    by_cases hn : m ∈ s0.sent
    · exact ih hn
    · exact Or.inr ⟨s0, a, hs, hl, he, hn, hm, (sent_new_by_sender hl hm hn).2⟩

/-- Lemma 1, no forgery: in each reachable state, a message with an honest sender
in the view of an honest process is in the pool, so its sender sent it. The votes
inside the messages of the view are in the view, so this includes the votes inside
S. -/
theorem lemma1_noForgery (hr : Reachable C s) {p : Process} (hp : C.Honest p)
    {m : Message Process Tx} (hm : m ∈ s.view p) (hh : C.Honest m.sender) :
    m ∈ s.sent :=
  (poolInv_of_reachable hr).2.2.2 p hp m hm hh

end Invariant

end SimplexLean.Async
