/-
The facts about the votes of a process (design, Section 5.1, item 3). For each
process p and height h:

* p sends at most one vote for a block other than ⊥ₕ;
* p does not send both ⟨finalize, h⟩ and ⟨vote, h, ⊥ₕ⟩.

The two flags `checkedProposal` and `timerFired`, and reading 3 of Section 3 of
the design, give these facts. A vote for a block other than ⊥ₕ is sent only
by a step 3 for h, and this step sets the flag `checkedProposal` of h. This flag
never becomes false again. A vote for ⊥ₕ is sent only when the timer fires, and
this step sets `timerFired`. A finalize vote is sent only when the timer did not
fire. The flag `timerFired` becomes false again only when the iteration
increases.
-/
import Safety.Effects

namespace SimplexLean.Async

variable {Process Tx : Type}

/-- The invariant of the votes. Let p be a process, and let h be a height.
1. If p sent a vote for a block other than ⊥ₕ, the flag `checkedProposal` of p
   for h is true.
2. A vote of p for ⊥ₕ is from an iteration before the current one, or from the
   current one with `timerFired p` true.
3. A finalize vote of p is from an iteration before the current one.
4. The votes of p for blocks other than ⊥ₕ are equal.
5. p did not send both ⟨finalize, h⟩ and ⟨vote, h, ⊥ₕ⟩. -/
def VoteInv (s : State Process Tx) : Prop :=
  (∀ p h b, Message.vote ⟨p, h, b⟩ ∈ s.sent → b ≠ .dummy h →
      s.checkedProposal p h = true)
  ∧ (∀ p h, Message.vote ⟨p, h, .dummy h⟩ ∈ s.sent →
      h < s.iteration p ∨ (h = s.iteration p ∧ s.timerFired p = true))
  ∧ (∀ p h, Message.finalize p h ∈ s.sent → h < s.iteration p)
  ∧ (∀ p h b b', Message.vote ⟨p, h, b⟩ ∈ s.sent → Message.vote ⟨p, h, b'⟩ ∈ s.sent →
      b ≠ .dummy h → b' ≠ .dummy h → b = b')
  ∧ (∀ p h, Message.finalize p h ∈ s.sent → Message.vote ⟨p, h, .dummy h⟩ ∈ s.sent →
      False)

/-! ## The messages of the steps -/

section Messages

variable [DecidableEq Process] [DecidableEq Tx] (C : Config Process)

omit [DecidableEq Process] in
/-- A message of the multicast of step 3 is a vote, for the height of the
proposal and for its last block, and the proposal passes the checks. -/
theorem checkMsgs_cases {p : Process} {m0 m : Message Process Tx}
    (hm : m ∈ checkMsgs C p m0) :
    ∃ sdr h chain S, m0 = .propose sdr h chain S ∧ ProposalPasses C h chain S
      ∧ m = .vote ⟨p, h, chain.getLastD .genesis⟩ := by
  cases m0 with
  | propose sdr h chain S => exact ⟨sdr, h, chain, S, rfl, hm⟩
  | vote v => exact hm.elim
  | finalize q h => exact hm.elim
  | notarized q chain S => exact hm.elim

omit [DecidableEq Process] in
/-- No message of the multicast of step 4 is a vote. -/
theorem vote_not_mem_nextMsgs (s : State Process Tx) (p : Process)
    (c c' : List (Block Tx)) (v : Vote Process Tx) :
    Message.vote v ∉ nextMsgs C s p c c' := by
  rintro (h | ⟨_, h⟩ | ⟨_, h⟩) <;> cases h

omit [DecidableEq Process] in
/-- A finalize vote in the multicast of step 4 is the vote of `p` for its
iteration, and the timer of `p` did not fire. -/
theorem finalize_mem_nextMsgs (s : State Process Tx) (p : Process)
    (c c' : List (Block Tx)) (q : Process) (h : Nat)
    (hm : Message.finalize q h ∈ nextMsgs C s p c c') :
    s.timerFired p = false ∧ q = p ∧ h = s.iteration p := by
  rcases hm with hm | ⟨ht, hm⟩ | ⟨_, hm⟩
  · cases hm
  · injection hm with h1 h2
    exact ⟨ht, h1, h2⟩
  · exact absurd hm (by unfold newProposal; intro e; cases e)

end Messages

/-! ## The invariant -/

section Invariant

variable [DecidableEq Process] [DecidableEq Tx] {C : Config Process}
  {s : State Process Tx}

omit [DecidableEq Process] [DecidableEq Tx] in
/-- The initial state satisfies the invariant: its pool holds only the proposal of
L₁. -/
theorem VoteInv.init (hi : Init C s) : VoteInv s := by
  have hsent := hi.2.2.2.2.2.1
  have hmem : ∀ m, m ∈ s.sent → m = initProposal C := by
    intro m hm
    rw [hsent] at hm
    exact hm.2
  have hv : ∀ (p : Process) (h : Nat) (b : Block Tx),
      Message.vote ⟨p, h, b⟩ ∉ s.sent := by
    intro p h b hm
    have := hmem _ hm
    unfold initProposal at this
    cases this
  have hf : ∀ (p : Process) (h : Nat), Message.finalize p h ∉ s.sent := by
    intro p h hm
    have := hmem _ hm
    unfold initProposal at this
    cases this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p h b hm; exact absurd hm (hv p h b)
  · intro p h hm; exact absurd hm (hv p h _)
  · intro p h hm; exact absurd hm (hf p h)
  · intro p h b b' hm; exact absurd hm (hv p h b)
  · intro p h hm; exact absurd hm (hf p h)

/-- Step 3 keeps the invariant. -/
theorem VoteInv.checkProposal (hI : VoteInv s) {p : Process} {k : Nat}
    {chain : List (Block Tx)} {S : Set (Vote Process Tx)}
    (hchk : s.checkedProposal p k = false) :
    VoteInv (effect C (.checkProposal p (.propose (C.Leader k) k chain S)) s) := by
  rw [effect_checkProposal]
  obtain ⟨h1, h2, h3, h4, h5⟩ := hI
  -- A vote of the new multicast is the vote of p for the last block.
  have hnew : ∀ m, m ∈ checkMsgs C p (.propose (C.Leader k) k chain S) →
      ProposalPasses C k chain S
      ∧ m = .vote ⟨p, k, chain.getLastD .genesis⟩ := fun m hm => hm
  -- The block of such a vote is not the dummy block.
  have hnd : ProposalPasses C k chain S →
      chain.getLastD .genesis ≠ .dummy k := fun hp => hp.2.2.1
  -- The new flags.
  have hflag : ∀ q h, s.checkedProposal q h = true →
      checkFlags s p (.propose (C.Leader k) k chain S) q h = true := by
    intro q h hq
    show Function.update s.checkedProposal p
      (Function.update (s.checkedProposal p) k true) q h = true
    by_cases hqp : q = p
    · subst hqp
      rw [Function.update_self]
      by_cases hk : h = k
      · rw [hk, Function.update_self]
      · rw [Function.update_of_ne hk]; exact hq
    · rw [Function.update_of_ne hqp]; exact hq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro q h b hm hb
    rcases hm with hm | hm
    · exact hflag q h (h1 q h b hm hb)
    · obtain ⟨_, he⟩ := hnew _ hm
      simp only [Message.vote.injEq, Vote.mk.injEq] at he
      obtain ⟨rfl, rfl, _⟩ := he
      show Function.update s.checkedProposal q
        (Function.update (s.checkedProposal q) h true) q h = true
      rw [Function.update_self, Function.update_self]
  · intro q h hm
    rcases hm with hm | hm
    · exact h2 q h hm
    · obtain ⟨hp, he⟩ := hnew _ hm
      simp only [Message.vote.injEq, Vote.mk.injEq] at he
      obtain ⟨_, rfl, hb⟩ := he
      exact absurd hb.symm (hnd hp)
  · intro q h hm
    rcases hm with hm | hm
    · exact h3 q h hm
    · obtain ⟨_, he⟩ := hnew _ hm
      cases he
  · intro q h b b' hm hm' hb hb'
    rcases hm with hm | hm <;> rcases hm' with hm' | hm'
    · exact h4 q h b b' hm hm' hb hb'
    · -- The new vote has no sibling in the pool.
      obtain ⟨_, he⟩ := hnew _ hm'
      simp only [Message.vote.injEq, Vote.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      have hc := h1 q _ b hm hb
      rw [hchk] at hc; cases hc
    · obtain ⟨_, he⟩ := hnew _ hm
      simp only [Message.vote.injEq, Vote.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      have hc := h1 q _ b' hm' hb'
      rw [hchk] at hc; cases hc
    · obtain ⟨_, he⟩ := hnew _ hm
      obtain ⟨_, he'⟩ := hnew _ hm'
      simp only [Message.vote.injEq, Vote.mk.injEq] at he he'
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨_, _, rfl⟩ := he'
      rfl
  · intro q h hm hm'
    rcases hm with hm | hm
    · rcases hm' with hm' | hm'
      · exact h5 q h hm hm'
      · obtain ⟨hp, he⟩ := hnew _ hm'
        simp only [Message.vote.injEq, Vote.mk.injEq] at he
        obtain ⟨_, rfl, hb⟩ := he
        exact hnd hp hb.symm
    · obtain ⟨_, he⟩ := hnew _ hm
      cases he

/-- Step 2, when the timer fires, keeps the invariant. -/
theorem VoteInv.fireTimer (hI : VoteInv s) {p : Process}
    (hft : s.timerFired p = false) :
    VoteInv (effect C (.fireTimer p) s) := by
  rw [effect_fireTimer]
  obtain ⟨h1, h2, h3, h4, h5⟩ := hI
  have hflag : ∀ q, s.timerFired q = true →
      Function.update s.timerFired p true q = true := by
    intro q hq
    by_cases hqp : q = p
    · rw [hqp, Function.update_self]
    · rw [Function.update_of_ne hqp]; exact hq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro q h b hm hb
    rcases hm with hm | hm
    · exact h1 q h b hm hb
    · have hm' : Message.vote ⟨q, h, b⟩ = timerMsg s p := hm
      unfold timerMsg at hm'
      simp only [Message.vote.injEq, Vote.mk.injEq] at hm'
      obtain ⟨_, rfl, rfl⟩ := hm'
      exact absurd rfl hb
  · intro q h hm
    rcases hm with hm | hm
    · rcases h2 q h hm with hlt | ⟨he, hc⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨he, hflag q hc⟩
    · have hm' : Message.vote ⟨q, h, .dummy h⟩ = timerMsg s p := hm
      unfold timerMsg at hm'
      simp only [Message.vote.injEq, Vote.mk.injEq] at hm'
      obtain ⟨rfl, rfl, _⟩ := hm'
      refine Or.inr ⟨rfl, ?_⟩
      show Function.update s.timerFired q true q = true
      rw [Function.update_self]
  · intro q h hm
    rcases hm with hm | hm
    · exact h3 q h hm
    · have hm' : Message.finalize q h = timerMsg s p := hm
      unfold timerMsg at hm'
      cases hm'
  · intro q h b b' hm hm' hb hb'
    rcases hm with hm | hm
    · rcases hm' with hm' | hm'
      · exact h4 q h b b' hm hm' hb hb'
      · have hm'' : Message.vote ⟨q, h, b'⟩ = timerMsg s p := hm'
        unfold timerMsg at hm''
        simp only [Message.vote.injEq, Vote.mk.injEq] at hm''
        obtain ⟨_, rfl, rfl⟩ := hm''
        exact absurd rfl hb'
    · have hm'' : Message.vote ⟨q, h, b⟩ = timerMsg s p := hm
      unfold timerMsg at hm''
      simp only [Message.vote.injEq, Vote.mk.injEq] at hm''
      obtain ⟨_, rfl, rfl⟩ := hm''
      exact absurd rfl hb
  · intro q h hm hm'
    have hm1 : Message.finalize q h ∈ s.sent := by
      rcases hm with hm | hm
      · exact hm
      · have hm'' : Message.finalize q h = timerMsg s p := hm
        unfold timerMsg at hm''
        cases hm''
    rcases hm' with hm' | hm'
    · exact h5 q h hm1 hm'
    · have hm'' : Message.vote ⟨q, h, .dummy h⟩ = timerMsg s p := hm'
      unfold timerMsg at hm''
      simp only [Message.vote.injEq, Vote.mk.injEq] at hm''
      obtain ⟨rfl, rfl, _⟩ := hm''
      exact absurd (h3 q _ hm1) (Nat.lt_irrefl _)

/-- Step 4 keeps the invariant. -/
theorem VoteInv.nextIteration (hI : VoteInv s) {p : Process}
    {c c' : List (Block Tx)} :
    VoteInv (effect C (.nextIteration p c c') s) := by
  rw [effect_nextIteration]
  obtain ⟨h1, h2, h3, h4, h5⟩ := hI
  -- The new iteration is larger than each height of the past votes of p.
  have hit : ∀ q h, h ≤ s.iteration q →
      q = p → h < Function.update s.iteration p (s.iteration p + 1) q := by
    intro q h hle hqp
    rw [hqp, Function.update_self]
    rw [hqp] at hle
    omega
  have hold : ∀ (m : Message Process Tx), m ∈ s.sent ∪ nextMsgs C s p c c' →
      (∀ v, m = Message.vote v → m ∈ s.sent) := by
    intro m hm v hv
    rcases hm with hm | hm
    · exact hm
    · subst hv
      exact absurd hm (vote_not_mem_nextMsgs C s p c c' v)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro q h b hm hb
    exact h1 q h b (hold _ hm _ rfl) hb
  · intro q h hm
    have hm' : Message.vote ⟨q, h, .dummy h⟩ ∈ s.sent := hold _ hm _ rfl
    by_cases hqp : q = p
    · refine Or.inl (hit q h ?_ hqp)
      rcases h2 q h hm' with hlt | ⟨he, _⟩
      · omega
      · omega
    · rcases h2 q h hm' with hlt | ⟨he, hc⟩
      · left
        show h < Function.update s.iteration p (s.iteration p + 1) q
        rw [Function.update_of_ne hqp]; exact hlt
      · right
        show h = Function.update s.iteration p (s.iteration p + 1) q
          ∧ Function.update s.timerFired p false q = true
        rw [Function.update_of_ne hqp, Function.update_of_ne hqp]
        exact ⟨he, hc⟩
  · intro q h hm
    rcases hm with hm | hm
    · have hlt := h3 q h hm
      show h < Function.update s.iteration p (s.iteration p + 1) q
      by_cases hqp : q = p
      · exact hit q h (by omega) hqp
      · rw [Function.update_of_ne hqp]; exact hlt
    · obtain ⟨_, rfl, rfl⟩ := finalize_mem_nextMsgs C s p c c' q h hm
      show s.iteration q < Function.update s.iteration q (s.iteration q + 1) q
      rw [Function.update_self]; omega
  · intro q h b b' hm hm' hb hb'
    exact h4 q h b b' (hold _ hm _ rfl) (hold _ hm' _ rfl) hb hb'
  · intro q h hm hm'
    have hm1 : Message.vote ⟨q, h, .dummy h⟩ ∈ s.sent := hold _ hm' _ rfl
    rcases hm with hm | hm
    · exact h5 q h hm hm1
    · obtain ⟨hft, rfl, rfl⟩ := finalize_mem_nextMsgs C s p c c' q h hm
      rcases h2 q _ hm1 with hlt | ⟨_, hc⟩
      · exact absurd hlt (Nat.lt_irrefl _)
      · rw [hft] at hc; cases hc

/-- Each enabled step keeps the invariant. A `faultyStep` does not change the
pool, so the invariant also holds with forgery. -/
theorem VoteInv.step (hI : VoteInv s) {a : Action Process Tx}
    (he : enabled C a s) : VoteInv (effect C a s) := by
  cases a with
  | checkProposal p m0 =>
    obtain ⟨_, k, chain, S, _, _, hchk, rfl⟩ := he
    exact hI.checkProposal hchk
  | fireTimer p => exact hI.fireTimer he
  | nextIteration p c c' => exact hI.nextIteration
  | deliver p => exact hI
  | faultyStep p m c => exact hI
  | input p tx => exact hI

/-- Each reachable state satisfies the invariant. -/
theorem voteInv_of_reachable (hr : Reachable C s) : VoteInv s := by
  induction hr with
  | init hi => exact VoteInv.init hi
  | step _ _ he ih => exact ih.step he

/-! ## The two vote facts -/

/-- A process sends at most one vote for a block other than ⊥ₕ at the height h.
A faulty process sends no vote to the pool, so the fact is also true for it. -/
theorem vote_uniqueNF (hr : ReachableNF C s) {p : Process} {h : Nat} {b b' : Block Tx}
    (hb : Message.vote ⟨p, h, b⟩ ∈ s.sent) (hb' : Message.vote ⟨p, h, b'⟩ ∈ s.sent)
    (hnb : b ≠ .dummy h) (hnb' : b' ≠ .dummy h) : b = b' :=
  (voteInv_of_reachable (ReachableNF.toReachable C hr).1).2.2.2.1 p h b b' hb hb' hnb hnb'

/-- A process does not send both ⟨finalize, h⟩ and ⟨vote, h, ⊥ₕ⟩. -/
theorem finalize_dummy_exclNF (hr : ReachableNF C s) {p : Process} {h : Nat}
    (hf : Message.finalize p h ∈ s.sent)
    (hd : Message.vote ⟨p, h, (.dummy h : Block Tx)⟩ ∈ s.sent) : False :=
  (voteInv_of_reachable (ReachableNF.toReachable C hr).1).2.2.2.2 p h hf hd

/-- A process sends at most one vote for a block other than ⊥ₕ at the height h,
in each reachable state of the model, also with forgery. -/
theorem vote_unique {s : State Process Tx} (hr : Reachable C s)
    {p : Process} {h : Nat} {b b' : Block Tx}
    (hb : Message.vote ⟨p, h, b⟩ ∈ s.sent) (hb' : Message.vote ⟨p, h, b'⟩ ∈ s.sent)
    (hnb : b ≠ .dummy h) (hnb' : b' ≠ .dummy h) : b = b' :=
  (voteInv_of_reachable hr).2.2.2.1 p h b b' hb hb' hnb hnb'

/-- A process does not send both ⟨finalize, h⟩ and ⟨vote, h, ⊥ₕ⟩, in each
reachable state of the model, also with forgery. -/
theorem finalize_dummy_excl {s : State Process Tx} (hr : Reachable C s)
    {p : Process} {h : Nat}
    (hf : Message.finalize p h ∈ s.sent)
    (hd : Message.vote ⟨p, h, (.dummy h : Block Tx)⟩ ∈ s.sent) : False :=
  (voteInv_of_reachable hr).2.2.2.2 p h hf hd

end Invariant

end SimplexLean.Async
