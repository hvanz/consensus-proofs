/-
Invariants of `Async` for the liveness proofs (design, Section 5.2).

The proofs of Lemmas 4 to 6 read the views, the pool and the flags of the honest
processes. The invariants below give the facts that these proofs need. Each is
a state invariant of `Async`, and it holds in `PartialSync` by refinement.

1. `ViewClosed`: a view holds the votes inside each message that it holds.
2. `NotarizedInv`: a forwarded blockchain in the pool is a blockchain, and its
   set of votes has a notarization for each of its blocks b₁, …, bₕ.
3. `IterChain`: a process in iteration h has a notarized blockchain of length h
   in its view.
4. `PropInv` and `PropUnique`: a proposal in the pool is a proposal of the
   leader for an iteration that the leader entered, it passes the checks of
   step 3, and the pool has at most one such proposal for each iteration.
5. `CheckedInv`: a process that checked a proposal in its iteration has this
   proposal in its view, and it voted for it if the proposal passes the checks.
6. `TimerVote`: a process whose timer fired voted for ⊥ₕ in its iteration h.
7. `VoteSrc`: a vote for a block other than ⊥ₕ comes from a proposal of the
   leader in the view of the voter, and the block is its last block.
-/
import Liveness.Chains

namespace SimplexLean.Async

variable {Process Tx : Type}

/-! ## Facts about updates of a view -/

section Updates

/-- Each element of a view stays in it after a multicast. -/
theorem subset_update_union {α : Type} [DecidableEq Process] (view : Process → Set α)
    (p q : Process) (M : Set α) : view q ⊆ Function.update view p (view p ∪ M) q := by
  by_cases hq : q = p
  · subst hq
    rw [Function.update_self]
    exact Set.subset_union_left
  · rw [Function.update_of_ne hq]

/-- An element of a view after a multicast was in the view, or the multicast adds
it to the view of the sender. -/
theorem mem_update_union {α : Type} [DecidableEq Process] {view : Process → Set α}
    {p q : Process} {M : Set α} {x : α}
    (hx : x ∈ Function.update view p (view p ∪ M) q) :
    x ∈ view q ∨ (q = p ∧ x ∈ M) := by
  by_cases hq : q = p
  · subst hq
    rw [Function.update_self] at hx
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr ⟨rfl, hx⟩
  · rw [Function.update_of_ne hq] at hx
    exact Or.inl hx

/-- The new view after a multicast, as a union of views. -/
theorem mem_update_union_of {α : Type} [DecidableEq Process] {view : Process → Set α}
    {p q : Process} {M : Set α} {x : α} (hx : x ∈ view q) :
    x ∈ Function.update view p (view p ∪ M) q :=
  subset_update_union view p q M hx

/-- The new view of the sender after a multicast holds the messages of the
multicast. -/
theorem mem_update_union_self {α : Type} [DecidableEq Process] {view : Process → Set α}
    {p : Process} {M : Set α} {x : α} (hx : x ∈ M) :
    x ∈ Function.update view p (view p ∪ M) p := by
  rw [Function.update_self]
  exact Or.inr hx

/-- A function that holds a value `v` at `p` holds `v` after an update at another
argument. -/
theorem update_apply_of_ne {α β : Type} [DecidableEq α] {f : α → β} {p q : α} {v : β}
    (h : q ≠ p) : Function.update f p v q = f q :=
  Function.update_of_ne h v f

end Updates

/-! ## Steps never lose a message, a vote or an iteration -/

section Monotone

variable [DecidableEq Process] [DecidableEq Tx] {C : Config Process}

/-- Each step adds only messages to the view of a process. -/
theorem view_subset_effect (a : Action Process Tx) (s : State Process Tx) (q : Process) :
    s.view q ⊆ (effect C a s).view q := by
  cases a with
  | checkProposal p m0 =>
    rw [effect_checkProposal]
    exact subset_update_union s.view p q _
  | fireTimer p =>
    rw [effect_fireTimer]
    exact subset_update_union s.view p q _
  | nextIteration p c c' =>
    rw [effect_nextIteration]
    exact subset_update_union s.view p q _
  | deliver p => exact subset_update_union s.view p q _
  | faultyStep p m c => exact subset_update_union s.view c q _
  | input p tx => exact Set.subset.refl _

/-- Each step adds only messages to the pool. -/
theorem sent_subset_effect (a : Action Process Tx) (s : State Process Tx) :
    s.sent ⊆ (effect C a s).sent := by
  cases a with
  | checkProposal p m0 =>
    rw [effect_checkProposal]
    exact Set.subset_union_left
  | fireTimer p =>
    rw [effect_fireTimer]
    exact Set.subset_union_left
  | nextIteration p c c' =>
    rw [effect_nextIteration]
    exact Set.subset_union_left
  | deliver p => exact Set.subset.refl _
  | faultyStep p m c => exact Set.subset.refl _
  | input p tx => exact Set.subset.refl _

/-- Each step keeps or increases the iteration of each process. -/
theorem iteration_le_effect (a : Action Process Tx) (s : State Process Tx) (q : Process) :
    s.iteration q ≤ (effect C a s).iteration q := by
  cases a with
  | checkProposal p m0 =>
    rw [effect_checkProposal]
    exact Nat.le_refl _
  | fireTimer p =>
    rw [effect_fireTimer]
    exact Nat.le_refl _
  | nextIteration p c c' =>
    rw [effect_nextIteration]
    show s.iteration q ≤ Function.update s.iteration p (s.iteration p + 1) q
    by_cases hq : q = p
    · subst hq
      rw [Function.update_self]
      omega
    · rw [Function.update_of_ne hq]
      exact Nat.le_refl _
  | deliver p => exact Nat.le_refl _
  | faultyStep p m c => exact Nat.le_refl _
  | input p tx => exact Nat.le_refl _

/-- Each step keeps the pending transactions of each process. -/
theorem pending_subset_effect (a : Action Process Tx) (s : State Process Tx) (p : Process)
    {tx : Tx} (h : tx ∈ s.pending p) : tx ∈ (effect C a s).pending p := by
  cases a with
  | checkProposal q m0 =>
    rw [effect_checkProposal]
    exact h
  | fireTimer q =>
    rw [effect_fireTimer]
    exact h
  | nextIteration q c c' =>
    rw [effect_nextIteration]
    exact h
  | deliver q => exact h
  | faultyStep q m c => exact h
  | input q tx0 =>
    show tx ∈ Function.update s.pending q
      (if tx0 ∈ s.pending q then s.pending q else s.pending q ++ [tx0]) p
    by_cases hp : p = q
    · subst hp
      rw [Function.update_self]
      by_cases h0 : tx0 ∈ s.pending p
      · simp only [h0, ite_true]
        exact h
      · simp only [h0, ite_false]
        exact List.mem_append_left _ h
    · rw [Function.update_of_ne hp]
      exact h

end Monotone

/-! ## Views are closed under the votes inside their messages -/

section ViewClosed

variable [DecidableEq Process] [DecidableEq Tx] {C : Config Process}
  {s : State Process Tx}

/-- A view holds the votes inside each message that it holds (design, Section 3,
reading 4). -/
def ViewClosed (s : State Process Tx) : Prop :=
  ∀ q m, m ∈ s.view q → ∀ v ∈ m.inner, Message.vote v ∈ s.view q

omit [DecidableEq Tx] in
/-- A multicast keeps a closed view. -/
theorem viewClosed_update {view : Process → Set (Message Process Tx)}
    (hI : ∀ q m, m ∈ view q → ∀ v ∈ m.inner, Message.vote v ∈ view q) (p : Process)
    (M : Set (Message Process Tx)) :
    ∀ q m, m ∈ Function.update view p (view p ∪ expand M) q →
      ∀ v ∈ m.inner, Message.vote v ∈ Function.update view p (view p ∪ expand M) q := by
  intro q m hm v hv
  rcases mem_update_union hm with hm' | ⟨rfl, hm'⟩
  · exact mem_update_union_of (hI q m hm' v hv)
  · rw [Function.update_self]
    rcases hm' with hm' | ⟨m0, hm0, v0, hv0, rfl⟩
    · exact Or.inr (Or.inr ⟨m, hm', v, hv, rfl⟩)
    · exact absurd hv (Set.notMem_empty v)

omit [DecidableEq Process] [DecidableEq Tx] in
/-- The initial state has closed views, because the proposal of L₁ holds no vote. -/
theorem ViewClosed.init (hi : Init C s) : ViewClosed s := by
  intro q m hm v hv
  have := hi.2.2.2.2.1 q
  rw [this] at hm
  obtain ⟨_, _, rfl⟩ := hm
  exact absurd hv (Set.notMem_empty v)

/-- Each step keeps the views closed. -/
theorem ViewClosed.step (hI : ViewClosed s)
    (a : Action Process Tx) : ViewClosed (effect C a s) := by
  cases a with
  | checkProposal p m0 =>
    rw [effect_checkProposal]
    exact viewClosed_update hI p _
  | fireTimer p =>
    rw [effect_fireTimer]
    exact viewClosed_update hI p _
  | nextIteration p c c' =>
    rw [effect_nextIteration]
    exact viewClosed_update hI p _
  | deliver p => exact viewClosed_update hI p _
  | faultyStep p m c => exact viewClosed_update hI c _
  | input p tx => exact hI

/-- Each reachable state has closed views. -/
theorem viewClosed_of_reachable (hr : Reachable C s) :
    ViewClosed s := by
  induction hr with
  | init hi => exact ViewClosed.init hi
  | step _ _ _ ih => exact ih.step _

end ViewClosed

/-! ## Forwarded blockchains -/

section Notarized

variable [DecidableEq Process] [DecidableEq Tx] {C : Config Process}
  {s : State Process Tx}

/-- A forwarded blockchain in the pool is a blockchain, and its set of votes has a
notarization for each of its blocks b₁, …, bₕ. -/
def NotarizedInv (C : Config Process) (s : State Process Tx) : Prop :=
  ∀ p c S, Message.notarized p c S ∈ s.sent →
    IsBlockchain c ∧ ∀ i (hi : i < c.length), 1 ≤ i → HasNotarizationIn C S i (c[i]'hi)

omit [DecidableEq Process] in
/-- The initial pool holds no forwarded blockchain. -/
theorem NotarizedInv.init (hi : Init C s) : NotarizedInv C s := by
  intro p c S hm
  rw [hi.2.2.2.2.2] at hm
  obtain ⟨_, h⟩ := hm
  unfold initProposal at h
  cases h

/-- Each step keeps the invariant. -/
theorem NotarizedInv.step (hI : NotarizedInv C s) {a : Action Process Tx}
    (he : enabled C a s) : NotarizedInv C (effect C a s) := by
  cases a with
  | checkProposal p m0 =>
    rw [effect_checkProposal]
    intro q c S hm
    rcases hm with hm | hm
    · exact hI q c S hm
    · obtain ⟨_, _, _, _, _, _, h⟩ := checkMsgs_cases C hm
      cases h
  | fireTimer p =>
    rw [effect_fireTimer]
    intro q c S hm
    rcases hm with hm | hm
    · exact hI q c S hm
    · have h : Message.notarized q c S = timerMsg s p := hm
      unfold timerMsg at h
      cases h
  | nextIteration p c0 c0' =>
    rw [effect_nextIteration]
    intro q c S hm
    rcases hm with hm | hm
    · exact hI q c S hm
    · rcases hm with h | ⟨_, h⟩ | ⟨_, h⟩
      · injection h with e1 e2 e3
        subst e1 e2 e3
        exact ⟨he.1.1, he.1.votesFor C⟩
      · cases h
      · unfold newProposal at h
        cases h
  | deliver p => exact hI
  | faultyStep p m c => exact hI
  | input p tx => exact hI

/-- Each reachable state satisfies the invariant. -/
theorem notarizedInv_of_reachable (hr : Reachable C s) : NotarizedInv C s := by
  induction hr with
  | init hi => exact NotarizedInv.init hi
  | step _ _ he ih => exact ih.step he

end Notarized

/-! ## The blockchain of the iteration -/

section IterChain

variable [DecidableEq Process] [DecidableEq Tx] {C : Config Process}
  {s : State Process Tx}

/-- A process in iteration h has a notarized blockchain of length h in its view:
the blockchain of height h − 1 that let it enter h. -/
def IterChain (C : Config Process) (s : State Process Tx) : Prop :=
  ∀ q, ∃ c, NotarizedChain C (s.view q) c ∧ c.length = s.iteration q

omit [DecidableEq Process] in
/-- In the initial state, the genesis block alone is a notarized blockchain of
length 1. -/
theorem IterChain.init (hi : Init C s) : IterChain C s := by
  intro q
  refine ⟨[.genesis], ⟨⟨by simp, ?_⟩, ?_⟩, ?_⟩
  · intro i hi'
    have : i = 0 := by simpa using hi'
    subst this
    simp [Block.fitsAt]
  · intro i hi' h1
    simp at hi'
    omega
  · simp [hi.1 q]

/-- Each step keeps the invariant. -/
theorem IterChain.step (hI : IterChain C s) {a : Action Process Tx}
    (he : enabled C a s) : IterChain C (effect C a s) := by
  intro q
  have hmono : s.view q ⊆ (effect C a s).view q := view_subset_effect a s q
  cases a with
  | checkProposal p m0 =>
    obtain ⟨c, hc, hl⟩ := hI q
    exact ⟨c, hc.mono C hmono, by rw [effect_checkProposal]; exact hl⟩
  | fireTimer p =>
    obtain ⟨c, hc, hl⟩ := hI q
    exact ⟨c, hc.mono C hmono, by rw [effect_fireTimer]; exact hl⟩
  | nextIteration p c0 c0' =>
    by_cases hq : q = p
    · subst hq
      refine ⟨c0, he.1.mono C hmono, ?_⟩
      rw [effect_nextIteration]
      show c0.length = Function.update s.iteration q (s.iteration q + 1) q
      rw [Function.update_self]
      exact he.2.1
    · obtain ⟨c, hc, hl⟩ := hI q
      refine ⟨c, hc.mono C hmono, ?_⟩
      rw [effect_nextIteration]
      show c.length = Function.update s.iteration p (s.iteration p + 1) q
      rw [Function.update_of_ne hq]
      exact hl
  | deliver p =>
    obtain ⟨c, hc, hl⟩ := hI q
    exact ⟨c, hc.mono C hmono, hl⟩
  | faultyStep p m c0 =>
    obtain ⟨c, hc, hl⟩ := hI q
    exact ⟨c, hc.mono C hmono, hl⟩
  | input p tx => exact hI q

/-- Each reachable state satisfies the invariant. -/
theorem iterChain_of_reachable (hr : Reachable C s) : IterChain C s := by
  induction hr with
  | init hi => exact IterChain.init hi
  | step _ _ he ih => exact ih.step he

end IterChain

/-! ## Proposals -/

section Proposals

variable [DecidableEq Process] [DecidableEq Tx] {C : Config Process}
  {s : State Process Tx}

/-- A proposal in the pool is a proposal of the leader of its iteration h, for an
iteration that the leader entered, and it passes the checks of step 3. -/
def PropInv (C : Config Process) (s : State Process Tx) : Prop :=
  ∀ p h chain S, Message.propose p h chain S ∈ s.sent →
    p = C.Leader h ∧ 1 ≤ h ∧ h ≤ s.iteration p ∧ ProposalPasses C h chain S

omit [DecidableEq Process] in
/-- The proposal of L₁ in the initial pool passes the checks. -/
theorem PropInv.init (hi : Init C s) : PropInv C s := by
  intro p h chain S hm
  rw [hi.2.2.2.2.2] at hm
  obtain ⟨_, h0⟩ := hm
  unfold initProposal at h0
  injection h0 with e1 e2 e3 e4
  subst e1 e2 e3 e4
  refine ⟨rfl, Nat.le_refl _, by rw [hi.1]; exact Nat.le_refl _, ?_, by simp, by simp, ?_⟩
  · refine ⟨by simp, ?_⟩
    intro i hi'
    have : i = 0 ∨ i = 1 := by simp at hi'; omega
    rcases this with rfl | rfl <;> simp [Block.fitsAt]
  · intro i hi' h1 h2
    omega

/-- Each step keeps the invariant. -/
theorem PropInv.step (hI : PropInv C s) {a : Action Process Tx}
    (he : enabled C a s) : PropInv C (effect C a s) := by
  have hit : ∀ q, s.iteration q ≤ (effect C a s).iteration q :=
    fun q => iteration_le_effect a s q
  cases a with
  | checkProposal p m0 =>
    rw [effect_checkProposal]
    intro q h chain S hm
    rcases hm with hm | hm
    · obtain ⟨h1, h2, h3, h4⟩ := hI q h chain S hm
      exact ⟨h1, h2, by have := hit q; rw [effect_checkProposal] at this; exact Nat.le_trans h3 this, h4⟩
    · obtain ⟨_, _, _, _, _, _, h⟩ := checkMsgs_cases C hm
      cases h
  | fireTimer p =>
    rw [effect_fireTimer]
    intro q h chain S hm
    rcases hm with hm | hm
    · obtain ⟨h1, h2, h3, h4⟩ := hI q h chain S hm
      exact ⟨h1, h2, by have := hit q; rw [effect_fireTimer] at this; exact Nat.le_trans h3 this, h4⟩
    · have h0 : Message.propose q h chain S = timerMsg s p := hm
      unfold timerMsg at h0
      cases h0
  | nextIteration p c0 c0' =>
    rw [effect_nextIteration]
    intro q h chain S hm
    rcases hm with hm | hm
    · obtain ⟨h1, h2, h3, h4⟩ := hI q h chain S hm
      refine ⟨h1, h2, ?_, h4⟩
      have := hit q
      rw [effect_nextIteration] at this
      exact Nat.le_trans h3 this
    · rcases hm with h0 | ⟨_, h0⟩ | ⟨hl, h0⟩
      · cases h0
      · cases h0
      · unfold newProposal newBlock at h0
        injection h0 with e1 e2 e3 e4
        subst e1 e2 e3 e4
        refine ⟨hl, Nat.succ_le_succ (Nat.zero_le _), ?_, ?_⟩
        · show s.iteration q + 1 ≤ Function.update s.iteration q (s.iteration q + 1) q
          rw [Function.update_self]
          exact Nat.le_refl _
        · have hg := he.2.2 hl
          exact proposalPasses_append_block C hg.1 hg.2 _
  | deliver p => exact hI
  | faultyStep p m c => exact hI
  | input p tx => exact hI

/-- Each reachable state satisfies the invariant. -/
theorem propInv_of_reachable (hr : Reachable C s) : PropInv C s := by
  induction hr with
  | init hi => exact PropInv.init hi
  | step _ _ he ih => exact ih.step he

/-- The pool has at most one proposal of a process for each iteration. -/
theorem propUnique_of_reachable (hr : Reachable C s) {p : Process} {h : Nat}
    {chain chain' : List (Block Tx)} {S S' : Set (Vote Process Tx)}
    (hm : Message.propose p h chain S ∈ s.sent)
    (hm' : Message.propose p h chain' S' ∈ s.sent) : chain = chain' ∧ S = S' := by
  induction hr with
  | init hi =>
    rw [hi.2.2.2.2.2] at hm hm'
    obtain ⟨_, h1⟩ := hm
    obtain ⟨_, h2⟩ := hm'
    have := h1.trans h2.symm
    injection this with e1 e2 e3 e4
    exact ⟨e3, e4⟩
  | @step s0 a hs hl he ih =>
    have hI := propInv_of_reachable hs
    -- A proposal that is new in the step has the iteration after the one of its sender.
    by_cases hn : ∃ c0 c0', a = .nextIteration p c0 c0'
    · obtain ⟨c0, c0', rfl⟩ := hn
      rw [effect_nextIteration] at hm hm'
      have key : ∀ {ch : List (Block Tx)} {S0 : Set (Vote Process Tx)},
          Message.propose p h ch S0 ∈ s0.sent ∪ nextMsgs C s0 p c0 c0' →
          Message.propose p h ch S0 ∈ s0.sent ∨
            Message.propose p h ch S0 = newProposal s0 p c0' ∧ p = C.Leader (s0.iteration p + 1) := by
        intro ch S0 hx
        rcases hx with hx | hx
        · exact Or.inl hx
        · rcases hx with h0 | ⟨_, h0⟩ | ⟨hl', h0⟩
          · cases h0
          · cases h0
          · exact Or.inr ⟨h0, hl'⟩
      have hiter : ∀ {ch : List (Block Tx)} {S0 : Set (Vote Process Tx)},
          Message.propose p h ch S0 ∈ s0.sent → h ≤ s0.iteration p :=
        fun hx => (hI p h _ _ hx).2.2.1
      rcases key hm with h1 | ⟨h1, _⟩ <;> rcases key hm' with h2 | ⟨h2, _⟩
      · exact ih h1 h2
      · exfalso
        have h3 := hiter h1
        have := congrArg (fun m => match m with | .propose _ h _ _ => h | _ => 0) h2
        unfold newProposal at this
        simp at this
        omega
      · exfalso
        have h3 := hiter h2
        have := congrArg (fun m => match m with | .propose _ h _ _ => h | _ => 0) h1
        unfold newProposal at this
        simp at this
        omega
      · have := h1.trans h2.symm
        injection this with e1 e2 e3 e4
        exact ⟨e3, e4⟩
    · have hsame : ∀ {ch : List (Block Tx)} {S0 : Set (Vote Process Tx)},
          Message.propose p h ch S0 ∈ (effect C a s0).sent →
          Message.propose p h ch S0 ∈ s0.sent := by
        intro ch S0 hx
        cases a with
        | checkProposal q m0 =>
          rw [effect_checkProposal] at hx
          rcases hx with hx | hx
          · exact hx
          · obtain ⟨_, _, _, _, _, _, h0⟩ := checkMsgs_cases C hx
            cases h0
        | fireTimer q =>
          rw [effect_fireTimer] at hx
          rcases hx with hx | hx
          · exact hx
          · have h0 : Message.propose p h ch S0 = timerMsg s0 q := hx
            unfold timerMsg at h0
            cases h0
        | nextIteration q c0 c0' =>
          rw [effect_nextIteration] at hx
          rcases hx with hx | hx
          · exact hx
          · rcases hx with h0 | ⟨_, h0⟩ | ⟨hl', h0⟩
            · cases h0
            · cases h0
            · exfalso
              unfold newProposal at h0
              injection h0 with e1 e2 e3 e4
              subst e1
              exact hn ⟨c0, c0', rfl⟩
        | deliver q => exact hx
        | faultyStep q m c => exact hx
        | input q tx => exact hx
      exact ih (hsame hm) (hsame hm')

end Proposals

/-! ## The votes of a process -/

section Votes

variable [DecidableEq Process] [DecidableEq Tx] {C : Config Process}
  {s : State Process Tx}

/-- A process that checked a proposal in its iteration has a proposal of the leader
in its view, and it voted for its last block if the proposal passes the checks. -/
def CheckedInv (C : Config Process) (s : State Process Tx) : Prop :=
  ∀ q, s.checkedProposal q = true →
    ∃ chain S, Message.propose (C.Leader (s.iteration q)) (s.iteration q) chain S ∈ s.view q
      ∧ (ProposalPasses C (s.iteration q) chain S →
          Message.vote ⟨q, s.iteration q, chain.getLastD .genesis⟩ ∈ s.sent)

omit [DecidableEq Process] in
/-- No process checked a proposal in the initial state. -/
theorem CheckedInv.init (hi : Init C s) : CheckedInv C s := by
  intro q hq
  rw [hi.2.2.1 q] at hq
  cases hq

/-- Each step keeps the invariant. -/
theorem CheckedInv.step (hI : CheckedInv C s) {a : Action Process Tx}
    (he : enabled C a s) : CheckedInv C (effect C a s) := by
  have hv : ∀ q, s.view q ⊆ (effect C a s).view q := fun q => view_subset_effect a s q
  have hs : s.sent ⊆ (effect C a s).sent := sent_subset_effect a s
  cases a with
  | checkProposal p m0 =>
    obtain ⟨hchk, hmv, chain, S, rfl⟩ := he
    rw [effect_checkProposal] at hv hs ⊢
    intro q hq
    by_cases hqp : q = p
    · subst hqp
      refine ⟨chain, S, hv q hmv, fun hp => ?_⟩
      exact Or.inr ⟨hp, rfl⟩
    · have hq' : s.checkedProposal q = true := by
        have : Function.update s.checkedProposal p true q = true := hq
        rwa [Function.update_of_ne hqp] at this
      obtain ⟨ch, S0, h1, h2⟩ := hI q hq'
      exact ⟨ch, S0, hv q h1, fun hp => hs (h2 hp)⟩
  | fireTimer p =>
    rw [effect_fireTimer] at hv hs ⊢
    intro q hq
    obtain ⟨ch, S0, h1, h2⟩ := hI q hq
    exact ⟨ch, S0, hv q h1, fun hp => hs (h2 hp)⟩
  | nextIteration p c0 c0' =>
    rw [effect_nextIteration] at hv hs ⊢
    intro q hq
    have hqp : q ≠ p := by
      rintro rfl
      have : Function.update s.checkedProposal q false q = true := hq
      rw [Function.update_self] at this
      cases this
    have hq' : s.checkedProposal q = true := by
      have : Function.update s.checkedProposal p false q = true := hq
      rwa [Function.update_of_ne hqp] at this
    obtain ⟨ch, S0, h1, h2⟩ := hI q hq'
    have hit : Function.update s.iteration p (s.iteration p + 1) q = s.iteration q :=
      Function.update_of_ne hqp _ _
    show ∃ chain S, Message.propose (C.Leader (Function.update s.iteration p (s.iteration p + 1) q))
        (Function.update s.iteration p (s.iteration p + 1) q) chain S
          ∈ Function.update s.view p (s.view p ∪ expand (nextMsgs C s p c0 c0')) q
      ∧ (ProposalPasses C (Function.update s.iteration p (s.iteration p + 1) q) chain S →
          Message.vote ⟨q, Function.update s.iteration p (s.iteration p + 1) q,
            chain.getLastD .genesis⟩ ∈ s.sent ∪ nextMsgs C s p c0 c0')
    rw [hit]
    exact ⟨ch, S0, hv q h1, fun hp => hs (h2 hp)⟩
  | deliver p =>
    intro q hq
    obtain ⟨ch, S0, h1, h2⟩ := hI q hq
    exact ⟨ch, S0, hv q h1, h2⟩
  | faultyStep p m c0 =>
    intro q hq
    obtain ⟨ch, S0, h1, h2⟩ := hI q hq
    exact ⟨ch, S0, hv q h1, h2⟩
  | input p tx => exact hI

/-- Each reachable state satisfies the invariant. -/
theorem checkedInv_of_reachable (hr : Reachable C s) : CheckedInv C s := by
  induction hr with
  | init hi => exact CheckedInv.init hi
  | step _ _ he ih => exact ih.step he

/-- A process whose timer fired voted for ⊥ₕ in its iteration h. -/
def TimerVote (s : State Process Tx) : Prop :=
  ∀ q, s.timerFired q = true →
    Message.vote ⟨q, s.iteration q, .dummy (s.iteration q)⟩ ∈ s.sent

omit [DecidableEq Process] [DecidableEq Tx] in
/-- No timer fired in the initial state. -/
theorem TimerVote.init (hi : Init C s) : TimerVote s := by
  intro q hq
  rw [hi.2.1 q] at hq
  cases hq

/-- Each step keeps the invariant. -/
theorem TimerVote.step (hI : TimerVote s) {a : Action Process Tx} :
    TimerVote (effect C a s) := by
  have hs : s.sent ⊆ (effect C a s).sent := sent_subset_effect a s
  cases a with
  | checkProposal p m0 =>
    intro q hq
    have hq' : s.timerFired q = true := by
      rw [effect_checkProposal] at hq
      exact hq
    have := hs (hI q hq')
    rw [effect_checkProposal] at this ⊢
    exact this
  | fireTimer p =>
    intro q hq
    by_cases hqp : q = p
    · subst hqp
      rw [effect_fireTimer]
      exact Or.inr rfl
    · have hq' : s.timerFired q = true := by
        rw [effect_fireTimer] at hq
        have : Function.update s.timerFired p true q = true := hq
        rwa [Function.update_of_ne hqp] at this
      have := hs (hI q hq')
      rw [effect_fireTimer] at this ⊢
      exact this
  | nextIteration p c0 c0' =>
    intro q hq
    rw [effect_nextIteration] at hq
    have hqp : q ≠ p := by
      rintro rfl
      have : Function.update s.timerFired q false q = true := hq
      rw [Function.update_self] at this
      cases this
    have hq' : s.timerFired q = true := by
      have : Function.update s.timerFired p false q = true := hq
      rwa [Function.update_of_ne hqp] at this
    have := hs (hI q hq')
    rw [effect_nextIteration] at this ⊢
    have hit : Function.update s.iteration p (s.iteration p + 1) q = s.iteration q :=
      Function.update_of_ne hqp _ _
    show Message.vote ⟨q, Function.update s.iteration p (s.iteration p + 1) q,
      .dummy (Function.update s.iteration p (s.iteration p + 1) q)⟩ ∈ s.sent ∪ nextMsgs C s p c0 c0'
    rw [hit]
    exact this
  | deliver p => exact hI
  | faultyStep p m c => exact hI
  | input p tx => exact hI

/-- Each reachable state satisfies the invariant. -/
theorem timerVote_of_reachable (hr : Reachable C s) : TimerVote s := by
  induction hr with
  | init hi => exact TimerVote.init hi
  | step _ _ _ ih => exact ih.step

/-- A vote for a block other than ⊥ₕ comes from a proposal of the leader of h in
the view of the voter. The proposal passes the checks of step 3, and the block is
its last block. -/
def VoteSrc (C : Config Process) (s : State Process Tx) : Prop :=
  ∀ r h b, Message.vote ⟨r, h, b⟩ ∈ s.sent → b ≠ .dummy h →
    ∃ chain S, Message.propose (C.Leader h) h chain S ∈ s.view r
      ∧ ProposalPasses C h chain S ∧ b = chain.getLastD .genesis

omit [DecidableEq Process] in
/-- The initial pool holds no vote. -/
theorem VoteSrc.init (hi : Init C s) : VoteSrc C s := by
  intro r h b hm
  rw [hi.2.2.2.2.2] at hm
  obtain ⟨_, h0⟩ := hm
  unfold initProposal at h0
  cases h0

/-- Each step keeps the invariant. -/
theorem VoteSrc.step (hI : VoteSrc C s) {a : Action Process Tx}
    (he : enabled C a s) : VoteSrc C (effect C a s) := by
  have hv : ∀ q, s.view q ⊆ (effect C a s).view q := fun q => view_subset_effect a s q
  cases a with
  | checkProposal p m0 =>
    obtain ⟨hchk, hmv, chain, S, rfl⟩ := he
    rw [effect_checkProposal]
    intro r h b hm hb
    rcases hm with hm | hm
    · obtain ⟨ch, S0, h1, h2, h3⟩ := hI r h b hm hb
      have := hv r h1
      rw [effect_checkProposal] at this
      exact ⟨ch, S0, this, h2, h3⟩
    · obtain ⟨hp, he'⟩ := (hm : ProposalPasses C (s.iteration p) chain S ∧ _)
      simp only [Message.vote.injEq, Vote.mk.injEq] at he'
      obtain ⟨rfl, rfl, rfl⟩ := he'
      refine ⟨chain, S, ?_, hp, rfl⟩
      have := hv r hmv
      rw [effect_checkProposal] at this
      exact this
  | fireTimer p =>
    rw [effect_fireTimer]
    intro r h b hm hb
    rcases hm with hm | hm
    · obtain ⟨ch, S0, h1, h2, h3⟩ := hI r h b hm hb
      have := hv r h1
      rw [effect_fireTimer] at this
      exact ⟨ch, S0, this, h2, h3⟩
    · have h0 : Message.vote ⟨r, h, b⟩ = timerMsg s p := hm
      unfold timerMsg at h0
      simp only [Message.vote.injEq, Vote.mk.injEq] at h0
      obtain ⟨_, rfl, rfl⟩ := h0
      exact absurd rfl hb
  | nextIteration p c0 c0' =>
    rw [effect_nextIteration]
    intro r h b hm hb
    rcases hm with hm | hm
    · obtain ⟨ch, S0, h1, h2, h3⟩ := hI r h b hm hb
      have := hv r h1
      rw [effect_nextIteration] at this
      exact ⟨ch, S0, this, h2, h3⟩
    · exact absurd hm (vote_not_mem_nextMsgs C s p c0 c0' _)
  | deliver p =>
    intro r h b hm hb
    obtain ⟨ch, S0, h1, h2, h3⟩ := hI r h b hm hb
    exact ⟨ch, S0, hv r h1, h2, h3⟩
  | faultyStep p m c0 =>
    intro r h b hm hb
    obtain ⟨ch, S0, h1, h2, h3⟩ := hI r h b hm hb
    exact ⟨ch, S0, hv r h1, h2, h3⟩
  | input p tx => exact hI

/-- Each reachable state satisfies the invariant. -/
theorem voteSrc_of_reachable (hr : Reachable C s) : VoteSrc C s := by
  induction hr with
  | init hi => exact VoteSrc.init hi
  | step _ _ he ih => exact ih.step he

end Votes

/-! ## Blockchains in a view -/

section InView

variable [DecidableEq Process] [DecidableEq Tx] {C : Config Process}
  {s : State Process Tx}

/-- A forwarded blockchain of the pool that is in a view is a notarized blockchain
of this view. -/
theorem notarizedChain_of_forwarded (hr : Reachable C s) {p q : Process}
    {c : List (Block Tx)} {S : Set (Vote Process Tx)}
    (hm : Message.notarized p c S ∈ s.sent) (hv : Message.notarized p c S ∈ s.view q) :
    NotarizedChain C (s.view q) c := by
  obtain ⟨hb, hn⟩ := notarizedInv_of_reachable hr p c S hm
  have hc := viewClosed_of_reachable hr
  refine ⟨hb, fun i hi h1 => ?_⟩
  obtain ⟨Q, hQ, hv'⟩ := hn i hi h1
  exact ⟨Q, hQ, fun r hr' => hc q _ hv _ (hv' r hr')⟩

/-- A proposal that passes the checks and is in a view gives a notarized blockchain of
this view, if the view has a notarization for the last block of the proposal. -/
theorem notarizedChain_of_proposal (hr : Reachable C s) {p q : Process} {h : Nat}
    {chain : List (Block Tx)} {S : Set (Vote Process Tx)}
    (hpp : ProposalPasses C h chain S) (hv : Message.propose p h chain S ∈ s.view q)
    (hlast : HasNotarization C (s.view q) h (chain.getLastD .genesis)) :
    NotarizedChain C (s.view q) chain := by
  have hc := viewClosed_of_reachable hr
  obtain ⟨hb, hlen, _, hS⟩ := hpp
  refine ⟨hb, fun i hi h1 => ?_⟩
  by_cases hih : i < h
  · obtain ⟨Q, hQ, hv'⟩ := hS i hi h1 hih
    exact ⟨Q, hQ, fun r hr' => hc q _ hv _ (hv' r hr')⟩
  · have hih' : i = h := by omega
    subst hih'
    rw [getLastD_eq_getElem_of_length hlen] at hlast
    exact hlast

/-- The iterations of the processes have an upper bound. -/
theorem iteration_bounded_of_reachable (hr : Reachable C s) :
    ∃ H, ∀ p, s.iteration p ≤ H := by
  induction hr with
  | init hi => exact ⟨1, fun p => by rw [hi.1 p]; exact Nat.le_refl _⟩
  | @step s0 a _ _ _ ih =>
    obtain ⟨H, hH⟩ := ih
    refine ⟨H + 1, fun q => ?_⟩
    cases a with
    | checkProposal p m0 =>
      rw [effect_checkProposal]
      exact Nat.le_succ_of_le (hH q)
    | fireTimer p =>
      rw [effect_fireTimer]
      exact Nat.le_succ_of_le (hH q)
    | nextIteration p c c' =>
      rw [effect_nextIteration]
      show Function.update s0.iteration p (s0.iteration p + 1) q ≤ H + 1
      by_cases hq : q = p
      · subst hq
        rw [Function.update_self]
        have := hH q
        omega
      · rw [Function.update_of_ne hq]
        exact Nat.le_succ_of_le (hH q)
    | deliver p => exact Nat.le_succ_of_le (hH q)
    | faultyStep p m c => exact Nat.le_succ_of_le (hH q)
    | input p tx => exact Nat.le_succ_of_le (hH q)

end InView

end SimplexLean.Async
