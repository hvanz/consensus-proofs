/-
A concrete instance of the `Async` level, and a run that shows that each step
can occur.

A specification whose guards cannot be satisfied proves each invariant. The run
below shows that each of the six steps occurs. It also shows that an honest
process can see a finalized blockchain of height 1.

The instance has four processes. Process 3 is faulty. The leader of iteration
h is process (h + 3) mod 4, so L₁ = 0, L₂ = 1, L₃ = 2 and L₄ = 3.
-/
import Async.Spec

namespace SimplexLean.Async.Examples

/-- The instance has four processes. -/
abbrev P := Fin 4

/-- The instance has two transactions. -/
abbrev T := Fin 2

/-- This definition is the configuration: four processes, the faulty process
3, and the leaders in turn. -/
def C : Config P where
  processes := [0, 1, 2, 3]
  processesNodup := by decide
  faulty := [3]
  faultyNodup := by decide
  faultySub := by decide
  faultBound := by decide
  Leader := fun h => ⟨(h + 3) % 4, Nat.mod_lt _ (by decide)⟩

/-- The block of L₁ for iteration 1. -/
abbrev b1 : Block T := .block 1 [.genesis] []

/-- The notarized blockchain of height 1. -/
abbrev c1 : List (Block T) := [.genesis, b1]

/-- This definition is the initial state. -/
def s0 : State P T where
  iteration := fun _ => 1
  timerFired := fun _ => false
  checkedProposal := fun _ _ => false
  pending := fun _ => []
  view := fun _ => ∅
  sent := {m | C.Honest (C.Leader 1) ∧ m = initProposal C}
  forged := false

theorem reachable_s0 : Reachable C s0 :=
  .init ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩

@[simp] theorem C_processes : C.processes = [0, 1, 2, 3] := rfl
@[simp] theorem C_faulty : C.faulty = [3] := rfl
@[simp] theorem C_Leader (h : Nat) : C.Leader h = ⟨(h + 3) % 4, Nat.mod_lt _ (by decide)⟩ := rfl

/-- The three honest processes are a quorum. -/
theorem quorum012 : C.IsQuorum [0, 1, 2] := by simp +decide [Config.IsQuorum]

/-- The proposal of L₁ passes the checks of step 3. -/
theorem passes1 : ProposalPasses C 1 c1 (∅ : Set (Vote P T)) := by
  refine ⟨by unfold IsBlockchain; decide, rfl, by decide, ?_⟩
  intro i _ h1 h2
  omega

/-- A set with the votes of 0, 1 and 2 for b₁ has the notarized blockchain
of height 1. -/
theorem notarized_c1 (M : Set (Message P T))
    (h : ∀ q ∈ ([0, 1, 2] : List P), Message.vote ⟨q, 1, b1⟩ ∈ M) :
    NotarizedChain C M c1 := by
  refine ⟨by unfold IsBlockchain; decide, ?_⟩
  intro i hi h1
  have hi1 : i = 1 := by simp at hi; omega
  subst hi1
  exact ⟨[0, 1, 2], quorum012, h⟩

/-- A set with the votes of 0, 1 and 2 for b₁ and their finalize votes for
height 1 has the finalized blockchain of height 1. -/
theorem finalized_c1 (M : Set (Message P T))
    (hv : ∀ q ∈ ([0, 1, 2] : List P), Message.vote ⟨q, 1, b1⟩ ∈ M)
    (hf : ∀ q ∈ ([0, 1, 2] : List P), Message.finalize q 1 ∈ M) :
    FinalizedChain C M c1 :=
  .inr ⟨notarized_c1 M hv, by decide, ⟨[0, 1, 2], quorum012, hf⟩⟩

/-- This lemma finds the iteration in the guard of a step 3. -/
theorem exists_and_and_and_eq {α : Type} {p q r : α → Prop} {a : α} :
    (∃ h, p h ∧ q h ∧ r h ∧ a = h) ↔ p a ∧ q a ∧ r a :=
  ⟨fun ⟨_, hp, hq, hr, e⟩ => e ▸ ⟨hp, hq, hr⟩, fun ⟨hp, hq, hr⟩ => ⟨a, hp, hq, hr, rfl⟩⟩

/-- Discharge a guard, a legality condition or a fact about a state of the
run. -/
macro "discharge" : tactic => `(tactic| simp +decide
  [legal, enabled, effect, CheckProposalGuard, FireTimerGuard, NextIterationGuard,
   NoForgery, Forges, checkFlags, checkProposalEffect, nextIterationEffect, newProposal, newBlock,
   State.multicast, State.enterNext, Config.Honest, s0, passes1,
   initProposal, expand, Message.inner, Message.sender, Function.update_apply,
   Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_insert_notation,
   Set.subset_def, exists_and_and_and_eq])

/-- The proposal of L₁ for iteration 1. -/
abbrev prop1 : Message P T := initProposal C

/-- The votes of the honest processes for b₁. -/
abbrev votes1 : Set (Message P T) :=
  {.vote ⟨0, 1, b1⟩, .vote ⟨1, 1, b1⟩, .vote ⟨2, 1, b1⟩}

/-- The finalize votes of processes 0, 1 and 2 for height 1. -/
abbrev finals1 : Set (Message P T) := {.finalize 0 1, .finalize 1 1, .finalize 2 1}

/-! ## The run

The run uses each of the six steps. L₁ = 0 proposes b₁ in the initial state.
The honest processes 0, 1 and 2 vote for b₁, and the faulty process 3 sends its
vote to process 0 only. Each honest process enters iteration 2 and sends a
finalize vote for height 1, because its timer of iteration 1 did not fire. The
new leader L₂ = 1 proposes a block with the transaction 0 that it got as input.
Then the timer of process 2 for iteration 2 fires. At the end, process 0 sees
the finalized blockchain b₀, b₁. -/

theorem run_finalizes :
    ∃ s : State P T, Reachable C s ∧ (∀ p ∈ ([0, 1, 2] : List P), s.iteration p = 2)
      ∧ FinalizedChain C (s.view 0) c1 := by
  -- The environment gives the transaction 0 to process 1.
  have h1 := reachable_s0.step (a := .input (1 : P) (0 : T)) (by discharge) (by discharge)
  -- The proposal of L₁ reaches the three honest processes, L₁ included.
  have h2 := h1.step (a := .deliver (0 : P) {prop1}) (by discharge) (by discharge)
  have h3 := h2.step (a := .deliver (1 : P) {prop1}) (by discharge) (by discharge)
  have h4 := h3.step (a := .deliver (2 : P) {prop1}) (by discharge) (by discharge)
  -- The three honest processes check the proposal, and they vote for b₁.
  have h5 := h4.step (a := .checkProposal (0 : P) prop1) (by discharge) (by discharge)
  have h6 := h5.step (a := .checkProposal (1 : P) prop1) (by discharge) (by discharge)
  have h7 := h6.step (a := .checkProposal (2 : P) prop1) (by discharge) (by discharge)
  -- The faulty process 3 sends its vote for b₁ to process 0 only.
  have h8 := h7.step (a := .faultyStep (3 : P) (.vote ⟨3, 1, b1⟩) (0 : P))
    (by discharge) (by discharge)
  -- Each honest process receives the votes.
  have h9 := h8.step (a := .deliver (0 : P) votes1) (by discharge) (by discharge)
  have h10 := h9.step (a := .deliver (1 : P) votes1) (by discharge) (by discharge)
  have h11 := h10.step (a := .deliver (2 : P) votes1) (by discharge) (by discharge)
  -- Each honest process sees the notarized blockchain b₀, b₁, and it enters
  -- iteration 2. Process 1 is L₂, so it also proposes on b₀, b₁.
  have h12 := h11.step (a := .nextIteration (0 : P) c1 c1) (by discharge) (by
    unfold enabled NextIterationGuard
    refine ⟨notarized_c1 _ ?_, ?_, ?_⟩ <;> discharge)
  have h13 := h12.step (a := .nextIteration (1 : P) c1 c1) (by discharge) (by
    unfold enabled NextIterationGuard
    refine ⟨notarized_c1 _ ?_, ?_, fun _ => ⟨notarized_c1 _ ?_, ?_⟩⟩ <;> discharge)
  have h14 := h13.step (a := .nextIteration (2 : P) c1 c1) (by discharge) (by
    unfold enabled NextIterationGuard
    refine ⟨notarized_c1 _ ?_, ?_, ?_⟩ <;> discharge)
  -- The timer of process 2 for iteration 2 fires.
  have h15 := h14.step (a := .fireTimer (2 : P)) (by discharge) (by discharge)
  -- Process 0 receives the finalize votes of processes 0, 1 and 2.
  have h16 := h15.step (a := .deliver (0 : P) finals1) (by discharge) (by discharge)
  exact ⟨_, h16, by discharge, finalized_c1 _ (by discharge) (by discharge)⟩

/-- The notarized blockchain b₀, ⊥₁. -/
abbrev d1 : List (Block T) := [.genesis, .dummy 1]

/-- The votes of the honest processes for ⊥₁. -/
abbrev dvotes1 : Set (Message P T) :=
  {.vote ⟨0, 1, .dummy 1⟩, .vote ⟨1, 1, .dummy 1⟩, .vote ⟨2, 1, .dummy 1⟩}

/-- A set with the votes of 0, 1 and 2 for ⊥₁ has the notarized blockchain
b₀, ⊥₁. -/
theorem notarized_d1 (M : Set (Message P T))
    (h : ∀ q ∈ ([0, 1, 2] : List P), Message.vote ⟨q, 1, .dummy 1⟩ ∈ M) :
    NotarizedChain C M d1 := by
  refine ⟨by unfold IsBlockchain; decide, ?_⟩
  intro i hi h1
  have hi1 : i = 1 := by simp at hi; omega
  subst hi1
  exact ⟨[0, 1, 2], quorum012, h⟩

/-- The model has executions in which a process votes for a proposal after it
left the iteration of the proposal. The timers of iteration 1 fire, and process 1
enters iteration 2 with the notarized blockchain b₀, ⊥₁. Then the proposal of
L₁ reaches process 1, and process 1 votes for b₁. In iteration 2, before the
check, the pool does not have this vote. -/
theorem run_lateVote :
    ∃ s : State P T, Reachable C s ∧ s.iteration 1 = 2
      ∧ Message.vote ⟨1, 1, b1⟩ ∉ s.sent
      ∧ Reachable C (effect C (.checkProposal 1 prop1) s)
      ∧ Message.vote ⟨1, 1, b1⟩ ∈ (effect C (.checkProposal 1 prop1) s).sent := by
  -- The timers of iteration 1 fire, and each honest process votes for ⊥₁.
  have h1 := reachable_s0.step (a := .fireTimer (0 : P)) (by discharge) (by discharge)
  have h2 := h1.step (a := .fireTimer (1 : P)) (by discharge) (by discharge)
  have h3 := h2.step (a := .fireTimer (2 : P)) (by discharge) (by discharge)
  -- Process 1 receives the votes for ⊥₁, and it enters iteration 2. Process 1 is
  -- L₂, so it also proposes on b₀, ⊥₁.
  have h4 := h3.step (a := .deliver (1 : P) dvotes1) (by discharge) (by discharge)
  have h5 := h4.step (a := .nextIteration (1 : P) d1 d1) (by discharge) (by
    unfold enabled NextIterationGuard
    refine ⟨notarized_d1 _ ?_, ?_, fun _ => ⟨notarized_d1 _ ?_, ?_⟩⟩ <;> discharge)
  -- The proposal of L₁ reaches process 1, and process 1 votes for b₁.
  have h6 := h5.step (a := .deliver (1 : P) {prop1}) (by discharge) (by discharge)
  have h7 := h6.step (a := .checkProposal (1 : P) prop1) (by discharge) (by discharge)
  exact ⟨_, h6, by discharge, by discharge, h7, by discharge⟩

/-- The model has executions in which the sender of a message does not have its
own copy yet. The timer of process 0 fires, and process 0 multicasts its vote
for ⊥₁. The vote is in the pool, but not in the view of process 0. -/
theorem run_lateOwnCopy :
    ∃ s : State P T, Reachable C s ∧ Message.vote ⟨0, 1, .dummy 1⟩ ∈ s.sent
      ∧ Message.vote ⟨0, 1, .dummy 1⟩ ∉ s.view 0 := by
  have h1 := reachable_s0.step (a := .fireTimer (0 : P)) (by discharge) (by discharge)
  exact ⟨_, h1, by discharge, by discharge⟩

/-- The model has executions with a forgery. In the initial state, the faulty
process 3 sends to process 1 a finalize vote with the name of the honest process 0.
The step sets the flag `forged`. -/
theorem run_forgery : ∃ s : State P T, Reachable C s ∧ s.forged = true := by
  have h1 := reachable_s0.step (a := .faultyStep (3 : P) (.finalize 0 1) (1 : P))
    (by discharge) (by discharge)
  exact ⟨_, h1, by discharge⟩

end SimplexLean.Async.Examples
