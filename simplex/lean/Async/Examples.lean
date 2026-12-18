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
  checkedProposal := fun _ => false
  pending := fun _ => []
  view := fun p => {m | p = C.Leader 1 ∧ C.Honest p ∧ m = initProposal C}
  sent := {m | C.Honest (C.Leader 1) ∧ m = initProposal C}

theorem reachable_s0 : Reachable C s0 :=
  .init ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩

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

/-- Discharge a guard, a legality condition or a fact about a state of the
run. -/
macro "discharge" : tactic => `(tactic| simp +decide
  [legal, enabled, effect, CheckProposalGuard, FireTimerGuard, NextIterationGuard,
   NoForgery, checkProposalEffect, nextIterationEffect, newProposal, newBlock,
   State.multicast, State.enterNext, Config.Honest, s0, passes1,
   initProposal, expand, Message.inner, Message.sender, Function.update_apply,
   Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq])

/-- The proposal of L₁ for iteration 1. -/
abbrev prop1 : Message P T := initProposal C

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
  -- The proposal of L₁ reaches processes 1 and 2.
  have h2 := h1.step (a := .deliver (1 : P)) (by discharge) (by discharge)
  have h3 := h2.step (a := .deliver (2 : P)) (by discharge) (by discharge)
  -- The three honest processes check the proposal, and they vote for b₁.
  have h4 := h3.step (a := .checkProposal (0 : P) prop1) (by discharge) (by discharge)
  have h5 := h4.step (a := .checkProposal (1 : P) prop1) (by discharge) (by discharge)
  have h6 := h5.step (a := .checkProposal (2 : P) prop1) (by discharge) (by discharge)
  -- The faulty process 3 sends its vote for b₁ to process 0 only.
  have h7 := h6.step (a := .faultyStep (3 : P) (.vote ⟨3, 1, b1⟩) (0 : P))
    (by discharge) (by discharge)
  -- Each honest process receives the votes.
  have h8 := h7.step (a := .deliver (0 : P)) (by discharge) (by discharge)
  have h9 := h8.step (a := .deliver (1 : P)) (by discharge) (by discharge)
  have h10 := h9.step (a := .deliver (2 : P)) (by discharge) (by discharge)
  -- Each honest process sees the notarized blockchain b₀, b₁, and it enters
  -- iteration 2. Process 1 is L₂, so it also proposes on b₀, b₁.
  have h11 := h10.step (a := .nextIteration (0 : P) c1 c1) (by discharge) (by
    unfold enabled NextIterationGuard
    refine ⟨notarized_c1 _ ?_, ?_, ?_⟩ <;> discharge)
  have h12 := h11.step (a := .nextIteration (1 : P) c1 c1) (by discharge) (by
    unfold enabled NextIterationGuard
    refine ⟨notarized_c1 _ ?_, ?_, fun _ => ⟨notarized_c1 _ ?_, ?_⟩⟩ <;> discharge)
  have h13 := h12.step (a := .nextIteration (2 : P) c1 c1) (by discharge) (by
    unfold enabled NextIterationGuard
    refine ⟨notarized_c1 _ ?_, ?_, ?_⟩ <;> discharge)
  -- The timer of process 2 for iteration 2 fires.
  have h14 := h13.step (a := .fireTimer (2 : P)) (by discharge) (by discharge)
  -- Process 0 receives the finalize votes of processes 1 and 2.
  have h15 := h14.step (a := .deliver (0 : P)) (by discharge) (by discharge)
  exact ⟨_, h15, by discharge, finalized_c1 _ (by discharge) (by discharge)⟩

end SimplexLean.Async.Examples
