/-
A concrete instance of the `PartialSync` level, and a run that shows that each
step can occur, `tick` included.

The instance has four processes, δ = 1, Δ = 2 and GST = 0. Process 3 is faulty.
The leader of iteration h is process (h + 2) mod 4, so L₁ = 3 is faulty and
L₂ = 0.
-/
import PartialSync.Spec

namespace SimplexLean.PartialSync.Examples

open SimplexLean.Async (CheckProposalGuard FireTimerGuard NextIterationGuard NoForgery
  checkFlags checkProposalEffect nextIterationEffect newProposal newBlock)

/-- The instance has four processes. -/
abbrev P := Fin 4

/-- The instance has two transactions. -/
abbrev T := Fin 2

/-- This definition is the configuration: four processes, the faulty process
3, and the leaders in turn from L₁ = 3. -/
def C : Config P where
  processes := [0, 1, 2, 3]
  processesNodup := by decide
  faulty := [3]
  faultyNodup := by decide
  faultySub := by decide
  faultBound := by decide
  Leader := fun h => ⟨(h + 2) % 4, Nat.mod_lt _ (by decide)⟩

/-- The timing constants: δ = 1, GST = 0 and Δ = 2. -/
def Tm : Timing where
  delta := 1
  gst := 0
  timerDelta := 2
  deltaLt := by decide

@[simp] theorem C_processes : C.processes = [0, 1, 2, 3] := rfl
@[simp] theorem C_faulty : C.faulty = [3] := rfl
@[simp] theorem C_Leader (h : Nat) : C.Leader h = ⟨(h + 2) % 4, Nat.mod_lt _ (by decide)⟩ := rfl
@[simp] theorem Tm_timerDelta : Tm.timerDelta = 2 := rfl

/-- The `Async` part of the initial state. L₁ is faulty, so the pool and the
views are empty. -/
def a0 : Async.State P T where
  iteration := fun _ => 1
  timerFired := fun _ => false
  checkedProposal := fun _ _ => false
  pending := fun _ => []
  view := fun _ => ∅
  sent := {m | C.Honest (C.Leader 1) ∧ m = initProposal C}
  forged := false

/-- This definition is the initial state. -/
def s0 : State P T where
  toState := a0
  now := 0
  sentTime := fun _ => 0
  timerExpiry := fun _ => 6
  enteredAt := fun _ h => if h = 1 then some 0 else none

theorem reachable_s0 : Reachable Tm C s0 :=
  .init ⟨⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩,
    rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- The three honest processes are a quorum. -/
theorem quorum012 : C.IsQuorum [0, 1, 2] := by simp +decide [Config.IsQuorum]

/-- A quorum of this instance has a member. -/
theorem quorum_ne_nil {Q : List P} (hQ : C.IsQuorum Q) : Q ≠ [] := by
  rintro rfl
  simp [Config.IsQuorum] at hQ

/-- Before the timers of iteration 1 fire, the clock can advance: in the
`Async` part of the initial state, no honest process can do a step. -/
theorem tickGuard_quiet (s : State P T) (hb : s.toState = a0)
    (hexp : ∀ p, s.timerExpiry p = 6) (hnow : s.now < 6) : TickGuard Tm C s := by
  have hview : ∀ p, C.Honest p → ∀ m, m ∉ s.view p := by
    intro p _ m hm
    rw [hb] at hm
    exact hm
  refine ⟨?_, ?_⟩
  · rintro p hp (⟨chain, S, hm, -⟩ | ⟨-, he⟩ | ⟨c, c', ⟨⟨-, hn⟩, hlen, -⟩⟩)
    · exact hview p hp _ hm
    · rw [hexp] at he; omega
    · rw [hb] at hlen
      obtain ⟨Q, hQ, hv⟩ := hn 1 (by simp [a0] at hlen; omega) (by omega)
      obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil Q (quorum_ne_nil hQ)
      exact hview p hp _ (hv q hq)
  · intro q _ m hm
    rw [hb] at hm
    exact absurd hm.1 (by simp [Config.Honest])

/-- The faulty L₁ proposes the block b₁ on the genesis block. -/
abbrev b1 : Block T := .block 1 [.genesis] []

/-- The proposal of the faulty L₁ for iteration 1. -/
abbrev prop1 : Message P T := .propose 3 1 [.genesis, b1] ∅

/-- The notarized blockchain b₀, ⊥₁. -/
abbrev d1 : List (Block T) := [.genesis, .dummy 1]

/-- The votes of the honest processes for ⊥₁. -/
abbrev dvotes1 : Set (Message P T) :=
  {.vote ⟨0, 1, .dummy 1⟩, .vote ⟨1, 1, .dummy 1⟩, .vote ⟨2, 1, .dummy 1⟩}

/-- The proposal of the faulty L₁ passes the checks of step 3. -/
theorem passes1 : ProposalPasses C 1 [.genesis, b1] (∅ : Set (Vote P T)) := by
  refine ⟨by unfold IsBlockchain; decide, rfl, by decide, ?_⟩
  intro i _ h1 h2
  omega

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

/-- This lemma finds the iteration in the guard of a step 3. -/
theorem exists_and_and_and_eq {α : Type} {p q r : α → Prop} {a : α} :
    (∃ h, p h ∧ q h ∧ r h ∧ a = h) ↔ p a ∧ q a ∧ r a :=
  ⟨fun ⟨_, hp, hq, hr, e⟩ => e ▸ ⟨hp, hq, hr⟩, fun ⟨hp, hq, hr⟩ => ⟨a, hp, hq, hr, rfl⟩⟩

/-- Discharge a guard, a legality condition or a fact about a state of the
run. -/
macro "discharge" : tactic => `(tactic| simp +decide
  [legal, enabled, timeGuard, effect, stamp, Async.legal, Async.enabled, Async.effect,
   CheckProposalGuard, FireTimerGuard, NextIterationGuard, NoForgery, Async.Forges,
   checkFlags, checkProposalEffect, nextIterationEffect, newProposal, newBlock,
   Async.State.multicast, Async.State.enterNext, Config.Honest, s0, a0, passes1,
   initProposal, expand, Message.inner, Message.sender, Function.update_apply,
   Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_insert_notation,
   Set.subset_def, exists_and_and_and_eq])

/-- Prove the guard of `tick` in a quiet state of the run. -/
macro "quiet" : tactic => `(tactic| exact tickGuard_quiet _ rfl (fun _ => rfl) (by
  simp [effect, s0]))

/-! ## The run

The clock goes from 0 to 6, and the timers of iteration 1 fire. Before that, the
faulty L₁ sends its proposal to process 0 only, and process 0 votes for it. The
three honest processes vote for ⊥₁, see the notarized blockchain b₀, ⊥₁, and
enter iteration 2 at time 6. L₂ = 0 got the transaction 0 as input, and it
proposes a block with it. -/

theorem run_nextIteration :
    ∃ s : State P T, Reachable Tm C s ∧ (∀ p ∈ ([0, 1, 2] : List P), s.iteration p = 2)
      ∧ s.enteredAt 0 2 = some 6 := by
  -- The clock goes from 0 to 6.
  have h1 := reachable_s0.step (a := .tick) trivial (by quiet)
  have h2 := h1.step (a := .tick) trivial (by quiet)
  have h3 := h2.step (a := .tick) trivial (by quiet)
  have h4 := h3.step (a := .tick) trivial (by quiet)
  have h5 := h4.step (a := .tick) trivial (by quiet)
  have h6 := h5.step (a := .tick) trivial (by quiet)
  -- The faulty L₁ sends its proposal to process 0 only, and process 0 votes for
  -- it.
  have h7 := h6.step (a := .step (.faultyStep (3 : P) prop1 (0 : P)))
    (by discharge) (by discharge)
  have h8 := h7.step (a := .step (.checkProposal (0 : P) prop1)) (by discharge)
    (by discharge)
  -- The environment gives the transaction 0 to L₂ = 0.
  have h9 := h8.step (a := .step (.input (0 : P) (0 : T))) (by discharge) (by discharge)
  -- The timers of iteration 1 fire, and each honest process votes for ⊥₁.
  have h10 := h9.step (a := .step (.fireTimer (0 : P))) (by discharge) (by discharge)
  have h11 := h10.step (a := .step (.fireTimer (1 : P))) (by discharge) (by discharge)
  have h12 := h11.step (a := .step (.fireTimer (2 : P))) (by discharge) (by discharge)
  -- Each honest process receives the votes for ⊥₁.
  have h13 := h12.step (a := .step (.deliver (0 : P) dvotes1)) (by discharge) (by discharge)
  have h14 := h13.step (a := .step (.deliver (1 : P) dvotes1)) (by discharge) (by discharge)
  have h15 := h14.step (a := .step (.deliver (2 : P) dvotes1)) (by discharge) (by discharge)
  -- Each honest process enters iteration 2. L₂ = 0 also proposes.
  have h16 := h15.step (a := .step (.nextIteration (0 : P) d1 d1)) (by discharge) (by
    unfold enabled Async.enabled NextIterationGuard
    refine ⟨⟨notarized_d1 _ ?_, ?_, fun _ => ⟨notarized_d1 _ ?_, ?_⟩⟩, ?_⟩ <;> discharge)
  have h17 := h16.step (a := .step (.nextIteration (1 : P) d1 d1)) (by discharge) (by
    unfold enabled Async.enabled NextIterationGuard
    refine ⟨⟨notarized_d1 _ ?_, ?_, ?_⟩, ?_⟩ <;> discharge)
  have h18 := h17.step (a := .step (.nextIteration (2 : P) d1 d1)) (by discharge) (by
    unfold enabled Async.enabled NextIterationGuard
    refine ⟨⟨notarized_d1 _ ?_, ?_, ?_⟩, ?_⟩ <;> discharge)
  exact ⟨_, h18, by discharge, by discharge⟩

end SimplexLean.PartialSync.Examples
