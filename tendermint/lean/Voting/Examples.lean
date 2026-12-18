/-
A concrete instance of the voting specification, and runs that show it is not
vacuous.

A specification whose guards cannot be satisfied type-checks, and proves
every invariant. The runs below show that each action can occur, as the runs
of the Byzantine layer do.

The instance has four validators, all honest, and two application-valid
values.
-/
import Voting.Spec

namespace TendermintLean.Voting.Examples

open TendermintLean.Abstract

/-- The instance has four validators, all honest. -/
abbrev V := Fin 4

/-- The instance has two values, both application-valid. -/
abbrev Val := Fin 2

/-- This definition is the first value. -/
abbrev v0 : Val := 0

/-- This definition is the second value. -/
abbrev v1 : Val := 1

/-- A quorum holds every validator except at most one. With four validators,
a quorum has at least `2f+1 = 3` validators. -/
def quorum : Set (Set V) := {Q | ∃ x, ∀ y, y ≠ x → y ∈ Q}

/-- Four validators leave a third one outside any two given validators. This
is the pigeonhole step of the quorum intersection axiom, at this size. -/
theorem exists_ne_ne : ∀ x₁ x₂ : V, ∃ p : V, p ≠ x₁ ∧ p ≠ x₂ := by decide

/-- This definition is the model of the instance. -/
def M : Model V Val where
  validators := Set.univ
  valid := fun _ => true
  quorum := quorum
  validatorsNonEmpty := ⟨0, trivial⟩
  validNonEmpty := ⟨v0, rfl⟩
  quorumSub := fun _ _ _ _ => trivial
  quorumIntersection := by
    rintro Q₁ ⟨x₁, h₁⟩ Q₂ ⟨x₂, h₂⟩
    obtain ⟨p, hp₁, hp₂⟩ := exists_ne_ne x₁ x₂
    exact ⟨p, h₁ p hp₁, h₂ p hp₂⟩

/-- This definition is the state type of the instance. -/
abbrev St := State V Val

/-- This definition is the initial state. -/
def s0 : St := ⟨∅, fun _ => LockState.unset, fun _ => none⟩

theorem init_s0 : Init s0 := ⟨rfl, fun _ => rfl, fun _ => rfl⟩

theorem reachable_s0 : Reachable M s0 := .init init_s0

/-- Discharge a guard, a legality condition, or a pool membership goal of the
concrete instance. -/
macro "discharge" : tactic => `(tactic| simp +decide
  [enabled, legal, effect, M, s0, LockState.unset, LockState.RoundLe,
   State.broadcast, State.setLocked, State.setDecision, Function.update_apply,
   ExistsProposal, sentProposals, votesAt, sentVotes,
   NoPrevoteAtOrAboveRound, NoHigherRoundPrevote, NoPrecommitAtOrAboveRound,
   proposalMsg, prevoteMsg, precommitMsg, or_assoc])

/-- The quorum `{0, 1, 2}` leaves out validator 3. -/
theorem quorum_012 : ({0, 1, 2} : Set V) ∈ M.quorum := ⟨3, by decide⟩

/-- The quorum `{1, 2, 3}` leaves out validator 0. -/
theorem quorum_123 : ({1, 2, 3} : Set V) ∈ M.quorum := ⟨0, by decide⟩

/-! ## Run 1: the happy path

This run has one round. It ends in a decision. It uses `propose`,
`prevoteValue`, `precommitValue` and `decide`. -/

theorem run1_decides :
    ∃ s : St, Reachable M s ∧ s.decision 0 = some v0 := by
  -- A proposal for `v0` at round 0, with no proof of lock.
  have h1 := reachable_s0.step (a := .propose 0 v0 none) (by discharge)
    (by discharge)
  -- Three validators prevote it. None of them is locked.
  have h2 := h1.step (a := .prevoteValue (0 : V) 0 v0) (by discharge)
    (by refine ⟨by discharge, by discharge, by discharge, by discharge, ?_⟩
        exact Or.inl (by discharge))
  have h3 := h2.step (a := .prevoteValue (1 : V) 0 v0) (by discharge)
    (by refine ⟨by discharge, by discharge, by discharge, by discharge, ?_⟩
        exact Or.inl (by discharge))
  have h4 := h3.step (a := .prevoteValue (2 : V) 0 v0) (by discharge)
    (by refine ⟨by discharge, by discharge, by discharge, by discharge, ?_⟩
        exact Or.inl (by discharge))
  -- The polka `{0, 1, 2}` lets each of them lock and precommit.
  have h5 := h4.step (a := .precommitValue (0 : V) 0 v0) (by discharge)
    (by refine ⟨by discharge, by discharge, by discharge,
          ⟨{0, 1, 2}, quorum_012, ?_⟩⟩
        intro q hq
        refine ⟨⟨.prevote, q, 0, some v0⟩, ?_, rfl⟩
        rcases hq with rfl | rfl | rfl <;> discharge)
  have h6 := h5.step (a := .precommitValue (1 : V) 0 v0) (by discharge)
    (by refine ⟨by discharge, by discharge, by discharge,
          ⟨{0, 1, 2}, quorum_012, ?_⟩⟩
        intro q hq
        refine ⟨⟨.prevote, q, 0, some v0⟩, ?_, rfl⟩
        rcases hq with rfl | rfl | rfl <;> discharge)
  have h7 := h6.step (a := .precommitValue (2 : V) 0 v0) (by discharge)
    (by refine ⟨by discharge, by discharge, by discharge,
          ⟨{0, 1, 2}, quorum_012, ?_⟩⟩
        intro q hq
        refine ⟨⟨.prevote, q, 0, some v0⟩, ?_, rfl⟩
        rcases hq with rfl | rfl | rfl <;> discharge)
  -- The commit quorum `{0, 1, 2}` lets validator 0 decide.
  have h8 := h7.step (a := .decide (0 : V) v0) (by discharge)
    (by refine ⟨by discharge, by discharge, 0, ⟨{0, 1, 2}, quorum_012, ?_⟩⟩
        intro q hq
        refine ⟨⟨.precommit, q, 0, some v0⟩, ?_, rfl⟩
        rcases hq with rfl | rfl | rfl <;> discharge)
  exact ⟨_, h8, by discharge⟩

/-! ## Run 2: the proof of lock unlocks a locked validator

Validator 0 locks `v0` at round 0. A polka for `v1` forms at round 1 without
it. Validator 0 then prevotes `v1` at round 2 through the third disjunct of
`prevoteValue`, which is the proof of lock rule.

The run adds `prevoteNil`, `precommitNil` and that third disjunct. Together
with run 1 it uses all 6 actions. -/

theorem run2_unlocks :
    ∃ s : St, Reachable M s ∧ s.locked 0 = ⟨some v0, some 0⟩
      ∧ prevoteMsg (0 : V) 2 (some v1) ∈ s.sent := by
  -- Round 0: a proposal for `v0`, and a polka for it among `{0, 1, 2}`.
  have h1 := reachable_s0.step (a := .propose 0 v0 none) (by discharge)
    (by discharge)
  have h2 := h1.step (a := .prevoteValue (0 : V) 0 v0) (by discharge)
    (by refine ⟨by discharge, by discharge, by discharge, by discharge, ?_⟩
        exact Or.inl (by discharge))
  have h3 := h2.step (a := .prevoteValue (1 : V) 0 v0) (by discharge)
    (by refine ⟨by discharge, by discharge, by discharge, by discharge, ?_⟩
        exact Or.inl (by discharge))
  have h4 := h3.step (a := .prevoteValue (2 : V) 0 v0) (by discharge)
    (by refine ⟨by discharge, by discharge, by discharge, by discharge, ?_⟩
        exact Or.inl (by discharge))
  -- Validator 0 alone precommits `v0`, and locks it at round 0.
  have h5 := h4.step (a := .precommitValue (0 : V) 0 v0) (by discharge)
    (by refine ⟨by discharge, by discharge, by discharge,
          ⟨{0, 1, 2}, quorum_012, ?_⟩⟩
        intro q hq
        refine ⟨⟨.prevote, q, 0, some v0⟩, ?_, rfl⟩
        rcases hq with rfl | rfl | rfl <;> discharge)
  -- Validator 3 gives up on round 0 and prevotes nil.
  have h6 := h5.step (a := .prevoteNil (3 : V) 0) (by discharge) (by discharge)
  -- Round 1: a proposal for `v1`, and a polka for it among `{1, 2, 3}`. None
  -- of those three is locked, so each takes the first disjunct.
  have h7 := h6.step (a := .propose 1 v1 none) (by discharge) (by discharge)
  have h8 := h7.step (a := .prevoteValue (1 : V) 1 v1) (by discharge)
    (by refine ⟨by discharge, by discharge, by discharge, by discharge, ?_⟩
        exact Or.inl (by discharge))
  have h9 := h8.step (a := .prevoteValue (2 : V) 1 v1) (by discharge)
    (by refine ⟨by discharge, by discharge, by discharge, by discharge, ?_⟩
        exact Or.inl (by discharge))
  have h10 := h9.step (a := .prevoteValue (3 : V) 1 v1) (by discharge)
    (by refine ⟨by discharge, by discharge, by discharge, by discharge, ?_⟩
        exact Or.inl (by discharge))
  -- Validator 3 gives up on round 1 and precommits nil.
  have h11 := h10.step (a := .precommitNil (3 : V) 1) (by discharge)
    (by discharge)
  -- Round 2: a proposal for `v1` that carries the round 1 polka.
  have h12 := h11.step (a := .propose 2 v1 (some 1)) (by discharge)
    (by discharge)
  -- Validator 0 is locked on `v0` at round 0. The round 1 polka for `v1` sits
  -- at or above the lock round and strictly below round 2, so the proof of
  -- lock rule lets it prevote `v1`.
  have h13 := h12.step (a := .prevoteValue (0 : V) 2 v1) (by discharge)
    (by refine ⟨by discharge, by discharge, by discharge, by discharge,
          Or.inr (Or.inr ⟨1, by decide, ⟨{1, 2, 3}, quorum_123, ?_⟩,
            by discharge⟩)⟩
        intro q hq
        refine ⟨⟨.prevote, q, 1, some v1⟩, ?_, rfl⟩
        rcases hq with rfl | rfl | rfl <;> discharge)
  exact ⟨_, h13, by discharge, by discharge⟩

/-- A proposal of the abstract layers has no sender. -/
theorem proposalMsg_sender (r : Nat) (v : Val) (vr : Option Nat) :
    (proposalMsg (Validator := V) r v vr).sender = none :=
  rfl

end TendermintLean.Voting.Examples
