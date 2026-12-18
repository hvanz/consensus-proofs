/-
A concrete instance of the specification, and runs that show it is not
vacuous.

A specification whose guards cannot be satisfied type-checks, and proves every
invariant. The runs below show that each of the 12 actions can fire in a
reachable state. They also show how each guard reads on concrete states.

The instance has four validators, one of them faulty, and two values that are
both application-valid.
-/
import Byzantine.Spec

namespace TendermintLean.Byzantine.Examples

/-- The instance has four validators. Validator 3 is the faulty one. -/
abbrev V := Fin 4

/-- The instance has two values, both application-valid. -/
abbrev Val := Fin 2

/-- This definition is the first value. -/
abbrev v0 : Val := 0

/-- This definition is the second value. -/
abbrev v1 : Val := 1

/-- The designated proposer of round 0 is honest, and the designated proposer
of every later round is the faulty validator.

`Context.proposer` can be any function from rounds to validators, and so it
can name a faulty proposer. The Byzantine layer exists to cover that case, so
the instance uses it. -/
instance instContext : Context V Val where
  valid := fun _ => true
  proposer := fun r => if r = 0 then 0 else 3
  validNonEmpty := ⟨v0, rfl⟩

/-- A Byzantine quorum holds every validator except at most one. With four
validators and one faulty validator this is the `2f+1 = 3` analogue. -/
def byzQuorum : Set (Set V) := {Q | ∃ x, ∀ y, y ≠ x → y ∈ Q}

/-- A weak quorum holds at least two validators. With one faulty validator
this is the `f+1 = 2` analogue. -/
def weakQuorum : Set (Set V) := {W | ∃ a b, a ≠ b ∧ a ∈ W ∧ b ∈ W}

/-- Three of the four validators are honest, so some honest validator avoids
any two given validators. This is the pigeonhole step of the Byzantine quorum
intersection axiom, at this size. -/
theorem exists_ne_ne_three : ∀ x₁ x₂ : V, ∃ p : V, p ≠ x₁ ∧ p ≠ x₂ ∧ p ≠ 3 := by
  decide

/-- Of two distinct validators, at least one is honest. -/
theorem ne_three_of_ne : ∀ a b : V, a ≠ b → a ≠ 3 ∨ b ≠ 3 := by decide

/-- This definition is the fault model. Validator 3 is faulty. -/
def F : FaultModel V where
  faulty := {3}
  byzQuorum := byzQuorum
  weakQuorum := weakQuorum
  honestNonEmpty := ⟨0, by decide⟩
  byzQuorumIntersection := by
    rintro Q₁ ⟨x₁, h₁⟩ Q₂ ⟨x₂, h₂⟩
    obtain ⟨p, hp₁, hp₂, hp₃⟩ := exists_ne_ne_three x₁ x₂
    exact ⟨p, h₁ p hp₁, h₂ p hp₂, by simpa using hp₃⟩
  weakQuorumHasHonest := by
    rintro W ⟨a, b, hab, ha, hb⟩
    rcases ne_three_of_ne a b hab with h | h
    · exact ⟨a, ha, by simpa using h⟩
    · exact ⟨b, hb, by simpa using h⟩

/-- This definition is the state type of the instance. -/
abbrev St := State V Val

/-- This definition is the initial state. -/
def s0 : St := ⟨fun _ => LocalState.init, ∅⟩

theorem init_s0 : Init s0 := ⟨fun _ => rfl, rfl⟩

theorem reachable_s0 : Reachable F s0 := .init init_s0


/-! ## Reading the instance -/

@[simp] theorem proposer_eq (r : Nat) :
    (Context.proposer Val r : V) = if r = 0 then 0 else 3 := rfl

@[simp] theorem valid_eq (v : Val) : Context.valid V v = true := rfl

/-- This definition is the proposal of the honest proposer of round 0, with
no proof of lock. -/
def P0 : Proposal V Val := ⟨some 0, 0, v0, none⟩

/-- The faulty proposer of round 1 injects this proposal. Its proof of lock
is the round 0 polka. -/
def P1 : Proposal V Val := ⟨some 3, 1, v0, some 0⟩

/-- Discharge a guard, a legality condition, or a pool membership goal of the
concrete instance. -/
macro "discharge" : tactic => `(tactic| simp +decide
  [enabled, legal, effect, Action.agent, F, s0, LocalState.init, LockState.unset,
   State.broadcast, State.setLocal, State.setStep, Function.update_apply,
   proposalsAt, sentProposals, proposalsFromProposerAt, votesAt, sentVotes,
   P0, P1, proposalMsg, prevoteMsg, precommitMsg, voteForFresh, voteForPOL,
   LockState.RoundLe, LockState.RoundLt])

/-! ## Run 1: the happy path

This run has one round, with no faulty participation. It ends in a decision.
It uses `propose`, `onProposalNoPOL`, `onPrevoteQuorumValueFirstTime` and
`onPrecommitQuorumValue`. -/

theorem run1_decides :
    ∃ s : St, Reachable F s ∧ (s.locals 0).decision = some v0 := by
  -- The honest proposer of round 0 proposes.
  have h1 := reachable_s0.step (a := .propose (0 : V) v0) (by discharge)
    (by discharge)
  -- The three honest validators prevote the proposal.
  have h2 := h1.step (a := .onProposalNoPOL (0 : V) P0) (by discharge)
    (by discharge)
  have h3 := h2.step (a := .onProposalNoPOL (1 : V) P0) (by discharge)
    (by discharge)
  have h4 := h3.step (a := .onProposalNoPOL (2 : V) P0) (by discharge)
    (by discharge)
  -- The polka {0, 1, 2} lets each of them lock and precommit.
  have h5 := h4.step (a := .onPrevoteQuorumValueFirstTime (0 : V) P0)
    (by discharge) (by
      refine ⟨by discharge, by discharge, ⟨{0, 1, 2}, ⟨3, by decide⟩, ?_⟩,
        by discharge⟩
      intro q hq
      refine ⟨⟨.prevote, q, 0, some v0⟩, ?_, rfl⟩
      rcases hq with rfl | rfl | rfl <;> discharge)
  have h6 := h5.step (a := .onPrevoteQuorumValueFirstTime (1 : V) P0)
    (by discharge) (by
      refine ⟨by discharge, by discharge, ⟨{0, 1, 2}, ⟨3, by decide⟩, ?_⟩,
        by discharge⟩
      intro q hq
      refine ⟨⟨.prevote, q, 0, some v0⟩, ?_, rfl⟩
      rcases hq with rfl | rfl | rfl <;> discharge)
  have h7 := h6.step (a := .onPrevoteQuorumValueFirstTime (2 : V) P0)
    (by discharge) (by
      refine ⟨by discharge, by discharge, ⟨{0, 1, 2}, ⟨3, by decide⟩, ?_⟩,
        by discharge⟩
      intro q hq
      refine ⟨⟨.prevote, q, 0, some v0⟩, ?_, rfl⟩
      rcases hq with rfl | rfl | rfl <;> discharge)
  -- The commit quorum {0, 1, 2} lets validator 0 decide.
  have h8 := h7.step (a := .onPrecommitQuorumValue (0 : V) P0) (by discharge)
    (by
      refine ⟨by discharge, by discharge,
        ⟨{0, 1, 2}, ⟨3, by decide⟩, ?_⟩, by discharge⟩
      intro q hq
      refine ⟨⟨.precommit, q, 0, some v0⟩, ?_, rfl⟩
      rcases hq with rfl | rfl | rfl <;> discharge)
  exact ⟨_, h8, by discharge⟩

/-! ## Run 2: a Byzantine leader and a cross-round proof of lock

Round 0 reaches a polka but no decision. The three honest validators advance.
The faulty validator, which is the designated proposer of round 1, injects a
proposal whose proof of lock is the round 0 polka, and the honest validators
act on it.

This run adds `faultyStep` (four times, once with a proposal from the
Byzantine leader), `advanceRound`, `onProposalWithPOL` in both of its lock
cases, `prevoteNil`, `precommitNil` and
`onPrevoteQuorumValueLateUpdate`. Both quorums it uses hold a faulty
sender, which is what `ByzQuorum` allows and a plain quorum does not. -/

theorem run2_decides :
    ∃ s : St, Reachable F s ∧ (s.locals 1).decision = some v0
      ∧ (s.locals 0).valid = ⟨some v0, some 1⟩ := by
  -- Round 0: the honest proposer proposes, two honest validators prevote,
  -- and the faulty validator prevotes as well.
  have h1 := reachable_s0.step (a := .propose (0 : V) v0) (by discharge)
    (by discharge)
  have h2 := h1.step (a := .onProposalNoPOL (1 : V) P0) (by discharge)
    (by discharge)
  have h3 := h2.step (a := .onProposalNoPOL (2 : V) P0) (by discharge)
    (by discharge)
  have h4 := h3.step (a := .faultyStep (3 : V) (prevoteMsg 3 0 (some v0)))
    (by discharge) (by discharge)
  -- Validator 1 locks on v0 at round 0.
  have h5 := h4.step (a := .onPrevoteQuorumValueFirstTime (1 : V) P0)
    (by discharge) (by
      refine ⟨by discharge, by discharge, ⟨{1, 2, 3}, ⟨0, by decide⟩, ?_⟩,
        by discharge⟩
      intro q hq
      refine ⟨⟨.prevote, q, 0, some v0⟩, ?_, rfl⟩
      rcases hq with rfl | rfl | rfl <;> discharge)
  -- All three honest validators give up on round 0.
  have h6 := h5.step (a := .advanceRound (0 : V)) (by discharge) (by discharge)
  have h7 := h6.step (a := .advanceRound (1 : V)) (by discharge) (by discharge)
  have h8 := h7.step (a := .advanceRound (2 : V)) (by discharge) (by discharge)
  -- The faulty designated proposer of round 1 injects its proposal.
  have h9 := h8.step (a := .faultyStep (3 : V) (proposalMsg 3 1 v0 (some 0)))
    (by discharge) (by discharge)
  -- Validator 1 is locked at round 0 and the proof of lock is round 0, so it
  -- prevotes the value. Validator 2 is unlocked and prevotes it too.
  have h10 := h9.step (a := .onProposalWithPOL (1 : V) P1) (by discharge) (by
    refine ⟨by discharge, by discharge, 0, rfl, by discharge,
      ⟨{1, 2, 3}, ⟨0, by decide⟩, ?_⟩⟩
    intro q hq
    refine ⟨⟨.prevote, q, 0, some v0⟩, ?_, rfl⟩
    rcases hq with rfl | rfl | rfl <;> discharge)
  have h11 := h10.step (a := .onProposalWithPOL (2 : V) P1) (by discharge) (by
    refine ⟨by discharge, by discharge, 0, rfl, by discharge,
      ⟨{1, 2, 3}, ⟨0, by decide⟩, ?_⟩⟩
    intro q hq
    refine ⟨⟨.prevote, q, 0, some v0⟩, ?_, rfl⟩
    rcases hq with rfl | rfl | rfl <;> discharge)
  have h12 := h11.step (a := .faultyStep (3 : V) (prevoteMsg 3 1 (some v0)))
    (by discharge) (by discharge)
  -- Validator 0 times out twice, then catches up on the round 1 polka.
  have h13 := h12.step (a := .prevoteNil (0 : V)) (by discharge) (by discharge)
  have h14 := h13.step (a := .precommitNil (0 : V)) (by discharge)
    (by discharge)
  have h15 := h14.step (a := .onPrevoteQuorumValueLateUpdate (0 : V) P1)
    (by discharge) (by
      refine ⟨by discharge, by discharge, by discharge,
        ⟨{1, 2, 3}, ⟨0, by decide⟩, ?_⟩, by discharge⟩
      intro q hq
      refine ⟨⟨.prevote, q, 1, some v0⟩, ?_, rfl⟩
      rcases hq with rfl | rfl | rfl <;> discharge)
  -- Validators 1 and 2 precommit the value at round 1.
  have h16 := h15.step (a := .onPrevoteQuorumValueFirstTime (1 : V) P1)
    (by discharge) (by
      refine ⟨by discharge, by discharge, ⟨{1, 2, 3}, ⟨0, by decide⟩, ?_⟩,
        by discharge⟩
      intro q hq
      refine ⟨⟨.prevote, q, 1, some v0⟩, ?_, rfl⟩
      rcases hq with rfl | rfl | rfl <;> discharge)
  have h17 := h16.step (a := .onPrevoteQuorumValueFirstTime (2 : V) P1)
    (by discharge) (by
      refine ⟨by discharge, by discharge, ⟨{1, 2, 3}, ⟨0, by decide⟩, ?_⟩,
        by discharge⟩
      intro q hq
      refine ⟨⟨.prevote, q, 1, some v0⟩, ?_, rfl⟩
      rcases hq with rfl | rfl | rfl <;> discharge)
  have h18 := h17.step (a := .faultyStep (3 : V) (precommitMsg 3 1 (some v0)))
    (by discharge) (by discharge)
  -- The commit quorum {1, 2, 3} holds the faulty sender, and validator 1
  -- decides.
  have h19 := h18.step (a := .onPrecommitQuorumValue (1 : V) P1)
    (by discharge) (by
      refine ⟨by discharge, by discharge,
        ⟨{1, 2, 3}, ⟨0, by decide⟩, ?_⟩, by discharge⟩
      intro q hq
      refine ⟨⟨.precommit, q, 1, some v0⟩, ?_, rfl⟩
      rcases hq with rfl | rfl | rfl <;> discharge)
  exact ⟨_, h19, by discharge, by discharge⟩

/-! ## Run 3: a nil polka and a round skip

This run adds the two actions that the first two runs leave untouched:
`onPrevoteQuorumNil` and `skipRound`. -/

theorem run3_skips :
    ∃ s : St, Reachable F s ∧ (s.locals 2).round = 1 := by
  -- Two honest validators and the faulty one prevote nil at round 0.
  have h1 := reachable_s0.step (a := .prevoteNil (1 : V)) (by discharge)
    (by discharge)
  have h2 := h1.step (a := .prevoteNil (2 : V)) (by discharge) (by discharge)
  have h3 := h2.step (a := .faultyStep (3 : V) (prevoteMsg 3 0 none))
    (by discharge) (by discharge)
  -- The nil polka makes validator 1 precommit nil.
  have h4 := h3.step (a := .onPrevoteQuorumNil (1 : V)) (by discharge) (by
    refine ⟨by discharge, ⟨{1, 2, 3}, ⟨0, by decide⟩, ?_⟩⟩
    intro q hq
    refine ⟨⟨.prevote, q, 0, none⟩, ?_, rfl⟩
    rcases hq with rfl | rfl | rfl <;> discharge)
  -- Validator 1 moves to round 1 and sends there. So does the faulty one.
  have h5 := h4.step (a := .advanceRound (1 : V)) (by discharge) (by discharge)
  have h6 := h5.step (a := .prevoteNil (1 : V)) (by discharge) (by discharge)
  have h7 := h6.step (a := .faultyStep (3 : V) (prevoteMsg 3 1 none))
    (by discharge) (by discharge)
  -- Validator 2 sees a weak quorum at round 1 and skips to it.
  have h8 := h7.step (a := .skipRound (2 : V) 1) (by discharge) (by
    refine ⟨by discharge, ⟨{1, 3}, ⟨1, 3, by decide, by decide,
      by decide⟩, ?_⟩, by discharge⟩
    intro q hq
    refine Or.inl (Or.inr ⟨⟨.prevote, q, 1, none⟩, ?_, rfl, rfl⟩)
    rcases hq with rfl | rfl <;> discharge)
  exact ⟨_, h8, by discharge⟩

/-- An unlocked validator prevotes the value of a proposal with a proof of
lock round, because `RoundLe` holds of the unset lock record for every
`vr`. -/
theorem voteForPOL_unlocked :
    voteForPOL (fun _ => true) (LocalState.init (Value := Val)) v1 0 = some v1 := by
  decide

/-- A proof of lock round at or above the current round does not enable
`onProposalWithPOL`, and a proposal with no proof of lock round does not
either. -/
theorem onProposalWithPOL_needs_lower_polRound (s : State V Val) (p : V)
    (prop : Proposal V Val)
    (h : ∀ vr ∈ prop.polRound, (s.locals p).round ≤ vr) :
    ¬ enabled F (.onProposalWithPOL p prop) s := by
  rintro ⟨-, -, vr, hvr, hlt, -⟩
  exact Nat.not_le.mpr hlt (h vr hvr)

/-- A faulty validator cannot send a proposal with no sender. -/
theorem faultyStep_needs_sender (s : State V Val) (p : V) (r : Nat) (v : Val)
    (vr : Option Nat) :
    ¬ enabled F (.faultyStep p (.prop ⟨none, r, v, vr⟩)) s := by
  intro h
  simp [enabled, Message.sender] at h

end TendermintLean.Byzantine.Examples
