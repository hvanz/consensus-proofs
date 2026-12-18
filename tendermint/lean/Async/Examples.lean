/-
A concrete instance of the `Async` specification, and runs that show it is
not vacuous.

A specification whose guards cannot be satisfied type-checks, and proves every
invariant. Lean has no check for an action that can never occur. The runs
below show that each action can occur, as they do at the layers above.

The instance is four validators of weight 1, one of them faulty, and two
application-valid values. The fault model comes from `Weighting`, so these runs
also witness that the weighted quorum families of `Async/Model.lean` are
inhabited.

Each run threads `deliver` explicitly. A guard that reads a quorum or a
proposal now reads the acting validator's own pool, so the messages must
reach that validator before its guard can fire. This is the one structural
difference from `Byzantine/Examples.lean`.
-/
import Async.Invariants
import Async.Model

namespace TendermintLean.Async.Examples

open TendermintLean.Byzantine

/-- The instance has four validators. Validator 3 is the faulty one. -/
abbrev V := Fin 4

/-- The instance has two values, both application-valid. -/
abbrev Val := Fin 2

/-- This definition is the first value. -/
abbrev v0 : Val := 0

/-- This definition is the second value. -/
abbrev v1 : Val := 1

/-- The designated proposer of round 0 is honest, and the designated proposer
of every later round is the faulty validator. -/
instance instContext : Context V Val where
  valid := fun _ => true
  proposer := fun r => if r = 0 then 0 else 3
  validNonEmpty := ⟨v0, rfl⟩

/-- Four validators of weight 1, one of them faulty. This is the `3f+1` model
at `f = 1`, stated by weight. -/
noncomputable def w : Weighting V where
  weights := [(0, 1), (1, 1), (2, 1), (3, 1)]
  nodup := by decide
  faulty := {3}
  faultBound := by simp [wsum_cons, wsum_nil, Set.mem_singleton_iff]

/-- The fault model, with all three of its proof fields discharged by
weight. -/
noncomputable def F : FaultModel V := w.toFaultModel

/-- This definition is the state type of the instance. -/
abbrev St := State V Val

/-- This definition is the initial state. Every pool is empty. -/
def s0 : St := ⟨fun _ => LocalState.init, ∅, fun _ => ∅⟩

theorem init_s0 : Init s0 := ⟨fun _ => rfl, rfl, fun _ => rfl⟩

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
  [enabled, legal, effect, Action.agent, F, w, s0, LocalState.init,
   LockState.unset, State.broadcast, State.setLocal, State.setStep,
   State.deliverTo, Function.update_apply, Set.subset_def,
   Weighting.toFaultModel,
   Weighting.byzQuorum, Weighting.weakQuorum, Weighting.total,
   wsum_cons, wsum_nil,
   proposalsAt, sentProposals, proposalsFromProposerAt, votesAt, sentVotes,
   P0, P1, proposalMsg, prevoteMsg, precommitMsg, voteForFresh, voteForPOL,
   LockState.RoundLe, LockState.RoundLt])

/-! ## Run 1: the happy path

This run has one round, with no faulty participation. It ends in a decision.
It uses `propose`, `deliver`, `onProposalNoPOL`,
`onPrevoteQuorumValueFirstTime` and `onPrecommitQuorumValue`. -/

theorem run1_decides :
    ∃ s : St, Reachable F s ∧ (s.locals 0).decision = some v0 := by
  -- The honest proposer of round 0 proposes.
  have h1 := reachable_s0.step (a := .propose (0 : V) v0) (by discharge)
    (by discharge)
  -- The proposal reaches all three honest validators.
  have h2 := h1.step (a := .deliver (0 : V) {proposalMsg 0 0 v0 none})
    (by discharge) (by discharge)
  have h3 := h2.step (a := .deliver (1 : V) {proposalMsg 0 0 v0 none})
    (by discharge) (by discharge)
  have h4 := h3.step (a := .deliver (2 : V) {proposalMsg 0 0 v0 none})
    (by discharge) (by discharge)
  -- The three honest validators prevote the proposal.
  have h5 := h4.step (a := .onProposalNoPOL (0 : V) P0) (by discharge)
    (by discharge)
  have h6 := h5.step (a := .onProposalNoPOL (1 : V) P0) (by discharge)
    (by discharge)
  have h7 := h6.step (a := .onProposalNoPOL (2 : V) P0) (by discharge)
    (by discharge)
  -- The three prevotes reach all three honest validators.
  have h8 := h7.step (a := .deliver (0 : V)
    {prevoteMsg 0 0 (some v0), prevoteMsg 1 0 (some v0),
     prevoteMsg 2 0 (some v0)}) (by discharge)
    (by rintro x (rfl | rfl | rfl) <;> discharge)
  have h9 := h8.step (a := .deliver (1 : V)
    {prevoteMsg 0 0 (some v0), prevoteMsg 1 0 (some v0),
     prevoteMsg 2 0 (some v0)}) (by discharge)
    (by rintro x (rfl | rfl | rfl) <;> discharge)
  have h10 := h9.step (a := .deliver (2 : V)
    {prevoteMsg 0 0 (some v0), prevoteMsg 1 0 (some v0),
     prevoteMsg 2 0 (some v0)}) (by discharge)
    (by rintro x (rfl | rfl | rfl) <;> discharge)
  -- The polka {0, 1, 2} lets each of them lock and precommit.
  have h11 := h10.step (a := .onPrevoteQuorumValueFirstTime (0 : V) P0)
    (by discharge) (by
      refine ⟨by discharge, by discharge, ⟨{0, 1, 2}, by discharge, ?_⟩,
        by discharge⟩
      intro q hq
      refine ⟨⟨.prevote, q, 0, some v0⟩, ?_, rfl⟩
      rcases hq with rfl | rfl | rfl <;> discharge)
  have h12 := h11.step (a := .onPrevoteQuorumValueFirstTime (1 : V) P0)
    (by discharge) (by
      refine ⟨by discharge, by discharge, ⟨{0, 1, 2}, by discharge, ?_⟩,
        by discharge⟩
      intro q hq
      refine ⟨⟨.prevote, q, 0, some v0⟩, ?_, rfl⟩
      rcases hq with rfl | rfl | rfl <;> discharge)
  have h13 := h12.step (a := .onPrevoteQuorumValueFirstTime (2 : V) P0)
    (by discharge) (by
      refine ⟨by discharge, by discharge, ⟨{0, 1, 2}, by discharge, ?_⟩,
        by discharge⟩
      intro q hq
      refine ⟨⟨.prevote, q, 0, some v0⟩, ?_, rfl⟩
      rcases hq with rfl | rfl | rfl <;> discharge)
  -- The three precommits reach validator 0.
  have h14 := h13.step (a := .deliver (0 : V)
    {precommitMsg 0 0 (some v0), precommitMsg 1 0 (some v0),
     precommitMsg 2 0 (some v0)}) (by discharge)
    (by rintro x (rfl | rfl | rfl) <;> discharge)
  -- The commit quorum {0, 1, 2} lets validator 0 decide.
  have h15 := h14.step (a := .onPrecommitQuorumValue (0 : V) P0)
    (by discharge) (by
      refine ⟨by discharge, by discharge,
        ⟨{0, 1, 2}, by discharge, ?_⟩, by discharge⟩
      intro q hq
      refine ⟨⟨.precommit, q, 0, some v0⟩, ?_, rfl⟩
      rcases hq with rfl | rfl | rfl <;> discharge)
  exact ⟨_, h15, by discharge⟩

/-! ## Run 2: a Byzantine leader and a cross-round proof of lock

Round 0 reaches a polka but no decision. The three honest validators advance.
The faulty validator, which is the designated proposer of round 1, injects a
proposal whose proof of lock is the round 0 polka.

This run adds `faultyStep`, `advanceRound`, `onProposalWithPOL` in both of
its lock cases, `prevoteNil`, `precommitNil` and
`onPrevoteQuorumValueLateUpdate`. Both quorums it uses hold a faulty sender,
which is what `ByzQuorum` allows and a plain quorum does not. -/

theorem run2_late_update :
    ∃ s : St, Reachable F s ∧ (s.locals 0).valid = ⟨some v0, some 1⟩ := by
  -- Round 0: the honest proposer proposes, and two honest validators
  -- receive the proposal and prevote it.
  have h1 := reachable_s0.step (a := .propose (0 : V) v0) (by discharge)
    (by discharge)
  have h2 := h1.step (a := .deliver (1 : V) {proposalMsg 0 0 v0 none})
    (by discharge) (by discharge)
  have h3 := h2.step (a := .deliver (2 : V) {proposalMsg 0 0 v0 none})
    (by discharge) (by discharge)
  have h4 := h3.step (a := .onProposalNoPOL (1 : V) P0) (by discharge)
    (by discharge)
  have h5 := h4.step (a := .onProposalNoPOL (2 : V) P0) (by discharge)
    (by discharge)
  have h6 := h5.step (a := .faultyStep (3 : V) (prevoteMsg 3 0 (some v0)))
    (by discharge) (by discharge)
  -- Validator 1 receives the round 0 polka and locks on it.
  have h7 := h6.step (a := .deliver (1 : V)
    {prevoteMsg 1 0 (some v0), prevoteMsg 2 0 (some v0),
     prevoteMsg 3 0 (some v0)}) (by discharge)
    (by rintro x (rfl | rfl | rfl) <;> discharge)
  have h8 := h7.step (a := .onPrevoteQuorumValueFirstTime (1 : V) P0)
    (by discharge) (by
      refine ⟨by discharge, by discharge, ⟨{1, 2, 3}, by discharge, ?_⟩,
        by discharge⟩
      intro q hq
      refine ⟨⟨.prevote, q, 0, some v0⟩, ?_, rfl⟩
      rcases hq with rfl | rfl | rfl <;> discharge)
  -- All three honest validators give up on round 0.
  have h9 := h8.step (a := .advanceRound (0 : V)) (by discharge) (by discharge)
  have h10 := h9.step (a := .advanceRound (1 : V)) (by discharge)
    (by discharge)
  have h11 := h10.step (a := .advanceRound (2 : V)) (by discharge)
    (by discharge)
  -- The faulty designated proposer of round 1 injects its proposal.
  have h12 := h11.step (a := .faultyStep (3 : V) (proposalMsg 3 1 v0 (some 0)))
    (by discharge) (by discharge)
  -- Validator 1 is locked at round 0 and the proof of lock is round 0, so it
  -- prevotes the value.
  have h13 := h12.step (a := .deliver (1 : V) {proposalMsg 3 1 v0 (some 0)})
    (by discharge) (by discharge)
  have h14 := h13.step (a := .onProposalWithPOL (1 : V) P1) (by discharge) (by
    refine ⟨by discharge, by discharge, 0, rfl, by discharge,
      ⟨{1, 2, 3}, by discharge, ?_⟩⟩
    intro q hq
    refine ⟨⟨.prevote, q, 0, some v0⟩, ?_, rfl⟩
    rcases hq with rfl | rfl | rfl <;> discharge)
  -- Validator 2 is unlocked, and it needs the round 0 polka as well.
  have h15 := h14.step (a := .deliver (2 : V)
    {proposalMsg 3 1 v0 (some 0), prevoteMsg 1 0 (some v0), prevoteMsg 2 0 (some v0),
     prevoteMsg 3 0 (some v0)}) (by discharge)
    (by rintro x (rfl | rfl | rfl | rfl) <;> discharge)
  have h16 := h15.step (a := .onProposalWithPOL (2 : V) P1) (by discharge) (by
    refine ⟨by discharge, by discharge, 0, rfl, by discharge,
      ⟨{1, 2, 3}, by discharge, ?_⟩⟩
    intro q hq
    refine ⟨⟨.prevote, q, 0, some v0⟩, ?_, rfl⟩
    rcases hq with rfl | rfl | rfl <;> discharge)
  have h17 := h16.step (a := .faultyStep (3 : V) (prevoteMsg 3 1 (some v0)))
    (by discharge) (by discharge)
  -- Validator 0 gives up twice, then catches up on the round 1 polka.
  have h18 := h17.step (a := .prevoteNil (0 : V)) (by discharge)
    (by discharge)
  have h19 := h18.step (a := .precommitNil (0 : V)) (by discharge)
    (by discharge)
  have h20 := h19.step (a := .deliver (0 : V)
    {proposalMsg 3 1 v0 (some 0), prevoteMsg 1 1 (some v0), prevoteMsg 2 1 (some v0),
     prevoteMsg 3 1 (some v0)}) (by discharge)
    (by rintro x (rfl | rfl | rfl | rfl) <;> discharge)
  have h21 := h20.step (a := .onPrevoteQuorumValueLateUpdate (0 : V) P1)
    (by discharge) (by
      refine ⟨by discharge, by discharge, by discharge,
        ⟨{1, 2, 3}, by discharge, ?_⟩, by discharge⟩
      intro q hq
      refine ⟨⟨.prevote, q, 1, some v0⟩, ?_, rfl⟩
      rcases hq with rfl | rfl | rfl <;> discharge)
  exact ⟨_, h21, by discharge⟩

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
  -- Validator 1 receives the nil polka and precommits nil.
  have h4 := h3.step (a := .deliver (1 : V)
    {prevoteMsg 1 0 none, prevoteMsg 2 0 none, prevoteMsg 3 0 none})
    (by discharge) (by rintro x (rfl | rfl | rfl) <;> discharge)
  have h5 := h4.step (a := .onPrevoteQuorumNil (1 : V)) (by discharge) (by
    refine ⟨by discharge, ⟨{1, 2, 3}, by discharge, ?_⟩⟩
    intro q hq
    refine ⟨⟨.prevote, q, 0, none⟩, ?_, rfl⟩
    rcases hq with rfl | rfl | rfl <;> discharge)
  -- Validator 1 moves to round 1 and sends there. So does the faulty one.
  have h6 := h5.step (a := .advanceRound (1 : V)) (by discharge) (by discharge)
  have h7 := h6.step (a := .prevoteNil (1 : V)) (by discharge) (by discharge)
  have h8 := h7.step (a := .faultyStep (3 : V) (prevoteMsg 3 1 none))
    (by discharge) (by discharge)
  -- Validator 2 receives two round 1 messages, a weak quorum, and skips.
  have h9 := h8.step (a := .deliver (2 : V)
    {prevoteMsg 1 1 none, prevoteMsg 3 1 none}) (by discharge)
    (by rintro x (rfl | rfl) <;> discharge)
  have h10 := h9.step (a := .skipRound (2 : V) 1) (by discharge) (by
    refine ⟨by discharge, ⟨{1, 3}, by discharge, ?_⟩, by discharge⟩
    intro q hq
    refine Or.inl (Or.inr ⟨⟨.prevote, q, 1, none⟩, ?_, rfl, rfl⟩)
    rcases hq with rfl | rfl <;> discharge)
  exact ⟨_, h10, by discharge⟩
