/-
A concrete fair behavior of `PartialSync`, which shows that `Spec` and
`EveryHonestProposesAgain` can be true together. The termination theorem is
thus not vacuous.

The instance has four honest validators of weight 1, two valid values and a
round-robin proposer. The behavior decides in round 0 in 24 steps, with no tick,
and then stays at its last state. No family of actions is enabled at the last
state, so each weak fairness condition holds.
-/
import Termination.Theorem

namespace TendermintLean.Termination.Examples

open TendermintLean.PartialSync TendermintLean.Temporal
open TendermintLean.Byzantine (Context FaultModel LocalState)
open TendermintLean.Async (Weighting)

/-- The instance has four validators. -/
abbrev V := Fin 4

/-- The instance has two values, both valid. -/
abbrev Val := Fin 2

/-- This definition is the decided value. -/
abbrev v0 : Val := 0

/-- The proposer of round `r` is validator `r % 4`. -/
instance instContext : Context V Val where
  valid := fun _ => true
  proposer := fun r => ⟨r % 4, Nat.mod_lt _ (by decide)⟩
  validNonEmpty := ⟨v0, rfl⟩

/-- Four honest validators of weight 1. -/
noncomputable def W : Weighting V where
  weights := [(0, 1), (1, 1), (2, 1), (3, 1)]
  nodup := by decide
  faulty := ∅
  faultBound := by simp [wsum_cons, wsum_nil]

/-- The timing constants. -/
def T : Timing where
  delta := 1
  gst := 0
  t0Propose := 1
  t0Prevote := 1
  t0Precommit := 1
  tDelta := 1
  deltaPos := by decide
  t0ProposePos := by decide
  t0PrevotePos := by decide
  t0PrecommitPos := by decide
  tDeltaPos := by decide

/-- This definition is the initial state. -/
def s0 : State V Val where
  locals := fun _ => LocalState.init
  sentTime := fun _ => none
  rcvd := fun _ => ∅
  timer := fun _ k => if k = .propose then some (T.propose 0) else none
  now := 0
  enteredAt := fun _ r => if r = 0 then some 0 else none
  decidedRound := fun _ => none

theorem init_s0 : Init T s0 :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl, fun _ => rfl⟩

/-- This definition is the proposal of round 0. -/
def P0 : Proposal V Val := ⟨some 0, 0, v0, none⟩

/-- The 24 actions of the behavior. -/
def run : List (Action V Val) :=
  [.propose 0 v0, .deliver 1, .deliver 2, .deliver 3,
   .onProposalNoPOL 0 P0, .onProposalNoPOL 1 P0, .onProposalNoPOL 2 P0, .onProposalNoPOL 3 P0,
   .deliver 0, .deliver 1, .deliver 2, .deliver 3,
   .onPrevoteQuorumValueFirstTime 0 P0, .onPrevoteQuorumValueFirstTime 1 P0,
   .onPrevoteQuorumValueFirstTime 2 P0, .onPrevoteQuorumValueFirstTime 3 P0,
   .deliver 0, .deliver 1, .deliver 2, .deliver 3,
   .onPrecommitQuorumValue 0 P0, .onPrecommitQuorumValue 1 P0,
   .onPrecommitQuorumValue 2 P0, .onPrecommitQuorumValue 3 P0]

/-- The state after the first `k` actions of the run. -/
def σ (k : Nat) : State V Val :=
  (run.take k).foldl (fun s a => effect T a s) s0


/-- The state after `k + 1` actions is the effect of action `k` on the state
after `k` actions. -/
theorem σ_succ {k : Nat} (hk : k < run.length) : σ (k + 1) = effect T run[k] (σ k) := by
  unfold σ
  rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem hk]
  rfl

/-- After the run, the state stays. -/
theorem σ_stays {k : Nat} (hk : run.length ≤ k) : σ (k + 1) = σ k := by
  unfold σ
  rw [List.take_of_length_le hk, List.take_of_length_le (by omega)]

/-- Discharge a guard, a legality condition, or a pool fact of the instance. -/
macro "discharge" : tactic => `(tactic| simp +decide
  [σ, run, enabled, legal, effect, Action.agent, W, s0, LocalState.init,
   LockState.unset, State.broadcast, State.setLocal, State.setStep, State.setTimer,
   State.setTimers, State.setEnteredAt, State.setDecidedRound, State.receiveAvailable,
   available, sent, Function.update_apply, Set.subset_def,
   Weighting.toFaultModel, Weighting.byzQuorum, Weighting.weakQuorum, Weighting.total,
   wsum_cons, wsum_nil,
   Byzantine.proposalsAt, Byzantine.sentProposals, Byzantine.proposalsFromProposerAt,
   Byzantine.votesAt, Byzantine.sentVotes, Byzantine.voteSendersFor,
   P0, Byzantine.proposalMsg, prevoteMsg, precommitMsg, Byzantine.voteForFresh,
   LockState.RoundLe, LockState.RoundLt, T, Timing.propose, Set.Nonempty])

theorem step0 : legal W.toFaultModel run[0] ∧ enabled T W.toFaultModel run[0] (σ 0) :=
  by constructor <;> discharge

theorem step1 : legal W.toFaultModel run[1] ∧ enabled T W.toFaultModel run[1] (σ 1) :=
  by constructor <;> discharge

theorem step2 : legal W.toFaultModel run[2] ∧ enabled T W.toFaultModel run[2] (σ 2) :=
  by constructor <;> discharge

theorem step3 : legal W.toFaultModel run[3] ∧ enabled T W.toFaultModel run[3] (σ 3) :=
  by constructor <;> discharge

theorem step4 : legal W.toFaultModel run[4] ∧ enabled T W.toFaultModel run[4] (σ 4) :=
  by constructor <;> discharge

theorem step5 : legal W.toFaultModel run[5] ∧ enabled T W.toFaultModel run[5] (σ 5) :=
  by constructor <;> discharge

theorem step6 : legal W.toFaultModel run[6] ∧ enabled T W.toFaultModel run[6] (σ 6) :=
  by constructor <;> discharge

theorem step7 : legal W.toFaultModel run[7] ∧ enabled T W.toFaultModel run[7] (σ 7) :=
  by constructor <;> discharge

theorem step8 : legal W.toFaultModel run[8] ∧ enabled T W.toFaultModel run[8] (σ 8) :=
  ⟨by discharge, ⟨prevoteMsg 1 0 (some v0), by discharge⟩⟩

theorem step9 : legal W.toFaultModel run[9] ∧ enabled T W.toFaultModel run[9] (σ 9) :=
  ⟨by discharge, ⟨prevoteMsg 2 0 (some v0), by discharge⟩⟩

theorem step10 : legal W.toFaultModel run[10] ∧ enabled T W.toFaultModel run[10] (σ 10) :=
  ⟨by discharge, ⟨prevoteMsg 3 0 (some v0), by discharge⟩⟩

theorem step11 : legal W.toFaultModel run[11] ∧ enabled T W.toFaultModel run[11] (σ 11) :=
  ⟨by discharge, ⟨prevoteMsg 0 0 (some v0), by discharge⟩⟩

theorem step12 : legal W.toFaultModel run[12] ∧ enabled T W.toFaultModel run[12] (σ 12) :=
  by
  refine ⟨by discharge, by discharge, by discharge, ⟨Set.univ, by discharge, fun q _ => ?_⟩, by discharge⟩
  refine ⟨⟨.prevote, q, 0, some v0⟩, ?_, rfl⟩
  rcases q with ⟨_ | _ | _ | _ | n, hn⟩ <;> first | omega | discharge

theorem step13 : legal W.toFaultModel run[13] ∧ enabled T W.toFaultModel run[13] (σ 13) :=
  by
  refine ⟨by discharge, by discharge, by discharge, ⟨Set.univ, by discharge, fun q _ => ?_⟩, by discharge⟩
  refine ⟨⟨.prevote, q, 0, some v0⟩, ?_, rfl⟩
  rcases q with ⟨_ | _ | _ | _ | n, hn⟩ <;> first | omega | discharge

theorem step14 : legal W.toFaultModel run[14] ∧ enabled T W.toFaultModel run[14] (σ 14) :=
  by
  refine ⟨by discharge, by discharge, by discharge, ⟨Set.univ, by discharge, fun q _ => ?_⟩, by discharge⟩
  refine ⟨⟨.prevote, q, 0, some v0⟩, ?_, rfl⟩
  rcases q with ⟨_ | _ | _ | _ | n, hn⟩ <;> first | omega | discharge

theorem step15 : legal W.toFaultModel run[15] ∧ enabled T W.toFaultModel run[15] (σ 15) :=
  by
  refine ⟨by discharge, by discharge, by discharge, ⟨Set.univ, by discharge, fun q _ => ?_⟩, by discharge⟩
  refine ⟨⟨.prevote, q, 0, some v0⟩, ?_, rfl⟩
  rcases q with ⟨_ | _ | _ | _ | n, hn⟩ <;> first | omega | discharge

theorem step16 : legal W.toFaultModel run[16] ∧ enabled T W.toFaultModel run[16] (σ 16) :=
  ⟨by discharge, ⟨precommitMsg 1 0 (some v0), by discharge⟩⟩

theorem step17 : legal W.toFaultModel run[17] ∧ enabled T W.toFaultModel run[17] (σ 17) :=
  ⟨by discharge, ⟨precommitMsg 2 0 (some v0), by discharge⟩⟩

theorem step18 : legal W.toFaultModel run[18] ∧ enabled T W.toFaultModel run[18] (σ 18) :=
  ⟨by discharge, ⟨precommitMsg 3 0 (some v0), by discharge⟩⟩

theorem step19 : legal W.toFaultModel run[19] ∧ enabled T W.toFaultModel run[19] (σ 19) :=
  ⟨by discharge, ⟨precommitMsg 0 0 (some v0), by discharge⟩⟩

theorem step20 : legal W.toFaultModel run[20] ∧ enabled T W.toFaultModel run[20] (σ 20) :=
  by
  refine ⟨by discharge, by discharge, by discharge, ⟨Set.univ, by discharge, fun q _ => ?_⟩, by discharge⟩
  refine ⟨⟨.precommit, q, 0, some v0⟩, ?_, rfl⟩
  rcases q with ⟨_ | _ | _ | _ | n, hn⟩ <;> first | omega | discharge

theorem step21 : legal W.toFaultModel run[21] ∧ enabled T W.toFaultModel run[21] (σ 21) :=
  by
  refine ⟨by discharge, by discharge, by discharge, ⟨Set.univ, by discharge, fun q _ => ?_⟩, by discharge⟩
  refine ⟨⟨.precommit, q, 0, some v0⟩, ?_, rfl⟩
  rcases q with ⟨_ | _ | _ | _ | n, hn⟩ <;> first | omega | discharge

theorem step22 : legal W.toFaultModel run[22] ∧ enabled T W.toFaultModel run[22] (σ 22) :=
  by
  refine ⟨by discharge, by discharge, by discharge, ⟨Set.univ, by discharge, fun q _ => ?_⟩, by discharge⟩
  refine ⟨⟨.precommit, q, 0, some v0⟩, ?_, rfl⟩
  rcases q with ⟨_ | _ | _ | _ | n, hn⟩ <;> first | omega | discharge

theorem step23 : legal W.toFaultModel run[23] ∧ enabled T W.toFaultModel run[23] (σ 23) :=
  by
  refine ⟨by discharge, by discharge, by discharge, ⟨Set.univ, by discharge, fun q _ => ?_⟩, by discharge⟩
  refine ⟨⟨.precommit, q, 0, some v0⟩, ?_, rfl⟩
  rcases q with ⟨_ | _ | _ | _ | n, hn⟩ <;> first | omega | discharge


/-- Each action of the run is legal and enabled at its state. -/
theorem steps : ∀ k (hk : k < run.length),
    legal W.toFaultModel run[k] ∧ enabled T W.toFaultModel run[k] (σ k)
  | 0, _ => step0
  | 1, _ => step1
  | 2, _ => step2
  | 3, _ => step3
  | 4, _ => step4
  | 5, _ => step5
  | 6, _ => step6
  | 7, _ => step7
  | 8, _ => step8
  | 9, _ => step9
  | 10, _ => step10
  | 11, _ => step11
  | 12, _ => step12
  | 13, _ => step13
  | 14, _ => step14
  | 15, _ => step15
  | 16, _ => step16
  | 17, _ => step17
  | 18, _ => step18
  | 19, _ => step19
  | 20, _ => step20
  | 21, _ => step21
  | 22, _ => step22
  | 23, _ => step23
  | n + 24, hk => absurd hk (by simp [run])

/-- The run ends at index 24. -/
theorem σ_final {k : Nat} (hk : 24 ≤ k) : σ k = σ 24 := by
  unfold σ
  rw [List.take_of_length_le (by simp [run]; omega), List.take_of_length_le (by simp [run])]

/-! ## The last state -/

/-- At the last state, each validator has decided `v0` in round 0, with a lock
and a valid record at round 0. -/
theorem final_locals (p : V) : (σ 24).locals p =
    ⟨0, .decided, ⟨some v0, some 0⟩, ⟨some v0, some 0⟩, some v0⟩ := by
  rcases p with ⟨_ | _ | _ | _ | n, hn⟩ <;> first | omega | discharge

/-- At the last state, each timer is off. -/
theorem final_timer (p : V) (k : TimerKind) : (σ 24).timer p k = none := by
  rcases p with ⟨_ | _ | _ | _ | n, hn⟩ <;> cases k <;> first | omega | discharge

/-- At the last state, each validator holds each sent message. -/
theorem final_rcvd (p : V) (m : Message V Val) (hm : m ∈ sent (σ 24)) : m ∈ (σ 24).rcvd p := by
  simp only [sent, Set.mem_ofPred_eq] at hm
  revert hm
  rcases p with ⟨_ | _ | _ | _ | n, hn⟩ <;> first
    | omega
    | (discharge
       intro hm
       repeat' (split at hm)
       all_goals first | (subst_vars; discharge) | simp at hm)

/-- No family of actions is enabled at the last state. -/
theorem no_family_enabled (f : Family V) : ¬ FamEnabled T W.toFaultModel f (σ 24) := by
  rintro ⟨a, hfa, hl, he, _⟩
  cases a with
  | deliver p =>
    obtain ⟨m, hm, hr, _⟩ := he
    exact hr (final_rcvd p m hm)
  | faultyStep _ _ _ => cases hfa
  | tick =>
    rcases he.1 with ⟨⟨c, m⟩, _, hm, hr⟩ | ⟨c, _, k, t, ht, _, _⟩
    · exact hr (final_rcvd c m hm)
    · rw [final_timer] at ht
      cases ht
  | onPrevoteQuorumValueLateUpdate p _ =>
    simp only [enabled, final_locals] at he
    exact absurd (he.2.1 0 rfl) (Nat.lt_irrefl 0)
  | _ =>
    simp only [enabled, final_locals, final_timer] at he
    first
    | (obtain ⟨h1, _⟩ := he; cases h1)
    | (obtain ⟨h1, _⟩ := he; exact h1 rfl)
    | (obtain ⟨_, h2, _⟩ := he; simp [LockState.RoundLt] at h2)
    | simp at he

/-! ## The behavior satisfies the specification -/

/-- The behavior satisfies `Spec`. -/
theorem spec_σ : Spec T W σ := by
  refine ⟨init_s0, fun k => ?_, fun f _ ⟨i, hi⟩ => ?_⟩
  · by_cases hk : k < run.length
    · exact Or.inl ⟨run[k], (steps k hk).1, (steps k hk).2, σ_succ hk⟩
    · exact Or.inr (σ_stays (Nat.le_of_not_lt hk))
  · exfalso
    have := hi (i + 24) (Nat.le_add_right i 24)
    rw [σ_final (Nat.le_add_left 24 i)] at this
    exact no_family_enabled f this

/-- Each honest validator proposes again above each round. -/
theorem everyHonestProposesAgain : EveryHonestProposesAgain (Value := Val) W := by
  intro p _ b
  refine ⟨4 * (b + 1) + p.val, by omega, ?_⟩
  apply Fin.ext
  show (4 * (b + 1) + p.val) % 4 = p.val
  have := p.isLt
  omega

/-- The termination theorem is not vacuous: this behavior satisfies its
hypotheses, and each validator decides. -/
theorem termination_not_vacuous :
    Spec T W σ ∧ EveryHonestProposesAgain (Value := Val) W
      ∧ (∀ p, p ∉ W.faulty → p ∈ W.weights.map Prod.fst)
      ∧ ∀ p : V, ((σ 24).locals p).decision = some v0 := by
  refine ⟨spec_σ, everyHonestProposesAgain, fun p _ => ?_, fun p => by rw [final_locals]⟩
  rcases p with ⟨_ | _ | _ | _ | n, hn⟩ <;> first | omega | simp [W]

end TendermintLean.Termination.Examples
