/-
Finite behaviors of the timed specification. Each action occurs in a run, and
each step of a run is enabled.

The instances are `M1` and `M6` of the untimed examples. The run of `M1` is
the fair behavior of the termination examples: the process proposes, decides,
and then expires its precommit timer. The run of `M6` has the other actions,
and it follows the run of `M6` of the asynchronous examples. The process 0
expires its timer of round 0 before it receives the precommit of the faulty
process, so it does not learn `v0`.
-/
import PartialSync.Spec
import Async.Examples

namespace FastTendermintLean.PartialSync.Examples

open FastTendermintLean.Spec.Examples (V v0 M1 M6)

/-- The timing constants. The bound on the delay is large, so no deadline of
a delivery limits a run. -/
def T : Timing where
  Delta := 100
  GST := 0
  T0Propose := 1
  T0Precommit := 1
  TDeltaPropose := 2
  TDeltaPrecommit := 1
  deltaPos := by decide
  t0ProposePos := by decide
  t0PrecommitPos := by decide
  tDeltaProposePos := by decide
  tDeltaPrecommitPos := by decide

open Classical in
/-- The initial state. -/
noncomputable def s0 {P : Type} (M : Model P V) : State P V where
  toAsync := FastTendermintLean.Async.Examples.s0
  now := 0
  sentTime := fun _ => 0
  rcvd := fun _ => ∅
  proposeTimer := fun p => if M.proposer 0 = p then OFF else (T.TimeoutPropose 0 : Int)
  waitTimer := fun _ => OFF
  pcDeadline := fun _ _ => 0
  enteredAt := fun _ r => if r = 0 then 0 else OFF

variable {P : Type} [DecidableEq P]

omit [DecidableEq P] in
theorem init_s0 (M : Model P V) : Init M T (s0 M) :=
  ⟨FastTendermintLean.Async.Examples.init_s0, rfl, fun _ => rfl, fun _ _ => rfl,
   fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- The state after the first `k` actions of a run. -/
noncomputable def after (M : Model P V) (run : List (Action P V)) (k : Nat) : State P V :=
  (run.take k).foldl (fun s a => effect M T a s) (s0 M)

/-- The state after `k + 1` actions is the effect of action `k` on the state
after `k` actions. -/
theorem after_succ (M : Model P V) (run : List (Action P V)) {k : Nat} (hk : k < run.length) :
    after M run (k + 1) = effect M T run[k] (after M run k) := by
  unfold after
  rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem hk]
  rfl

/-- A run of enabled steps reaches each of its states. -/
theorem reachable_after (M : Model P V) (run : List (Action P V))
    (h : ∀ k (hk : k < run.length), enabled M T run[k] (after M run k)) :
    ∀ k, k ≤ run.length → Reachable M T (after M run k) := by
  intro k
  induction k with
  | zero => intro _; exact .init (init_s0 M)
  | succ k ih =>
    intro hk
    exact .step (ih (by omega)) ⟨run[k], h k (by omega), after_succ M run (by omega)⟩

omit [DecidableEq P] in
/-- The deadline of a delivery is at least `Delta`. -/
theorem delta_le_deadline (s : State P V) (m : Msg P V) : 100 ≤ DeliveryDeadline T s m := by
  unfold DeliveryDeadline
  split <;> simp [T]

/-! ## The runs -/

/-- The run of one process. -/
def run1 : List (Action (Fin 1) V) :=
  [.tPropose 0 v0, .tFreshProposal 0 v0, .tObservation 0 v0, .tQuorumAny 0 0,
   .tDecision 0 v0, .tick, .tOnTimeoutPrecommit 0 0 none]

/-- The run of six processes. -/
def run6 : List (Action (Fin 6) V) :=
  [.tFaultyStep 5 (.proposal 5 0 v0 (-1)) 1, .deliver 2, .tFreshProposal 1 v0,
   .tFreshProposal 2 v0, .tick, .tOnTimeoutPropose 0, .tOnTimeoutPropose 3,
   .tOnTimeoutPropose 4, .deliver 0, .tQuorumAny 0 0, .tOnTimeoutPropose 1,
   .tOnTimeoutPropose 2, .tick, .tOnTimeoutPrecommit 0 0 none,
   .tFaultyStep 5 (.precommit 5 0 (some v0)) 0, .tWaitForValidStep 0 0 v0, .tPropose 0 v0,
   .tReProposal 0 v0 0]

/-! ## The steps of the runs -/

omit [DecidableEq P] in
/-- The membership in `PrecommitsOf`. -/
theorem mem_precommitsOf {S : Set (Msg P V)} {r : Nat} {m : Msg P V} :
    m ∈ Async.PrecommitsOf S r ↔ m ∈ S ∧ ∃ q x, m = Msg.precommit q r x := Iff.rfl

omit [DecidableEq P] in
/-- The membership in `Available`. -/
theorem mem_available {s : State P V} {p : P} {m : Msg P V} :
    m ∈ Available s p ↔ m ∈ s.sent ∧ m ∉ s.rcvd p ∧ s.now ≥ s.sentTime m := Iff.rfl

set_option hygiene false in
/-- Discharge a guard of a run. -/
local macro "discharge" : tactic => `(tactic| simp +decide
  [after, enabled, effect, s0, FastTendermintLean.Async.Examples.s0,
   FastTendermintLean.Spec.Examples.s0, M1, M6, T, broadcast, startRound, OFF,
   Timing.TimeoutPropose, Timing.TimeoutPrecommit, ProposedAmong, CanCompute, TickUseful,
   Pending, mem_available, mem_precommitsOf, Async.setPc, Async.LearnsAtIn,
   Async.TimeoutTest, Spec.ProposalFromProposer, Spec.freshPayload, Spec.ReAccepts,
   Model.Correct, Model.SmallIn, Model.LargeIn, Model.LargeAnyIn, Model.SendersIn,
   Model.AnySendersIn, Model.card, Model.n, count_cons, ValidPair.none,
   Function.update_apply, Msg.WellFormed, run1, run6])

theorem run1_steps : ∀ k (hk : k < run1.length), enabled M1 T run1[k] (after M1 run1 k)
  | 0, _ => by discharge
  | 1, _ => by discharge
  | 2, _ => by discharge
  | 3, _ => by discharge
  | 4, _ => by discharge; exact ⟨0, by simp⟩
  | 5, _ => by discharge
  | 6, _ => by discharge
  | n + 7, hk => absurd hk (by simp [run1])

theorem run6_steps : ∀ k (hk : k < run6.length), enabled M6 T run6[k] (after M6 run6 k)
  | 0, _ => by discharge
  | 1, _ => by discharge
  | 2, _ => by discharge
  | 3, _ => by discharge
  | 4, _ => by
    refine ⟨by discharge, fun p _ => ?_, fun _ _ _ =>
      Nat.lt_of_lt_of_le (by discharge) (delta_le_deadline _ _)⟩
    rcases p with ⟨_ | _ | _ | _ | _ | _ | n, hn⟩ <;> first
      | omega
      | (exfalso; simp_all [M6, Model.Correct]; done)
      | (discharge <;> (intro x; by_cases hx : x = 0 <;> simp [hx]))
  | 5, _ => by discharge
  | 6, _ => by discharge
  | 7, _ => by discharge
  | 8, _ => by discharge
  | 9, _ => by discharge
  | 10, _ => by discharge
  | 11, _ => by discharge
  | 12, _ => by
    refine ⟨Or.inr ⟨0, by discharge, Or.inr (Or.inr ⟨0, by discharge, by discharge⟩)⟩,
      fun p _ => ?_, fun _ _ _ =>
      Nat.lt_of_lt_of_le (by discharge) (delta_le_deadline _ _)⟩
    rcases p with ⟨_ | _ | _ | _ | _ | _ | n, hn⟩ <;> first
      | omega
      | (exfalso; simp_all [M6, Model.Correct]; done)
      | (discharge <;> (intro x; by_cases hx : x = 0 <;> simp [hx]))
  | 13, _ => by discharge
  | 14, _ => by discharge
  | 15, _ => by discharge
  | 16, _ => by discharge
  | 17, _ => by discharge
  | n + 18, hk => absurd hk (by simp [run6])

theorem run6_reachable : Reachable M6 T (after M6 run6 18) :=
  reachable_after M6 run6 run6_steps 18 (by simp [run6])

/-- The wait rule sets the valid pair of the process 0, and the process 0
precommits `v0` on its re-proposal in round 1. -/
theorem run6_effects : (after M6 run6 16).valid 0 = ⟨0, some v0⟩
    ∧ Msg.precommit 0 1 (some v0) ∈ (after M6 run6 18).sent := ⟨by discharge, by discharge⟩

end FastTendermintLean.PartialSync.Examples
