/-
Finite behaviors of the untimed specification. Each action occurs in a run, and
each step of a run is enabled. Thus no action has a guard that is always false.

There are two instances. `M1` has one correct process, which proposes in each
round. `M6` has six processes, and the process 5 is faulty and proposes in
round 0. A step of `onTimeoutPropose` needs a process that does not propose,
and `faultyStep` needs a faulty process, so these two actions use `M6`.
-/
import Spec.Spec

namespace FastTendermintLean.Spec.Examples

/-- The instances have two values, and each value is valid. -/
abbrev V := Fin 2

/-- This definition is the proposed value. -/
abbrev v0 : V := 0

/-- One correct process. It proposes in each round. -/
def M1 : Model (Fin 1) V where
  procs := [0]
  procs_nodup := by decide
  mem_procs := by decide
  faulty := fun _ => False
  f := 0
  faultBound := by simp [count_cons]
  resilience := by decide
  validate := fun _ => True
  validNonEmpty := ⟨v0, trivial⟩
  proposer := fun _ => 0

/-- Six processes. The process 5 is faulty and proposes in round 0. The
process 0 proposes in each other round. -/
def M6 : Model (Fin 6) V where
  procs := [0, 1, 2, 3, 4, 5]
  procs_nodup := by decide
  mem_procs := by decide
  faulty := fun p => p = 5
  f := 1
  faultBound := by simp [count_cons]
  resilience := by decide
  validate := fun _ => True
  validNonEmpty := ⟨v0, trivial⟩
  proposer := fun r => if r = 0 then 5 else 0

/-- The initial state. -/
def s0 {P : Type} : State P V where
  round := fun _ => 0
  step := fun _ => .propose
  valid := fun _ => ValidPair.none
  decision := fun _ => none
  sent := ∅

theorem init_s0 {P : Type} : Init (s0 (P := P)) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ h => h⟩

/-- The state after the first `k` actions of a run. -/
noncomputable def after {P : Type} [DecidableEq P] (M : Model P V) (run : List (Action P V))
    (k : Nat) : State P V :=
  (run.take k).foldl (fun s a => effect M a s) s0

/-- A run of enabled steps reaches each of its states. -/
theorem reachable_after {P : Type} [DecidableEq P] (M : Model P V) (run : List (Action P V))
    (h : ∀ k (hk : k < run.length), enabled M run[k] (after M run k)) :
    ∀ k, k ≤ run.length → Reachable M (after M run k) := by
  intro k
  induction k with
  | zero => intro _; exact .init init_s0
  | succ k ih =>
    intro hk
    refine .step (ih (by omega)) ⟨run[k], h k (by omega), ?_⟩
    unfold after
    rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem (by omega)]
    rfl

/-! ## A run of one process

The process proposes in round 0 and precommits. Its timer of round 0 expires,
and L49 sets its valid value. It proposes again in round 1 with its valid
round, precommits on the re-proposal, sees the small quorum of round 1, and
then decides. -/

/-- The run. -/
def run1 : List (Action (Fin 1) V) :=
  [.propose 0 ValidPair.none v0, .freshProposal 0 v0, .onTimeoutPrecommit 0 0 (some v0),
   .propose 0 ⟨0, some v0⟩ v0, .reProposal 0 v0 0, .observation 0 v0, .decision 0 v0]

/-- The run of the section "A late third precommit" below. -/
def runLate : List (Action (Fin 6) V) :=
  [.faultyStep 5 (.proposal 5 0 v0 (-1)), .freshProposal 1 v0, .freshProposal 2 v0,
   .onTimeoutPropose 0, .onTimeoutPropose 3, .onTimeoutPropose 4,
   .onTimeoutPrecommit 0 0 none, .faultyStep 5 (.precommit 5 0 (some v0)),
   .propose 0 ⟨0, some v0⟩ v0]

set_option hygiene false in
/-- Discharge a guard of a run. -/
local macro "discharge" : tactic => `(tactic| simp +decide
  [after, run1, runLate, enabled, effect, s0, M1, M6, Proposed, ProposalFromProposer, freshPayload,
   ReAccepts, LearnsAt, Model.Correct, Model.SmallIn, Model.LargeIn, Model.LargeAnyIn,
   Model.SendersIn, Model.AnySendersIn, Model.card, Model.n, count_cons, ValidPair.none,
   Function.update_apply, Msg.sender, Msg.WellFormed, WaitForValidResult])

theorem run1_steps : ∀ k (hk : k < run1.length), enabled M1 run1[k] (after M1 run1 k)
  | 0, _ => by discharge
  | 1, _ => by discharge
  | 2, _ => by discharge
  | 3, _ => by discharge
  | 4, _ => by discharge
  | 5, _ => by discharge
  | 6, _ => by discharge; exact ⟨0, by simp⟩
  | n + 7, hk => absurd hk (by simp [run1])

/-- The last state of the run is reachable, and the process decided `v0`. -/
theorem run1_decides :
    Reachable M1 (after M1 run1 7) ∧ (after M1 run1 7).decision 0 = some v0 :=
  ⟨reachable_after M1 run1 run1_steps 7 (by simp [run1]), by discharge⟩

/-- L49 sets the valid pair at the expiry of the timer of round 0. -/
theorem run1_learns : (after M1 run1 3).valid 0 = ⟨0, some v0⟩ := by discharge

/-! ## A run of six processes

The faulty process 5 sends a proposal. The correct process 0 does not
propose in round 0, so its propose timer expires. -/

/-- The run. -/
def run6 : List (Action (Fin 6) V) :=
  [.faultyStep 5 (.proposal 5 0 v0 (-1)), .onTimeoutPropose 0]

theorem run6_steps : ∀ k (hk : k < run6.length), enabled M6 run6[k] (after M6 run6 k)
  | 0, _ => by simp +decide [run6, enabled, M6, Msg.WellFormed]
  | 1, _ => by simp +decide [after, run6, enabled, effect, s0, M6, Model.Correct]
  | n + 2, hk => absurd hk (by simp [run6])

theorem run6_reachable : Reachable M6 (after M6 run6 2) :=
  reachable_after M6 run6 run6_steps 2 (by simp [run6])

/-! ## A late third precommit

The processes 1 and 2 precommit `v0` in round 0, and the processes 0, 3 and 4
precommit `nil`. The process 0 expires its timer of round 0 and does not learn
`v0`. Then the faulty process 5 sends a third precommit for `v0`. In round 1,
`WaitForValid` of the process 0 finds this small quorum, and L41 sets its
valid pair. -/

theorem runLate_steps : ∀ k (hk : k < runLate.length), enabled M6 runLate[k] (after M6 runLate k)
  | 0, _ => by discharge
  | 1, _ => by discharge
  | 2, _ => by discharge
  | 3, _ => by discharge
  | 4, _ => by discharge
  | 5, _ => by discharge
  | 6, _ => by discharge
  | 7, _ => by discharge
  | 8, _ => by discharge
  | n + 9, hk => absurd hk (by simp [runLate])

/-- The last state is reachable. The process 0 did not learn `v0` at L49,
and L41 set its valid pair in round 1. -/
theorem runLate_learns :
    Reachable M6 (after M6 runLate 9) ∧ (after M6 runLate 7).valid 0 = ValidPair.none
      ∧ (after M6 runLate 9).valid 0 = ⟨0, some v0⟩ :=
  ⟨reachable_after M6 runLate runLate_steps 9 (by simp [runLate]), by discharge, by discharge⟩

end FastTendermintLean.Spec.Examples
