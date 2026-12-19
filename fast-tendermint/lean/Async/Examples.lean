/-
Finite behaviors of the asynchronous specification. Each action occurs in a
run, and each step of a run is enabled.

The instances are `M1` and `M6` of the untimed examples. `waitForValidStep`
needs a proposer whose valid round is two rounds old, while a small quorum
exists. In `M1` the process always sees its own precommit, so this action uses
`M6`: the process 0 expires its timer of round 0 with a set `E` that holds
only two precommits for `v0`.
-/
import Async.Spec
import Spec.Examples

namespace FastTendermintLean.Async.Examples

open FastTendermintLean.Spec.Examples (V v0 M1 M6)

/-- The initial state. -/
def s0 {P : Type} : State P FastTendermintLean.Spec.Examples.V :=
  { toState := FastTendermintLean.Spec.Examples.s0, pc := fun _ _ => .off }

theorem init_s0 {P : Type} : Init (s0 (P := P)) :=
  ⟨FastTendermintLean.Spec.Examples.init_s0, fun _ _ => rfl⟩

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

/-! ## A run of one process -/

/-- The precommits of round 0 that the process uses. -/
def E1 : Set (Msg (Fin 1) V) := Set.setOf (· = .precommit 0 0 (some v0))

/-- The run. -/
def run1 : List (Action (Fin 1) V) :=
  [.proposeAsync 0 v0, .freshProposal 0 v0, .quorumAny 0 0 E1,
   .onTimeoutPrecommitAt 0 0 E1 (some v0), .proposeAsync 0 v0, .reProposal 0 v0 0,
   .observation 0 v0, .decision 0 v0]

/-! ## A run of six processes

The faulty process 5 proposes `v0` in round 0. The processes 1 and 2
precommit `v0`, and the processes 0, 3 and 4 precommit `nil` at the expiry of
their propose timers. The process 5 also precommits `v0`. The process 0
expires its timer of round 0 with the precommits of 0 to 4, so it does not
learn `v0`. In round 1 it proposes, and `WaitForValid` finds the small quorum
of round 0. -/

/-- The precommits of round 0 that the process 0 uses. -/
def E0 : Set (Msg (Fin 6) V) :=
  Set.setOf (· ∈ [.precommit 0 0 none, .precommit 1 0 (some v0), .precommit 2 0 (some v0),
    .precommit 3 0 none, .precommit 4 0 none])

/-- The run. -/
def run6 : List (Action (Fin 6) V) :=
  [.faultyStep 5 (.proposal 5 0 v0 (-1)), .freshProposal 1 v0, .freshProposal 2 v0,
   .faultyStep 5 (.precommit 5 0 (some v0)), .onTimeoutPropose 0, .onTimeoutPropose 3,
   .onTimeoutPropose 4, .quorumAny 0 0 E0, .onTimeoutPrecommitAt 0 0 E0 none,
   .waitForValidStep 0 0 v0]

/-! ## The steps of the runs -/

/-- The membership in `PrecommitsOf`. -/
theorem mem_precommitsOf {P : Type} {S : Set (Msg P V)} {r : Nat} {m : Msg P V} :
    m ∈ PrecommitsOf S r ↔ m ∈ S ∧ ∃ q x, m = Msg.precommit q r x := Iff.rfl

set_option hygiene false in
/-- Discharge a guard of a run. -/
local macro "discharge" : tactic => `(tactic| simp +decide
  [after, enabled, effect, s0, FastTendermintLean.Spec.Examples.s0, M1, M6, setPc,
   PrecommitsOf, LearnsAtIn, TimeoutTest, Set.subset_def,
   Spec.enabled, Spec.effect, Spec.Proposed, Spec.ProposalFromProposer, Spec.freshPayload,
   Spec.ReAccepts, Model.Correct, Model.SmallIn, Model.LargeIn, Model.LargeAnyIn,
   Model.SendersIn, Model.AnySendersIn, Model.card, Model.n, count_cons, ValidPair.none,
   Function.update_apply, mem_precommitsOf, Msg.WellFormed, run1, run6, E1, E0])

theorem run1_steps : ∀ k (hk : k < run1.length), enabled M1 run1[k] (after M1 run1 k)
  | 0, _ => by discharge
  | 1, _ => by discharge
  | 2, _ => by discharge
  | 3, _ => by discharge
  | 4, _ => by discharge
  | 5, _ => by discharge
  | 6, _ => by discharge
  | 7, _ => by discharge; exact ⟨0, by simp⟩
  | n + 8, hk => absurd hk (by simp [run1])

theorem run1_reachable : Reachable M1 (after M1 run1 8) :=
  reachable_after M1 run1 run1_steps 8 (by simp [run1])

theorem run6_steps : ∀ k (hk : k < run6.length), enabled M6 run6[k] (after M6 run6 k)
  | 0, _ => by discharge
  | 1, _ => by discharge
  | 2, _ => by discharge
  | 3, _ => by discharge
  | 4, _ => by discharge
  | 5, _ => by discharge
  | 6, _ => by discharge
  | 7, _ => by discharge
  | 8, _ => by discharge
  | 9, _ => by discharge
  | n + 10, hk => absurd hk (by simp [run6])

theorem run6_reachable : Reachable M6 (after M6 run6 10) :=
  reachable_after M6 run6 run6_steps 10 (by simp [run6])

/-- The process 0 of `run1` decides `v0`. -/
theorem run1_decides : (after M1 run1 8).decision 0 = some v0 := by discharge

/-- The process 0 of `run6` does not learn `v0` at L49, and the wait rule
sets its valid pair. -/
theorem run6_learns : (after M6 run6 9).valid 0 = ValidPair.none
    ∧ (after M6 run6 10).valid 0 = ⟨0, some v0⟩ := ⟨by discharge, by discharge⟩

end FastTendermintLean.Async.Examples
