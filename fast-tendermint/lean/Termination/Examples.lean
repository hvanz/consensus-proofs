/-
A fair behavior of the timed specification, which shows that `Spec` and the
conditions of the termination theorem can be true together. The termination
theorem is thus not vacuous.

The instance `M1` has one correct process, which proposes in each round. The
behavior is the run of `M1` of the timed examples: the process decides in
round 0 in 7 steps, and then the state stays. No family of actions is enabled
at the last state, so each weak fairness condition holds.
-/
import Termination.Spec
import PartialSync.Examples

namespace FastTendermintLean.Termination.Examples

open FastTendermintLean.PartialSync FastTendermintLean.Temporal
open FastTendermintLean.Spec.Examples (V v0 M1)
open FastTendermintLean.PartialSync.Examples (T run1 run1_steps after after_succ init_s0)

/-- The behavior. -/
noncomputable def σ (k : Nat) : State (Fin 1) V := after M1 run1 k

/-- After the run, the state stays. -/
theorem σ_final {k : Nat} (hk : 7 ≤ k) : σ k = σ 7 := by
  unfold σ after
  rw [List.take_of_length_le (by simp [run1]; omega), List.take_of_length_le (by simp [run1])]

/-- A decision step changes nothing when the process already decided the
value. -/
theorem effect_tDecision_self {P : Type} [DecidableEq P] {M : Model P V} {s : State P V}
    {p : P} {v : V} (h : s.decision p = some v) : effect M T (.tDecision p v) s = s := by
  have hd : Function.update s.decision p (some v) = s.decision := by
    rw [← h]; exact Function.update_eq_self _ _
  simp only [effect, hd]

/-- The instance has one process. -/
theorem fin_one_eq_zero (p : Fin 1) : p = 0 := Subsingleton.elim _ _

set_option hygiene false in
/-- Discharge a fact of the last state. -/
local macro "discharge" : tactic => `(tactic| simp +decide
  [σ, after, enabled, effect, PartialSync.Examples.s0, FastTendermintLean.Async.Examples.s0,
   FastTendermintLean.Spec.Examples.s0, M1, T, broadcast, startRound, OFF,
   Timing.TimeoutPropose, Timing.TimeoutPrecommit, ProposedAmong, TickUseful, Pending,
   PartialSync.Examples.mem_available, PartialSync.Examples.mem_precommitsOf,
   Async.setPc, Async.LearnsAtIn, Async.TimeoutTest, Spec.ProposalFromProposer,
   Spec.freshPayload, Model.Correct, Model.SmallIn, Model.LargeIn, Model.LargeAnyIn,
   Model.SendersIn, Model.AnySendersIn, Model.card, Model.n, count_cons, ValidPair.none,
   Function.update_apply, run1, fin_one_eq_zero] at *)

/-- At the last state, the process decided `v0`. -/
theorem final_decision (p : Fin 1) : (σ 7).decision p = some v0 := by
  discharge

/-- No family of actions is enabled at the last state. -/
theorem no_family_enabled (f : Family (Fin 1) V) : ¬ FamEnabled M1 T f (σ 7) := by
  rintro ⟨a, hfa, he, hne⟩
  cases a with
  | tDecision p v =>
    rcases v with ⟨_ | _ | n, hv⟩
    · exact hne (effect_tDecision_self (final_decision p))
    · discharge
    · omega
  | tFaultyStep _ _ _ => cases hfa
  | tick =>
    discharge
    obtain ⟨⟨r, h1, _⟩, _⟩ := he
    by_cases hr : r = 0 <;> simp [hr] at h1
  | tQuorumAny p r =>
    discharge
    by_cases hr : r = 0 <;> simp [hr] at he
  | tOnTimeoutPrecommit p r w =>
    discharge
    by_cases hr : r = 0 <;> simp [hr] at he
  | _ => discharge

/-! ## The behavior satisfies the specification -/

/-- The behavior satisfies `Spec`. -/
theorem spec_σ : Spec M1 T σ := by
  refine ⟨init_s0 M1, fun k => ?_, fun f _ ⟨i, hi⟩ => ?_⟩
  · by_cases hk : k < run1.length
    · exact Or.inl ⟨run1[k], run1_steps k hk, after_succ M1 run1 hk⟩
    · right
      simp only [run1, List.length_cons, List.length_nil] at hk
      exact (σ_final (k := k + 1) (by omega)).trans (σ_final (k := k) (by omega)).symm
  · exfalso
    have := hi (i + 7) (Nat.le_add_right i 7)
    rw [σ_final (Nat.le_add_left 7 i)] at this
    exact no_family_enabled f this

/-- The conditions of the termination theorem hold in the instance. -/
theorem terminationConditions : TerminationConditions M1 T := by
  refine ⟨fun p _ r => ⟨r + 1, by omega, ?_⟩, by decide⟩
  rcases p with ⟨_ | n, hn⟩
  · rfl
  · omega

/-- The termination theorem is not vacuous: this behavior satisfies its
hypotheses, and the process decides. -/
theorem termination_not_vacuous :
    Spec M1 T σ ∧ TerminationConditions M1 T ∧ ∀ p : Fin 1, (σ 7).decision p = some v0 :=
  ⟨spec_σ, terminationConditions, final_decision⟩

end FastTendermintLean.Termination.Examples
