/-
The number of faulty leaders in a row from the first iteration (design,
Section 5.3).

`leadingFaulty F σ` is X(σ), the number of faulty leaders in a row from the
first iteration of the schedule σ. The theorems of this module show that
X(σ) is the number x such that the first x leaders are faulty and the leader x
is honest, as in the proof of Theorem 5 of the paper.
-/
import Probability.FaultyRuns

namespace SimplexLean.Probability

variable {Process : Type}

section Runs

variable {F : List Process} {k : Nat} {σ : List Process}

/-- A run of faulty entries from the position 0 grows by one faulty entry. -/
theorem faultyRunAt_zero_succ (h : FaultyRunAt F 0 k σ) (h' : FaultyAt F k σ) :
    FaultyRunAt F 0 (k + 1) σ := by
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
  · exact h j hj
  · simpa using h'

end Runs

section Leading

variable [DecidableEq Process]

/-- This function gives X(σ), the number of faulty leaders in a row from the
first iteration of the schedule `σ`. -/
def leadingFaulty (F : List Process) : List Process → Nat
  | [] => 0
  | p :: σ => if p ∈ F then leadingFaulty F σ + 1 else 0

variable {F : List Process}

@[simp] theorem leadingFaulty_nil : leadingFaulty F [] = 0 := rfl

theorem leadingFaulty_cons (p : Process) (σ : List Process) :
    leadingFaulty F (p :: σ) = if p ∈ F then leadingFaulty F σ + 1 else 0 := rfl

/-- X(σ) is at most the number of iterations. -/
theorem leadingFaulty_le_length : ∀ σ : List Process, leadingFaulty F σ ≤ σ.length
  | [] => by simp
  | p :: σ => by
    have := leadingFaulty_le_length σ
    simp only [leadingFaulty_cons, List.length_cons]
    split <;> omega

/-- `j ≤ X(σ)` exactly when the first `j` entries of `σ` are faulty. -/
theorem le_leadingFaulty_iff :
    ∀ (σ : List Process) (j : Nat), j ≤ leadingFaulty F σ ↔ FaultyRunAt F 0 j σ
  | [], j => by
      cases j with
      | zero => simp [faultyRunAt_zero]
      | succ j =>
        simp only [FaultyRunAt, leadingFaulty_nil]
        exact ⟨fun h => absurd h (by omega), fun h => absurd (h 0 (by omega)) faultyAt_nil⟩
  | p :: σ, j => by
      cases j with
      | zero => simp [faultyRunAt_zero]
      | succ j =>
        rw [faultyRunAt_zero_succ_cons, leadingFaulty_cons]
        by_cases hp : p ∈ F
        · simp [hp, le_leadingFaulty_iff σ j]
        · simp [hp]

/-- The first X(σ) entries of `σ` are faulty. -/
theorem faultyRunAt_leadingFaulty (σ : List Process) :
    FaultyRunAt F 0 (leadingFaulty F σ) σ :=
  (le_leadingFaulty_iff σ _).1 (Nat.le_refl _)

/-- The entry X(σ) of `σ` does not exist, or it is not faulty. -/
theorem not_faultyAt_leadingFaulty (σ : List Process) : ¬ FaultyAt F (leadingFaulty F σ) σ := by
  intro h
  have := (le_leadingFaulty_iff σ (leadingFaulty F σ + 1)).2
    (faultyRunAt_zero_succ (faultyRunAt_leadingFaulty σ) h)
  omega

/-- X(σ) is the number x such that the first x entries of `σ` are faulty and the
entry x does not exist or is not faulty. -/
theorem eq_leadingFaulty_iff {σ : List Process} {x : Nat} :
    x = leadingFaulty F σ ↔ FaultyRunAt F 0 x σ ∧ ¬ FaultyAt F x σ := by
  constructor
  · rintro rfl
    exact ⟨faultyRunAt_leadingFaulty σ, not_faultyAt_leadingFaulty σ⟩
  · rintro ⟨h1, h2⟩
    refine Nat.le_antisymm ((le_leadingFaulty_iff σ x).2 h1) (Nat.le_of_not_lt fun hlt => ?_)
    have := (le_leadingFaulty_iff σ (x + 1)).1 hlt x (Nat.lt_succ_self x)
    exact h2 (by simpa using this)

/-- The leader of each iteration before the iteration X(σ) is faulty. -/
theorem mem_of_lt_leadingFaulty {σ : List Process} {i : Nat} (hi : i < leadingFaulty F σ)
    (h : i < σ.length) : σ[i] ∈ F := by
  have h1 := faultyRunAt_leadingFaulty (F := F) σ i hi
  rw [Nat.zero_add] at h1
  obtain ⟨_, hmem⟩ := faultyAt_iff.1 h1
  exact hmem

/-- If X(σ) is less than the number of iterations, the leader of the iteration
X(σ) is honest. -/
theorem notMem_getElem_leadingFaulty {σ : List Process} (h : leadingFaulty F σ < σ.length) :
    σ[leadingFaulty F σ] ∉ F :=
  fun hmem => not_faultyAt_leadingFaulty σ (faultyAt_iff.2 ⟨h, hmem⟩)

/-- Of the schedules of `m` iterations, f^j · n^(m−j) have X(σ) ≥ j, for j ≤ m. -/
theorem countP_le_leadingFaulty (C : Config Process) {j m : Nat} (hjm : j ≤ m) :
    (schedules C.processes m).countP (fun σ => decide (j ≤ leadingFaulty C.faulty σ))
      = C.faulty.length ^ j * C.processes.length ^ (m - j) := by
  rw [← countP_faultyRunAt_zero C hjm]
  exact List.countP_congr fun σ _ => by simp [le_leadingFaulty_iff]

end Leading

end SimplexLean.Probability
