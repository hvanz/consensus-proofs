/-
Faulty leaders in a row, and their counts (design, Sections 4.4 and 5.3).

A schedule is the list of the leaders of its iterations. `FaultyRunAt F i k σ`
tells that the entries i, …, i+k−1 of σ are faulty. A schedule has k faulty
leaders in a row when this holds for some i. For each position i, f^k · n^(m−k)
of the n^m schedules of m iterations have k faulty leaders from i.
-/
import Core.Types
import Probability.Schedules

namespace SimplexLean.Probability

open Classical

variable {Process : Type}

/-! ## Faulty leaders in a row -/

/-- The entry `i` of the schedule `σ` exists, and it is a faulty process. -/
def FaultyAt (F : List Process) (i : Nat) (σ : List Process) : Prop :=
  ∃ p, σ[i]? = some p ∧ p ∈ F

/-- The entries i, …, i+k−1 of the schedule `σ` are faulty processes: `k` faulty
leaders in a row from the position `i`. -/
def FaultyRunAt (F : List Process) (i k : Nat) (σ : List Process) : Prop :=
  ∀ j, j < k → FaultyAt F (i + j) σ

/-- The schedule `σ` has `k` faulty leaders in a row: it has them from some
position `i`. -/
def HasFaultyRun (F : List Process) (k : Nat) (σ : List Process) : Prop :=
  ∃ i, FaultyRunAt F i k σ

section Runs

variable {F : List Process} {i k : Nat} {σ : List Process} {p : Process}

/-- The entry `i` of `σ` is faulty exactly when `i` is less than the length of `σ`
and `σ[i]` is in `F`. -/
theorem faultyAt_iff : FaultyAt F i σ ↔ ∃ h : i < σ.length, σ[i] ∈ F := by
  simp only [FaultyAt, List.getElem?_eq_some_iff]
  constructor
  · rintro ⟨q, ⟨h, rfl⟩, hq⟩
    exact ⟨h, hq⟩
  · rintro ⟨h, hq⟩
    exact ⟨_, ⟨h, rfl⟩, hq⟩

@[simp] theorem faultyAt_nil : ¬ FaultyAt F i [] := by simp [FaultyAt]

@[simp] theorem faultyAt_zero_cons : FaultyAt F 0 (p :: σ) ↔ p ∈ F := by simp [FaultyAt]

@[simp] theorem faultyAt_succ_cons : FaultyAt F (i + 1) (p :: σ) ↔ FaultyAt F i σ := by
  simp [FaultyAt]

/-- A run of 0 faulty leaders holds at each position. -/
theorem faultyRunAt_zero : FaultyRunAt F i 0 σ := fun _ hj => absurd hj (Nat.not_lt_zero _)

/-- The first `k + 1` entries are faulty exactly when the first is faulty and the
next `k` are faulty. -/
theorem faultyRunAt_zero_succ_cons :
    FaultyRunAt F 0 (k + 1) (p :: σ) ↔ p ∈ F ∧ FaultyRunAt F 0 k σ := by
  unfold FaultyRunAt
  rw [Nat.forall_lt_succ_left]
  simp

/-- A run that starts at the position `i + 1` of `p :: σ` starts at `i` in `σ`. -/
theorem faultyRunAt_succ_cons : FaultyRunAt F (i + 1) k (p :: σ) ↔ FaultyRunAt F i k σ := by
  unfold FaultyRunAt
  refine forall_congr' fun j => imp_congr_right fun _ => ?_
  rw [Nat.add_right_comm]
  exact faultyAt_succ_cons

/-- A run of `k ≥ 1` faulty leaders from the position `i` fits in the schedule. -/
theorem le_length_of_faultyRunAt (hk : 1 ≤ k) (h : FaultyRunAt F i k σ) :
    i + k ≤ σ.length := by
  have h1 := faultyAt_iff.1 (h (k - 1) (by omega))
  obtain ⟨hlt, _⟩ := h1
  omega

end Runs

/-! ## The number of schedules with a faulty run at a position -/

/-- Exactly f of the processes are faulty. -/
theorem countP_faulty (C : Config Process) :
    (C.processes.countP fun p => decide (p ∈ C.faulty)) = C.faulty.length := by
  rw [List.countP_eq_length_filter]
  have hperm : (C.processes.filter fun p => decide (p ∈ C.faulty)).Perm C.faulty := by
    rw [List.perm_ext_iff_of_nodup (C.processesNodup.filter _) C.faultyNodup]
    intro a
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨C.faultySub a h, h⟩⟩
  exact hperm.length_eq

/-- Of the schedules of `m` iterations, f^k · n^(m−k) have `k` faulty leaders
from the position 0. -/
theorem countP_faultyRunAt_zero (C : Config Process) :
    ∀ {k m : Nat}, k ≤ m →
      (schedules C.processes m).countP (fun σ => FaultyRunAt C.faulty 0 k σ)
        = C.faulty.length ^ k * C.processes.length ^ (m - k)
  | 0, m, _ => by simp [faultyRunAt_zero, length_schedules]
  | k + 1, 0, h => absurd h (by omega)
  | k + 1, m + 1, h => by
      have ih := countP_faultyRunAt_zero C (Nat.le_of_succ_le_succ h)
      have key : ∀ p, ((schedules C.processes m).countP fun σ =>
          decide (FaultyRunAt C.faulty 0 (k + 1) (p :: σ)))
          = if p ∈ C.faulty then C.faulty.length ^ k * C.processes.length ^ (m - k) else 0 := by
        intro p
        by_cases hp : p ∈ C.faulty
        · simp [faultyRunAt_zero_succ_cons, hp, ih]
        · simp [faultyRunAt_zero_succ_cons, hp]
      rw [countP_schedules_succ]
      simp only [key]
      rw [sum_map_ite, countP_faulty, Nat.add_sub_add_right, Nat.pow_succ, Nat.mul_assoc,
        Nat.mul_left_comm]

/-- Of the schedules of `m` iterations, f^k · n^(m−k) have `k` faulty leaders
from the position `i`, when the run fits in the schedule. -/
theorem countP_faultyRunAt (C : Config Process) {i k : Nat} :
    ∀ {m : Nat}, i + k ≤ m →
      (schedules C.processes m).countP (fun σ => FaultyRunAt C.faulty i k σ)
        = C.faulty.length ^ k * C.processes.length ^ (m - k) := by
  induction i with
  | zero => intro m h; exact countP_faultyRunAt_zero C (by omega)
  | succ i ih =>
    intro m h
    cases m with
    | zero => omega
    | succ m =>
      have h' := ih (m := m) (by omega)
      rw [countP_schedules_succ]
      simp only [faultyRunAt_succ_cons, h']
      rw [sum_map_const, show m + 1 - k = (m - k) + 1 by omega, Nat.pow_succ]
      ac_rfl

end SimplexLean.Probability
