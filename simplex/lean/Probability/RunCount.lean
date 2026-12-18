/-
Theorem 4b (design, Sections 4.4 and 5.3): the number of schedules with `k`
faulty leaders in a row.

This is the second part of the proof of Theorem 4 of the paper. The paper
counts the sequences of m coin flips with k tails in a row. A run of k faulty
leaders can start at m−k+1 positions. For each position, f^k · n^(m−k)
schedules have k faulty leaders from this position.
-/
import Probability.FaultyRuns

namespace SimplexLean.Probability

open Classical

variable {Process : Type}

/-! ## The union bound -/

section UnionBound

variable {α ι : Type}

/-- The number of elements that satisfy `p` or `q` is at most the number that
satisfy `p` plus the number that satisfy `q`. -/
theorem countP_or_le (L : List α) (p q : α → Bool) :
    L.countP (fun a => p a || q a) ≤ L.countP p + L.countP q := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.countP_cons]
    cases p a <;> cases q a <;> simp <;> omega

/-- Union bound: if each element that satisfies `p` satisfies `q i` for some `i`
of `I`, then the number of elements that satisfy `p` is at most the sum, for `i`
in `I`, of the numbers of elements that satisfy `q i`. -/
theorem countP_le_sum_countP (L : List α) (I : List ι) (q : ι → α → Bool) :
    ∀ p : α → Bool, (∀ a ∈ L, p a = true → ∃ i ∈ I, q i a = true) →
      L.countP p ≤ (I.map fun i => L.countP (q i)).sum := by
  induction I with
  | nil =>
    intro p h
    have : L.countP p = 0 := List.countP_eq_zero.2 fun a ha hpa => by simpa using h a ha hpa
    simp [this]
  | cons i I ih =>
    intro p h
    have h1 : L.countP p ≤ L.countP (fun a => q i a || (p a && !q i a)) :=
      List.countP_mono_left fun a _ hpa => by cases hq : q i a <;> simp [hpa]
    have h2 := countP_or_le L (q i) (fun a => p a && !q i a)
    have h3 := ih (fun a => p a && !q i a) (by
      intro a ha hpa
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpa
      obtain ⟨j, hj, hqj⟩ := h a ha hpa.1
      rcases List.mem_cons.1 hj with rfl | hj
      · simp [hpa.2] at hqj
      · exact ⟨j, hj, hqj⟩)
    simp only [List.map_cons, List.sum_cons]
    omega

end UnionBound

/-! ## Theorem 4b -/

/-- **Theorem 4b.** Let 1 ≤ k ≤ m. At most (m−k+1) · f^k · n^(m−k) of the n^m
schedules of `m` iterations have `k` faulty leaders in a row. The theorem
`length_schedules` gives the number n^m of schedules. -/
theorem theorem4b_runCount (C : Config Process) {k m : Nat} (hk : 1 ≤ k) (hkm : k ≤ m) :
    (schedules C.processes m).countP (fun σ => HasFaultyRun C.faulty k σ)
      ≤ (m - k + 1) * C.faulty.length ^ k * C.processes.length ^ (m - k) := by
  -- Each position has f^k · n^(m−k) schedules.
  have hcount : ∀ i ∈ List.range (m - k + 1),
      (schedules C.processes m).countP (fun σ => FaultyRunAt C.faulty i k σ)
        = C.faulty.length ^ k * C.processes.length ^ (m - k) := by
    intro i hi
    rw [List.mem_range] at hi
    exact countP_faultyRunAt C (by omega)
  -- A run of `k` faulty leaders starts at one of the positions 0, …, m−k.
  refine Nat.le_trans (countP_le_sum_countP (schedules C.processes m)
    (List.range (m - k + 1)) (fun i σ => decide (FaultyRunAt C.faulty i k σ)) _ ?_) ?_
  · intro σ hσ hrun
    obtain ⟨i, hi⟩ := of_decide_eq_true hrun
    have hlen : σ.length = m := (mem_schedules.1 hσ).1
    have := le_length_of_faultyRunAt hk hi
    exact ⟨i, List.mem_range.2 (by omega), decide_eq_true hi⟩
  · rw [List.map_congr_left hcount, sum_map_const, List.length_range, Nat.mul_assoc]
    exact Nat.le_refl _

end SimplexLean.Probability
