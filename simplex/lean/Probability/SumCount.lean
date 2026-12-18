/-
The counting core of the sum of Theorem 5 (design, Section 5.3, item 2).

X(σ) is the number of faulty leaders in a row from the first iteration of the
schedule σ. The sum of X(σ) over the n^m schedules is the sum of f^j · n^(m−j)
for j from 1 to m. Two times this sum is at most n^m when 3f < n. Then a bound
D(σ) ≤ 3δ + X(σ) · (3Δ+δ) for each schedule gives the bound of the sum of
Theorem 5.

The proof of `theorem5_sum` uses two results of this module. The lemma
`delay_le_of_cases` gives the bound for one schedule from its two cases. The
theorem `theorem5_countingCore` gives the bound of the sum from the bounds of
the schedules.
-/
import Probability.LeadingFaulty

namespace SimplexLean.Probability

/-! ## The sum of f^j · n^(m−j) -/

/-- The sum of f^j · n^(m−j) for j from 1 to m. -/
def geomSum (f n m : Nat) : Nat :=
  ((List.range' 1 m).map fun j => f ^ j * n ^ (m - j)).sum

@[simp] theorem geomSum_zero (f n : Nat) : geomSum f n 0 = 0 := rfl

/-- The last term of the sum is f^(m+1). The other terms have a factor n more. -/
theorem geomSum_succ (f n m : Nat) :
    geomSum f n (m + 1) = n * geomSum f n m + f ^ (m + 1) := by
  unfold geomSum
  rw [List.range'_concat, List.map_append, List.sum_append]
  have h : ∀ j ∈ List.range' 1 m, f ^ j * n ^ (m + 1 - j) = n * (f ^ j * n ^ (m - j)) := by
    intro j hj
    rw [List.mem_range'_1] at hj
    rw [show m + 1 - j = (m - j) + 1 by omega, Nat.pow_succ]
    ac_rfl
  rw [List.map_congr_left h, sum_map_mul]
  simp [Nat.add_comm]

/-- The identity of the sum, with n = f + d, so that n − f = d. -/
theorem geomSum_mul_add (f d m : Nat) :
    d * geomSum f (f + d) m + f ^ (m + 1) = f * (f + d) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [geomSum_succ, Nat.pow_succ f, Nat.pow_succ (f + d)]
    grind

/-- For f ≤ n, (n−f) times the sum, plus f^(m+1), is f · n^m. -/
theorem geomSum_sub_mul_add (f n m : Nat) (h : f ≤ n) :
    (n - f) * geomSum f n m + f ^ (m + 1) = f * n ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  exact geomSum_mul_add f d m

/-- For f ≤ n, (n−f) times the sum is f · n^m − f^(m+1). -/
theorem geomSum_sub_mul (f n m : Nat) (h : f ≤ n) :
    (n - f) * geomSum f n m = f * n ^ m - f ^ (m + 1) := by
  have := geomSum_sub_mul_add f n m h
  omega

/-- For 3f < n, two times the sum is at most n^m. -/
theorem two_mul_geomSum_le {f n : Nat} (h : 3 * f < n) (m : Nat) :
    2 * geomSum f n m ≤ n ^ m := by
  have hid := geomSum_sub_mul_add f n m (by omega)
  by_cases hf : f = 0
  · -- With no faulty process, each term of the sum is 0.
    subst hf
    have h1 : n * geomSum 0 n m = 0 := by simpa using hid
    rcases Nat.mul_eq_zero.1 h1 with h2 | h2
    · omega
    · simp [h2]
  · have h1 : 2 * f * geomSum f n m ≤ (n - f) * geomSum f n m :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (n - f) * geomSum f n m ≤ f * n ^ m := by omega
    have h3 : f * (2 * geomSum f n m) ≤ f * n ^ m := by
      calc f * (2 * geomSum f n m) = 2 * f * geomSum f n m := by ac_rfl
        _ ≤ f * n ^ m := Nat.le_trans h1 h2
    exact Nat.le_of_mul_le_mul_left h3 (Nat.pos_of_ne_zero hf)

/-! ## The sum of X(σ) -/

section LayerCake

variable {α : Type}

/-- The number of `j` in 1, …, m with `j ≤ x` is the least of `x` and `m`. -/
theorem sum_range'_ite (x m : Nat) :
    ((List.range' 1 m).map fun j => if j ≤ x then 1 else 0).sum = min x m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range'_concat, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.one_mul,
      Nat.add_zero]
    split <;> omega

/-- The sum of `X a` over `L` is the sum, for j from 1 to m, of the number of
elements `a` with `j ≤ X a`, when `X a ≤ m` for each `a`. -/
theorem sum_eq_sum_countP (L : List α) (X : α → Nat) (m : Nat) (h : ∀ a ∈ L, X a ≤ m) :
    (L.map X).sum = ((List.range' 1 m).map fun j => L.countP fun a => decide (j ≤ X a)).sum := by
  induction L with
  | nil => simp [sum_map_const]
  | cons a L ih =>
    have ha : X a ≤ m := h a (by simp)
    have ih' := ih fun b hb => h b (by simp [hb])
    have hs : ∀ j, ((a :: L).countP fun b => decide (j ≤ X b))
        = (L.countP fun b => decide (j ≤ X b)) + if j ≤ X a then 1 else 0 := by
      intro j
      simp [List.countP_cons]
    simp only [hs, sum_map_add, sum_range'_ite, ← ih']
    simp [Nat.min_eq_left ha, Nat.add_comm]

end LayerCake

variable {Process : Type}

/-- **The sum of X(σ).** The sum of X(σ) over the n^m schedules of `m`
iterations is the sum of f^j · n^(m−j) for j from 1 to m. For each j, f^j · n^(m−j)
schedules have X(σ) ≥ j, that is, j faulty leaders from the first iteration. -/
theorem sum_leadingFaulty [DecidableEq Process] (C : Config Process) (m : Nat) :
    ((schedules C.processes m).map (leadingFaulty C.faulty)).sum
      = geomSum C.faulty.length C.processes.length m := by
  have hle : ∀ σ ∈ schedules C.processes m, leadingFaulty C.faulty σ ≤ m := by
    intro σ hσ
    have := leadingFaulty_le_length (F := C.faulty) σ
    have := (mem_schedules.1 hσ).1
    omega
  rw [sum_eq_sum_countP _ _ m hle]
  unfold geomSum
  refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
  rw [List.mem_range'_1] at hj
  exact countP_le_leadingFaulty C (by omega)

/-! ## The sum of Theorem 5 -/

/-- Let `d` be the delay of a schedule σ of `m` iterations. If X(σ) < m, Theorem 5
for one schedule gives the bound. If X(σ) = m, the definition of the delay gives
`d ≤ cₘ`, where cₘ = 3δ + m · (3Δ+δ). In both cases, `d ≤ 3δ + X(σ) · (3Δ+δ)`. -/
theorem delay_le_of_cases [DecidableEq Process] {F : List Process} {σ : List Process}
    {m delta timerDelta d : Nat} (hσ : σ.length = m)
    (hlt : leadingFaulty F σ < m →
      d ≤ 3 * delta + leadingFaulty F σ * (3 * timerDelta + delta))
    (hcap : d ≤ 3 * delta + m * (3 * timerDelta + delta)) :
    d ≤ 3 * delta + leadingFaulty F σ * (3 * timerDelta + delta) := by
  have hle := leadingFaulty_le_length (F := F) σ
  rcases Nat.lt_or_ge (leadingFaulty F σ) m with h | h
  · exact hlt h
  · have : leadingFaulty F σ = m := by omega
    rw [this]
    exact hcap

/-- **The counting core of the sum of Theorem 5.** Let `D σ` be at most
3δ + X(σ) · (3Δ+δ) for each schedule σ of `m` iterations. Then 2 · Σ D(σ) is at
most n^m · (7δ + 3Δ), where the sum is over the n^m schedules. In rational
numbers, Σ D(σ) is at most n^m · (3.5δ + 1.5Δ). -/
theorem theorem5_countingCore [DecidableEq Process] (C : Config Process)
    (m delta timerDelta : Nat) (D : List Process → Nat)
    (hD : ∀ σ ∈ schedules C.processes m,
      D σ ≤ 3 * delta + leadingFaulty C.faulty σ * (3 * timerDelta + delta)) :
    2 * ((schedules C.processes m).map D).sum
      ≤ C.processes.length ^ m * (7 * delta + 3 * timerDelta) := by
  have h1 := sum_map_le (schedules C.processes m) D
    (fun σ => 3 * delta + leadingFaulty C.faulty σ * (3 * timerDelta + delta)) hD
  rw [sum_map_add, sum_map_const, sum_map_mul_right, length_schedules] at h1
  have h2 := two_mul_geomSum_le C.faultBound m
  rw [← sum_leadingFaulty] at h2
  have h3 := Nat.mul_le_mul_right (3 * timerDelta + delta) h2
  generalize C.processes.length ^ m = N at *
  generalize ((schedules C.processes m).map (leadingFaulty C.faulty)).sum = S at *
  grind

end SimplexLean.Probability
