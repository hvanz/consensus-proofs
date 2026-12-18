/-
The schedules of m iterations and the counts over them (design, Section 4.4).

A schedule of m iterations is a function from these iterations to the
processes. Here a schedule is the list of its m leaders. The list
`schedules ps m` holds each schedule once, so its length is the number n^m of
schedules. A count or a sum over the schedules is a count or a sum over this
list.
-/

namespace SimplexLean.Probability

/-! ## Sums of natural numbers over a list -/

section Sums

variable {α β : Type}

/-- The sum of `g a + h a` is the sum of `g` plus the sum of `h`. -/
theorem sum_map_add (l : List α) (g h : α → Nat) :
    (l.map fun a => g a + h a).sum = (l.map g).sum + (l.map h).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; omega

/-- The sum of `c * g a` is `c` times the sum of `g`. -/
theorem sum_map_mul (l : List α) (c : Nat) (g : α → Nat) :
    (l.map fun a => c * g a).sum = c * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.mul_add]

/-- The sum of `g a * c` is the sum of `g` times `c`. -/
theorem sum_map_mul_right (l : List α) (g : α → Nat) (c : Nat) :
    (l.map fun a => g a * c).sum = (l.map g).sum * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.add_mul]

/-- The sum of a constant over a list is the length times the constant. -/
theorem sum_map_const (l : List α) (c : Nat) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.add_mul, Nat.add_comm]

/-- If `g a ≤ h a` for each element, the sum of `g` is at most the sum of `h`. -/
theorem sum_map_le (l : List α) (g h : α → Nat) (hgh : ∀ a ∈ l, g a ≤ h a) :
    (l.map g).sum ≤ (l.map h).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := hgh a (by simp)
    have h2 := ih fun b hb => hgh b (by simp [hb])
    simp only [List.map_cons, List.sum_cons]
    omega

/-- A sum of `a` for each element that satisfies `P`, and 0 for each other
element, is the number of elements that satisfy `P`, times `a`. -/
theorem sum_map_ite (l : List α) (P : α → Prop) [DecidablePred P] (a : Nat) :
    (l.map fun x => if P x then a else 0).sum = (l.countP fun x => decide (P x)) * a := by
  induction l with
  | nil => simp
  | cons x l ih => by_cases h : P x <;> simp [h, ih, Nat.add_mul, Nat.add_comm]

end Sums

variable {Process : Type}

/-! ## The list of the schedules -/

/-- This function lists the schedules of `m` iterations over the processes `ps`.
The entry `i` of a schedule is the leader of iteration `i`, counted from 0. -/
def schedules (ps : List Process) : Nat → List (List Process)
  | 0 => [[]]
  | m + 1 => ps.flatMap fun p => (schedules ps m).map (p :: ·)

@[simp] theorem schedules_zero (ps : List Process) : schedules ps 0 = [[]] := rfl

theorem schedules_succ (ps : List Process) (m : Nat) :
    schedules ps (m + 1) = ps.flatMap fun p => (schedules ps m).map (p :: ·) := rfl

/-- A list is a schedule of `m` iterations over `ps` exactly when it has length
`m` and its entries are in `ps`. -/
theorem mem_schedules {ps : List Process} {m : Nat} {σ : List Process} :
    σ ∈ schedules ps m ↔ σ.length = m ∧ ∀ p ∈ σ, p ∈ ps := by
  induction m generalizing σ with
  | zero => cases σ <;> simp [schedules]
  | succ m ih =>
    cases σ with
    | nil => simp [schedules]
    | cons q σ => simp [schedules, ih, and_left_comm]

/-- The list holds each schedule once, when the processes are distinct. -/
theorem nodup_schedules {ps : List Process} (hps : ps.Nodup) (m : Nat) :
    (schedules ps m).Nodup := by
  induction m with
  | zero => simp [schedules]
  | succ m ih =>
    unfold List.Nodup at ih hps ⊢
    rw [schedules_succ, List.pairwise_flatMap]
    refine ⟨fun p _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      exact ih.imp fun h e => h (List.cons.inj e).2
    · refine hps.imp fun {a b} hab x hx y hy e => ?_
      simp only [List.mem_map] at hx hy
      obtain ⟨σ, _, rfl⟩ := hx
      obtain ⟨σ', _, rfl⟩ := hy
      exact hab (List.cons.inj e).1

/-- The number of schedules of `m` iterations is n^m, where n is the number of
processes. -/
theorem length_schedules (ps : List Process) (m : Nat) :
    (schedules ps m).length = ps.length ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp [schedules_succ, List.length_flatMap, ih, sum_map_const, Nat.pow_succ, Nat.mul_comm]

/-- Each function from the iterations to the processes is a schedule of the
list: the list of its values. -/
theorem ofFn_mem_schedules {ps : List Process} {m : Nat} (f : Fin m → Process)
    (hf : ∀ i, f i ∈ ps) : List.ofFn f ∈ schedules ps m := by
  rw [mem_schedules]
  exact ⟨List.length_ofFn, fun p hp => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
    exact hf i⟩

/-- Each schedule of the list is the list of the values of a function from the
iterations to the processes. -/
theorem exists_ofFn_of_mem_schedules {ps : List Process} {m : Nat} {σ : List Process}
    (h : σ ∈ schedules ps m) :
    ∃ f : Fin m → Process, (∀ i, f i ∈ ps) ∧ σ = List.ofFn f := by
  obtain ⟨hlen, hps⟩ := mem_schedules.1 h
  subst hlen
  exact ⟨fun i => σ[i], fun i => hps _ (List.getElem_mem _), List.ofFn_getElem.symm⟩

/-! ## Counts over the schedules -/

/-- A count over the schedules of `m + 1` iterations splits at the first
leader. -/
theorem countP_schedules_succ (ps : List Process) (m : Nat) (P : List Process → Bool) :
    (schedules ps (m + 1)).countP P
      = (ps.map fun p => (schedules ps m).countP fun σ => P (p :: σ)).sum := by
  simp [schedules_succ, List.countP_flatMap, List.countP_map, Function.comp_def]

end SimplexLean.Probability
