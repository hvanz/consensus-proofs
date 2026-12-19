/-
Temporal operators over behaviors, with no Mathlib.

A behavior is a function `Nat → S`. Each temporal operator is a quantifier
over the indices of the behavior, so a temporal formula is an ordinary
proposition. The rules below use index arithmetic and `omega` only.

At the start of a behavior, "eventually `P`" is `∃ i, P (σ i)`, and "always
`P`" is `∀ i, P (σ i)`.
-/

namespace FastTendermintLean.Temporal

variable {S : Type}

/-- Each `P` state is followed, at the same index or later, by a `Q` state. -/
def LeadsTo (σ : Nat → S) (P Q : S → Prop) : Prop :=
  ∀ i, P (σ i) → ∃ j, i ≤ j ∧ Q (σ j)

/-- `P` is true at an index at or after each index. -/
def InfOften (σ : Nat → S) (P : S → Prop) : Prop :=
  ∀ i, ∃ j, i ≤ j ∧ P (σ j)

/-- From some index on, `P` is always true. -/
def EventuallyAlways (σ : Nat → S) (P : S → Prop) : Prop :=
  ∃ i, ∀ j, i ≤ j → P (σ j)

/-- Weak fairness of the step relation `A` with the enabling condition `En`.
If `En` is true from some index on, then `A` steps occur at an index at or
after each index. -/
def WeakFair (σ : Nat → S) (En : S → Prop) (A : S → S → Prop) : Prop :=
  EventuallyAlways σ En → ∀ i, ∃ j, i ≤ j ∧ A (σ j) (σ (j + 1))

variable {σ : Nat → S} {P Q R : S → Prop}

namespace LeadsTo

/-- Each state predicate leads to itself. -/
theorem refl : LeadsTo σ P P :=
  fun i h => ⟨i, Nat.le_refl i, h⟩

/-- Leads-to is transitive. -/
theorem trans (h₁ : LeadsTo σ P Q) (h₂ : LeadsTo σ Q R) : LeadsTo σ P R := by
  intro i hp
  obtain ⟨j, hij, hq⟩ := h₁ i hp
  obtain ⟨k, hjk, hr⟩ := h₂ j hq
  exact ⟨k, Nat.le_trans hij hjk, hr⟩

/-- A stronger hypothesis and a weaker conclusion keep leads-to. -/
theorem mono {P' Q' : S → Prop} (h : LeadsTo σ P Q) (hp : ∀ s, P' s → P s)
    (hq : ∀ s, Q s → Q' s) : LeadsTo σ P' Q' := by
  intro i h'
  obtain ⟨j, hij, hj⟩ := h i (hp _ h')
  exact ⟨j, hij, hq _ hj⟩

/-- Two predicates that lead to `R` have a disjunction that leads to `R`. -/
theorem or (hp : LeadsTo σ P R) (hq : LeadsTo σ Q R) :
    LeadsTo σ (fun s => P s ∨ Q s) R := by
  intro i h
  cases h with
  | inl h => exact hp i h
  | inr h => exact hq i h

/-- If `P` is true at some index, then `Q` is true at some index. -/
theorem eventually (h : LeadsTo σ P Q) (hp : ∃ i, P (σ i)) : ∃ j, Q (σ j) := by
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, _, hj⟩ := h i hi
  exact ⟨j, hj⟩

/-- This theorem is the rule WF1. Each step from a `P` state keeps `P` or makes
`Q` true. An `A` step from a `P` state makes `Q` true. Each `P` state of the
behavior makes `En` true, and `A` is weakly fair with `En`. Then `P` leads to
`Q`. -/
theorem wf1 {En : S → Prop} {A : S → S → Prop}
    (hstep : ∀ i, P (σ i) → P (σ (i + 1)) ∨ Q (σ (i + 1)))
    (hfair : ∀ i, P (σ i) → A (σ i) (σ (i + 1)) → Q (σ (i + 1)))
    (hen : ∀ i, P (σ i) → En (σ i)) (hwf : WeakFair σ En A) : LeadsTo σ P Q := by
  intro i hp
  apply Classical.byContradiction
  intro hno
  have hnq : ∀ j, i ≤ j → ¬ Q (σ j) := fun j hj hq => hno ⟨j, hj, hq⟩
  -- `P` stays true from `i` on, because `Q` never becomes true.
  have hall : ∀ k, P (σ (i + k)) := by
    intro k
    induction k with
    | zero => exact hp
    | succ k ih =>
      cases hstep (i + k) ih with
      | inl h => exact h
      | inr h => exact absurd h (hnq (i + k + 1) (by omega))
  have hP : ∀ j, i ≤ j → P (σ j) := by
    intro j hj
    have := hall (j - i)
    rwa [Nat.add_sub_cancel' hj] at this
  obtain ⟨j, hij, ha⟩ := hwf ⟨i, fun j hj => hen j (hP j hj)⟩ i
  exact hnq (j + 1) (by omega) (hfair j (hP j hij) ha)

/-- This theorem is the measure rule. Each `P` state with the measure `n` leads
to `Q`, or to a `P` state with a measure below `n`. Then `P` leads to `Q`. -/
theorem measure (m : S → Nat)
    (h : ∀ n, LeadsTo σ (fun s => P s ∧ m s = n) (fun s => Q s ∨ (P s ∧ m s < n))) :
    LeadsTo σ P Q := by
  have key : ∀ n, LeadsTo σ (fun s => P s ∧ m s = n) Q := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i hi
      obtain ⟨j, hij, hj⟩ := h n i hi
      cases hj with
      | inl hq => exact ⟨j, hij, hq⟩
      | inr hp =>
        obtain ⟨k, hjk, hk⟩ := ih (m (σ j)) hp.2 j ⟨hp.1, rfl⟩
        exact ⟨k, Nat.le_trans hij hjk, hk⟩
  intro i hp
  exact key (m (σ i)) i ⟨hp, rfl⟩

end LeadsTo

/-- For a predicate on the elements of a list that stays true at later
indices, an index for each element gives one index for all the elements. -/
theorem exists_common_index {α : Type} (L : List α) (P : α → Nat → Prop)
    (hmono : ∀ a i j, i ≤ j → P a i → P a j) (h : ∀ a ∈ L, ∃ i, P a i) :
    ∃ k, ∀ a ∈ L, P a k := by
  induction L with
  | nil => exact ⟨0, fun a ha => nomatch ha⟩
  | cons x xs ih =>
    obtain ⟨i, hi⟩ := h x (List.mem_cons_self ..)
    obtain ⟨k, hk⟩ := ih (fun a ha => h a (List.mem_cons_of_mem x ha))
    refine ⟨i + k, fun a ha => ?_⟩
    cases List.mem_cons.mp ha with
    | inl hax => subst hax; exact hmono _ i (i + k) (Nat.le_add_right i k) hi
    | inr has => exact hmono a k (i + k) (Nat.le_add_left k i) (hk a has)

namespace InfOften

/-- A predicate that is true infinitely often is true at some index. -/
theorem «exists» (h : InfOften σ P) : ∃ i, P (σ i) := by
  obtain ⟨j, _, hj⟩ := h 0
  exact ⟨j, hj⟩

/-- If `P` is true infinitely often and `P` leads to `Q`, then `Q` is true
infinitely often. -/
theorem leadsTo (h : InfOften σ P) (hl : LeadsTo σ P Q) : InfOften σ Q := by
  intro i
  obtain ⟨j, hij, hj⟩ := h i
  obtain ⟨k, hjk, hk⟩ := hl j hj
  exact ⟨k, Nat.le_trans hij hjk, hk⟩

end InfOften

/-- If `P` is not true infinitely often, then `¬ P` is true from some index
on. -/
theorem eventuallyAlways_not_of_not_infOften (h : ¬ InfOften σ P) :
    EventuallyAlways σ (fun s => ¬ P s) := by
  apply Classical.byContradiction
  intro hne
  apply h
  intro i
  apply Classical.byContradiction
  intro hno
  exact hne ⟨i, fun j hj hp => hno ⟨j, hj, hp⟩⟩

/-- If `¬ P` is true from some index on, then `P` is not true infinitely
often. -/
theorem not_infOften_of_eventuallyAlways_not
    (h : EventuallyAlways σ (fun s => ¬ P s)) : ¬ InfOften σ P := by
  intro hinf
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hij, hj⟩ := hinf i
  exact hi j hij hj

/-- Two predicates that are each true from some index on are true together
from some index on. -/
theorem EventuallyAlways.and (hp : EventuallyAlways σ P) (hq : EventuallyAlways σ Q) :
    EventuallyAlways σ (fun s => P s ∧ Q s) := by
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hq
  exact ⟨i + j, fun k hk => ⟨hi k (by omega), hj k (by omega)⟩⟩

end FastTendermintLean.Temporal
