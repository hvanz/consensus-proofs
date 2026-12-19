-- This file is a copy of `tendermint/lean/Prelude/Set.lean`.
/-
The Mathlib-free replacement for `Mathlib.Data.Set.Basic`,
`Mathlib.Data.Set.Insert` and the propositional-set lemmas the chain cites.
`Set a` is `a -> Prop`; every operation below unfolds to logic Lean's core
already proves, so most lemmas are `Iff.rfl` or one elementary tactic.
-/

def Set (α : Type) := α → Prop

namespace Set

variable {α : Type}

instance : Membership α (Set α) := ⟨fun s a => s a⟩

def setOf (p : α → Prop) : Set α := p

def univ : Set α := fun _ => True

instance : EmptyCollection (Set α) := ⟨fun _ => False⟩

def insert (a : α) (s : Set α) : Set α := fun x => x = a ∨ s x
instance : Insert α (Set α) := ⟨insert⟩

instance : Singleton α (Set α) := ⟨fun a => setOf (· = a)⟩

def union (s t : Set α) : Set α := fun x => s x ∨ t x
instance : Union (Set α) := ⟨union⟩

def inter (s t : Set α) : Set α := fun x => s x ∧ t x
instance : Inter (Set α) := ⟨inter⟩

def subset (s t : Set α) : Prop := ∀ ⦃x⦄, x ∈ s → x ∈ t
instance : HasSubset (Set α) := ⟨subset⟩

@[ext] theorem ext {s t : Set α} (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t :=
  funext fun x => propext (h x)

def Nonempty (s : Set α) : Prop := ∃ x, x ∈ s

/-- This theorem is tagged `@[refl]`, not just a lemma, for the same reason as
`Compat.le_refl`: `rw` and `simp` both try to close a goal by reflexivity, and
that move reads the `[refl]` attribute set. Bare core registers nothing for
`Subset`, so `sentGrows` cannot close its no-op cases without this tag. -/
@[refl, simp] theorem subset.refl (s : Set α) : s ⊆ s := fun _ hx => hx

theorem subset.trans {s t u : Set α} (h1 : s ⊆ t) (h2 : t ⊆ u) : s ⊆ u :=
  fun _ hx => h2 (h1 hx)

@[simp] theorem mem_ofPred_eq {p : α → Prop} {a : α} : a ∈ setOf p ↔ p a := Iff.rfl
@[simp] theorem mem_union {s t : Set α} {a : α} : a ∈ s ∪ t ↔ a ∈ s ∨ a ∈ t := Iff.rfl
@[simp] theorem mem_inter_iff {s t : Set α} {a : α} : a ∈ s ∩ t ↔ a ∈ s ∧ a ∈ t := Iff.rfl
@[simp] theorem mem_insert_iff {a b : α} {s : Set α} :
    a ∈ Set.insert b s ↔ a = b ∨ a ∈ s := Iff.rfl
/-- This theorem is `mem_insert_iff` for the notation `{a, b, c}`, which
elaborates to `Insert.insert`. -/
@[simp] theorem mem_insert_notation {a b : α} {s : Set α} :
    a ∈ (Insert.insert b s : Set α) ↔ a = b ∨ a ∈ s := Iff.rfl
@[simp] theorem mem_univ (a : α) : a ∈ (univ : Set α) := trivial
theorem notMem_empty (a : α) : a ∉ (∅ : Set α) := fun h => h

@[simp] theorem mem_empty_iff_false {a : α} : a ∈ (∅ : Set α) ↔ False :=
  ⟨notMem_empty a, False.elim⟩

/-- This instance gives decidability of `∈` for a set built from
`insert`/`{}`/`∅`, needed for the `decide`-based sanity-check runs
(`Byzantine/Examples.lean`, `Voting/Examples.lean`). It is keyed on the
typeclass methods `Insert.insert` and `Singleton.singleton` themselves, and not
on `Set.insert`. Notation of the `{0, 1, 2}` style elaborates to that literal
head symbol, and instance search matches syntactically on the head. -/
instance decEmpty (a : α) : Decidable (a ∈ (∅ : Set α)) := isFalse (notMem_empty a)

instance decInsert [DecidableEq α] (a b : α) (s : Set α) [Decidable (a ∈ s)] :
    Decidable (a ∈ Insert.insert b s) :=
  if h : a = b then isTrue (Or.inl h)
  else
    match ‹Decidable (a ∈ s)› with
    | isTrue hs => isTrue (Or.inr hs)
    | isFalse hs => isFalse (fun hh => hh.elim h hs)

instance decSingleton [DecidableEq α] (a b : α) : Decidable (a ∈ ({b} : Set α)) :=
  inferInstanceAs (Decidable (a = b))

@[simp] theorem mem_singleton_iff {a b : α} : a ∈ ({b} : Set α) ↔ a = b := Iff.rfl

theorem union_singleton {s : Set α} {a : α} : s ∪ {a} = Set.insert a s := by
  apply ext; intro x
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · rcases mem_singleton_iff.mp h with rfl
      exact Or.inl rfl
  · rintro (rfl | h)
    · exact Or.inr (mem_singleton_iff.mpr rfl)
    · exact Or.inl h

@[simp] theorem subset_univ (s : Set α) : s ⊆ (univ : Set α) := fun _ _ => trivial
@[simp] theorem subset_union_left {s t : Set α} : s ⊆ s ∪ t := fun _ h => Or.inl h

@[simp] theorem subset_union_right {s t : Set α} : t ⊆ s ∪ t := fun _ h => Or.inr h

/-- One set is a subset of another exactly when every element of the first is
an element of the second. The `deliver` guard of the `Async` layer is a
subset of two concrete finite sets, and this is what lets `simp` decide
it. -/
theorem subset_def {s t : Set α} : s ⊆ t ↔ ∀ x, x ∈ s → x ∈ t := Iff.rfl
@[simp] theorem inter_subset_right {s t : Set α} : s ∩ t ⊆ t := fun _ h => h.2

theorem not_subset {s t : Set α} : ¬ s ⊆ t ↔ ∃ x, x ∈ s ∧ x ∉ t := by
  show ¬ (∀ x, x ∈ s → x ∈ t) ↔ ∃ x, x ∈ s ∧ x ∉ t
  rw [Classical.not_forall]
  constructor
  · rintro ⟨x, hx⟩
    rw [Classical.not_imp] at hx
    exact ⟨x, hx.1, hx.2⟩
  · rintro ⟨x, hx, hxt⟩
    exact ⟨x, Classical.not_imp.mpr ⟨hx, hxt⟩⟩

end Set

/-- This syntax defines `{x | p}` set-builder notation, over `Set.setOf`. -/
syntax "{" ident " | " term "}" : term
macro_rules
  | `({ $x | $p }) => `(Set.setOf (fun $x => $p))

/-- This syntax defines `{x ∈ s | p}` separation notation, over `Set.setOf` and
membership in `s`. -/
syntax "{" ident " ∈ " term " | " term "}" : term
macro_rules
  | `({ $x ∈ $s | $p }) => `(Set.setOf (fun $x => $x ∈ $s ∧ $p))
