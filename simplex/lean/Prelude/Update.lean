-- This file is a copy of `tendermint/lean/Prelude/Update.lean`.
/-
The Mathlib-free replacement for `Mathlib.Logic.Function.Basic`'s
`Function.update`. Non-dependent, because every call site in this chain
updates a plain `Validator -> β` function.
-/
import Prelude.Set

namespace Function

def update {α : Type} {β : Type} [DecidableEq α]
    (f : α → β) (a : α) (v : β) : α → β :=
  fun x => if x = a then v else f x

theorem update_apply {α : Type} {β : Type} [DecidableEq α]
    (f : α → β) (a : α) (v : β) (x : α) :
    update f a v x = if x = a then v else f x := rfl

/-- This theorem is tagged `@[simp]`, matching Mathlib's default simp set, under
Mathlib's own names. Neither lemma is cited by name anywhere in the chain: they
fire from the ambient simp set. `Refinement/ByzantineToOperational.lean` leans
on that in 10 proofs, where `by_cases hq : q = p <;> simp [effect, hq]` has to
reduce an update with no `update_apply` in its simp set to turn it into an
`if`. -/
@[simp] theorem update_self {α : Type} {β : Type} [DecidableEq α]
    (f : α → β) (a : α) (v : β) : update f a v a = v := by
  simp [update]

@[simp] theorem update_of_ne {α : Type} {β : Type} [DecidableEq α]
    {a a' : α} (h : a ≠ a') (v : β) (f : α → β) : update f a' v a = f a := by
  simp [update, h]

/-- Writing back what a function already holds changes nothing. -/
theorem update_eq_self {α : Type} {β : Type} [DecidableEq α]
    (f : α → β) (a : α) : update f a (f a) = f := by
  funext x
  by_cases h : x = a
  · rw [h]; exact update_self f a (f a)
  · exact update_of_ne h (f a) f

end Function
