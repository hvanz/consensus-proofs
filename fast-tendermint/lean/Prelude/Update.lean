/-
A replacement for `Function.update` of Mathlib, with no Mathlib. It is not
dependent, because each update in the proofs changes a function `P -> β`.
-/
import Prelude.Set

namespace Function

def update {α : Type} {β : Type} [DecidableEq α]
    (f : α → β) (a : α) (v : β) : α → β :=
  fun x => if x = a then v else f x

theorem update_apply {α : Type} {β : Type} [DecidableEq α]
    (f : α → β) (a : α) (v : β) (x : α) :
    update f a v x = if x = a then v else f x := rfl

/-- This theorem and the next one have the tag `@[simp]`, as in Mathlib, and
the names of Mathlib. `simp` uses them to reduce an update at the updated
point and at another point. -/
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
