/-
The bare `Nat` order lemmas the imported chain cites, and the `[refl]` tag its
proofs need. Mathlib exports all of these into the root namespace, so the
chain cites them unqualified, with no `import` line that names them.

`Voting/Invariants.lean` and `Voting/Agreement.lean` cite the lemmas by name.
`Operational/Invariants.lean` cites nothing here: it imports this module only
for the `[refl]` attribute on `le_refl`.
-/

theorem le_of_eq {a b : Nat} (h : a = b) : a ≤ b := by omega
theorem le_of_lt {a b : Nat} (h : a < b) : a ≤ b := by omega
theorem eq_or_lt_of_le {a b : Nat} (h : a ≤ b) : a = b ∨ a < b := by omega
theorem le_trans {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by omega
theorem le_total (a b : Nat) : a ≤ b ∨ b ≤ a := Nat.le_total a b

/-- This theorem is tagged `@[refl]`, not just a lemma: `rw` tries a trailing
`rfl` after its rewrites, and `rfl` only closes a `≤` goal if some lemma for
`LE.le` is registered as `[refl]`. Bare core registers none. -/
@[refl] theorem le_refl (a : Nat) : a ≤ a := by omega
