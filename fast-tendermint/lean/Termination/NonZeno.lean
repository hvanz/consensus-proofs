/-
The progress of the clock: while no correct process decides, the clock gets
past each bound.
-/
import Termination.NonZenoStep

namespace FastTendermintLean.Termination

open Classical
open FastTendermintLean.PartialSync FastTendermintLean.Temporal

variable {P V : Type} [DecidableEq P] (M : Model P V) (T : Timing)

/-- A function on the indices from `i` has a minimum. -/
private theorem exists_min (f : Nat → Nat) (i : Nat) :
    ∃ j, i ≤ j ∧ ∀ k, i ≤ k → f j ≤ f k := by
  have key : ∀ n, ∀ j, i ≤ j → f j = n → ∃ j', i ≤ j' ∧ ∀ k, i ≤ k → f j' ≤ f k := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro j hj hfj
      by_cases hall : ∀ k, i ≤ k → f j ≤ f k
      · exact ⟨j, hj, hall⟩
      · have : ∃ k, i ≤ k ∧ f k < f j := by
          refine Classical.byContradiction fun hne => hall fun k hk => ?_
          refine Classical.byContradiction fun hlt => hne ⟨k, hk, ?_⟩
          omega
        obtain ⟨k, hk, hlt⟩ := this
        exact ih (f k) (by omega) k hk rfl
  exact key (f i) i (Nat.le_refl _) rfl

/-- Induction on the indices from `i`. -/
private theorem nat_ind_from {i : Nat} {Q : Nat → Prop} (h0 : Q i)
    (hs : ∀ j, i ≤ j → Q j → Q (j + 1)) : ∀ j, i ≤ j → Q j := by
  intro j hj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction d with
  | zero => exact h0
  | succ d ih => exact hs _ (Nat.le_add_right i d) (ih (Nat.le_add_right i d))

/-- A step of the behavior does not move the clock back. -/
private theorem now_succ_ge {σ : Nat → State P V} (hspec : Spec M T σ) (j : Nat) :
    (σ j).now ≤ (σ (j + 1)).now := by
  rcases hspec.2.1 j with ⟨a, -, ha⟩ | h
  · rw [ha]; exact effect_now_ge M T a (σ j)
  · rw [h]; exact Nat.le_refl _

/-- The clock moves after each index. The proof assumes that the clock stays at
its value from the index `i`. Then `Work` has a minimum, and from there on no
correct step occurs. Weak fairness gives a step for each family of a correct
process that is enabled, for each delivery, and for `tick`. -/
theorem clockMoves {σ : Nat → State P V} (hspec : Spec M T σ)
    (hinv : ∀ i, TermInv M T (σ i) ∧ ClockInv M (σ i)) (hnd : ∀ i, NoDecision M (σ i))
    (i : Nat) : ∃ j, i ≤ j ∧ (σ i).now < (σ j).now := by
  refine Classical.byContradiction fun hno => ?_
  -- The clock stays at its value from `i` on.
  have hnow : ∀ j, i ≤ j → (σ j).now = (σ i).now := by
    refine nat_ind_from (Q := fun j => (σ j).now = (σ i).now) rfl (fun j hj ih => ?_)
    have h1 := now_succ_ge M T hspec j
    have h2 : ¬ (σ i).now < (σ (j + 1)).now := fun h => hno ⟨j + 1, by omega, h⟩
    omega
  -- Each step is a correct step or a step of the network.
  have hstep : ∀ j, i ≤ j →
      (∃ a : Action P V, IsCorrectAction a ∧ enabled M T a (σ j) ∧ σ (j + 1) = effect M T a (σ j))
      ∨ NetFrame M (σ j) (σ (j + 1)) := by
    intro j hj
    rcases hspec.2.1 j with hn | h
    · rcases next_cases M T (hinv j).1 hn with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · have := hnow j hj
        have := hnow (j + 1) (by omega)
        omega
    · rw [h]; exact Or.inr (netFrame_refl M (σ j))
  -- `Work` does not grow.
  have hw : ∀ j, i ≤ j → Work M (σ i).now (σ (j + 1)) ≤ Work M (σ i).now (σ j) := by
    intro j hj
    rcases hstep j hj with ⟨a, hc, ha, heq⟩ | hf
    · have h := workCorrect M T (hinv j).1 hc ha (heq ▸ hnd (j + 1))
      rw [hnow j hj] at h
      rw [heq]
      exact Nat.le_of_lt h
    · exact work_net M hf
  obtain ⟨j₀, hj₀, hmin⟩ := exists_min (fun j => Work M (σ i).now (σ j)) i
  -- From `j₀` on, `Work` is constant.
  have hconst : ∀ j, j₀ ≤ j → Work M (σ i).now (σ j) = Work M (σ i).now (σ j₀) := by
    intro j hj
    have hle : Work M (σ i).now (σ j) ≤ Work M (σ i).now (σ j₀) :=
      nat_ind_from (Q := fun j => Work M (σ i).now (σ j) ≤ Work M (σ i).now (σ j₀)) (Nat.le_refl _)
        (fun j hj ih => Nat.le_trans (hw j (by omega)) ih) j hj
    exact Nat.le_antisymm hle (hmin j (by omega))
  -- No correct step occurs from `j₀` on.
  have hnet : ∀ j, j₀ ≤ j → NetFrame M (σ j) (σ (j + 1)) := by
    intro j hj
    rcases hstep j (by omega) with ⟨a, hc, ha, heq⟩ | hf
    · exfalso
      have h := workCorrect M T (hinv j).1 hc ha (heq ▸ hnd (j + 1))
      rw [hnow j (by omega)] at h
      rw [← heq] at h
      have h1 := hconst j hj
      have h2 := hconst (j + 1) (by omega)
      omega
    · exact hf
  have hnocorrect : ∀ j, j₀ ≤ j → ∀ a : Action P V, IsCorrectAction a → enabled M T a (σ j) →
      σ (j + 1) ≠ effect M T a (σ j) := by
    intro j hj a hc ha heq
    have h := workCorrect M T (hinv j).1 hc ha (heq ▸ hnd (j + 1))
    rw [hnow j (by omega)] at h
    rw [← heq] at h
    have h1 := hconst j hj
    have h2 := hconst (j + 1) (by omega)
    omega
  -- No correct process can compute from `j₀` on.
  have hA : ∀ j, j₀ ≤ j → ∀ p, M.Correct p → ¬ CanCompute M (σ j) p := by
    intro j hj p hp hcc
    obtain ⟨a, f, hfa, hag, hac, hae⟩ := enabled_of_canCompute M T hp hcc
    have hper : ∀ k, ∃ a', IsCorrectAction a' ∧ familyOf a' = some f
        ∧ enabled M T a' (σ (j + k)) := by
      intro k
      induction k with
      | zero => exact ⟨a, hac, hfa, hae⟩
      | succ k ih =>
        obtain ⟨a', hc', hf', he'⟩ := ih
        obtain ⟨a'', hc'', hf'', he''⟩ :=
          enabled_stable M T (hnet (j + k) (by omega)) hc' he'
        exact ⟨a'', hc'', hf''.trans hf', he''⟩
    have hen : ∀ m, j ≤ m → FamEnabled M T f (σ m) := by
      intro m hm
      obtain ⟨a', hc', hf', he'⟩ := hper (m - j)
      rw [Nat.add_sub_cancel' hm] at he'
      exact ⟨a', hf', he', effect_ne M T (hnd m) hc' he'⟩
    have hcorr : ∀ p', f.agent = some p' → M.Correct p' := by
      intro p' h
      rw [hag] at h
      exact (Option.some.inj h) ▸ hp
    obtain ⟨j', hj', a₁, hf₁, he₁, heq₁, -⟩ := hspec.2.2 f hcorr ⟨j, hen⟩ j
    exact hnocorrect j' (by omega) a₁ (isCorrect_of_family hac hfa hf₁) he₁ heq₁
  -- Each correct process receives each message from `j₀` on, up to the
  -- messages that become available at the clock.
  have hUstay : ∀ q k, j₀ ≤ k → ¬ UndelP M (σ i).now (σ k) q →
      ∀ j, k ≤ j → ¬ UndelP M (σ i).now (σ j) q := by
    intro q k hk hu j hj
    refine nat_ind_from (Q := fun j => ¬ UndelP M (σ i).now (σ j) q) hu (fun j hj ih => ?_) j hj
    exact fun h => ih (undel_net M (hnet j (by omega)) (hnow j (by omega)) h)
  have hB : ∀ q, ∃ k, j₀ ≤ k ∧ ¬ UndelP M (σ i).now (σ k) q := by
    intro q
    refine Classical.byContradiction fun hne => ?_
    have hall : ∀ k, j₀ ≤ k → UndelP M (σ i).now (σ k) q := fun k hk =>
      Classical.byContradiction fun h => hne ⟨k, hk, h⟩
    have hq : M.Correct q := (hall j₀ (Nat.le_refl _)).1
    have hen : ∀ m, j₀ ≤ m → FamEnabled M T (.deliver q) (σ m) := fun m hm =>
      undel_famEnabled M T (hinv m).1 (hall m hm)
    have hcorr : ∀ p', (Family.deliver q : Family P V).agent = some p' → M.Correct p' := by
      intro p' h
      have h : q = p' := Option.some.inj h
      exact h ▸ hq
    obtain ⟨j', hj', a₁, hf₁, he₁, heq₁, -⟩ := hspec.2.2 (.deliver q) hcorr ⟨j₀, hen⟩ j₀
    have ha₁ : a₁ = .deliver q := by
      cases a₁ <;> simp [familyOf] at hf₁ <;> simp [hf₁]
    subst ha₁
    exact undel_deliver M T (hinv j').1 q (heq₁ ▸ hall (j' + 1) (by omega))
  obtain ⟨k₁, hk₁⟩ := exists_common_index M.procs
    (fun q n => j₀ ≤ n ∧ ¬ UndelP M (σ i).now (σ n) q)
    (fun q n m hnm h => ⟨Nat.le_trans h.1 hnm, hUstay q n h.1 h.2 m hnm⟩)
    (fun q _ => let ⟨k, hk, h⟩ := hB q; ⟨k, hk, h⟩)
  have hC : ∀ j, k₁ ≤ j → ∀ q, ¬ UndelP M (σ i).now (σ j) q := by
    intro j hj q
    have h := hk₁ q (M.mem_procs q)
    exact hUstay q k₁ h.1 h.2 j hj
  have hFin : ∀ j, k₁ + j₀ ≤ j → FamEnabled M T .tick (σ j) := by
    intro j hj
    exact tick_famEnabled M T (hinv j).1 (hinv j).2 (hnd j) (hA j (by omega))
      (fun q => by rw [hnow j (by omega)]; exact hC j (by omega) q)
  obtain ⟨j', hj', a₁, hf₁, he₁, heq₁, -⟩ :=
    hspec.2.2 .tick (fun p' h => by cases h) ⟨k₁ + j₀, hFin⟩ (k₁ + j₀)
  have ha₁ : a₁ = .tick := by
    cases a₁ <;> simp [familyOf] at hf₁ ⊢
  subst ha₁
  have h3 : (σ (j' + 1)).now = (σ j').now + 1 := by rw [heq₁]; rfl
  have h4 := hnow (j' + 1) (by omega)
  have h5 := hnow j' (by omega)
  omega

/-- `ClockReaches`: while no correct process decides, the clock gets past each
bound. -/
theorem clockReaches {σ : Nat → State P V} (hspec : Spec M T σ)
    (hinv : ∀ i, TermInv M T (σ i) ∧ ClockInv M (σ i)) (hnd : ∀ i, NoDecision M (σ i))
    (X : Nat) : ∃ i, X ≤ (σ i).now := by
  induction X with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ X ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, -, hj⟩ := clockMoves M T hspec hinv hnd i
    exact ⟨j, by omega⟩

end FastTendermintLean.Termination
