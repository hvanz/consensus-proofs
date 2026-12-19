/-
Counting facts about sets of processes. No lemma here reads a state. The only
hypotheses are the assumptions of `Model`.
-/
import Core.Types

namespace FastTendermintLean.Model

variable {P V : Type} (M : Model P V)

theorem card_le_n (S : P → Prop) : M.card S ≤ M.n := count_le_length _ _

theorem card_mono {S T : P → Prop} (h : ∀ q, S q → T q) : M.card S ≤ M.card T :=
  count_mono fun q _ => h q

theorem card_congr {S T : P → Prop} (h : ∀ q, S q ↔ T q) : M.card S = M.card T :=
  count_congr fun q _ => h q

theorem card_union_le (S T : P → Prop) :
    M.card (fun q => S q ∨ T q) ≤ M.card S + M.card T := count_union_le _ _ _

theorem card_union_add_inter (S T : P → Prop) :
    M.card (fun q => S q ∨ T q) + M.card (fun q => S q ∧ T q) = M.card S + M.card T :=
  count_union_add_inter _ _ _

theorem card_split (S T : P → Prop) :
    M.card S = M.card (fun q => S q ∧ T q) + M.card (fun q => S q ∧ ¬ T q) :=
  count_split _ _ _

theorem card_eq_zero {S : P → Prop} (h : ∀ q, ¬ S q) : M.card S = 0 :=
  count_eq_zero fun q _ => h q

theorem exists_of_card_pos {S : P → Prop} (h : 0 < M.card S) : ∃ q, S q := by
  obtain ⟨q, _, hq⟩ := exists_of_count_pos h
  exact ⟨q, hq⟩

/-- The number of faulty processes, its bound, and `n ≥ 5f + 1`. -/
theorem processesFacts :
    M.card M.faulty ≤ M.f ∧ M.n ≥ 5 * M.f + 1
      ∧ M.card M.Correct = M.n - M.card M.faulty := by
  refine ⟨M.faultBound, M.resilience, ?_⟩
  have h1 := M.card_split (fun _ => True) M.faulty
  have h2 : M.card (fun _ => True) = M.n := by
    have := M.card_le_n (fun _ => True)
    have : M.n ≤ M.card (fun _ => True) := by
      unfold card n
      generalize M.procs = L
      induction L with
      | nil => simp
      | cons a L ih => rw [count_cons]; simp; omega
    omega
  have h3 : M.card (fun q => True ∧ M.faulty q) = M.card M.faulty :=
    M.card_congr fun q => by simp
  have h4 : M.card (fun q => True ∧ ¬ M.faulty q) = M.card M.Correct :=
    M.card_congr fun q => by simp [Correct]
  omega

/-- A set of processes has at most `card faulty` members that are not
correct. -/
theorem correctShare (S : P → Prop) :
    M.card (fun q => S q ∧ M.Correct q) ≥ M.card S - M.card M.faulty := by
  have h := M.card_split S M.Correct
  have : M.card (fun q => S q ∧ ¬ M.Correct q) ≤ M.card M.faulty :=
    M.card_mono fun q hq => by simpa [Correct] using hq.2
  omega

/-- Two sets of correct processes have no common member. One of them has
`n - f - card faulty` members or more. Then the other one has `f` members or
fewer. -/
theorem fewLeft {A B : P → Prop} (hA : ∀ q, A q → M.Correct q) (hB : ∀ q, B q → M.Correct q)
    (hdis : ∀ q, A q → B q → False) (hcard : M.card B ≥ M.n - M.f - M.card M.faulty) :
    M.card A ≤ M.f := by
  have hu := M.card_union_add_inter A B
  have hi : M.card (fun q => A q ∧ B q) = 0 := M.card_eq_zero fun q h => hdis q h.1 h.2
  have hc : M.card (fun q => A q ∨ B q) ≤ M.card M.Correct :=
    M.card_mono fun q h => h.elim (hA q) (hB q)
  have := M.processesFacts
  omega

theorem smallHasCorrect {S : P → Prop} (h : M.card S ≥ 2 * M.f + 1) :
    M.card (fun q => S q ∧ M.Correct q) ≥ M.f + 1 := by
  have := M.correctShare S
  have := M.processesFacts
  omega

theorem largeHasCorrect {S : P → Prop} (h : M.card S ≥ M.n - M.f) :
    M.card (fun q => S q ∧ M.Correct q) ≥ M.n - M.f - M.card M.faulty := by
  have := M.correctShare S
  omega

/-- Lemma 1 of the paper: two sets of `n - f` and `2f + 1` processes have a
correct process in common. -/
theorem lemma1 {A B : P → Prop} (hA : M.card A ≥ M.n - M.f) (hB : M.card B ≥ 2 * M.f + 1) :
    ∃ q, A q ∧ B q ∧ M.Correct q := by
  have hu := M.card_union_add_inter A B
  have hle := M.card_le_n (fun q => A q ∨ B q)
  have hc := M.correctShare (fun q => A q ∧ B q)
  have := M.processesFacts
  obtain ⟨q, hq⟩ := M.exists_of_card_pos (S := fun q => (A q ∧ B q) ∧ M.Correct q) (by omega)
  exact ⟨q, hq.1.1, hq.1.2, hq.2⟩

theorem largeIsSmall : M.n - M.f ≥ 2 * M.f + 1 := by
  have := M.processesFacts
  omega

/-- `n - f` senders split into the senders of `v` and the others. At most `f`
of the others are correct, so `2f + 1` or more are senders of `v`. -/
theorem splitCount {All Yes No : P → Prop} (hsub : ∀ q, All q → Yes q ∨ No q)
    (hall : M.card All ≥ M.n - M.f) (hno : M.card (fun q => No q ∧ M.Correct q) ≤ M.f) :
    M.card Yes ≥ 2 * M.f + 1 := by
  have h1 := M.correctShare No
  have h2 : M.card All ≤ M.card Yes + M.card No :=
    Nat.le_trans (M.card_mono hsub) (M.card_union_le Yes No)
  have := M.processesFacts
  omega

/-- The frame case of the inductive step of the escape bound: smaller sets
keep the bound. -/
theorem frameMono {T B T2 B2 : P → Prop}
    (h : (∀ q, ¬ T q) ∨ M.card (fun q => T q ∨ B q) ≤ M.f)
    (hT : ∀ q, T2 q → T q) (hB : ∀ q, B2 q → B q) :
    (∀ q, ¬ T2 q) ∨ M.card (fun q => T2 q ∨ B2 q) ≤ M.f := by
  cases h with
  | inl h => exact Or.inl fun q hq => h q (hT q hq)
  | inr h =>
    exact Or.inr (Nat.le_trans (M.card_mono fun q hq => hq.elim (Or.inl ∘ hT q) (Or.inr ∘ hB q)) h)

/-- The skip case of the inductive step of the escape bound: one process of
`B` joins `T`, and `B` has `f` members or fewer. -/
theorem frameSkip {T B T2 B2 : P → Prop} {p : P}
    (h : (∀ q, ¬ T q) ∨ M.card (fun q => T q ∨ B q) ≤ M.f)
    (hT : ∀ q, T2 q → T q ∨ q = p) (hB : ∀ q, B2 q → B q) (hp : B p) (hBf : M.card B ≤ M.f) :
    (∀ q, ¬ T2 q) ∨ M.card (fun q => T2 q ∨ B2 q) ≤ M.f := by
  right
  cases h with
  | inl h =>
    refine Nat.le_trans (M.card_mono fun q hq => ?_) hBf
    rcases hq with hq | hq
    · rcases hT q hq with h' | rfl
      · exact absurd h' (h q)
      · exact hp
    · exact hB q hq
  | inr h =>
    refine Nat.le_trans (M.card_mono fun q hq => ?_) h
    rcases hq with hq | hq
    · rcases hT q hq with h' | rfl
      · exact Or.inl h'
      · exact Or.inr hp
    · exact Or.inr (hB q hq)

/-! ## Quorums in a larger set of messages -/

theorem smallIn_mono {E E' : Set (Msg P V)} (h : E ⊆ E') {r : Nat} {x : Option V}
    (hs : M.SmallIn E r x) : M.SmallIn E' r x :=
  Nat.le_trans hs (M.card_mono fun _ hq => h hq)

theorem largeIn_mono {E E' : Set (Msg P V)} (h : E ⊆ E') {r : Nat} {x : Option V}
    (hs : M.LargeIn E r x) : M.LargeIn E' r x :=
  Nat.le_trans hs (M.card_mono fun _ hq => h hq)

theorem largeAnyIn_mono {E E' : Set (Msg P V)} (h : E ⊆ E') {r : Nat}
    (hs : M.LargeAnyIn E r) : M.LargeAnyIn E' r :=
  Nat.le_trans hs (M.card_mono fun _ ⟨x, hx⟩ => ⟨x, h hx⟩)

/-- A large quorum is a small quorum. -/
theorem smallIn_of_largeIn {E : Set (Msg P V)} {r : Nat} {x : Option V}
    (h : M.LargeIn E r x) : M.SmallIn E r x := by
  have := M.largeIsSmall
  unfold LargeIn at h; unfold SmallIn; omega

end FastTendermintLean.Model
