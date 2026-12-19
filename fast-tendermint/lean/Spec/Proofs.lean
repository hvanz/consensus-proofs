/-
The proof of Agreement of the untimed specification.

The inductive invariant is `Helpers ∧ EscapeInv`. The proof has these steps:

1. `n - f` precommits for `v` in round `r` give `CanCommit sent r v`, because a
   correct process precommits one time in a round.
2. If `CanCommit sent r v`, then each set of `n - f` precommits of round `r`
   has `2f + 1` precommits for `v`. Thus the timer of round `r` and L48 give a
   valid round of `r` or more.
3. A process can also skip round `r` through the timer of a round `r0 > r`.
   The quorum of round `r0` has `n - f` senders. Each correct sender is above
   round `r`. Thus after the first skip, at most `f` correct processes are at
   or below round `r`.
4. Steps 2 and 3 make `EscapeInv` inductive (`escapeStep`).
5. With `EscapeInv`, no value other than `v` has `2f + 1` precommits in a
   round at or above `r`. A decision needs `n - f` precommits, so two
   decisions have the same value.
-/
import Spec.Helpers

namespace FastTendermintLean.Spec

open Classical

variable {P V : Type} (M : Model P V)

/-! ## Counting lemmas about the state -/

/-- If `v` can commit in round `r` and round `r` has `n - f` precommits, then
`v` has `2f + 1` precommits in round `r`. -/
theorem canCommitLearns {S : Set (Msg P V)} {r : Nat} {v : V} (hc : CanCommit M S r v)
    (hl : M.LargeAnyIn S r) : M.SmallIn S r (some v) := by
  apply M.splitCount (All := Model.AnySendersIn S r) (No := fun q => ∃ x, Msg.precommit q r x ∈ S ∧ x ≠ some v)
  · intro q ⟨x, hx⟩
    by_cases h : x = some v
    · subst h; exact Or.inl hx
    · exact Or.inr ⟨x, hx, h⟩
  · exact hl
  · exact Nat.le_trans (M.card_mono fun q ⟨hq, hc⟩ => ⟨hc, hq⟩) hc

/-- After a quorum of `n - f` precommits of a round `r0 > r`, at most `f`
correct processes are at or below round `r`. -/
theorem skipBelowBound {s : State P V} (hcr : CorrectPrecommitRound M s) {r r0 : Nat}
    (hr : r0 > r) (hl : M.LargeAnyIn s.sent r0) : M.card (Below M s.round r) ≤ M.f := by
  apply M.fewLeft (B := fun q => Model.AnySendersIn s.sent r0 q ∧ M.Correct q)
  · exact fun q h => h.1
  · exact fun q h => h.2
  · intro q hb ⟨⟨x, hx⟩, hq⟩
    have := hcr q r0 x hq hx
    have := hb.2
    omega
  · exact M.largeHasCorrect hl

/-- `n - f` precommits for `v` in round `r` give `CanCommit sent r v`. -/
theorem largeImpliesCanCommit {s : State P V} (hvu : VoteUnique M s) {r : Nat} {v : V}
    (hl : M.LargeIn s.sent r (some v)) : CanCommit M s.sent r v := by
  apply M.fewLeft (B := fun q => Model.SendersIn s.sent r (some v) q ∧ M.Correct q)
  · exact fun q h => h.1
  · exact fun q h => h.2
  · intro q ⟨hq, x, hx, hne⟩ ⟨hv, _⟩
    exact hne (hvu q r x (some v) hq hx hv)
  · exact M.largeHasCorrect hl

/-- With the escape bound, at most `f` correct processes precommit a value
other than `v` in a round at or above `r`. -/
theorem noConflictFromEscape {s : State P V} (he : EscapeInv M s) {r : Nat} {v : V}
    (hc : CanCommit M s.sent r v) {r2 : Nat} (hr : r2 ≥ r) {w : V} (hw : w ≠ v) :
    M.card (fun q => Model.SendersIn s.sent r2 (some w) q ∧ M.Correct q) ≤ M.f := by
  rcases Nat.eq_or_lt_of_le hr with rfl | hlt
  · refine Nat.le_trans (M.card_mono fun q ⟨hs, hq⟩ => ?_) hc
    exact ⟨hq, some w, hs, fun h => hw (Option.some.inj h)⟩
  · have hother : ∀ q, Model.SendersIn s.sent r2 (some w) q ∧ M.Correct q →
        Tainted M s.sent s.round s.valid r v q :=
      fun q ⟨hs, hq⟩ => Or.inr ⟨hq, r2, w, hlt, hw, hs⟩
    rcases he r v hc with h | h
    · rw [M.card_eq_zero fun q hq => h q (hother q hq)]; exact Nat.zero_le _
    · exact Nat.le_trans (M.card_mono fun q hq => Or.inl (hother q hq)) h

/-- With the escape bound, no value other than `v` has `2f + 1` precommits
in a round at or above `r`. -/
theorem noSmallConflict {s : State P V} (he : EscapeInv M s) {r : Nat} {v : V}
    (hc : CanCommit M s.sent r v) {r2 : Nat} (hr : r2 ≥ r) {w : V} (hw : w ≠ v) :
    ¬ M.SmallIn s.sent r2 (some w) := by
  intro hs
  have := M.smallHasCorrect hs
  have := noConflictFromEscape M he hc hr hw
  omega

theorem agreementFromInv {s : State P V} (hh : Helpers M s) (he : EscapeInv M s) :
    Agreement M s := by
  intro p q v w hp hq hdp hdq
  obtain ⟨r1, h1⟩ := hh.decisionHasQuorum p v hp hdp
  obtain ⟨r2, h2⟩ := hh.decisionHasQuorum q w hq hdq
  apply Classical.byContradiction
  intro hne
  rcases Nat.le_total r1 r2 with h | h
  · exact noSmallConflict M he (largeImpliesCanCommit M hh.voteUnique h1) h (Ne.symm hne)
      (M.smallIn_of_largeIn h2)
  · exact noSmallConflict M he (largeImpliesCanCommit M hh.voteUnique h2) h hne
      (M.smallIn_of_largeIn h1)

theorem noConflictingPolkaFromInv {s : State P V} (hh : Helpers M s) (he : EscapeInv M s) :
    NoConflictingPolka M s := by
  intro r1 r2 v w hr hl hs
  apply Classical.byContradiction
  intro hne
  exact noSmallConflict M he (largeImpliesCanCommit M hh.voteUnique hl) hr (Ne.symm hne) hs

/-! ## The inductive step of the escape bound -/

theorem initEscape {s : State P V} (h : Init s) : EscapeInv M s := by
  obtain ⟨hr, -, -, -, hs⟩ := h
  intro r v _
  left
  rintro q (⟨-, hq, -⟩ | ⟨-, _, _, -, -, hm⟩)
  · rw [hr q] at hq; exact Nat.not_lt_zero _ hq
  · exact hs _ hm

/-- `CanCommit` in a larger set of messages gives `CanCommit` in the smaller
set. -/
theorem canCommit_anti {S S' : Set (Msg P V)} (hsub : S ⊆ S') {r : Nat} {v : V}
    (h : CanCommit M S' r v) : CanCommit M S r v :=
  Nat.le_trans (M.card_mono fun _ ⟨hq, x, hx, hne⟩ => ⟨hq, x, hsub hx, hne⟩) h

/-- While `v` can commit in round `r`, a correct process has no valid pair for
another value with a valid round at or above `r`. -/
theorem validConflict {s : State P V} (hh : Helpers M s) (he : EscapeInv M s) {r : Nat} {v : V}
    (hc : CanCommit M s.sent r v) {p : P} (hp : M.Correct p) (hr : (s.valid p).round ≥ r)
    {w : V} (hw : (s.valid p).value = some w) (hne : w ≠ v) : False := by
  obtain ⟨w', hw', hs⟩ := hh.validHasQuorum p hp (by omega)
  rw [hw] at hw'; cases hw'
  exact noSmallConflict M he hc (r2 := (s.valid p).round.toNat) (by omega) hne hs

/-- The frame case of the escape bound. If the tainted processes and the
processes at or below each round do not get more, and no message is deleted,
then the escape bound stays true. -/
theorem escapeFrame {s s' : State P V} (he : EscapeInv M s) (hsub : s.sent ⊆ s'.sent)
    (hT : ∀ r v q, CanCommit M s.sent r v → Tainted M s'.sent s'.round s'.valid r v q →
      Tainted M s.sent s.round s.valid r v q)
    (hB : ∀ r q, s'.round q ≤ r → s.round q ≤ r) : EscapeInv M s' := by
  intro r v hc'
  have hc := canCommit_anti M hsub hc'
  exact M.frameMono (he r v hc) (hT r v · hc) fun q ⟨hq, hb⟩ => ⟨hq, hB r q hb⟩

variable [DecidableEq P]

/-- A step that only raises the valid round of `p` keeps the escape bound. -/
theorem validOnlyEscape {s : State P V} (he : EscapeInv M s) {p : P} {r : Nat} {v : V}
    (hle : (s.valid p).round ≤ r) :
    EscapeInv M { s with valid := Function.update s.valid p ⟨r, some v⟩ } := by
  refine escapeFrame M he (fun _ h => h) (fun r0 v0 q _ => ?_) (fun _ _ h => h)
  rintro (⟨hq, hr, hv⟩ | h)
  · left
    refine ⟨hq, hr, ?_⟩
    simp only [Function.update_apply] at hv
    split at hv
    · rename_i hqp; subst hqp; simp at hv; omega
    · exact hv
  · exact Or.inr h

/-- The step of L46 to L50 for the quorum of round `r0`, where L48 reads the
set `E` of precommits of round `r0`, keeps the escape bound. `E` is a subset of
`sent` with `n - f` senders. If L48 is true in `E`, then the step writes a
valid pair. -/
theorem timeoutAtEscape {s : State P V} (hh : Helpers M s) (he : EscapeInv M s) {p : P}
    (hp : M.Correct p) {E : Set (Msg P V)} (hE : E ⊆ s.sent) {r0 : Nat}
    (hl : M.LargeAnyIn E r0) (hge : r0 ≥ s.round p) {w0 : Option V}
    (hlearn : (r0 : Int) > (s.valid p).round → (∃ v, M.SmallIn E r0 (some v)) → w0 ≠ none) :
    EscapeInv M (effect M (.onTimeoutPrecommit p r0 w0) s) := by
  intro r v hc'
  have hc : CanCommit M s.sent r v := hc'
  have hold := he r v hc
  have hT : ∀ q, Tainted M (effect M (.onTimeoutPrecommit p r0 w0) s).sent
      (effect M (.onTimeoutPrecommit p r0 w0) s).round
      (effect M (.onTimeoutPrecommit p r0 w0) s).valid r v q →
      Tainted M s.sent s.round s.valid r v q ∨ q = p := by
    rintro q (⟨hq, hr, hv⟩ | ⟨hq, r2, w, h1, h2, hm⟩)
    · by_cases hqp : q = p
      · exact Or.inr hqp
      · simp only [effect, Function.update_apply, hqp, ite_false] at hr hv
        cases w0 <;> simp only [Function.update_apply, hqp, ite_false] at hv <;>
          exact Or.inl (Or.inl ⟨hq, hr, hv⟩)
    · exact Or.inl (Or.inr ⟨hq, r2, w, h1, h2, hm⟩)
  have hB : ∀ q, (effect M (.onTimeoutPrecommit p r0 w0) s).round q ≤ r → s.round q ≤ r := by
    intro q h
    simp only [effect, Function.update_apply] at h
    split at h
    · rename_i hqp; subst hqp; omega
    · exact h
  by_cases hskip : s.round p ≤ r ∧ r < r0
  · -- `p` skips round `r` through the quorum of a higher round.
    exact M.frameSkip hold hT (fun q ⟨hq, hb⟩ => ⟨hq, hB q hb⟩) ⟨hp, hskip.1⟩
      (skipBelowBound M hh.correctPrecommitRound hskip.2 (M.largeAnyIn_mono hE hl))
  · refine M.frameMono hold (fun q hq => ?_) fun q ⟨hq, hb⟩ => ⟨hq, hB q hb⟩
    rcases hT q hq with h | hqp
    · exact h
    · rw [hqp] at hq ⊢
      rcases hq with ⟨-, hr, hv⟩ | ⟨-, r2, w, h1, h2, hm⟩
      · simp only [effect, Function.update_self] at hr
        by_cases hpr : s.round p > r
        · -- `p` was above round `r`. A new pair has the round `r0 ≥ round p`.
          cases w0 with
          | none =>
            simp only [effect] at hv
            exact Or.inl ⟨hp, hpr, hv⟩
          | some _ =>
            simp only [effect, Function.update_self] at hv
            omega
        · -- `p` leaves round `r` through the quorum of round `r`. Then L48 is
          -- true in `E`, and the new valid round is `r`.
          have hr0 : r0 = r := by omega
          subst hr0
          have hsm := canCommitLearns M (canCommit_anti M hE hc) hl
          cases w0 with
          | none =>
            simp only [effect] at hv
            exact (hlearn (by omega) ⟨v, hsm⟩ rfl).elim
          | some _ =>
            simp only [effect, Function.update_self] at hv
            omega
      · exact Or.inr ⟨hp, r2, w, h1, h2, hm⟩

theorem escapeStep {s s' : State P V} (hh : Helpers M s) (he : EscapeInv M s)
    (hn : Next M s s') : EscapeInv M s' := by
  have hsub := sent_mono M hn
  obtain ⟨a, ha, rfl⟩ := hn
  cases a with
  | propose p vp v0 =>
    obtain ⟨-, -, -, hw, -, -⟩ := ha
    refine escapeFrame M he hsub (fun r v q _ => ?_) (fun _ _ h => h)
    rintro (⟨hq, hr, hv⟩ | ⟨hq, r2, w, h1, h2, hm⟩)
    · left
      refine ⟨hq, hr, ?_⟩
      simp only [effect, Function.update_apply] at hv
      split at hv
      · rename_i hqp; subst hqp
        rcases hw with ⟨-, -, r', w', -, hgt, -, rfl⟩ | rfl
        · simp at hv; omega
        · exact hv
      · exact hv
    · right
      simp only [effect, Set.mem_union, Set.mem_singleton_iff, reduceCtorEq, or_false] at hm
      exact ⟨hq, r2, w, h1, h2, hm⟩
  | freshProposal p v0 =>
    refine escapeFrame M he hsub (fun r v q hc => ?_) (fun _ _ h => h)
    rintro (⟨hq, hr, hv⟩ | ⟨hq, r2, w, h1, h2, hm⟩)
    · exact Or.inl ⟨hq, hr, hv⟩
    · simp only [effect, Set.mem_union, Set.mem_singleton_iff, Msg.precommit.injEq] at hm
      rcases hm with hm | ⟨rfl, rfl, hx⟩
      · exact Or.inr ⟨hq, r2, w, h1, h2, hm⟩
      · unfold freshPayload at hx
        split at hx
        · rename_i hcond
          cases hx
          by_cases hvr : (s.valid q).round < r
          · exact Or.inl ⟨hq, h1, hvr⟩
          · rcases hcond.2 with h | h
            · omega
            · exact (validConflict M hh he hc hq (by omega) h h2).elim
        · cases hx
  | reProposal p v0 vr =>
    obtain ⟨-, -, -, -, hsm⟩ := ha
    refine escapeFrame M he hsub (fun r v q hc => ?_)
      (fun _ q h => by simp only [effect] at h; split at h <;> exact h)
    rintro (⟨hq, hr, hv⟩ | ⟨hq, r2, w, h1, h2, hm⟩)
    · left
      simp only [effect] at hr hv
      refine ⟨hq, by split at hr <;> exact hr, ?_⟩
      split at hv
      · split at hv
        · simp only [Function.update_apply] at hv
          split at hv
          · rename_i hqp; subst hqp; simp at hv; omega
          · exact hv
        · exact hv
      · exact hv
    · simp only [effect] at hm
      split at hm
      · rename_i hacc
        simp only [Set.mem_union, Set.mem_singleton_iff, Msg.precommit.injEq] at hm
        rcases hm with hm | ⟨rfl, rfl, hx⟩
        · exact Or.inr ⟨hq, r2, w, h1, h2, hm⟩
        · cases hx
          by_cases hge : vr ≥ r
          · exact (noSmallConflict M he hc hge h2 hsm).elim
          · by_cases hvl : (s.valid q).round < r
            · exact Or.inl ⟨hq, h1, hvl⟩
            · rcases hacc with h | h
              · omega
              · exact (validConflict M hh he hc hq (by omega) h h2).elim
      · simp only [Set.mem_union, Set.mem_singleton_iff, Msg.precommit.injEq] at hm
        rcases hm with hm | ⟨rfl, rfl, hx⟩
        · exact Or.inr ⟨hq, r2, w, h1, h2, hm⟩
        · cases hx
  | observation p v0 =>
    obtain ⟨-, hgt, -⟩ := ha
    exact validOnlyEscape M he (by omega)
  | onTimeoutPropose p =>
    refine escapeFrame M he hsub (fun r v q _ => ?_) (fun _ _ h => h)
    rintro (⟨hq, hr, hv⟩ | ⟨hq, r2, w, h1, h2, hm⟩)
    · exact Or.inl ⟨hq, hr, hv⟩
    · simp only [effect, Set.mem_union, Set.mem_singleton_iff, Msg.precommit.injEq] at hm
      rcases hm with hm | ⟨-, -, hx⟩
      · exact Or.inr ⟨hq, r2, w, h1, h2, hm⟩
      · cases hx
  | onTimeoutPrecommit p r0 w0 =>
    obtain ⟨hp, -, hl, hge, hlearn, -⟩ := ha
    refine timeoutAtEscape M hh he hp (fun _ h => h) hl hge fun hgt hex hw => ?_
    obtain ⟨v, hv, -⟩ := hlearn ⟨hgt, hex⟩
    rw [hw] at hv; cases hv
  | decision p v0 =>
    exact escapeFrame M he hsub (fun _ _ _ _ h => h) (fun _ _ h => h)
  | faultyStep p m =>
    obtain ⟨hf, hsnd, -⟩ := ha
    refine escapeFrame M he hsub (fun r v q _ => ?_) (fun _ _ h => h)
    rintro (⟨hq, hr, hv⟩ | ⟨hq, r2, w, h1, h2, hm⟩)
    · exact Or.inl ⟨hq, hr, hv⟩
    · simp only [effect, Set.mem_union, Set.mem_singleton_iff] at hm
      rcases hm with hm | rfl
      · exact Or.inr ⟨hq, r2, w, h1, h2, hm⟩
      · simp [Msg.sender] at hsnd; subst hsnd; exact absurd hf hq

/-! ## The theorems -/

/-- `EscapeInvThm`: the escape bound holds in each reachable state. -/
theorem escapeInvThm {s : State P V} (h : Reachable M s) : EscapeInv M s := by
  induction h with
  | init hi => exact initEscape M hi
  | step hr hn ih => exact escapeStep M (helpersInv M hr) ih hn

/-- `AgreementThm`: no two correct processes decide different values, in each
reachable state. -/
theorem agreementThm {s : State P V} (h : Reachable M s) : Agreement M s :=
  agreementFromInv M (helpersInv M h) (escapeInvThm M h)

/-- `NoConflictingPolkaThm`: a value with `n - f` precommits in a round and a
value with `2f + 1` precommits in the same round or a later round are equal. -/
theorem noConflictingPolkaThm {s : State P V} (h : Reachable M s) : NoConflictingPolka M s :=
  noConflictingPolkaFromInv M (helpersInv M h) (escapeInvThm M h)

end FastTendermintLean.Spec
