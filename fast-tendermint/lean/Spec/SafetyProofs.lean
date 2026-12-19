/-
The proofs of Validity and of `ValidBounded` for the untimed specification.
-/
import Spec.Helpers

namespace FastTendermintLean.Spec

open Classical

variable {P V : Type} (M : Model P V)

/-- A small quorum for `x` in round `r` has a correct sender. -/
theorem smallHasCorrectPrecommit {S : Set (Msg P V)} {r : Nat} {x : Option V}
    (h : M.SmallIn S r x) : ∃ q, M.Correct q ∧ Msg.precommit q r x ∈ S := by
  have := M.smallHasCorrect h
  obtain ⟨q, hs, hq⟩ := M.exists_of_card_pos (S := fun q => Model.SendersIn S r x q ∧ M.Correct q)
    (by omega)
  exact ⟨q, hq, hs⟩

theorem initValidity {s : State P V} (h : Init s) : ValidityInv M s := by
  obtain ⟨-, -, hd, -, hs⟩ := h
  exact ⟨fun q r v _ hm => absurd hm (hs _), fun p v _ hdp => by simp [hd p] at hdp⟩

variable [DecidableEq P]

omit [DecidableEq P] in
/-- The new precommit of `p` keeps `PrecommitValid` if its payload is valid
or `nil`. -/
theorem precommitValidStep {s : State P V} (h : PrecommitValid M s) {p : P} {r : Nat}
    {x : Option V} (hx : ∀ v, x = some v → M.validate v) {S : Set (Msg P V)}
    (hS : S = s.sent ∪ {Msg.precommit p r x}) :
    ∀ q r' v, M.Correct q → Msg.precommit q r' (some v) ∈ S → M.validate v := by
  intro q r' v hq hm
  rw [hS] at hm
  simp only [Set.mem_union, Set.mem_singleton_iff, Msg.precommit.injEq] at hm
  rcases hm with hm | ⟨-, -, hx'⟩
  · exact h q r' v hq hm
  · exact hx v hx'.symm

theorem validityStep {s s' : State P V} (hv : ValidityInv M s) (hn : Next M s s') :
    ValidityInv M s' := by
  obtain ⟨hpv, hval⟩ := hv
  obtain ⟨a, ha, rfl⟩ := hn
  cases a with
  | propose p vp v =>
    refine ⟨fun q r w hq hm => ?_, hval⟩
    simp only [effect, Set.mem_union, Set.mem_singleton_iff, reduceCtorEq, or_false] at hm
    exact hpv q r w hq hm
  | freshProposal p v =>
    refine ⟨precommitValidStep M hpv (fun w hw => ?_) rfl, hval⟩
    unfold freshPayload at hw
    split at hw
    · rename_i hc; cases hw; exact hc.1
    · cases hw
  | reProposal p v vr =>
    obtain ⟨-, -, -, -, hsm⟩ := ha
    obtain ⟨q0, hq0, hm0⟩ := smallHasCorrectPrecommit M hsm
    by_cases hacc : ReAccepts s p v vr
    · refine ⟨precommitValidStep M hpv (p := p) (r := s.round p) (x := some v) (fun w hw => ?_)
        (by simp [effect, hacc]), fun q w hq hd => hval q w hq (by simpa [effect, hacc] using hd)⟩
      cases hw; exact hpv q0 vr v hq0 hm0
    · exact ⟨precommitValidStep M hpv (p := p) (r := s.round p) (x := none) (by simp)
        (by simp [effect, hacc]), fun q w hq hd => hval q w hq (by simpa [effect, hacc] using hd)⟩
  | observation p v => exact ⟨hpv, hval⟩
  | onTimeoutPropose p => exact ⟨precommitValidStep M hpv (by simp) rfl, hval⟩
  | onTimeoutPrecommit p r w => exact ⟨hpv, hval⟩
  | decision p v =>
    obtain ⟨-, -, rp, hl⟩ := ha
    obtain ⟨q0, hq0, hm0⟩ := smallHasCorrectPrecommit M (M.smallIn_of_largeIn hl)
    refine ⟨hpv, fun q w hq hd => ?_⟩
    simp only [effect, Function.update_apply] at hd
    split at hd
    · cases hd; exact hpv q0 rp v hq0 hm0
    · exact hval q w hq hd
  | faultyStep p m =>
    obtain ⟨hf, hsnd, -⟩ := ha
    refine ⟨fun q r w hq hm => ?_, hval⟩
    simp only [effect, Set.mem_union, Set.mem_singleton_iff] at hm
    rcases hm with hm | rfl
    · exact hpv q r w hq hm
    · simp [Msg.sender] at hsnd; subst hsnd; exact absurd hf hq

theorem validityInvThm {s : State P V} (h : Reachable M s) : ValidityInv M s := by
  induction h with
  | init hi => exact initValidity M hi
  | step _ hn ih => exact validityStep M ih hn

/-- `ValidityThm`, Theorem 4 of the paper: each decided value is valid, in each
reachable state. -/
theorem validityThm {s : State P V} (h : Reachable M s) : Validity M s :=
  (validityInvThm M h).2

/-- `ValidBoundedThm`: the valid round of a correct process is at or below its
round, in each reachable state. L27, L33, L41 and L49 write a valid round at or
below the current round. -/
theorem validBoundedThm {s : State P V} (h : Reachable M s) : ValidBounded M s := by
  induction h with
  | init hi =>
    obtain ⟨hr, -, -, hv, -⟩ := hi
    intro p _; simp [hr p, hv p, ValidPair.none]
  | step _ hn ih =>
    obtain ⟨a, ha, rfl⟩ := hn
    intro q hq
    have hold := ih q hq
    cases a with
    | propose p vp v =>
      obtain ⟨-, -, -, hw, -, -⟩ := ha
      simp only [effect, Function.update_apply]
      split
      · rename_i hqp; subst hqp
        rcases hw with ⟨-, -, r', w', hlt, -, -, rfl⟩ | rfl
        · simp; omega
        · exact hold
      · exact hold
    | reProposal p v vr =>
      obtain ⟨-, -, -, hlt, -⟩ := ha
      simp only [effect]
      split
      · split
        · simp only [Function.update_apply]
          split
          · rename_i hqp; subst hqp; simp; omega
          · exact hold
        · exact hold
      · exact hold
    | observation p v =>
      simp only [effect, Function.update_apply]
      split
      · rename_i hqp; subst hqp; simp
      · exact hold
    | onTimeoutPrecommit p r w =>
      obtain ⟨-, -, -, hge, -, -⟩ := ha
      simp only [effect, Function.update_apply]
      by_cases hqp : q = p
      · subst hqp
        cases w <;> simp <;> omega
      · cases w <;> simp [hqp] <;> exact hold
    | _ => exact hold

end FastTendermintLean.Spec
