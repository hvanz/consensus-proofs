/-
The helper invariants of the untimed specification.
-/
import Spec.Inv
import Spec.Counting

namespace FastTendermintLean.Spec

open Classical

variable {P V : Type} [DecidableEq P] (M : Model P V)

/-! ## Facts about each step -/

/-- A step does not delete a message. -/
theorem sent_mono {s s' : State P V} (h : Next M s s') : s.sent ⊆ s'.sent := by
  obtain ⟨a, _, rfl⟩ := h
  intro m hm
  cases a <;> simp only [effect] <;> try split
  all_goals first | exact hm | exact Or.inl hm

/-- A step does not decrease the round of a process. -/
theorem round_mono {s s' : State P V} (h : Next M s s') (q : P) : s.round q ≤ s'.round q := by
  obtain ⟨a, ha, rfl⟩ := h
  cases a with
  | onTimeoutPrecommit p r w =>
    simp only [effect, Function.update_apply]
    split <;> rename_i hq
    · subst hq; have := ha.2.2.2.1; omega
    · exact Nat.le_refl _
  | reProposal => simp only [effect]; split <;> exact Nat.le_refl _
  | _ => exact Nat.le_refl _

omit [DecidableEq P] in
theorem initHelpers {s : State P V} (h : Init s) : Helpers M s := by
  obtain ⟨_, _, hd, hv, hs⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q _; simp [hv q, ValidPair.none]
  · intro q r x _ hm; exact absurd hm (hs _)
  · intro q x _ _ hm; exact absurd hm (hs _)
  · intro q r x y _ hm; exact absurd hm (hs _)
  · intro q _ hr; simp [hv q, ValidPair.none] at hr
  · intro q v _ hdq; simp [hd q] at hdq

omit [DecidableEq P] in
/-- A precommit of `p` in its round, from the step `propose`, keeps
`VoteUnique` and `CorrectPrecommitRound`. -/
theorem precommitStep {s : State P V} (hh : Helpers M s) {p : P} (hp : M.Correct p)
    (hstep : s.step p = .propose) (x : Option V) :
    VoteUnique M { s with sent := s.sent ∪ {Msg.precommit p (s.round p) x} } := by
  intro q r y z hq hy hz
  simp only [Set.mem_union, Set.mem_singleton_iff, Msg.precommit.injEq] at hy hz
  rcases hy with hy | ⟨rfl, rfl, rfl⟩ <;> rcases hz with hz | ⟨hzq, hzr, rfl⟩
  · exact hh.voteUnique q r y z hq hy hz
  · subst hzq hzr; exact absurd hy (hh.proposeStepFresh _ y hp hstep)
  · exact absurd hz (hh.proposeStepFresh _ z hp hstep)
  · rfl

omit [DecidableEq P] in
/-- A state with the same precommits of correct processes, the same rounds
and the same steps keeps the three invariants that read only these. -/
theorem precommitFrame {s s' : State P V}
    (hpc : ∀ q r x, M.Correct q → Msg.precommit q r x ∈ s'.sent → Msg.precommit q r x ∈ s.sent)
    (hr : s'.round = s.round) (hst : s'.step = s.step)
    (h1 : CorrectPrecommitRound M s) (h2 : ProposeStepFresh M s) (h3 : VoteUnique M s) :
    CorrectPrecommitRound M s' ∧ ProposeStepFresh M s' ∧ VoteUnique M s' := by
  refine ⟨?_, ?_, ?_⟩
  · intro q r x hq hm; rw [hr]; exact h1 q r x hq (hpc q r x hq hm)
  · intro q x hq hs hm; rw [hr, hst] at *; exact h2 q x hq hs (hpc _ _ x hq hm)
  · intro q r x y hq hx hy; exact h3 q r x y hq (hpc _ _ _ hq hx) (hpc _ _ _ hq hy)

omit [DecidableEq P] in
/-- A larger set of messages keeps `ValidHasQuorum` and `DecisionHasQuorum`
when the valid pairs and the decisions do not change. -/
theorem quorumFrame {s s' : State P V} (hsub : s.sent ⊆ s'.sent)
    (hv : s'.valid = s.valid) (hd : s'.decision = s.decision)
    (h1 : ValidHasQuorum M s) (h2 : DecisionHasQuorum M s) :
    ValidHasQuorum M s' ∧ DecisionHasQuorum M s' := by
  refine ⟨?_, ?_⟩
  · intro q hq hr
    rw [hv] at *
    obtain ⟨v, hv', hs⟩ := h1 q hq hr
    exact ⟨v, hv', M.smallIn_mono hsub hs⟩
  · intro q v hq hdq
    rw [hd] at hdq
    obtain ⟨r, hl⟩ := h2 q v hq hdq
    exact ⟨r, M.largeIn_mono hsub hl⟩

omit [DecidableEq P] in
theorem decisionFrame {s s' : State P V} (hsub : s.sent ⊆ s'.sent)
    (hd : s'.decision = s.decision) (h : DecisionHasQuorum M s) : DecisionHasQuorum M s' := by
  intro q v hq hdq
  rw [hd] at hdq
  obtain ⟨r, hl⟩ := h q v hq hdq
  exact ⟨r, M.largeIn_mono hsub hl⟩

/-- The update of the valid pair of `p` to `vp` keeps `ValidHasQuorum` and
`LocalTypeOK`, if `vp` has a small quorum in a round. -/
theorem validUpdate {s s' : State P V} {p : P} {vp : ValidPair V} (hsub : s.sent ⊆ s'.sent)
    (hv : s'.valid = Function.update s.valid p vp)
    (h1 : ValidHasQuorum M s) (h0 : LocalTypeOK M s)
    (hvp : ∃ (r : Nat) (v : V), vp = ⟨r, some v⟩ ∧ M.SmallIn s'.sent r (some v)) :
    ValidHasQuorum M s' ∧ LocalTypeOK M s' := by
  obtain ⟨r, v, rfl, hs⟩ := hvp
  refine ⟨?_, ?_⟩
  · intro q hq hr
    rw [hv] at *
    by_cases hqp : q = p
    · subst hqp; simp at hr ⊢; exact hs
    · rw [Function.update_of_ne hqp] at hr ⊢
      obtain ⟨w, hw, hs'⟩ := h1 q hq hr
      exact ⟨w, hw, M.smallIn_mono hsub hs'⟩
  · intro q hq
    rw [hv]
    by_cases hqp : q = p
    · subst hqp; simp
    · rw [Function.update_of_ne hqp]; exact h0 q hq

/-- A step that changes only the valid pair of `p` to a pair with a small
quorum keeps the helper invariants. -/
theorem validOnlyHelpers {s : State P V} (hh : Helpers M s) {p : P} {r : Nat} {v : V}
    (hs : M.SmallIn s.sent r (some v)) :
    Helpers M { s with valid := Function.update s.valid p ⟨r, some v⟩ } := by
  obtain ⟨g4, g0⟩ := validUpdate M (s := s) (s' := { s with valid := Function.update s.valid p ⟨r, some v⟩ })
    (p := p) (fun _ h => h) rfl hh.validHasQuorum hh.localTypeOK ⟨r, v, rfl, hs⟩
  exact ⟨g0, hh.correctPrecommitRound, hh.proposeStepFresh, hh.voteUnique, g4, hh.decisionHasQuorum⟩

/-- The step of L49 and L50 for round `r ≥ round_p` keeps the helper
invariants, if a new valid value has a small quorum in round `r`. -/
theorem timeoutAtHelpers {s : State P V} (hh : Helpers M s) {p : P} (hp : M.Correct p) {r : Nat}
    (hge : r ≥ s.round p) {w : Option V} (hw : ∀ v, w = some v → M.SmallIn s.sent r (some v)) :
    Helpers M (effect M (.onTimeoutPrecommit p r w) s) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hh
  have g1 : CorrectPrecommitRound M (effect M (.onTimeoutPrecommit p r w) s) := by
    intro q r' x hq hm
    simp only [effect, Function.update_apply] at hm ⊢
    have := h1 q r' x hq hm
    split <;> rename_i hqp
    · subst hqp; omega
    · exact this
  have g2 : ProposeStepFresh M (effect M (.onTimeoutPrecommit p r w) s) := by
    intro q x hq hs hm
    simp only [effect, Function.update_apply] at hs hm
    by_cases hqp : q = p
    · subst hqp; simp at hm; have := h1 q (r + 1) x hq hm; omega
    · simp [hqp] at hs hm; exact h2 q x hq hs hm
  have g3 : VoteUnique M (effect M (.onTimeoutPrecommit p r w) s) := h3
  have g5 : DecisionHasQuorum M (effect M (.onTimeoutPrecommit p r w) s) := h5
  cases w with
  | none =>
    exact ⟨h0, g1, g2, g3, h4, g5⟩
  | some v =>
    obtain ⟨g4, g0⟩ := validUpdate M (s := s) (s' := effect M (.onTimeoutPrecommit p r (some v)) s)
      (p := p) (vp := ⟨r, some v⟩) (fun _ h => h) rfl h4 h0 ⟨r, v, rfl, hw v rfl⟩
    exact ⟨g0, g1, g2, g3, g4, g5⟩

theorem helpersStep {s s' : State P V} (hh : Helpers M s) (hn : Next M s s') : Helpers M s' := by
  have hsub := sent_mono M hn
  obtain ⟨a, ha, rfl⟩ := hn
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hh
  have hh : Helpers M s := ⟨h0, h1, h2, h3, h4, h5⟩
  cases a with
  | propose p vp v =>
    obtain ⟨hp, -, -, hw, -, -⟩ := ha
    obtain ⟨g1, g2, g3⟩ := precommitFrame M (s := s) (s' := effect M (.propose p vp v) s)
      (fun q r x _ hm => by simpa [effect] using hm) rfl rfl h1 h2 h3
    obtain ⟨-, g5⟩ := quorumFrame M (s' := { s with sent := (effect M (.propose p vp v) s).sent })
      hsub rfl rfl h4 h5
    rcases hw with ⟨-, -, r, w, -, -, hs, rfl⟩ | rfl
    · obtain ⟨g4, g0⟩ := validUpdate M (p := p) (vp := ⟨r, some w⟩) hsub rfl h4 h0
        ⟨r, w, rfl, M.smallIn_mono hsub hs⟩
      exact ⟨g0, g1, g2, g3, g4, g5⟩
    · obtain ⟨g4, -⟩ := quorumFrame M (s' := effect M (.propose p (s.valid p) v) s) hsub
        (by simp [effect, Function.update_eq_self]) rfl h4 h5
      refine ⟨?_, g1, g2, g3, g4, g5⟩
      intro q hq; simp only [effect, Function.update_eq_self]; exact h0 q hq
  | freshProposal p v =>
    obtain ⟨hp, hst, -⟩ := ha
    obtain ⟨g4, g5⟩ := quorumFrame M (s' := effect M (.freshProposal p v) s) hsub rfl rfl h4 h5
    refine ⟨h0, ?_, ?_, precommitStep M hh hp hst _, g4, g5⟩
    · intro q r x hq hm
      simp only [effect, Set.mem_union, Set.mem_singleton_iff, Msg.precommit.injEq] at hm ⊢
      rcases hm with hm | ⟨rfl, rfl, -⟩
      · exact h1 q r x hq hm
      · exact Nat.le_refl _
    · intro q x hq hs hm
      simp only [effect, Set.mem_union, Set.mem_singleton_iff, Msg.precommit.injEq] at hs hm
      by_cases hqp : q = p
      · subst hqp; simp at hs
      · rw [Function.update_of_ne hqp] at hs
        rcases hm with hm | ⟨rfl, -, -⟩
        · exact h2 q x hq hs hm
        · exact hqp rfl
  | reProposal p v vr =>
    obtain ⟨hp, hst, -, -, hsm⟩ := ha
    have hsm' := M.smallIn_mono hsub hsm
    -- The precommit of `p`, the step and the round, in both branches of L25.
    have key : ∀ (x : Option V) (s' : State P V),
        s'.sent = s.sent ∪ {Msg.precommit p (s.round p) x} →
        s'.step = Function.update s.step p .precommit → s'.round = s.round →
        CorrectPrecommitRound M s' ∧ ProposeStepFresh M s' ∧ VoteUnique M s' := by
      intro x s' hse hst' hr'
      refine ⟨?_, ?_, ?_⟩
      · intro q r y hq hm
        rw [hse] at hm; rw [hr']
        simp only [Set.mem_union, Set.mem_singleton_iff, Msg.precommit.injEq] at hm
        rcases hm with hm | ⟨rfl, rfl, -⟩
        · exact h1 q r y hq hm
        · exact Nat.le_refl _
      · intro q y hq hs hm
        rw [hst'] at hs; rw [hse, hr'] at hm
        simp only [Set.mem_union, Set.mem_singleton_iff, Msg.precommit.injEq] at hm
        by_cases hqp : q = p
        · subst hqp; simp at hs
        · rw [Function.update_of_ne hqp] at hs
          rcases hm with hm | ⟨rfl, -, -⟩
          · exact h2 q y hq hs hm
          · exact hqp rfl
      · have := precommitStep M hh hp hst x
        intro q r y z hq hy hz
        rw [hse] at hy hz
        exact this q r y z hq hy hz
    by_cases hacc : ReAccepts s p v vr
    · obtain ⟨g1, g2, g3⟩ := key (some v) (effect M (.reProposal p v vr) s)
        (by simp [effect, hacc]) (by simp [effect, hacc]) (by simp [effect, hacc])
      have g5 := decisionFrame M (s' := effect M (.reProposal p v vr) s) hsub
        (by simp [effect, hacc]) h5
      by_cases hle : (s.valid p).round ≤ vr
      · obtain ⟨g4, g0⟩ := validUpdate M (s' := effect M (.reProposal p v vr) s) (p := p)
          (vp := ⟨vr, some v⟩) hsub (by simp [effect, hacc, hle]) h4 h0 ⟨vr, v, rfl, hsm'⟩
        exact ⟨g0, g1, g2, g3, g4, g5⟩
      · obtain ⟨g4, -⟩ := quorumFrame M (s' := effect M (.reProposal p v vr) s) hsub
          (by simp [effect, hacc, hle]) (by simp [effect, hacc]) h4 h5
        refine ⟨?_, g1, g2, g3, g4, g5⟩
        intro q hq; simp only [effect, hacc, hle, ite_true, ite_false]; exact h0 q hq
    · obtain ⟨g1, g2, g3⟩ := key none (effect M (.reProposal p v vr) s)
        (by simp [effect, hacc]) (by simp [effect, hacc]) (by simp [effect, hacc])
      obtain ⟨g4, g5⟩ := quorumFrame M (s' := effect M (.reProposal p v vr) s) hsub
        (by simp [effect, hacc]) (by simp [effect, hacc]) h4 h5
      refine ⟨?_, g1, g2, g3, g4, g5⟩
      intro q hq; simp only [effect, hacc, ite_false]; exact h0 q hq
  | observation p v =>
    exact validOnlyHelpers M hh ha.2.2
  | onTimeoutPropose p =>
    obtain ⟨hp, -, hst⟩ := ha
    obtain ⟨g4, g5⟩ := quorumFrame M (s' := effect M (.onTimeoutPropose p) s) hsub rfl rfl h4 h5
    refine ⟨h0, ?_, ?_, precommitStep M hh hp hst _, g4, g5⟩
    · intro q r x hq hm
      simp only [effect, Set.mem_union, Set.mem_singleton_iff, Msg.precommit.injEq] at hm ⊢
      rcases hm with hm | ⟨rfl, rfl, -⟩
      · exact h1 q r x hq hm
      · exact Nat.le_refl _
    · intro q x hq hs hm
      simp only [effect, Set.mem_union, Set.mem_singleton_iff, Msg.precommit.injEq] at hs hm
      by_cases hqp : q = p
      · subst hqp; simp at hs
      · rw [Function.update_of_ne hqp] at hs
        rcases hm with hm | ⟨rfl, -, -⟩
        · exact h2 q x hq hs hm
        · exact hqp rfl
  | onTimeoutPrecommit p r w =>
    obtain ⟨hp, -, -, hge, hlearn, hnolearn⟩ := ha
    refine timeoutAtHelpers M hh hp hge fun v hv => ?_
    subst hv
    by_cases hl : LearnsAt M s p r
    · obtain ⟨v', hv', hs⟩ := hlearn hl
      cases hv'; exact hs
    · exact absurd (hnolearn hl) (by simp)
  | decision p v =>
    obtain ⟨hp, -, hl⟩ := ha
    obtain ⟨g1, g2, g3⟩ := precommitFrame M (s' := effect M (.decision p v) s)
      (fun q r x _ hm => hm) rfl rfl h1 h2 h3
    refine ⟨h0, g1, g2, g3, h4, ?_⟩
    intro q w hq hd
    simp only [effect, Function.update_apply] at hd
    split at hd
    · cases hd; exact hl
    · exact h5 q w hq hd
  | faultyStep p m =>
    obtain ⟨hf, hsnd, -⟩ := ha
    obtain ⟨g1, g2, g3⟩ := precommitFrame M (s := s) (s' := effect M (.faultyStep p m) s)
      (fun q r x hq hm => by
        simp only [effect, Set.mem_union, Set.mem_singleton_iff] at hm
        rcases hm with hm | rfl
        · exact hm
        · simp [Msg.sender] at hsnd; subst hsnd; exact absurd hf hq) rfl rfl h1 h2 h3
    obtain ⟨g4, g5⟩ := quorumFrame M (s' := effect M (.faultyStep p m) s) hsub rfl rfl h4 h5
    exact ⟨h0, g1, g2, g3, g4, g5⟩

/-- `HelpersInv`: the helper invariants hold in each reachable state. -/
theorem helpersInv {s : State P V} (h : Reachable M s) : Helpers M s := by
  induction h with
  | init hi => exact initHelpers M hi
  | step _ hn ih => exact helpersStep M ih hn

end FastTendermintLean.Spec
