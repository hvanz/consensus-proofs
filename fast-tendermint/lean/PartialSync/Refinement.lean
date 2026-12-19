/-
The refinement of the asynchronous specification by the timed specification,
and Agreement of the timed specification.

The mapping is the identity on the variables of the asynchronous
specification. Each timed step is an asynchronous step, or it does not change
these variables. A timed action reads `rcvd p`, and `RefinementInv` gives
`rcvd p ⊆ sent`, so each timed guard implies the asynchronous guard. L48 of
the timed step reads the precommits of round `r` in `rcvd p`, and these are
the set `E` of the asynchronous step.
-/
import PartialSync.Inv
import Async.Proofs

namespace FastTendermintLean.PartialSync

open Classical

variable {P V : Type} [DecidableEq P] (M : Model P V) (T : Timing)

/-! ## Monotonicity -/

theorem sent_mono {s s' : State P V} (h : Next M T s s') : s.sent ⊆ s'.sent := by
  obtain ⟨a, _, rfl⟩ := h
  intro m hm
  cases a <;> simp only [effect, broadcast, startRound] <;> (try split) <;>
    first | exact hm | exact Or.inl hm

theorem mem_update_union {f : P → Set (Msg P V)} {q p : P} {X : Set (Msg P V)} {m : Msg P V}
    (hm : m ∈ f p) : m ∈ Function.update f q (f q ∪ X) p := by
  rw [Function.update_apply]
  split
  · subst_vars; exact Or.inl hm
  · exact hm

theorem rcvd_mono {s s' : State P V} (h : Next M T s s') (p : P) : s.rcvd p ⊆ s'.rcvd p := by
  obtain ⟨a, _, rfl⟩ := h
  intro m hm
  cases a <;> simp only [effect, broadcast, startRound] <;> (try split) <;>
    first | exact hm | exact mem_update_union hm

/-! ## The invariant -/

omit [DecidableEq P] in
theorem anySendersIn_precommitsOf (S : Set (Msg P V)) (r : Nat) (q : P) :
    Model.AnySendersIn (Async.PrecommitsOf S r) r q ↔ Model.AnySendersIn S r q :=
  ⟨fun ⟨x, hx, _⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, hx, q, x, rfl⟩⟩

omit [DecidableEq P] in
theorem largeAnyIn_precommitsOf {S : Set (Msg P V)} {r : Nat} :
    M.LargeAnyIn (Async.PrecommitsOf S r) r ↔ M.LargeAnyIn S r := by
  unfold Model.LargeAnyIn
  rw [M.card_congr (anySendersIn_precommitsOf S r)]

theorem update_union_subset {f : P → Set (Msg P V)} {p q : P} {X S : Set (Msg P V)}
    (hq : f q ⊆ S) : Function.update f p (f p ∪ X) q ⊆ S ∪ X := by
  intro m hm
  rw [Function.update_apply] at hm
  split at hm
  · subst_vars
    rcases hm with hm | hm
    · exact Or.inl (hq hm)
    · exact Or.inr hm
  · exact Or.inl (hq hm)

/-- A message that a broadcast adds is in the received set of its sender. -/
theorem broadcast_own {s : State P V} {p : P} {m0 m : Msg P V} (hs : m0.sender = p)
    (hm : m ∈ (broadcast s p m0).sent) (hnew : m ∉ s.sent) :
    m ∈ (broadcast s p m0).rcvd m.sender := by
  rcases hm with hm | hm
  · exact absurd hm hnew
  · have hm : m = m0 := hm
    subst hm
    rw [hs]
    simp [broadcast]

omit [DecidableEq P] in
theorem initRefinementInv {s : State P V} (h : Init M T s) : RefinementInv M T s := by
  obtain ⟨⟨⟨hr, -, -, -, hsent⟩, hpc⟩, -, -, hrcvd, hpt, -, -, hent⟩ := h
  refine ⟨fun p hp m hm => ?_, fun p m _ hm _ => absurd hm (hsent m), fun p hp hne => ?_,
    fun p r _ h => absurd (hpc p r) h⟩
  · rw [hrcvd p hp] at hm; exact hm.elim
  · rw [hpt p hp] at hne ⊢
    rw [hr p, hent p 0 hp]
    by_cases h0 : M.proposer 0 = p
    · simp [h0] at hne
    · simp [h0]

theorem rcvdInSentStep {s s' : State P V} (h : RcvdInSent M s) (hn : Next M T s s') :
    RcvdInSent M s' := by
  obtain ⟨a, _, rfl⟩ := hn
  intro q hq
  have hs := h q hq
  cases a <;> simp only [effect, broadcast, startRound] <;> (try split) <;>
    first
    | exact hs
    | exact update_union_subset hs
    | exact fun m hm => (update_union_subset hs hm).elim id fun h => h.1

theorem ownSentRcvdStep {s s' : State P V} (h : OwnSentRcvd M s) (hn : Next M T s s') :
    OwnSentRcvd M s' := by
  intro q m hq hm hs
  by_cases hold : m ∈ s.sent
  · exact rcvd_mono M T hn q (h q m hq hold hs)
  subst hs
  obtain ⟨a, ha, rfl⟩ := hn
  cases a with
  | tPropose p v => exact broadcast_own rfl hm hold
  | tFreshProposal p v => exact broadcast_own rfl hm hold
  | tReProposal p v vr =>
    by_cases hc : Spec.ReAccepts s.toState p v vr
    · simp only [effect, hc, ↓reduceIte] at hm ⊢; exact broadcast_own rfl hm hold
    · simp only [effect, hc, ↓reduceIte] at hm ⊢; exact broadcast_own rfl hm hold
  | tOnTimeoutPropose p =>
    by_cases hc : s.step p = .propose
    · simp only [effect, hc, ↓reduceIte] at hm ⊢; exact broadcast_own rfl hm hold
    · simp only [effect, hc, ↓reduceIte] at hm; exact absurd hm hold
  | tOnTimeoutPrecommit p r w =>
    simp only [effect] at hm
    split at hm <;> exact absurd hm hold
  | tFaultyStep p m0 c =>
    rcases hm with hm | hm
    · exact absurd hm hold
    · have hm : m = m0 := hm
      subst hm
      exact absurd (ha.2.1 ▸ ha.1) hq
  | tWaitForValidStep | tObservation | tQuorumAny | tDecision | deliver | tick =>
    exact absurd hm hold

theorem proposeTimerExactStep {s s' : State P V} (h : ProposeTimerExact M T s)
    (hn : Next M T s s') : ProposeTimerExact M T s' := by
  obtain ⟨a, _, rfl⟩ := hn
  intro q hq hne
  cases a with
  | tOnTimeoutPropose p =>
    have key : Function.update s.proposeTimer p OFF q ≠ OFF →
        M.proposer (s.round q) ≠ q
        ∧ Function.update s.proposeTimer p OFF q
          = s.enteredAt q (s.round q) + (T.TimeoutPropose (s.round q) : Int) := by
      intro hne
      by_cases hqp : q = p
      · subst hqp; simp at hne
      · rw [Function.update_of_ne hqp] at hne ⊢; exact h q hq hne
    by_cases hc : s.step p = .propose
    · simp only [effect, hc, ↓reduceIte, broadcast] at hne ⊢; exact key hne
    · simp only [effect, hc, ↓reduceIte] at hne ⊢; exact key hne
  | tOnTimeoutPrecommit p r w =>
    by_cases ht : Async.TimeoutTest s.toAsync p r
    · simp only [effect, ht, ↓reduceIte, startRound] at hne ⊢
      by_cases hqp : q = p
      · subst hqp
        by_cases hpr : M.proposer (r + 1) = q
        · simp [hpr] at hne
        · simp only [Function.update_self, hpr, ↓reduceIte]
          refine ⟨hpr, ?_⟩
          push_cast; rfl
      · simp only [Function.update_of_ne hqp] at hne ⊢; exact h q hq hne
    · simp only [effect, ht, ↓reduceIte] at hne ⊢; exact h q hq hne
  | _ => simp only [effect, broadcast] at hne ⊢ <;> (try split at hne) <;> (try split) <;>
      exact h q hq hne

theorem scheduledQuorumStep {s s' : State P V} (h : ScheduledQuorum M s) (hn : Next M T s s') :
    ScheduledQuorum M s' := by
  have hmono := rcvd_mono M T hn
  obtain ⟨a, ha, rfl⟩ := hn
  intro q r' hq hne
  refine M.largeAnyIn_mono (hmono q) ?_
  have hpc : ∀ {p r x}, Async.setPc s.pc p r x q r' ≠ .off → (x ≠ .off) →
      s.pc q r' ≠ .off ∨ (q = p ∧ r' = r) := by
    intro p r x hne hx
    by_cases hc : Async.setPc s.pc p r x q r' = s.pc q r'
    · exact Or.inl (hc ▸ hne)
    · exact Or.inr (Async.setPc_other hc)
  cases a with
  | tQuorumAny p r =>
    rcases hpc hne (by decide) with h' | ⟨rfl, rfl⟩
    · exact h q r' hq h'
    · exact (largeAnyIn_precommitsOf M).mp ha.2.2.2
  | tOnTimeoutPrecommit p r w =>
    have hon := ha.2.1
    simp only [effect] at hne
    split at hne <;>
    · rcases hpc hne (by decide) with h' | ⟨rfl, rfl⟩
      · exact h q r' hq h'
      · exact h q r' hq (by rw [hon]; decide)
  | _ => simp only [effect, broadcast] at hne <;> (try split at hne) <;> exact h q r' hq hne

theorem refinementInvStep {s s' : State P V} (h : RefinementInv M T s) (hn : Next M T s s') :
    RefinementInv M T s' :=
  ⟨rcvdInSentStep M T h.rcvdInSent hn, ownSentRcvdStep M T h.ownSentRcvd hn,
    proposeTimerExactStep M T h.proposeTimerExact hn, scheduledQuorumStep M T h.scheduledQuorum hn⟩

/-- The invariant of the refinement proof holds in each reachable state. -/
theorem refinementInvThm {s : State P V} (h : Reachable M T s) : RefinementInv M T s := by
  induction h with
  | init hi => exact initRefinementInv M T hi
  | step _ hn ih => exact refinementInvStep M T ih hn

/-! ## The refinement -/

omit [DecidableEq P] in
/-- A correct process that has no proposal of its own in its received set
sent no proposal. -/
theorem notProposed {s : State P V} (hi : RefinementInv M T s) {p : P} (hp : M.Correct p)
    (h : ¬ ProposedAmong (s.rcvd p) p (s.round p)) : ¬ Spec.Proposed s.toState p (s.round p) :=
  fun ⟨v, vr, hm⟩ => h ⟨v, vr, hi.ownSentRcvd p _ hp hm rfl⟩

/-- Each timed step is an asynchronous step, or it does not change the
variables of the asynchronous specification. -/
theorem refinementStep {s s' : State P V} (hi : RefinementInv M T s) (hn : Next M T s s') :
    Async.Next M s.toAsync s'.toAsync ∨ s'.toAsync = s.toAsync := by
  obtain ⟨a, ha, rfl⟩ := hn
  have sub := hi.rcvdInSent
  cases a with
  | tPropose p v =>
    obtain ⟨hp, hnp, hpr, -, h1, h2⟩ := ha
    exact Or.inl ⟨.proposeAsync p v, ⟨hp, notProposed M T hi hp hnp, hpr, h1, h2⟩, rfl⟩
  | tWaitForValidStep p r v =>
    obtain ⟨hp, hpr, h0, hnp, -, hv, hr, hrv, hs⟩ := ha
    exact Or.inl ⟨.waitForValidStep p r v, ⟨hp, hpr, h0, notProposed M T hi hp hnp, hv, hr, hrv,
      M.smallIn_mono (sub p hp) hs⟩, rfl⟩
  | tFreshProposal p v =>
    obtain ⟨hp, hst, hm⟩ := ha
    exact Or.inl ⟨.freshProposal p v, ⟨hp, hst, sub p hp hm⟩, rfl⟩
  | tReProposal p v vr =>
    obtain ⟨hp, hst, hm, hvr, hs⟩ := ha
    refine Or.inl ⟨.reProposal p v vr, ⟨hp, hst, sub p hp hm, hvr, M.smallIn_mono (sub p hp) hs⟩, ?_⟩
    simp only [effect, Async.effect, Spec.effect]
    split <;> rfl
  | tObservation p v =>
    obtain ⟨hp, hv, hs⟩ := ha
    exact Or.inl ⟨.observation p v, ⟨hp, hv, M.smallIn_mono (sub p hp) hs⟩, rfl⟩
  | tQuorumAny p r =>
    obtain ⟨hp, hoff, hr, hl⟩ := ha
    exact Or.inl ⟨.quorumAny p r (Async.PrecommitsOf (s.rcvd p) r),
      ⟨hp, hoff, hr, fun m hm => ⟨sub p hp hm.1, hm.2⟩, hl⟩, rfl⟩
  | tDecision p v =>
    obtain ⟨hp, ⟨r, hm⟩, ⟨rp, hl⟩⟩ := ha
    exact Or.inl ⟨.decision p v, ⟨hp, ⟨r, sub p hp hm⟩, ⟨rp, M.largeIn_mono (sub p hp) hl⟩⟩, rfl⟩
  | tOnTimeoutPropose p =>
    obtain ⟨hp, hne, -⟩ := ha
    by_cases hc : s.step p = .propose
    · refine Or.inl ⟨.onTimeoutPropose p, ⟨hp, (hi.proposeTimerExact p hp hne).1, hc⟩, ?_⟩
      simp only [effect, hc, ↓reduceIte]
      rfl
    · right
      simp only [effect, hc, ↓reduceIte]
  | tOnTimeoutPrecommit p r w =>
    obtain ⟨hp, hon, -, htest, -⟩ := ha
    have hl := (largeAnyIn_precommitsOf M).mpr (hi.scheduledQuorum p r hp (by rw [hon]; decide))
    refine Or.inl ⟨.onTimeoutPrecommitAt p r (Async.PrecommitsOf (s.rcvd p) r) w,
      ⟨hp, hon, fun ht => ⟨fun m hm => ⟨sub p hp hm.1, hm.2⟩, hl, (htest ht).1, (htest ht).2⟩⟩, ?_⟩
    simp only [effect, Async.effect]
    split <;> rfl
  | tFaultyStep p m c =>
    obtain ⟨hf, hs, hw, -, -⟩ := ha
    exact Or.inl ⟨.faultyStep p m, ⟨hf, hs, hw⟩, rfl⟩
  | deliver p => exact Or.inr rfl
  | tick => exact Or.inr rfl

/-- `RefinementThm`: each reachable state of the timed specification is a
reachable state of the asynchronous specification. -/
theorem refinementThm {s : State P V} (h : Reachable M T s) : Async.Reachable M s.toAsync := by
  induction h with
  | init hi => exact .init hi.1
  | step hr hn ih =>
    rcases refinementStep M T (refinementInvThm M T hr) hn with h | h
    · exact .step ih h
    · rw [h]; exact ih

/-- `TimedAgreementThm`: no two correct processes decide different values, in
each reachable state of the timed specification. -/
theorem timedAgreementThm {s : State P V} (h : Reachable M T s) :
    Spec.Agreement M s.toAsync.toState :=
  Async.asyncAgreementThm M (refinementThm M T h)

end FastTendermintLean.PartialSync
