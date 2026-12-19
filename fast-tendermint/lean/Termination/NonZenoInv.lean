/-
The proof that `ClockInv` is an invariant of the timed specification.
-/
import Termination.Spec
import Termination.Base

namespace FastTendermintLean.Termination

open FastTendermintLean.PartialSync

variable {P V : Type} [DecidableEq P] (M : Model P V) (T : Timing)

omit [DecidableEq P] in
theorem initClockInv {s : State P V} (h : Init M T s) : ClockInv M s := by
  obtain ⟨⟨⟨hr, -, -, -, hsent⟩, -⟩, -, -, -, hpt, -, -, -⟩ := h
  refine ⟨fun p hp _ hne => ?_, fun q r v vr _ hm => absurd hm (hsent _),
    fun q r v _ hm => absurd hm (hsent _), fun q r v1 vr1 v2 vr2 _ hm => absurd hm (hsent _),
    fun p _ hpos => ?_⟩
  · rw [hpt p hp]
    rw [hr p] at hne
    simp only [hne, ↓reduceIte]
    unfold OFF
    omega
  · rw [hr p] at hpos
    exact absurd hpos (Nat.lt_irrefl 0)

/-! ## Frame facts -/

omit [DecidableEq P] in
/-- A step that changes no message, no received set, no round and no precommit
timer keeps `ClockInv`, if it keeps `ProposeStepTimer`. -/
theorem clockFrame {s s' : State P V} (hc : ClockInv M s) (hpst : ProposeStepTimer M s')
    (hround : s'.round = s.round) (hsent : s'.sent = s.sent) (hrcvd : s'.rcvd = s.rcvd)
    (hpc : s'.pc = s.pc) : ClockInv M s' := by
  refine ⟨hpst, fun q r v vr hq => ?_, fun q r v hq => ?_,
    fun q r v1 vr1 v2 vr2 hq => ?_, fun p hp => ?_⟩
  · rw [hsent, hrcvd]; exact hc.proposalBacked q r v vr hq
  · rw [hsent]; exact hc.precommitHasProposal q r v hq
  · rw [hsent]; exact hc.proposalUnique q r v1 vr1 v2 vr2 hq
  · rw [hround, hpc]; exact hc.roundEnteredByTimer p hp

omit [DecidableEq P] in
/-- A step that adds messages keeps the three invariants of the messages when
it adds no correct proposal, and each correct precommit that it adds for a
value has a proposal. -/
theorem clockSentGrow {s s' : State P V} (hc : ClockInv M s) (hsent : s.sent ⊆ s'.sent)
    (hrcvd : ∀ p, s.rcvd p ⊆ s'.rcvd p)
    (hnew : ∀ x, x ∈ s'.sent → x ∉ s.sent → ∀ q r v vr, M.Correct q →
      x ≠ Msg.proposal q r v vr)
    (hphp : ∀ q r v, M.Correct q → Msg.precommit q r (some v) ∈ s'.sent →
      Msg.precommit q r (some v) ∉ s.sent →
      ∃ vr, Spec.ProposalFromProposer M r v vr ∈ s'.sent ∧ vr < (r : Int)) :
    ProposalBacked M s' ∧ PrecommitHasProposal M s' ∧ ProposalUnique M s' := by
  refine ⟨fun q r v vr hq hm => ?_, fun q r v hq hm => ?_, fun q r v1 vr1 v2 vr2 hq h1 h2 => ?_⟩
  · by_cases hold : Msg.proposal q r v (vr : Int) ∈ s.sent
    · exact M.smallIn_mono (hrcvd q) (hc.proposalBacked q r v vr hq hold)
    · exact absurd rfl (hnew _ hm hold q r v vr hq)
  · by_cases hold : Msg.precommit q r (some v) ∈ s.sent
    · obtain ⟨vr, h1, h2⟩ := hc.precommitHasProposal q r v hq hold
      exact ⟨vr, hsent h1, h2⟩
    · exact hphp q r v hq hm hold
  · by_cases o1 : Msg.proposal q r v1 vr1 ∈ s.sent
    · by_cases o2 : Msg.proposal q r v2 vr2 ∈ s.sent
      · exact hc.proposalUnique q r v1 vr1 v2 vr2 hq o1 o2
      · exact absurd rfl (hnew _ h2 o2 q r v2 vr2 hq)
    · exact absurd rfl (hnew _ h1 o1 q r v1 vr1 hq)

/-! ## The steps -/

omit [DecidableEq P] in
/-- The messages of a step that broadcasts a correct precommit of its round
whose value has a proposal. -/
theorem clockPrecommit {s s' : State P V} (hc : ClockInv M s) {p : P} {x : Option V}
    (hsent : s'.sent = s.sent ∪ {Msg.precommit p (s.round p) x})
    (hrcvd : ∀ q, s.rcvd q ⊆ s'.rcvd q)
    (hx : ∀ w, x = some w → ∃ vr, Spec.ProposalFromProposer M (s.round p) w vr ∈ s.sent
      ∧ vr < ((s.round p : Nat) : Int)) :
    ProposalBacked M s' ∧ PrecommitHasProposal M s' ∧ ProposalUnique M s' := by
  refine clockSentGrow M hc (fun m hm => hsent ▸ Or.inl hm) hrcvd (fun y hy hn q r v vr _ => ?_)
    (fun q r v _ hy hn => ?_)
  · rw [hsent] at hy
    rcases hy with hy | hy
    · exact absurd hy hn
    · have hy : y = Msg.precommit p (s.round p) x := hy
      rw [hy]; intro h; cases h
  · rw [hsent] at hy
    rcases hy with hy | hy
    · exact absurd hy hn
    · have hy : Msg.precommit q r (some v) = Msg.precommit p (s.round p) x := hy
      cases hy
      obtain ⟨vr, h1, h2⟩ := hx v rfl
      exact ⟨vr, hsent ▸ Or.inl h1, h2⟩

/-- A step of `p` that sets its step to `precommit`, and that changes the
propose timer of `p` only, keeps `ProposeStepTimer`. -/
theorem proposeStepTimerPrecommit {s s' : State P V} (hc : ClockInv M s) {p : P}
    (hround : s'.round = s.round) (hstep : s'.step = Function.update s.step p .precommit)
    (hpt : ∀ q, q ≠ p → s'.proposeTimer q = s.proposeTimer q) : ProposeStepTimer M s' := by
  intro q hq hst hne
  by_cases hqp : q = p
  · subst hqp
    rw [hstep] at hst
    simp at hst
  · rw [hstep, Function.update_of_ne hqp] at hst
    rw [hround] at hne
    rw [hpt q hqp]
    exact hc.proposeStepTimer q hq hst hne

/-- A timer that is not `off` stays not `off` when `setPc` sets a state that is
not `off`. -/
theorem setPc_ne_off {pc : P → Nat → Async.PcState} {p q : P} {r r' : Nat} {x : Async.PcState}
    (hx : x ≠ .off) (h : pc q r' ≠ .off) : Async.setPc pc p r x q r' ≠ .off := by
  by_cases hc : Async.setPc pc p r x q r' = pc q r'
  · rw [hc]; exact h
  · obtain ⟨rfl, rfl⟩ := Async.setPc_other hc
    simp only [Async.setPc, Function.update_self]
    exact hx

/-- L5 and L11 to L15. -/
theorem clockStepTPropose {s : State P V} (hi : TermInv M T s) (hc : ClockInv M s) {p : P}
    {v : V} (ha : enabled M T (.tPropose p v) s) :
    ClockInv M (effect M T (.tPropose p v) s) := by
  obtain ⟨hp, hnp, -, -, h1, h2⟩ := ha
  have hsent : (effect M T (.tPropose p v) s).sent
      = s.sent ∪ {Msg.proposal p (s.round p) v (s.valid p).round} := rfl
  have hrc : ∀ q, s.rcvd q ⊆ (effect M T (.tPropose p v) s).rcvd q :=
    fun q m hm => mem_update_union hm
  refine ⟨hc.proposeStepTimer, fun q r v' vr hq hm => ?_, fun q r v' hq hm => ?_,
    fun q r v1 vr1 v2 vr2 hq h1' h2' => ?_, hc.roundEnteredByTimer⟩
  · rw [hsent] at hm
    rcases hm with hm | hm
    · exact M.smallIn_mono (hrc q) (hc.proposalBacked q r v' vr hq hm)
    · have hm : Msg.proposal q r v' (vr : Int) = Msg.proposal p (s.round p) v (s.valid p).round :=
        hm
      injection hm with e1 e2 e3 e4
      subst e1 e2 e3
      have hge : 0 ≤ (s.valid q).round := by omega
      have hne := (hi.validValueType q hq).1 hge
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hne
      have hvw := h2 w hw
      subst hvw
      have hq' := hi.validRcvdQuorum q hq hge
      rw [hw] at hq'
      have : (s.valid q).round.toNat = vr := by omega
      rw [this] at hq'
      exact M.smallIn_mono (hrc q) hq'
  · rw [hsent] at hm
    rcases hm with hm | hm
    · obtain ⟨vr, h3, h4⟩ := hc.precommitHasProposal q r v' hq hm
      exact ⟨vr, hsent ▸ Or.inl h3, h4⟩
    · have hm : Msg.precommit q r (some v') = Msg.proposal p (s.round p) v (s.valid p).round := hm
      cases hm
  · have old : ∀ {v' vr'}, Msg.proposal p (s.round p) v' vr' ∈ s.sent → False := by
      intro v' vr' hm
      exact hnp ⟨v', vr', hi.ownSentRcvd p _ hp hm rfl⟩
    rw [hsent] at h1' h2'
    rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2'
    · exact hc.proposalUnique q r v1 vr1 v2 vr2 hq h1' h2'
    · have h2' : Msg.proposal q r v2 vr2 = Msg.proposal p (s.round p) v (s.valid p).round := h2'
      injection h2' with e1 e2
      subst e1; subst e2
      exact (old h1').elim
    · have h1' : Msg.proposal q r v1 vr1 = Msg.proposal p (s.round p) v (s.valid p).round := h1'
      injection h1' with e1 e2
      subst e1; subst e2
      exact (old h2').elim
    · have h1' : Msg.proposal q r v1 vr1 = Msg.proposal p (s.round p) v (s.valid p).round := h1'
      have h2' : Msg.proposal q r v2 vr2 = Msg.proposal p (s.round p) v (s.valid p).round := h2'
      injection h1' with e1 e2 e3 e4
      injection h2' with f1 f2 f3 f4
      exact ⟨e3.trans f3.symm, e4.trans f4.symm⟩

/-- The step of `p` that sets its step to `precommit` and broadcasts a precommit
keeps `ClockInv`. -/
theorem clockStepPrecommit {s s' : State P V} (hc : ClockInv M s) {p : P} {x : Option V}
    (hsent : s'.sent = s.sent ∪ {Msg.precommit p (s.round p) x})
    (hrcvd : ∀ q, s.rcvd q ⊆ s'.rcvd q)
    (hx : ∀ w, x = some w → ∃ vr, Spec.ProposalFromProposer M (s.round p) w vr ∈ s.sent
      ∧ vr < ((s.round p : Nat) : Int))
    (hround : s'.round = s.round) (hstep : s'.step = Function.update s.step p .precommit)
    (hpt : ∀ q, q ≠ p → s'.proposeTimer q = s.proposeTimer q) (hpc : s'.pc = s.pc) :
    ClockInv M s' := by
  obtain ⟨h1, h2, h3⟩ := clockPrecommit M hc hsent hrcvd hx
  refine ⟨proposeStepTimerPrecommit M hc hround hstep hpt, h1, h2, h3, fun q hq => ?_⟩
  rw [hround, hpc]
  exact hc.roundEnteredByTimer q hq

/-- L18 to L23. -/
theorem clockStepTFreshProposal {s : State P V} (hi : TermInv M T s) (hc : ClockInv M s)
    {p : P} {v : V} (ha : enabled M T (.tFreshProposal p v) s) :
    ClockInv M (effect M T (.tFreshProposal p v) s) := by
  obtain ⟨hp, -, hm⟩ := ha
  refine clockStepPrecommit M hc rfl (fun q m hm => mem_update_union hm) (fun w hw => ?_) rfl rfl
    (fun q hq => rfl) rfl
  by_cases hcond : M.validate v ∧ ((s.valid p).round = -1 ∨ (s.valid p).value = some v)
  · simp only [Spec.freshPayload, hcond, and_self, ↓reduceIte, Option.some.injEq] at hw
    subst hw
    exact ⟨-1, hi.rcvdInSent p hp hm, by omega⟩
  · simp only [Spec.freshPayload, hcond, ↓reduceIte] at hw
    cases hw

/-- L24 to L31. -/
theorem clockStepTReProposal {s : State P V} (hi : TermInv M T s) (hc : ClockInv M s)
    {p : P} {v : V} {vr : Nat} (ha : enabled M T (.tReProposal p v vr) s) :
    ClockInv M (effect M T (.tReProposal p v vr) s) := by
  obtain ⟨hp, -, hm, hvr, -⟩ := ha
  by_cases hca : Spec.ReAccepts s.toState p v vr
  · simp only [effect, hca, ↓reduceIte]
    refine clockStepPrecommit M hc rfl (fun q m hm => mem_update_union hm) (fun w hw => ?_) rfl rfl
      (fun q hq => rfl) rfl
    cases hw
    exact ⟨vr, hi.rcvdInSent p hp hm, by exact_mod_cast hvr⟩
  · simp only [effect, hca, ↓reduceIte]
    exact clockStepPrecommit M hc rfl (fun q m hm => mem_update_union hm)
      (fun w hw => by cases hw) rfl rfl (fun q hq => rfl) rfl

/-- L42 to L45. -/
theorem clockStepTOnTimeoutPropose {s : State P V} (hc : ClockInv M s) {p : P} :
    ClockInv M (effect M T (.tOnTimeoutPropose p) s) := by
  by_cases hst : s.step p = .propose
  · simp only [effect, hst, ↓reduceIte]
    refine clockStepPrecommit M hc rfl (fun q m hm => mem_update_union hm)
      (fun w hw => by cases hw) rfl rfl (fun q hq => ?_) rfl
    exact Function.update_of_ne hq _ _
  · simp only [effect, hst, ↓reduceIte]
    refine clockFrame M hc (fun q hq hs hne => ?_) rfl rfl rfl rfl
    have hqp : q ≠ p := fun h => hst (h ▸ hs)
    show Function.update s.proposeTimer p OFF q ≠ OFF
    rw [Function.update_of_ne hqp]
    exact hc.proposeStepTimer q hq hs hne

/-- L34 and L35. -/
theorem clockStepTQuorumAny {s : State P V} (hc : ClockInv M s) {p : P} {r : Nat} :
    ClockInv M (effect M T (.tQuorumAny p r) s) := by
  refine ⟨hc.proposeStepTimer, hc.proposalBacked, hc.precommitHasProposal, hc.proposalUnique,
    fun q hq hpos => ?_⟩
  exact setPc_ne_off (by decide) (hc.roundEnteredByTimer q hq hpos)

/-- L46 to L50. -/
theorem clockStepTOnTimeoutPrecommit {s : State P V} (hc : ClockInv M s) {p : P} {r : Nat}
    {w : Option V} : ClockInv M (effect M T (.tOnTimeoutPrecommit p r w) s) := by
  by_cases ht : Async.TimeoutTest s.toAsync p r
  · simp only [effect, ht, ↓reduceIte, startRound]
    refine ⟨fun q hq hst hne => ?_, hc.proposalBacked, hc.precommitHasProposal,
      hc.proposalUnique, fun q hq hpos => ?_⟩
    · by_cases hqp : q = p
      · subst hqp
        have hne' : M.proposer (r + 1) ≠ q := by simpa using hne
        show Function.update s.proposeTimer q
          (if M.proposer (r + 1) = q then OFF else ((s.now + T.TimeoutPropose (r + 1) : Nat) : Int))
            q ≠ OFF
        simp only [Function.update_self, hne', ↓reduceIte]
        unfold OFF
        omega
      · have hst' : s.step q = .propose := by simpa [Function.update_of_ne hqp] using hst
        have hne' : M.proposer (s.round q) ≠ q := by simpa [Function.update_of_ne hqp] using hne
        show Function.update s.proposeTimer p _ q ≠ OFF
        rw [Function.update_of_ne hqp]
        exact hc.proposeStepTimer q hq hst' hne'
    · by_cases hqp : q = p
      · subst hqp
        have : (Function.update s.round q (r + 1)) q = r + 1 := Function.update_self _ _ _
        show Async.setPc s.pc q r .done q (Function.update s.round q (r + 1) q - 1) ≠ .off
        rw [this]
        simp only [Nat.add_sub_cancel, Async.setPc, Function.update_self]
        decide
      · have hpos' : 0 < s.round q := by simpa [Function.update_of_ne hqp] using hpos
        have := hc.roundEnteredByTimer q hq hpos'
        show Async.setPc s.pc p r .done q (Function.update s.round p (r + 1) q - 1) ≠ .off
        rw [Function.update_of_ne hqp]
        exact setPc_ne_off (by decide) this
  · simp only [effect, ht, ↓reduceIte]
    exact ⟨hc.proposeStepTimer, hc.proposalBacked, hc.precommitHasProposal, hc.proposalUnique,
      fun q hq hpos => setPc_ne_off (by decide) (hc.roundEnteredByTimer q hq hpos)⟩

/-- A faulty step. -/
theorem clockStepTFaultyStep {s : State P V} (hc : ClockInv M s) {p : P} {m : Msg P V} {c : P}
    (ha : enabled M T (.tFaultyStep p m c) s) :
    ClockInv M (effect M T (.tFaultyStep p m c) s) := by
  obtain ⟨hf, hs, -, -, -⟩ := ha
  have hsent : (effect M T (.tFaultyStep p m c) s).sent = s.sent ∪ {m} := rfl
  have hyp : ∀ y, y ∈ (effect M T (.tFaultyStep p m c) s).sent → y ∉ s.sent → y = m := by
    intro y hy hn
    rw [hsent] at hy
    rcases hy with hy | hy
    · exact absurd hy hn
    · exact hy
  obtain ⟨h1, h2, h3⟩ := clockSentGrow M hc (fun y hy => by rw [hsent]; exact Or.inl hy)
    (fun q x hx => mem_update_union hx)
    (fun y hy hn q r v vr hq hxy => by
      rw [hyp y hy hn] at hxy
      subst hxy
      have hs' : q = p := hs
      exact hq (by rw [hs']; exact hf))
    (fun q r v hq hy hn => by
      have := hyp _ hy hn
      subst this
      have hs' : q = p := hs
      exact absurd (by rw [hs']; exact hf) hq)
  exact ⟨hc.proposeStepTimer, h1, h2, h3, hc.roundEnteredByTimer⟩

/-- The delivery of messages. -/
theorem clockStepDeliver {s : State P V} (hc : ClockInv M s) {p : P} :
    ClockInv M (effect M T (.deliver p) s) := by
  obtain ⟨h1, h2, h3⟩ := clockSentGrow M hc (s' := effect M T (.deliver p) s) (fun y hy => hy)
    (fun q x hx => mem_update_union hx) (fun y hy hn => absurd hy hn)
    (fun q r v hq hy hn => absurd hy hn)
  exact ⟨hc.proposeStepTimer, h1, h2, h3, hc.roundEnteredByTimer⟩

theorem clockInvStep {s s' : State P V} (ht : TermInv M T s) (hc : ClockInv M s)
    (hn : Next M T s s') : ClockInv M s' := by
  obtain ⟨a, ha, rfl⟩ := hn
  cases a with
  | tPropose p v => exact clockStepTPropose M T ht hc ha
  | tWaitForValidStep p r v => exact clockFrame M hc hc.proposeStepTimer rfl rfl rfl rfl
  | tFreshProposal p v => exact clockStepTFreshProposal M T ht hc ha
  | tReProposal p v vr => exact clockStepTReProposal M T ht hc ha
  | tObservation p v => exact clockFrame M hc hc.proposeStepTimer rfl rfl rfl rfl
  | tQuorumAny p r => exact clockStepTQuorumAny M T hc
  | tDecision p v => exact clockFrame M hc hc.proposeStepTimer rfl rfl rfl rfl
  | tOnTimeoutPropose p => exact clockStepTOnTimeoutPropose M T hc
  | tOnTimeoutPrecommit p r w => exact clockStepTOnTimeoutPrecommit M T hc
  | tFaultyStep p m c => exact clockStepTFaultyStep M T hc ha
  | deliver p => exact clockStepDeliver M T hc
  | tick => exact clockFrame M hc hc.proposeStepTimer rfl rfl rfl rfl

/-- `ClockInvThm`: `ClockInv` holds in each reachable state. -/
theorem clockInvThm {s : State P V} (h : Reachable M T s) : ClockInv M s := by
  induction h with
  | init hi => exact initClockInv M T hi
  | step hr hn ih => exact clockInvStep M T (termInvThm M T hr) ih hn

end FastTendermintLean.Termination
