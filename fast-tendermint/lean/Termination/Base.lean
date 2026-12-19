/-
The proof that `TermInv` is an invariant of the timed specification.
-/
import Termination.Spec
import PartialSync.Refinement

namespace FastTendermintLean.Termination

open FastTendermintLean.PartialSync

open Classical

variable {P V : Type} [DecidableEq P] (M : Model P V) (T : Timing)

/-- The steps, with the effect of each case in a form that reduces. -/
private inductive StepShape (s : State P V) : State P V → Prop where
  | propose (p : P) (v : V) (h : enabled M T (.tPropose p v) s) :
      StepShape s (effect M T (.tPropose p v) s)
  | waitForValid (p : P) (r : Nat) (v : V) (h : enabled M T (.tWaitForValidStep p r v) s) :
      StepShape s (effect M T (.tWaitForValidStep p r v) s)
  | fresh (p : P) (v : V) (h : enabled M T (.tFreshProposal p v) s) :
      StepShape s (effect M T (.tFreshProposal p v) s)
  | reAccUpd (p : P) (v : V) (vr : Nat) (h : enabled M T (.tReProposal p v vr) s)
      (hacc : Spec.ReAccepts s.toState p v vr) (hle : (s.valid p).round ≤ vr) :
      StepShape s { broadcast s p (Msg.precommit p (s.round p) (some v)) with
        valid := Function.update s.valid p ⟨vr, some v⟩
        step := Function.update s.step p .precommit }
  | reAccKeep (p : P) (v : V) (vr : Nat) (h : enabled M T (.tReProposal p v vr) s)
      (hacc : Spec.ReAccepts s.toState p v vr) (hle : ¬ (s.valid p).round ≤ vr) :
      StepShape s { broadcast s p (Msg.precommit p (s.round p) (some v)) with
        step := Function.update s.step p .precommit }
  | reRej (p : P) (v : V) (vr : Nat) (h : enabled M T (.tReProposal p v vr) s)
      (hacc : ¬ Spec.ReAccepts s.toState p v vr) :
      StepShape s { broadcast s p (Msg.precommit p (s.round p) none) with
        step := Function.update s.step p .precommit }
  | observation (p : P) (v : V) (h : enabled M T (.tObservation p v) s) :
      StepShape s (effect M T (.tObservation p v) s)
  | quorumAny (p : P) (r : Nat) (h : enabled M T (.tQuorumAny p r) s) :
      StepShape s (effect M T (.tQuorumAny p r) s)
  | decision (p : P) (v : V) (h : enabled M T (.tDecision p v) s) :
      StepShape s (effect M T (.tDecision p v) s)
  | toProposeSend (p : P) (h : enabled M T (.tOnTimeoutPropose p) s) (hst : s.step p = .propose) :
      StepShape s { broadcast s p (Msg.precommit p (s.round p) none) with
        step := Function.update s.step p .precommit
        proposeTimer := Function.update s.proposeTimer p OFF }
  | toProposeSkip (p : P) (h : enabled M T (.tOnTimeoutPropose p) s) (hst : s.step p ≠ .propose) :
      StepShape s { s with proposeTimer := Function.update s.proposeTimer p OFF }
  | toPrecommitSome (p : P) (r : Nat) (v : V) (h : enabled M T (.tOnTimeoutPrecommit p r (some v)) s)
      (ht : Async.TimeoutTest s.toAsync p r) (hsm : M.SmallIn (s.rcvd p) r (some v)) :
      StepShape s (startRound M T { s with
        valid := Function.update s.valid p ⟨r, some v⟩
        pc := Async.setPc s.pc p r .done } p (r + 1))
  | toPrecommitNone (p : P) (r : Nat) (h : enabled M T (.tOnTimeoutPrecommit p r none) s)
      (ht : Async.TimeoutTest s.toAsync p r) :
      StepShape s (startRound M T { s with pc := Async.setPc s.pc p r .done } p (r + 1))
  | toPrecommitNo (p : P) (r : Nat) (w : Option V) (h : enabled M T (.tOnTimeoutPrecommit p r w) s)
      (ht : ¬ Async.TimeoutTest s.toAsync p r) :
      StepShape s { s with pc := Async.setPc s.pc p r .done }
  | faulty (p : P) (m : Msg P V) (c : P) (h : enabled M T (.tFaultyStep p m c) s) :
      StepShape s (broadcast s c m)
  | deliver (p : P) (h : enabled M T (.deliver p) s) :
      StepShape s (effect M T (.deliver p) s)
  | tick (h : enabled M T .tick s) :
      StepShape s (effect M T .tick s)

private theorem next_trans {s s' : State P V} (hn : Next M T s s') : StepShape M T s s' := by
  obtain ⟨a, ha, rfl⟩ := hn
  cases a with
  | tPropose p v => exact .propose p v ha
  | tWaitForValidStep p r v => exact .waitForValid p r v ha
  | tFreshProposal p v => exact .fresh p v ha
  | tReProposal p v vr =>
    by_cases hacc : Spec.ReAccepts s.toState p v vr
    · by_cases hle : (s.valid p).round ≤ vr
      · have e : effect M T (.tReProposal p v vr) s = { broadcast s p (Msg.precommit p (s.round p) (some v)) with
            valid := Function.update s.valid p ⟨vr, some v⟩
            step := Function.update s.step p .precommit } := by
          simp only [effect, hacc, hle, ↓reduceIte] <;> rfl
        rw [e]; exact .reAccUpd p v vr ha hacc hle
      · have e : effect M T (.tReProposal p v vr) s = { broadcast s p (Msg.precommit p (s.round p) (some v)) with
            step := Function.update s.step p .precommit } := by
          simp only [effect, hacc, hle, ↓reduceIte] <;> rfl
        rw [e]; exact .reAccKeep p v vr ha hacc hle
    · have e : effect M T (.tReProposal p v vr) s = { broadcast s p (Msg.precommit p (s.round p) none) with
          step := Function.update s.step p .precommit } := by
        simp only [effect, hacc, ↓reduceIte] <;> rfl
      rw [e]; exact .reRej p v vr ha hacc
  | tObservation p v => exact .observation p v ha
  | tQuorumAny p r => exact .quorumAny p r ha
  | tDecision p v => exact .decision p v ha
  | tOnTimeoutPropose p =>
    by_cases hst : s.step p = .propose
    · have e : effect M T (.tOnTimeoutPropose p) s = { broadcast s p (Msg.precommit p (s.round p) none) with
          step := Function.update s.step p .precommit
          proposeTimer := Function.update s.proposeTimer p OFF } := by
        simp only [effect, hst, ↓reduceIte] <;> rfl
      rw [e]; exact .toProposeSend p ha hst
    · have e : effect M T (.tOnTimeoutPropose p) s =
          { s with proposeTimer := Function.update s.proposeTimer p OFF } := by
        simp only [effect, hst, ↓reduceIte] <;> rfl
      rw [e]; exact .toProposeSkip p ha hst
  | tOnTimeoutPrecommit p r w =>
    by_cases ht : Async.TimeoutTest s.toAsync p r
    · cases w with
      | none =>
        have e : effect M T (.tOnTimeoutPrecommit p r none) s =
            startRound M T { s with pc := Async.setPc s.pc p r .done } p (r + 1) := by
          simp only [effect, ht, ↓reduceIte] <;> rfl
        rw [e]; exact .toPrecommitNone p r ha ht
      | some v =>
        have hl : Async.LearnsAtIn M (Async.PrecommitsOf (s.rcvd p) r) s.toAsync p r :=
          Classical.byContradiction fun hn => by
            have := (ha.2.2.2.1 ht).2 hn
            cases this
        obtain ⟨v', hv', hsm⟩ := (ha.2.2.2.1 ht).1 hl
        cases hv'
        have e : effect M T (.tOnTimeoutPrecommit p r (some v)) s =
            startRound M T { s with
              valid := Function.update s.valid p ⟨r, some v⟩
              pc := Async.setPc s.pc p r .done } p (r + 1) := by
          simp only [effect, ht, ↓reduceIte] <;> rfl
        rw [e]; exact .toPrecommitSome p r v ha ht (M.smallIn_mono (fun m hm => hm.1) hsm)
    · have e : effect M T (.tOnTimeoutPrecommit p r w) s =
          { s with pc := Async.setPc s.pc p r .done } := by
        simp only [effect, ht, ↓reduceIte] <;> rfl
      rw [e]; exact .toPrecommitNo p r w ha ht
  | tFaultyStep p m c => exact .faulty p m c ha
  | deliver p => exact .deliver p ha
  | tick => exact .tick ha


/-! ## Helpers -/

private theorem update_ge {f : P → Int} {p q : P} {v : Int} (hf : -1 ≤ f q) (hv : -1 ≤ v) :
    -1 ≤ Function.update f p v q := by
  rw [Function.update_apply]; split <;> assumption

private theorem off_eq : OFF = -1 := rfl

private theorem sr_ent {s0 : State P V} {p q : P} {R r' : Nat} :
    (startRound M T s0 p R).enteredAt q r' =
      if q = p ∧ r' = R then (s0.now : Int) else s0.enteredAt q r' := by
  simp only [startRound, Function.update_apply]
  by_cases hq : q = p
  · subst hq
    by_cases hr : r' = R <;> simp [hr]
  · simp [hq]

private theorem sr_round_le {s0 : State P V} {p : P} {R : Nat} (h : s0.round p ≤ R) (q : P) :
    s0.round q ≤ (startRound M T s0 p R).round q := by
  simp only [startRound, Function.update_apply]
  split
  · rename_i hq; subst hq; exact h
  · exact Nat.le_refl _

private theorem timedTypeOKStep {s s' : State P V} (hs : TermInv M T s) (hst : StepShape M T s s') :
    TimedTypeOK M s' := by
  have h0 := hs.tLocalTypeOK.2
  cases hst <;> try exact h0
  case propose p0 v h =>
    intro q hq
    obtain ⟨h1, h2, h3⟩ := h0 q hq
    exact ⟨h1, update_ge h2 (by decide), h3⟩
  case toProposeSend p0 h hst =>
    intro q hq
    obtain ⟨h1, h2, h3⟩ := h0 q hq
    exact ⟨update_ge h1 (by decide), h2, h3⟩
  case toProposeSkip p0 h hst =>
    intro q hq
    obtain ⟨h1, h2, h3⟩ := h0 q hq
    exact ⟨update_ge h1 (by decide), h2, h3⟩
  all_goals
    intro q hq
    obtain ⟨h1, h2, h3⟩ := h0 q hq
    refine ⟨?_, ?_, fun r' => ?_⟩
    · simp only [startRound, Function.update_apply]
      split
      · split
        · decide
        · push_cast; omega
      · exact h1
    · simp only [startRound, Function.update_apply]
      split
      · split
        · push_cast; omega
        · decide
      · exact h2
    · rw [sr_ent]
      split
      · omega
      · exact h3 r'


private theorem validUpd_ge {valid : P → ValidPair V} {p q : P} {r : Nat} {x : Option V}
    (h : -1 ≤ (valid q).round) : -1 ≤ (Function.update valid p ⟨(r : Int), x⟩ q).round := by
  rw [Function.update_apply]; split
  · show -1 ≤ (r : Int); omega
  · exact h

private theorem localTypeOKStep {s s' : State P V} (hs : TermInv M T s) (hst : StepShape M T s s') :
    Spec.LocalTypeOK M s'.toState := by
  have h0 := hs.tLocalTypeOK.1
  cases hst <;> try exact h0
  all_goals
    intro q hq
    first
    | exact validUpd_ge (h0 q hq)
    | exact h0 q hq

private theorem stb_bc {s : State P V} (h : SentTimeBounded s) (p : P) (m : Msg P V) :
    SentTimeBounded (broadcast s p m) := by
  intro x hx
  by_cases hxs : x ∈ s.sent
  · simp only [broadcast, hxs, ↓reduceIte]; exact h x hxs
  · simp only [broadcast, hxs, ↓reduceIte]; exact Nat.le_refl _

private theorem sentTimeBoundedStep {s s' : State P V} (hs : TermInv M T s) (hst : StepShape M T s s') :
    SentTimeBounded s' := by
  have h0 := hs.sentTimeBounded
  cases hst <;> try exact h0
  case propose p v h => exact stb_bc h0 p (Msg.proposal p (s.round p) v (s.valid p).round)
  case fresh p v h => exact stb_bc h0 p (Msg.precommit p (s.round p) (Spec.freshPayload M s.toState p v))
  case reAccUpd p v vr h _ _ => exact stb_bc h0 p (Msg.precommit p (s.round p) (some v))
  case reAccKeep p v vr h _ _ => exact stb_bc h0 p (Msg.precommit p (s.round p) (some v))
  case reRej p v vr h _ => exact stb_bc h0 p (Msg.precommit p (s.round p) none)
  case toProposeSend p h _ => exact stb_bc h0 p (Msg.precommit p (s.round p) none)
  case faulty p m c h => exact stb_bc h0 c m
  case tick h =>
    intro x hx
    exact Nat.le_succ_of_le (h0 x hx)

private theorem dbd_bc {s : State P V} (h : DeliveredByDeadline M T s) (p : P) (m : Msg P V) :
    DeliveredByDeadline M T (broadcast s p m) := by
  intro q x hq hx hgt
  by_cases hxs : x ∈ s.sent
  · have hdd : DeliveryDeadline T (broadcast s p m) x = DeliveryDeadline T s x := by
      simp only [DeliveryDeadline, broadcast, hxs, ↓reduceIte]
    rw [hdd] at hgt
    exact mem_update_union (h q x hq hxs hgt)
  · exfalso
    have hd := T.deltaPos
    simp only [DeliveryDeadline, broadcast, hxs, ↓reduceIte] at hgt
    split at hgt <;> omega

private theorem deliveredByDeadlineStep {s s' : State P V} (hs : TermInv M T s)
    (hst : StepShape M T s s') : DeliveredByDeadline M T s' := by
  have h0 := hs.deliveredByDeadline
  cases hst <;> try exact h0
  case propose p v h => exact dbd_bc M T h0 p (Msg.proposal p (s.round p) v (s.valid p).round)
  case fresh p v h => exact dbd_bc M T h0 p (Msg.precommit p (s.round p) (Spec.freshPayload M s.toState p v))
  case reAccUpd p v vr h _ _ => exact dbd_bc M T h0 p (Msg.precommit p (s.round p) (some v))
  case reAccKeep p v vr h _ _ => exact dbd_bc M T h0 p (Msg.precommit p (s.round p) (some v))
  case reRej p v vr h _ => exact dbd_bc M T h0 p (Msg.precommit p (s.round p) none)
  case toProposeSend p h _ => exact dbd_bc M T h0 p (Msg.precommit p (s.round p) none)
  case faulty p m c h => exact dbd_bc M T h0 c m
  case deliver p h =>
    intro q x hq hx hgt
    exact mem_update_union (h0 q x hq hx hgt)
  case tick h =>
    intro q x hq hx hgt
    by_cases hr : x ∈ s.rcvd q
    · exact hr
    · have := h.2.2 q x ⟨hq, hx, hr⟩
      have hgt' : s.now + 1 > DeliveryDeadline T s x := hgt
      omega

private theorem correctProposalRoundStep {s s' : State P V} (hs : TermInv M T s)
    (hst : StepShape M T s s') : CorrectProposalRound M s' := by
  have h0 := hs.correctProposalRound
  cases hst <;> try exact h0
  case propose p v h =>
    intro q r v' vr hq hx
    rcases hx with hx | hx
    · exact h0 q r v' vr hq hx
    · have hx : Msg.proposal q r v' vr = Msg.proposal p (s.round p) v (s.valid p).round := hx
      have ⟨h1, h2, _⟩ := Msg.proposal.inj hx
      subst h1; show r ≤ s.round q; omega
  case fresh p v h =>
    intro q r v' vr hq hx
    rcases hx with hx | hx
    · exact h0 q r v' vr hq hx
    · exact absurd hx (by intro h; cases h)
  case reAccUpd p v vr h _ _ =>
    intro q r v' vr' hq hx
    rcases hx with hx | hx
    · exact h0 q r v' vr' hq hx
    · exact absurd hx (by intro h; cases h)
  case reAccKeep p v vr h _ _ =>
    intro q r v' vr' hq hx
    rcases hx with hx | hx
    · exact h0 q r v' vr' hq hx
    · exact absurd hx (by intro h; cases h)
  case reRej p v vr h _ =>
    intro q r v' vr' hq hx
    rcases hx with hx | hx
    · exact h0 q r v' vr' hq hx
    · exact absurd hx (by intro h; cases h)
  case toProposeSend p h _ =>
    intro q r v' vr' hq hx
    rcases hx with hx | hx
    · exact h0 q r v' vr' hq hx
    · exact absurd hx (by intro h; cases h)
  case faulty p m c h =>
    intro q r v' vr hq hx
    rcases hx with hx | hx
    · exact h0 q r v' vr hq hx
    · have hx : Msg.proposal q r v' vr = m := hx
      have hsd := h.2.1
      rw [← hx] at hsd
      have : q = p := hsd
      subst this
      exact absurd h.1 hq
  case toPrecommitSome p r w h ht _ =>
    intro q r' v' vr hq hx
    have h1 := h0 q r' v' vr hq hx
    have h2 := ht.1
    by_cases hqp : q = p
    · subst hqp
      show r' ≤ Function.update s.round q (r + 1) q
      rw [Function.update_self]; omega
    · show r' ≤ Function.update s.round p (r + 1) q
      rw [Function.update_of_ne hqp]; exact h1
  case toPrecommitNone p r h ht =>
    intro q r' v' vr hq hx
    have h1 := h0 q r' v' vr hq hx
    have h2 := ht.1
    by_cases hqp : q = p
    · subst hqp
      show r' ≤ Function.update s.round q (r + 1) q
      rw [Function.update_self]; omega
    · show r' ≤ Function.update s.round p (r + 1) q
      rw [Function.update_of_ne hqp]; exact h1


omit [DecidableEq P] in
private theorem faulty_sender {s : State P V} {p c q : P} {m : Msg P V}
    (h : enabled M T (.tFaultyStep p m c) s) (hq : M.Correct q) : m.sender ≠ q := by
  intro hm
  rw [h.2.1] at hm
  subst hm
  exact hq h.1

private theorem cpr_bc {s : State P V} (h : Spec.CorrectPrecommitRound M s.toState) (p : P)
    (m : Msg P V) (hm : ∀ q r x, M.Correct q → m = Msg.precommit q r x → r ≤ s.round q) :
    Spec.CorrectPrecommitRound M (broadcast s p m).toState := by
  intro q r x hq hx
  rcases hx with hx | hx
  · exact h q r x hq hx
  · exact hm q r x hq hx.symm

omit [DecidableEq P] in
private theorem cpr_own {s : State P V} {p q : P} {r : Nat} {x y : Option V}
    (h : Msg.precommit p (s.round p) y = Msg.precommit q r x) : r ≤ s.round q := by
  have ⟨h1, h2, _⟩ := Msg.precommit.inj h
  subst h1; omega

private theorem correctPrecommitRoundStep {s s' : State P V} (hs : TermInv M T s)
    (hst : StepShape M T s s') : Spec.CorrectPrecommitRound M s'.toState := by
  have h0 := hs.correctPrecommitRound
  cases hst <;> try exact h0
  case propose p v h => exact cpr_bc M h0 p _ (fun q r x _ h => by cases h)
  case fresh p v h => exact cpr_bc M h0 p _ (fun q r x _ h => cpr_own h)
  case reAccUpd p v vr h _ _ => exact cpr_bc M h0 p _ (fun q r x _ h => cpr_own h)
  case reAccKeep p v vr h _ _ => exact cpr_bc M h0 p _ (fun q r x _ h => cpr_own h)
  case reRej p v vr h _ => exact cpr_bc M h0 p _ (fun q r x _ h => cpr_own h)
  case toProposeSend p h _ => exact cpr_bc M h0 p _ (fun q r x _ h => cpr_own h)
  case faulty p m c h =>
    exact cpr_bc M h0 c m (fun q r x hq hm => absurd (by rw [hm]; rfl) (faulty_sender M T h hq))
  case toPrecommitSome p r w h ht _ =>
    intro q r' x hq hx
    exact Nat.le_trans (h0 q r' x hq hx) (sr_round_le M T (Nat.le_succ_of_le ht.1) q)
  case toPrecommitNone p r h ht =>
    intro q r' x hq hx
    exact Nat.le_trans (h0 q r' x hq hx) (sr_round_le M T (Nat.le_succ_of_le ht.1) q)


private theorem sr_step {s0 : State P V} {p : P} {R : Nat} (q : P) :
    (startRound M T s0 p R).step q = if q = p then Step.propose else s0.step q := by
  simp only [startRound, Function.update_apply]

private theorem sr_round {s0 : State P V} {p : P} {R : Nat} (q : P) :
    (startRound M T s0 p R).round q = if q = p then R else s0.round q := by
  simp only [startRound, Function.update_apply]

private theorem psf_bc {s : State P V} (h : Spec.ProposeStepFresh M s.toState) (p : P)
    (m : Msg P V)
    (hm : ∀ q x, M.Correct q → s.step q = .propose → m ≠ Msg.precommit q (s.round q) x) :
    Spec.ProposeStepFresh M (broadcast s p m).toState := by
  intro q x hq hst hx
  rcases hx with hx | hx
  · exact h q x hq hst hx
  · exact hm q x hq hst hx.symm

private theorem psf_pbc {s s' : State P V} (h : Spec.ProposeStepFresh M s.toState) {p : P}
    {y : Option V} (hsent : s'.sent = s.sent ∪ {Msg.precommit p (s.round p) y})
    (hround : s'.round = s.round) (hstep : s'.step = Function.update s.step p .precommit) :
    Spec.ProposeStepFresh M s'.toState := by
  intro q x hq hst hx
  have hst' : s'.step q = .propose := hst
  have hx' : Msg.precommit q (s'.round q) x ∈ s'.sent := hx
  rw [hstep] at hst'
  rw [hround, hsent] at hx'
  by_cases hqp : q = p
  · subst hqp; simp at hst'
  · rw [Function.update_of_ne hqp] at hst'
    rcases hx' with hx' | hx'
    · exact h q x hq hst' hx'
    · have ⟨h1, _⟩ := Msg.precommit.inj hx'
      exact hqp h1

private theorem proposeStepFreshStep {s s' : State P V} (hs : TermInv M T s)
    (hst : StepShape M T s s') : Spec.ProposeStepFresh M s'.toState := by
  have h0 := hs.proposeStepFresh
  cases hst <;> try exact h0
  case propose p v h => exact psf_bc M h0 p _ (fun q x _ _ h => by cases h)
  case fresh p v h => exact psf_pbc M h0 rfl rfl rfl
  case reAccUpd p v vr h _ _ => exact psf_pbc M h0 rfl rfl rfl
  case reAccKeep p v vr h _ _ => exact psf_pbc M h0 rfl rfl rfl
  case reRej p v vr h _ => exact psf_pbc M h0 rfl rfl rfl
  case toProposeSend p h _ => exact psf_pbc M h0 rfl rfl rfl
  case faulty p m c h =>
    exact psf_bc M h0 c m (fun q x hq _ hm => faulty_sender M T h hq (by rw [hm]; rfl))
  case toPrecommitSome p r w h ht _ =>
    intro q x hq hst hx
    rw [sr_step] at hst
    rw [sr_round] at hx
    by_cases hqp : q = p
    · subst hqp
      simp only [↓reduceIte] at hx
      have := hs.correctPrecommitRound q (r + 1) x hq hx
      have := ht.1
      omega
    · simp only [hqp, ↓reduceIte] at hst hx
      exact h0 q x hq hst hx
  case toPrecommitNone p r h ht =>
    intro q x hq hst hx
    rw [sr_step] at hst
    rw [sr_round] at hx
    by_cases hqp : q = p
    · subst hqp
      simp only [↓reduceIte] at hx
      have := hs.correctPrecommitRound q (r + 1) x hq hx
      have := ht.1
      omega
    · simp only [hqp, ↓reduceIte] at hst hx
      exact h0 q x hq hst hx


private theorem vu_bc {s : State P V} (h : Spec.VoteUnique M s.toState) (p : P) (m : Msg P V)
    (hm : ∀ q r x, M.Correct q → m ≠ Msg.precommit q r x) :
    Spec.VoteUnique M (broadcast s p m).toState := by
  intro q r x y hq hx hy
  rcases hx with hx | hx
  · rcases hy with hy | hy
    · exact h q r x y hq hx hy
    · exact absurd hy.symm (hm q r y hq)
  · exact absurd hx.symm (hm q r x hq)

omit [DecidableEq P] in
private theorem vu_pbc {s s' : State P V} (h : Spec.VoteUnique M s.toState)
    (hpsf : Spec.ProposeStepFresh M s.toState) {p : P} {y : Option V} (hp : M.Correct p)
    (hst : s.step p = .propose)
    (hsent : s'.sent = s.sent ∪ {Msg.precommit p (s.round p) y}) :
    Spec.VoteUnique M s'.toState := by
  intro q r x z hq hx hz
  have hx' : Msg.precommit q r x ∈ s'.sent := hx
  have hz' : Msg.precommit q r z ∈ s'.sent := hz
  rw [hsent] at hx' hz'
  rcases hx' with hx' | hx'
  · rcases hz' with hz' | hz'
    · exact h q r x z hq hx' hz'
    · have ⟨h1, h2, h3⟩ := Msg.precommit.inj hz'
      subst h1; subst h2
      exact absurd hx' (hpsf q x hq hst)
  · have ⟨h1, h2, h3⟩ := Msg.precommit.inj hx'
    subst h1
    rcases hz' with hz' | hz'
    · subst h2
      exact absurd hz' (hpsf q z hq hst)
    · have ⟨_, _, h6⟩ := Msg.precommit.inj hz'
      rw [h3, h6]

private theorem voteUniqueStep {s s' : State P V} (hs : TermInv M T s) (hst : StepShape M T s s') :
    Spec.VoteUnique M s'.toState := by
  have h0 := hs.voteUnique
  cases hst <;> try exact h0
  case propose p v h => exact vu_bc M h0 p _ (fun q r x _ h => by cases h)
  case fresh p v h => exact vu_pbc M h0 hs.proposeStepFresh h.1 h.2.1 rfl
  case reAccUpd p v vr h _ _ => exact vu_pbc M h0 hs.proposeStepFresh h.1 h.2.1 rfl
  case reAccKeep p v vr h _ _ => exact vu_pbc M h0 hs.proposeStepFresh h.1 h.2.1 rfl
  case reRej p v vr h _ => exact vu_pbc M h0 hs.proposeStepFresh h.1 h.2.1 rfl
  case toProposeSend p h hst =>
    exact vu_pbc M h0 hs.proposeStepFresh h.1 hst rfl
  case faulty p m c h =>
    exact vu_bc M h0 c m (fun q r x hq hm => faulty_sender M T h hq (by rw [hm]; rfl))

private theorem sft_bc {s : State P V} (h : SentFieldTypes s) (p : P) (m : Msg P V)
    (hm : m.WellFormed) : SentFieldTypes (broadcast s p m) := by
  intro x hx
  rcases hx with hx | hx
  · exact h x hx
  · rw [hx]; exact hm

private theorem sentFieldTypesStep {s s' : State P V} (hs : TermInv M T s) (hst : StepShape M T s s') :
    SentFieldTypes s' := by
  have h0 := hs.sentFieldTypes
  cases hst <;> try exact h0
  case propose p v h => exact sft_bc h0 p _ (hs.tLocalTypeOK.1 p h.1)
  case fresh p v h => exact sft_bc h0 p _ trivial
  case reAccUpd p v vr h _ _ => exact sft_bc h0 p _ trivial
  case reAccKeep p v vr h _ _ => exact sft_bc h0 p _ trivial
  case reRej p v vr h _ => exact sft_bc h0 p _ trivial
  case toProposeSend p h _ => exact sft_bc h0 p _ trivial
  case faulty p m c h => exact sft_bc h0 c m h.2.2.1


/-! ## The shape of a step -/

/-- A step does not delete a message, it keeps the send times of the old
messages, and it does not shrink a received set. -/
private structure Grow (s s' : State P V) : Prop where
  sent : s.sent ⊆ s'.sent
  sentTime : ∀ m, m ∈ s.sent → s'.sentTime m = s.sentTime m
  rcvd : ∀ q, s.rcvd q ⊆ s'.rcvd q

omit [DecidableEq P] in
private theorem grow_frame {s s' : State P V} (h1 : s'.sent = s.sent)
    (h2 : s'.sentTime = s.sentTime) (h3 : s'.rcvd = s.rcvd) : Grow s s' :=
  ⟨fun _ hx => h1 ▸ hx, fun m _ => by rw [h2], fun q _ hx => by rw [h3]; exact hx⟩

private theorem grow_bc {s s' : State P V} {p : P} {m : Msg P V} (h1 : s'.sent = s.sent ∪ {m})
    (h2 : s'.sentTime = fun x => if x ∈ s.sent then s.sentTime x else s.now)
    (h3 : s'.rcvd = Function.update s.rcvd p (s.rcvd p ∪ {m})) : Grow s s' :=
  ⟨fun _ hx => by rw [h1]; exact Or.inl hx,
   fun x hx => by rw [h2]; simp only [hx, ↓reduceIte],
   fun q _ hx => by rw [h3]; exact mem_update_union hx⟩

private theorem trans_grow {s s' : State P V} (hst : StepShape M T s s') : Grow s s' := by
  cases hst <;> first | exact grow_frame rfl rfl rfl | exact grow_bc rfl rfl rfl | skip
  case deliver p h =>
    exact ⟨fun _ hx => hx, fun _ _ => rfl, fun q _ hx => mem_update_union hx⟩

private theorem trans_valid {s s' : State P V} (hst : StepShape M T s s') :
    s'.valid = s.valid ∨ ∃ p r v, M.Correct p ∧ M.SmallIn (s.rcvd p) r (some v)
      ∧ s'.valid = Function.update s.valid p ⟨(r : Int), some v⟩ := by
  cases hst <;> try exact Or.inl rfl
  case waitForValid p r v h =>
    obtain ⟨hp, -, -, -, -, -, -, -, hsm⟩ := h
    exact Or.inr ⟨p, r, v, hp, hsm, rfl⟩
  case reAccUpd p v vr h _ _ =>
    obtain ⟨hp, -, -, -, hsm⟩ := h
    exact Or.inr ⟨p, vr, v, hp, hsm, rfl⟩
  case observation p v h =>
    obtain ⟨hp, -, hsm⟩ := h
    exact Or.inr ⟨p, s.round p, v, hp, hsm, rfl⟩
  case toPrecommitSome p r v h ht hsm =>
    exact Or.inr ⟨p, r, v, h.1, hsm, rfl⟩

private theorem trans_ent {s s' : State P V} (hs : TermInv M T s) (hst : StepShape M T s s') :
    ∀ q r, s.enteredAt q r ≠ OFF → s'.enteredAt q r = s.enteredAt q r := by
  have hent := hs.entryHistory
  cases hst <;> try (intro q r _; rfl)
  case toPrecommitSome p r0 v h ht hsm =>
    intro q r hne
    rw [sr_ent]
    split
    · rename_i hq
      obtain ⟨rfl, rfl⟩ := hq
      exact absurd (((hent q h.1).2 (r0 + 1)).2 (by have := ht.1; omega)) hne
    · rfl
  case toPrecommitNone p r0 h ht =>
    intro q r hne
    rw [sr_ent]
    split
    · rename_i hq
      obtain ⟨rfl, rfl⟩ := hq
      exact absurd (((hent q h.1).2 (r0 + 1)).2 (by have := ht.1; omega)) hne
    · rfl

omit [DecidableEq P] in
private theorem fresh_mono {S S' : Set (Msg P V)} {v : V} (h : FreshProposalIn M S v)
    (hsub : S ⊆ S') : FreshProposalIn M S' v :=
  let ⟨r, hr⟩ := h
  ⟨r, hsub hr⟩

omit [DecidableEq P] in
private theorem small_correct {E : Set (Msg P V)} {r : Nat} {x : Option V}
    (h : M.SmallIn E r x) : ∃ q, M.Correct q ∧ Msg.precommit q r x ∈ E := by
  have := M.smallHasCorrect (S := Model.SendersIn E r x) h
  obtain ⟨q, hq1, hq2⟩ := M.exists_of_card_pos
    (S := fun q => Model.SendersIn E r x q ∧ M.Correct q) (by omega)
  exact ⟨q, hq2, hq1⟩

omit [DecidableEq P] in
private theorem large_correct {E : Set (Msg P V)} {r : Nat} (h : M.LargeAnyIn E r) :
    ∃ q x, M.Correct q ∧ Msg.precommit q r x ∈ E := by
  have h1 := M.largeHasCorrect (S := Model.AnySendersIn E r) h
  have h2 := M.processesFacts
  obtain ⟨q, ⟨x, hx⟩, hq2⟩ := M.exists_of_card_pos
    (S := fun q => Model.AnySendersIn E r q ∧ M.Correct q) (by omega)
  exact ⟨q, x, hq2, hx⟩

private theorem validFacts {s s' : State P V} (hs : TermInv M T s) (hg : Grow s s')
    (hent : ∀ q r, s.enteredAt q r ≠ OFF → s'.enteredAt q r ≠ OFF)
    (hv : s'.valid = s.valid ∨ ∃ p r v, M.Correct p ∧ M.SmallIn (s.rcvd p) r (some v)
      ∧ s'.valid = Function.update s.valid p ⟨(r : Int), some v⟩) :
    Spec.LocalTypeOK M s'.toState ∧ ValidRcvdQuorum M s' ∧ ValidHasFresh M s'
      ∧ ValidValueType M s' ∧ ValidRoundEntered M s' := by
  rcases hv with hv | ⟨p0, r0, v0, hp0, hsm, hv⟩
  · refine ⟨fun q hq => ?_, fun q hq hr => ?_, fun q v hq hr hval => ?_, fun q hq => ?_,
      fun q hq hr => ?_⟩
    · show -1 ≤ (s'.valid q).round
      rw [hv]; exact hs.tLocalTypeOK.1 q hq
    · rw [hv] at hr ⊢
      exact M.smallIn_mono (hg.rcvd q) (hs.validRcvdQuorum q hq hr)
    · rw [hv] at hr hval
      exact fresh_mono M (hs.validHasFresh q v hq hr hval) hg.sent
    · rw [hv]; exact hs.validValueType q hq
    · rw [hv] at hr ⊢
      obtain ⟨q2, h2, h3⟩ := hs.validRoundEntered q hq hr
      exact ⟨q2, h2, hent _ _ h3⟩
  · have e : s'.valid p0 = ⟨(r0 : Int), some v0⟩ := by rw [hv]; exact Function.update_self ..
    have e2 : ∀ q, q ≠ p0 → s'.valid q = s.valid q := fun q hq => by
      rw [hv]; exact Function.update_of_ne hq _ _
    obtain ⟨q', hq', hm'⟩ := small_correct M hsm
    have hfresh : FreshProposalIn M s'.sent v0 :=
      fresh_mono M (hs.precommitHasFresh q' r0 v0 hq' (hs.rcvdInSent p0 hp0 hm')) hg.sent
    have hentd : s'.enteredAt q' r0 ≠ OFF :=
      hent _ _ (hs.precommitEntered q' r0 _ hq' (hs.rcvdInSent p0 hp0 hm'))
    refine ⟨fun q hq => ?_, fun q hq hr => ?_, fun q v hq hr hval => ?_, fun q hq => ?_,
      fun q hq hr => ?_⟩
    · show -1 ≤ (s'.valid q).round
      by_cases hqp : q = p0
      · subst hqp; rw [e]; show -1 ≤ (r0 : Int); omega
      · rw [e2 q hqp]; exact hs.tLocalTypeOK.1 q hq
    · by_cases hqp : q = p0
      · subst hqp; rw [e] at hr ⊢
        show M.SmallIn (s'.rcvd q) (r0 : Int).toNat (some v0)
        rw [Int.toNat_natCast]
        exact M.smallIn_mono (hg.rcvd q) hsm
      · rw [e2 q hqp] at hr ⊢
        exact M.smallIn_mono (hg.rcvd q) (hs.validRcvdQuorum q hq hr)
    · by_cases hqp : q = p0
      · subst hqp; rw [e] at hval
        have : some v0 = some v := hval
        cases this; exact hfresh
      · rw [e2 q hqp] at hr hval
        exact fresh_mono M (hs.validHasFresh q v hq hr hval) hg.sent
    · by_cases hqp : q = p0
      · subst hqp; rw [e]
        refine ⟨fun _ => by simp, fun h => ?_⟩
        have h : (r0 : Int) = -1 := h
        omega
      · rw [e2 q hqp]; exact hs.validValueType q hq
    · by_cases hqp : q = p0
      · subst hqp; rw [e] at hr ⊢
        show ∃ q2, M.Correct q2 ∧ s'.enteredAt q2 (r0 : Int).toNat ≠ OFF
        rw [Int.toNat_natCast]
        exact ⟨q', hq', hentd⟩
      · rw [e2 q hqp] at hr ⊢
        obtain ⟨q2, h2, h3⟩ := hs.validRoundEntered q hq hr
        exact ⟨q2, h2, hent _ _ h3⟩


omit [DecidableEq P] in
private theorem fresh_of_small {s : State P V} (hs : TermInv M T s) {p : P} (hp : M.Correct p)
    {r : Nat} {v : V} (hsm : M.SmallIn (s.rcvd p) r (some v)) : FreshProposalIn M s.sent v := by
  obtain ⟨q', hq', hm'⟩ := small_correct M hsm
  exact hs.precommitHasFresh q' r v hq' (hs.rcvdInSent p hp hm')

private theorem phf_bc {s : State P V} (hs : TermInv M T s) (p : P) (m : Msg P V)
    (hm : ∀ q r v, M.Correct q → m = Msg.precommit q r (some v) → FreshProposalIn M s.sent v) :
    PrecommitHasFresh M (broadcast s p m) := by
  intro q r v hq hx
  rcases hx with hx | hx
  · exact fresh_mono M (hs.precommitHasFresh q r v hq hx) (fun _ h => Or.inl h)
  · exact fresh_mono M (hm q r v hq hx.symm) (fun _ h => Or.inl h)

private theorem precommitHasFreshStep {s s' : State P V} (hs : TermInv M T s)
    (hst : StepShape M T s s') : PrecommitHasFresh M s' := by
  have h0 := hs.precommitHasFresh
  have hg := trans_grow M T hst
  cases hst <;> try exact fun q r v hq hx => fresh_mono M (h0 q r v hq hx) hg.sent
  case propose p v h => exact phf_bc M T hs p _ (fun q r v _ h => by cases h)
  case fresh p v h =>
    refine phf_bc M T hs p _ (fun q r v' _ hm => ?_)
    have hp := Msg.precommit.inj hm
    have h3 := hp.2.2
    unfold Spec.freshPayload at h3
    split at h3
    · have : v = v' := by cases h3; rfl
      subst this
      exact ⟨s.round p, hs.rcvdInSent p h.1 h.2.2⟩
    · cases h3
  case reAccUpd p v vr h _ _ =>
    refine phf_bc M T hs p _ (fun q r v' _ hm => ?_)
    have h3 := (Msg.precommit.inj hm).2.2
    have : v = v' := by cases h3; rfl
    subst this
    exact fresh_of_small M T hs h.1 h.2.2.2.2
  case reAccKeep p v vr h _ _ =>
    refine phf_bc M T hs p _ (fun q r v' _ hm => ?_)
    have h3 := (Msg.precommit.inj hm).2.2
    have : v = v' := by cases h3; rfl
    subst this
    exact fresh_of_small M T hs h.1 h.2.2.2.2
  case reRej p v vr h _ =>
    exact phf_bc M T hs p _ (fun q r v' _ hm => by have := (Msg.precommit.inj hm).2.2; cases this)
  case toProposeSend p h _ =>
    exact phf_bc M T hs p _ (fun q r v' _ hm => by have := (Msg.precommit.inj hm).2.2; cases this)
  case faulty p m c h =>
    exact phf_bc M T hs c m (fun q r v' hq hm => absurd (by rw [hm]; rfl) (faulty_sender M T h hq))


/-! ## The timers of the precommits -/

private theorem setPc_eq {pc : P → Nat → Async.PcState} {p q : P} {r r' : Nat}
    {x : Async.PcState} :
    Async.setPc pc p r x q r' = if q = p ∧ r' = r then x else pc q r' := by
  simp only [Async.setPc, Function.update_apply]
  by_cases hq : q = p
  · subst hq
    by_cases hr : r' = r <;> simp [hr]
  · simp [hq]

private theorem pc_done_ne {pc : P → Nat → Async.PcState} {p q : P} {r r' : Nat}
    (hon : pc p r = .on) (h : Async.setPc pc p r .done q r' ≠ .off) : pc q r' ≠ .off := by
  rw [setPc_eq] at h
  split at h
  · rename_i hq; obtain ⟨rfl, rfl⟩ := hq; rw [hon]; decide
  · exact h

omit [DecidableEq P] in
private theorem sqe_grow {s s' : State P V} (hs : TermInv M T s) (hg : Grow s s')
    (hpc : ∀ q r, M.Correct q → s'.pc q r ≠ .off →
      (s.pc q r ≠ .off ∧ s'.pcDeadline q r = s.pcDeadline q r)
      ∨ M.LargeAnyIn (SentBy (s'.rcvd q) s'.sentTime
          ((s'.pcDeadline q r : Int) - (T.TimeoutPrecommit r : Int))) r) :
    ScheduledQuorumEarly M T s' := by
  intro q r hq hne
  rcases hpc q r hq hne with ⟨hne', hdl⟩ | h
  · have h1 := hs.scheduledQuorumEarly q r hq hne'
    rw [hdl]
    refine M.largeAnyIn_mono (fun m hm => ?_) h1
    have hm' : m ∈ s.rcvd q ∧ (s.sentTime m : Int) ≤ _ := hm
    exact ⟨hg.rcvd q hm'.1, by rw [hg.sentTime m (hs.rcvdInSent q hq hm'.1)]; exact hm'.2⟩
  · exact h

private theorem scheduledQuorumEarlyStep {s s' : State P V} (hs : TermInv M T s)
    (hst : StepShape M T s s') : ScheduledQuorumEarly M T s' := by
  have hg := trans_grow M T hst
  cases hst <;> try exact sqe_grow M T hs hg (fun _ _ _ h => Or.inl ⟨h, rfl⟩)
  case quorumAny p r h =>
    refine sqe_grow M T hs hg (fun q r' hq hne => ?_)
    by_cases hqr : q = p ∧ r' = r
    · obtain ⟨rfl, rfl⟩ := hqr
      right
      have e : (effect M T (.tQuorumAny q r') s).pcDeadline q r' = s.now + T.TimeoutPrecommit r' := by
        simp [effect]
      rw [e]
      have e2 : ((s.now + T.TimeoutPrecommit r' : Nat) : Int) - (T.TimeoutPrecommit r' : Int)
          = (s.now : Int) := by omega
      rw [e2]
      refine M.largeAnyIn_mono (fun m hm => ?_) ((largeAnyIn_precommitsOf M).mp h.2.2.2)
      have hmem := hs.rcvdInSent q h.1 hm
      exact ⟨hm, Int.ofNat_le.mpr (hs.sentTimeBounded m hmem)⟩
    · left
      refine ⟨?_, ?_⟩
      · have : Async.setPc s.pc p r .on q r' ≠ .off := hne
        rw [setPc_eq] at this
        simp only [hqr, ↓reduceIte] at this
        exact this
      · show Function.update s.pcDeadline p (Function.update (s.pcDeadline p) r _) q r' = _
        rw [Function.update_apply]
        split
        · rename_i hq'; subst hq'
          rw [Function.update_apply]
          have : r' ≠ r := fun h => hqr ⟨rfl, h⟩
          simp [this]
        · rfl
  case toPrecommitSome p r v h ht hsm =>
    exact sqe_grow M T hs hg (fun q r' hq hne => Or.inl ⟨pc_done_ne h.2.1 hne, rfl⟩)
  case toPrecommitNone p r h ht =>
    exact sqe_grow M T hs hg (fun q r' hq hne => Or.inl ⟨pc_done_ne h.2.1 hne, rfl⟩)
  case toPrecommitNo p r w h ht =>
    exact sqe_grow M T hs hg (fun q r' hq hne => Or.inl ⟨pc_done_ne h.2.1 hne, rfl⟩)


omit [DecidableEq P] in
private theorem dir_grow {s s' : State P V} (hs : TermInv M T s) (hg : Grow s s')
    (hdec : s'.decision = s.decision) : DecisionInRcvd M s' := by
  intro p v hp hd
  rw [hdec] at hd
  obtain ⟨h1, r, h2⟩ := hs.decisionInRcvd p v hp hd
  exact ⟨fresh_mono M h1 (hg.rcvd p), r, M.largeIn_mono (hg.rcvd p) h2⟩

private theorem decisionInRcvdStep {s s' : State P V} (hs : TermInv M T s)
    (hst : StepShape M T s s') : DecisionInRcvd M s' := by
  have hg := trans_grow M T hst
  cases hst <;> try exact dir_grow M T hs hg rfl
  case decision p0 v0 h =>
    intro q v hq hd
    by_cases hqp : q = p0
    · subst hqp
      have hd' : Function.update s.decision q (some v0) q = some v := hd
      rw [Function.update_self] at hd'
      have : v0 = v := Option.some.inj hd'
      subst this
      exact ⟨h.2.1, h.2.2⟩
    · have hd' : Function.update s.decision p0 (some v0) q = some v := hd
      rw [Function.update_of_ne hqp] at hd'
      exact hs.decisionInRcvd q v hq hd'

/-! ### The timers that have not passed -/

private theorem tnp_start {s0 : State P V} (h : TTimerNotPassed M s0) (p : P) (R : Nat) :
    TTimerNotPassed M (startRound M T s0 p R) := by
  intro q hq
  obtain ⟨h1, h2, h3⟩ := h q hq
  refine ⟨fun hne => ?_, fun hne => ?_, h3⟩
  · simp only [startRound, Function.update_apply] at hne ⊢
    split at hne
    · rename_i hqp
      simp only [hqp, ↓reduceIte]
      split at hne
      · exact absurd rfl hne
      · rename_i hpr; simp only [hpr, ↓reduceIte]; push_cast; omega
    · rename_i hqp; simp only [hqp, ↓reduceIte]; exact h1 hne
  · simp only [startRound, Function.update_apply] at hne ⊢
    split at hne
    · rename_i hqp
      simp only [hqp, ↓reduceIte]
      split at hne
      · rename_i hpr; simp only [hpr, ↓reduceIte]; push_cast; omega
      · exact absurd rfl hne
    · rename_i hqp; simp only [hqp, ↓reduceIte]; exact h2 hne

private theorem tnp_done {s s0 : State P V} (h : TTimerNotPassed M s) {p : P} {r : Nat}
    (hn : s0.now = s.now) (hpt : s0.proposeTimer = s.proposeTimer)
    (hwt : s0.waitTimer = s.waitTimer) (hpc : s0.pc = Async.setPc s.pc p r .done)
    (hdl : s0.pcDeadline = s.pcDeadline) : TTimerNotPassed M s0 := by
  intro q hq
  obtain ⟨h1, h2, h3⟩ := h q hq
  refine ⟨fun hne => ?_, fun hne => ?_, fun r' hon' => ?_⟩
  · rw [hpt] at hne ⊢; rw [hn]; exact h1 hne
  · rw [hwt] at hne ⊢; rw [hn]; exact h2 hne
  · rw [hpc] at hon'
    rw [hn, hdl]
    refine h3 r' (?_)
    rw [setPc_eq] at hon'
    split at hon'
    · cases hon'
    · exact hon'

omit [DecidableEq P] in
private theorem cc_timeoutPropose {s : State P V} {p : P}
    (h : s.proposeTimer p ≠ OFF ∧ (s.now : Int) ≥ s.proposeTimer p) : CanCompute M s p :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl h

omit [DecidableEq P] in
private theorem cc_timeoutPrecommit {s : State P V} {p : P} {r : Nat}
    (h : s.pc p r = .on ∧ s.now ≥ s.pcDeadline p r) : CanCompute M s p :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨r, h⟩

private theorem tTimerNotPassedStep {s s' : State P V} (hs : TermInv M T s)
    (hst : StepShape M T s s') : TTimerNotPassed M s' := by
  have h0 := hs.tTimerNotPassed
  cases hst <;> try exact h0
  case propose p0 v h =>
    intro q hq
    obtain ⟨a, b, c⟩ := h0 q hq
    refine ⟨a, fun hne => ?_, c⟩
    have hne' : Function.update s.waitTimer p0 OFF q ≠ OFF := hne
    by_cases hqp : q = p0
    · subst hqp; exact absurd (Function.update_self ..) hne'
    · rw [Function.update_of_ne hqp] at hne'
      show (s.now : Int) ≤ Function.update s.waitTimer p0 OFF q
      rw [Function.update_of_ne hqp]; exact b hne'
  case toProposeSend p0 h _ =>
    intro q hq
    obtain ⟨a, b, c⟩ := h0 q hq
    refine ⟨fun hne => ?_, b, c⟩
    have hne' : Function.update s.proposeTimer p0 OFF q ≠ OFF := hne
    by_cases hqp : q = p0
    · subst hqp; exact absurd (Function.update_self ..) hne'
    · rw [Function.update_of_ne hqp] at hne'
      show (s.now : Int) ≤ Function.update s.proposeTimer p0 OFF q
      rw [Function.update_of_ne hqp]; exact a hne'
  case toProposeSkip p0 h _ =>
    intro q hq
    obtain ⟨a, b, c⟩ := h0 q hq
    refine ⟨fun hne => ?_, b, c⟩
    have hne' : Function.update s.proposeTimer p0 OFF q ≠ OFF := hne
    by_cases hqp : q = p0
    · subst hqp; exact absurd (Function.update_self ..) hne'
    · rw [Function.update_of_ne hqp] at hne'
      show (s.now : Int) ≤ Function.update s.proposeTimer p0 OFF q
      rw [Function.update_of_ne hqp]; exact a hne'
  case quorumAny p0 r0 h =>
    intro q hq
    obtain ⟨a, b, c⟩ := h0 q hq
    refine ⟨a, b, fun r' hon => ?_⟩
    by_cases hqr : q = p0 ∧ r' = r0
    · obtain ⟨rfl, rfl⟩ := hqr
      have e : (effect M T (.tQuorumAny q r') s).pcDeadline q r' = s.now + T.TimeoutPrecommit r' := by
        simp [effect]
      rw [e]; exact Nat.le_add_right _ _
    · have hon' : Async.setPc s.pc p0 r0 .on q r' = .on := hon
      rw [setPc_eq] at hon'
      simp only [hqr, ↓reduceIte] at hon'
      have e : (effect M T (.tQuorumAny p0 r0) s).pcDeadline q r' = s.pcDeadline q r' := by
        simp only [effect, Function.update_apply]
        by_cases hq' : q = p0
        · subst hq'
          have : r' ≠ r0 := fun h => hqr ⟨rfl, h⟩
          simp [this]
        · simp [hq']
      rw [e]; exact c r' hon'
  case toPrecommitSome p r v h ht hsm =>
    refine tnp_start M T ?_ p (r + 1)
    exact tnp_done M h0 rfl rfl rfl rfl rfl
  case toPrecommitNone p r h ht =>
    refine tnp_start M T ?_ p (r + 1)
    exact tnp_done M h0 rfl rfl rfl rfl rfl
  case toPrecommitNo p r w h ht =>
    exact tnp_done M h0 rfl rfl rfl rfl rfl
  case tick h =>
    intro q hq
    obtain ⟨a, b, c⟩ := h0 q hq
    have hncc := h.2.1 q hq
    refine ⟨fun hne => ?_, fun hne => ?_, fun r' hon => ?_⟩
    · have h1 := a hne
      have h2 : (s.now : Int) ≠ s.proposeTimer q := fun he =>
        hncc (cc_timeoutPropose M ⟨hne, Int.le_of_eq he.symm⟩)
      show ((s.now + 1 : Nat) : Int) ≤ s.proposeTimer q
      push_cast; omega
    · have h1 := b hne
      obtain ⟨hpr, hpos, hnp⟩ := hs.tWaitTimerOwned q hq hne
      have h2 : (s.now : Int) ≠ s.waitTimer q := fun he =>
        hncc (Or.inl ⟨hnp, hpr, Or.inr (Or.inr (Int.le_of_eq he.symm))⟩)
      show ((s.now + 1 : Nat) : Int) ≤ s.waitTimer q
      push_cast; omega
    · have h1 := c r' hon
      have h2 : s.now ≠ s.pcDeadline q r' := fun he =>
        hncc (cc_timeoutPrecommit M ⟨hon, Nat.le_of_eq he.symm⟩)
      show s.now + 1 ≤ s.pcDeadline q r'
      omega


/-! ### The wait timers -/

omit [DecidableEq P] in
private theorem wto_frame {s s' : State P V} (hs : TermInv M T s)
    (hr : ∀ q, s'.round q = s.round q)
    (hw : ∀ q, M.Correct q → s'.waitTimer q ≠ OFF → s.waitTimer q ≠ OFF)
    (hrc : ∀ q, M.Correct q → s'.waitTimer q ≠ OFF → ∀ r v vr,
      Msg.proposal q r v vr ∈ s'.rcvd q → Msg.proposal q r v vr ∈ s.rcvd q) :
    TWaitTimerOwned M s' := by
  intro q hq hne
  obtain ⟨h1, h2, h3⟩ := hs.tWaitTimerOwned q hq (hw q hq hne)
  rw [hr q]
  exact ⟨h1, h2, fun ⟨v, vr, hm⟩ => h3 ⟨v, vr, hrc q hq hne _ _ _ hm⟩⟩

private theorem wto_bc {s : State P V} (hs : TermInv M T s) (p : P) (m : Msg P V)
    (hm : ∀ r v vr, m ≠ Msg.proposal p r v vr) : TWaitTimerOwned M (broadcast s p m) :=
  wto_frame M T hs (fun _ => rfl) (fun _ _ h => h) (fun q hq _ r v vr hx => by
    have hx' : Msg.proposal q r v vr ∈ Function.update s.rcvd p (s.rcvd p ∪ {m}) q := hx
    by_cases hqp : q = p
    · subst hqp
      rw [Function.update_self] at hx'
      rcases hx' with hx' | hx'
      · exact hx'
      · exact absurd hx'.symm (hm r v vr)
    · rw [Function.update_of_ne hqp] at hx'; exact hx')

private theorem wto_start {s s0 : State P V} (hs : TermInv M T s) {p : P} (hp : M.Correct p)
    {r : Nat} (hge : s.round p ≤ r) (hr : s0.round = s.round) (hrc : s0.rcvd = s.rcvd)
    (hw : s0.waitTimer = s.waitTimer) :
    TWaitTimerOwned M (startRound M T s0 p (r + 1)) := by
  intro q hq hne
  by_cases hqp : q = p
  · subst hqp
    have hne' : Function.update s0.waitTimer q (if M.proposer (r + 1) = q
        then ((s0.now + T.TimeoutPrecommit (r + 1) : Nat) : Int) else OFF) q ≠ OFF := hne
    rw [Function.update_self] at hne'
    by_cases hpr : M.proposer (r + 1) = q
    · show M.proposer (Function.update s0.round q (r + 1) q) = q
        ∧ 0 < Function.update s0.round q (r + 1) q
        ∧ ¬ ProposedAmong (s0.rcvd q) q (Function.update s0.round q (r + 1) q)
      rw [Function.update_self]
      refine ⟨hpr, Nat.succ_pos _, ?_⟩
      rintro ⟨v, vr, hm⟩
      rw [hrc] at hm
      have := hs.correctProposalRound q (r + 1) v vr hq (hs.rcvdInSent q hq hm)
      omega
    · simp only [hpr, ↓reduceIte] at hne'; exact absurd rfl hne'
  · have hne' : Function.update s0.waitTimer p (if M.proposer (r + 1) = p
        then ((s0.now + T.TimeoutPrecommit (r + 1) : Nat) : Int) else OFF) q ≠ OFF := hne
    rw [Function.update_of_ne hqp, hw] at hne'
    obtain ⟨h1, h2, h3⟩ := hs.tWaitTimerOwned q hq hne'
    show M.proposer (Function.update s0.round p (r + 1) q) = q
      ∧ 0 < Function.update s0.round p (r + 1) q
      ∧ ¬ ProposedAmong (s0.rcvd q) q (Function.update s0.round p (r + 1) q)
    rw [Function.update_of_ne hqp, hr, hrc]
    exact ⟨h1, h2, h3⟩

private theorem tWaitTimerOwnedStep {s s' : State P V} (hs : TermInv M T s)
    (hst : StepShape M T s s') : TWaitTimerOwned M s' := by
  have h0 := hs.tWaitTimerOwned
  cases hst <;> try exact h0
  case propose p0 v h =>
    refine wto_frame M T hs (fun _ => rfl) (fun q hq hne => ?_) (fun q hq hne r v' vr hx => ?_)
    · have hne' : Function.update s.waitTimer p0 OFF q ≠ OFF := hne
      by_cases hqp : q = p0
      · subst hqp; exact absurd (Function.update_self ..) hne'
      · rwa [Function.update_of_ne hqp] at hne'
    · have hne' : Function.update s.waitTimer p0 OFF q ≠ OFF := hne
      have hqp : q ≠ p0 := fun h' => by subst h'; exact hne' (Function.update_self ..)
      have hx' : Msg.proposal q r v' vr ∈ Function.update s.rcvd p0 (s.rcvd p0 ∪
          {Msg.proposal p0 (s.round p0) v (s.valid p0).round}) q := hx
      rwa [Function.update_of_ne hqp] at hx'
  case fresh p v h => exact wto_bc M T hs p _ (fun _ _ _ h => by cases h)
  case reAccUpd p v vr h _ _ => exact wto_bc M T hs p _ (fun _ _ _ h => by cases h)
  case reAccKeep p v vr h _ _ => exact wto_bc M T hs p _ (fun _ _ _ h => by cases h)
  case reRej p v vr h _ => exact wto_bc M T hs p _ (fun _ _ _ h => by cases h)
  case toProposeSend p h _ => exact wto_bc M T hs p _ (fun _ _ _ h => by cases h)
  case faulty p m c h =>
    exact wto_bc M T hs c m (fun r v vr hm =>
      faulty_sender M T h h.2.2.2.2 (by rw [hm]; rfl))
  case deliver p0 h =>
    refine wto_frame M T hs (fun _ => rfl) (fun _ _ h => h) (fun q hq _ r v vr hx => ?_)
    have hx' : Msg.proposal q r v vr ∈ Function.update s.rcvd p0 (s.rcvd p0 ∪ Available s p0) q := hx
    by_cases hqp : q = p0
    · subst hqp
      rw [Function.update_self] at hx'
      rcases hx' with hx' | hx'
      · exact hx'
      · exact hs.ownSentRcvd q _ hq hx'.1 rfl
    · rwa [Function.update_of_ne hqp] at hx'
  case toPrecommitSome p r v h ht hsm =>
    exact wto_start M T hs h.1 ht.1 rfl rfl rfl
  case toPrecommitNone p r h ht =>
    exact wto_start M T hs h.1 ht.1 rfl rfl rfl

private theorem wte_start {s0 : State P V} (h : WaitTimerExact M T s0) (p : P) (R : Nat) :
    WaitTimerExact M T (startRound M T s0 p R) := by
  intro q hq hne
  by_cases hqp : q = p
  · subst hqp
    have hne' : Function.update s0.waitTimer q (if M.proposer R = q
        then ((s0.now + T.TimeoutPrecommit R : Nat) : Int) else OFF) q ≠ OFF := hne
    rw [Function.update_self] at hne'
    by_cases hpr : M.proposer R = q
    · show Function.update s0.waitTimer q (if M.proposer R = q
          then ((s0.now + T.TimeoutPrecommit R : Nat) : Int) else OFF) q
        = Function.update s0.enteredAt q (Function.update (s0.enteredAt q) R (s0.now : Int)) q
            (Function.update s0.round q R q)
          + (T.TimeoutPrecommit (Function.update s0.round q R q) : Int)
      simp only [Function.update_self, hpr, ↓reduceIte]
      push_cast; rfl
    · simp only [hpr, ↓reduceIte] at hne'; exact absurd rfl hne'
  · have hne' : Function.update s0.waitTimer p (if M.proposer R = p
        then ((s0.now + T.TimeoutPrecommit R : Nat) : Int) else OFF) q ≠ OFF := hne
    rw [Function.update_of_ne hqp] at hne'
    show Function.update s0.waitTimer p (if M.proposer R = p
          then ((s0.now + T.TimeoutPrecommit R : Nat) : Int) else OFF) q
        = Function.update s0.enteredAt p (Function.update (s0.enteredAt p) R (s0.now : Int)) q
            (Function.update s0.round p R q)
          + (T.TimeoutPrecommit (Function.update s0.round p R q) : Int)
    simp only [Function.update_of_ne hqp]
    exact h q hq hne'

private theorem waitTimerExactStep {s s' : State P V} (hs : TermInv M T s)
    (hst : StepShape M T s s') : WaitTimerExact M T s' := by
  have h0 := hs.waitTimerExact
  cases hst <;> try exact h0
  case propose p0 v h =>
    intro q hq hne
    have hne' : Function.update s.waitTimer p0 OFF q ≠ OFF := hne
    by_cases hqp : q = p0
    · subst hqp; exact absurd (Function.update_self ..) hne'
    · show Function.update s.waitTimer p0 OFF q = s.enteredAt q (s.round q)
        + (T.TimeoutPrecommit (s.round q) : Int)
      rw [Function.update_of_ne hqp]
      rw [Function.update_of_ne hqp] at hne'
      exact h0 q hq hne'
  case toPrecommitSome p r v h ht hsm => exact wte_start M T h0 p (r + 1)
  case toPrecommitNone p r h ht => exact wte_start M T h0 p (r + 1)

/-! ### The deadlines of the precommit timers -/

private theorem pdb_done {s s' : State P V} (h : PcDeadlineBound M T s) {p : P} {r : Nat}
    (hn : s'.now = s.now) (hpc : s'.pc = Async.setPc s.pc p r .done)
    (hdl : s'.pcDeadline = s.pcDeadline) : PcDeadlineBound M T s' := by
  intro q r' hq hon
  rw [hpc] at hon
  rw [hn, hdl]
  rw [setPc_eq] at hon
  split at hon
  · cases hon
  · exact h q r' hq hon

private theorem pcDeadlineBoundStep {s s' : State P V} (hs : TermInv M T s)
    (hst : StepShape M T s s') : PcDeadlineBound M T s' := by
  have h0 := hs.pcDeadlineBound
  cases hst <;> try exact h0
  case quorumAny p0 r0 h =>
    intro q r' hq hon
    by_cases hqr : q = p0 ∧ r' = r0
    · obtain ⟨rfl, rfl⟩ := hqr
      have e : (effect M T (.tQuorumAny q r') s).pcDeadline q r' = s.now + T.TimeoutPrecommit r' := by
        simp [effect]
      rw [e]; exact Nat.le_refl _
    · have hon' : Async.setPc s.pc p0 r0 .on q r' = .on := hon
      rw [setPc_eq] at hon'
      simp only [hqr, ↓reduceIte] at hon'
      have e : (effect M T (.tQuorumAny p0 r0) s).pcDeadline q r' = s.pcDeadline q r' := by
        simp only [effect, Function.update_apply]
        by_cases hq' : q = p0
        · subst hq'
          have : r' ≠ r0 := fun h => hqr ⟨rfl, h⟩
          simp [this]
        · simp [hq']
      rw [e]; exact h0 q r' hq hon'
  case toPrecommitSome p r v h ht hsm => exact pdb_done M T h0 rfl rfl rfl
  case toPrecommitNone p r h ht => exact pdb_done M T h0 rfl rfl rfl
  case toPrecommitNo p r w h ht => exact pdb_done M T h0 rfl rfl rfl
  case tick h =>
    intro q r' hq hon
    have := h0 q r' hq hon
    show s.pcDeadline q r' ≤ s.now + 1 + T.TimeoutPrecommit r'
    omega


omit [DecidableEq P] in
private theorem pdl_ent {s s' : State P V}
    (h : PcDeadlineLower M T s) (hent : ∀ q r, s.enteredAt q r ≠ OFF → s'.enteredAt q r = s.enteredAt q r)
    (hpc : ∀ q r, M.Correct q → s'.pc q r ≠ .off → s.pc q r ≠ .off)
    (hdl : ∀ q r, s'.pcDeadline q r = s.pcDeadline q r) : PcDeadlineLower M T s' := by
  intro q r hq hne
  obtain ⟨q1, hq1, h1, h2⟩ := h q r hq (hpc q r hq hne)
  have e := hent q1 r h1
  exact ⟨q1, hq1, by rw [e]; exact h1, by rw [e, hdl]; exact h2⟩

private theorem pcDeadlineLowerStep {s s' : State P V} (hs : TermInv M T s)
    (hst : StepShape M T s s') : PcDeadlineLower M T s' := by
  have h0 := hs.pcDeadlineLower
  have hent := trans_ent M T hs hst
  cases hst <;> try exact pdl_ent M T h0 hent (fun _ _ _ h => h) (fun _ _ => rfl)
  case quorumAny p0 r0 h =>
    intro q r' hq hne
    by_cases hqr : q = p0 ∧ r' = r0
    · obtain ⟨rfl, rfl⟩ := hqr
      obtain ⟨q1, x, hq1, hm⟩ := large_correct M ((largeAnyIn_precommitsOf M).mp h.2.2.2)
      have hmem := hs.rcvdInSent q h.1 hm
      have h1 := hs.precommitEntered q1 r' x hq1 hmem
      have h2 := ((hs.entryHistory q1 hq1).2 r').1 h1
      have e : (effect M T (.tQuorumAny q r') s).pcDeadline q r' = s.now + T.TimeoutPrecommit r' := by
        simp [effect]
      refine ⟨q1, hq1, h1, ?_⟩
      show s.enteredAt q1 r' + (T.TimeoutPrecommit r' : Int)
        ≤ ((effect M T (.tQuorumAny q r') s).pcDeadline q r' : Int)
      rw [e]; push_cast; omega
    · have hne' : s.pc q r' ≠ .off := by
        have hne2 : Async.setPc s.pc p0 r0 .on q r' ≠ .off := hne
        rw [setPc_eq] at hne2
        simp only [hqr, ↓reduceIte] at hne2
        exact hne2
      obtain ⟨q1, hq1, h1, h2⟩ := h0 q r' hq hne'
      have e : (effect M T (.tQuorumAny p0 r0) s).pcDeadline q r' = s.pcDeadline q r' := by
        simp only [effect, Function.update_apply]
        by_cases hq' : q = p0
        · subst hq'
          have : r' ≠ r0 := fun h => hqr ⟨rfl, h⟩
          simp [this]
        · simp [hq']
      refine ⟨q1, hq1, h1, ?_⟩
      show s.enteredAt q1 r' + (T.TimeoutPrecommit r' : Int)
        ≤ ((effect M T (.tQuorumAny p0 r0) s).pcDeadline q r' : Int)
      rw [e]; exact h2
  case toPrecommitSome p r v h ht hsm =>
    exact pdl_ent M T h0 hent (fun q r' _ hne => pc_done_ne h.2.1 hne) (fun _ _ => rfl)
  case toPrecommitNone p r h ht =>
    exact pdl_ent M T h0 hent (fun q r' _ hne => pc_done_ne h.2.1 hne) (fun _ _ => rfl)
  case toPrecommitNo p r w h ht =>
    exact pdl_ent M T h0 hent (fun q r' _ hne => pc_done_ne h.2.1 hne) (fun _ _ => rfl)

/-! ### The entries into the rounds -/

private theorem eh_start {s0 : State P V} (h : EntryHistory M s0) {p : P} {r : Nat}
    (hge : s0.round p ≤ r) : EntryHistory M (startRound M T s0 p (r + 1)) := by
  intro q hq
  obtain ⟨h1, h2⟩ := h q hq
  by_cases hqp : q = p
  · subst hqp
    refine ⟨?_, fun r2 => ?_⟩
    · rw [sr_round, sr_ent]
      simp only [and_self, ↓reduceIte]
      rw [off_eq]; omega
    · rw [sr_round, sr_ent]
      simp only [↓reduceIte]
      by_cases hr2 : r2 = r + 1
      · subst hr2
        simp only [and_self, ↓reduceIte]
        exact ⟨fun _ => Int.le_refl _, fun h => absurd h (Nat.lt_irrefl _)⟩
      · simp only [hr2, and_false, ↓reduceIte]
        refine ⟨(h2 r2).1, fun hgt => (h2 r2).2 ?_⟩
        omega
  · have e : ∀ r2, (startRound M T s0 p (r + 1)).enteredAt q r2 = s0.enteredAt q r2 := by
      intro r2; rw [sr_ent]; simp [hqp]
    refine ⟨?_, fun r2 => ?_⟩
    · rw [sr_round, e]; simp only [hqp, ↓reduceIte]; exact h1
    · rw [sr_round, e]; simp only [hqp, ↓reduceIte]; exact h2 r2

private theorem entryHistoryStep {s s' : State P V} (hs : TermInv M T s)
    (hst : StepShape M T s s') : EntryHistory M s' := by
  have h0 := hs.entryHistory
  cases hst <;> try exact h0
  case toPrecommitSome p r v h ht hsm => exact eh_start M T h0 ht.1
  case toPrecommitNone p r h ht => exact eh_start M T h0 ht.1
  case tick h =>
    intro q hq
    obtain ⟨h1, h2⟩ := h0 q hq
    refine ⟨h1, fun r2 => ⟨fun hne => ?_, (h2 r2).2⟩⟩
    have := (h2 r2).1 hne
    show s.enteredAt q r2 ≤ ((s.now + 1 : Nat) : Int)
    push_cast; omega

private theorem ec_start {s s0 : State P V} (hs : TermInv M T s) {p : P} {r : Nat}
    (hon : s.pc p r = .on) (hdl : s.pcDeadline p r ≤ s.now)
    (hent0 : s0.enteredAt = s.enteredAt) (hnow : s0.now = s.now)
    (hent : ∀ q r2, s.enteredAt q r2 ≠ OFF →
      (startRound M T s0 p (r + 1)).enteredAt q r2 = s.enteredAt q r2) :
    EntryChain M T (startRound M T s0 p (r + 1)) := by
  intro q r2 hq hr hne
  by_cases hqr : q = p ∧ r2 = r + 1
  · obtain ⟨rfl, rfl⟩ := hqr
    obtain ⟨q1, hq1, h1, h2⟩ := hs.pcDeadlineLower q r hq (by rw [hon]; decide)
    refine ⟨q1, hq1, ?_, ?_⟩
    · simp only [Nat.add_sub_cancel]; rw [hent q1 r h1]; exact h1
    · simp only [Nat.add_sub_cancel]
      rw [hent q1 r h1, sr_ent]
      simp only [and_self, ↓reduceIte, hnow]
      omega
  · have e : (startRound M T s0 p (r + 1)).enteredAt q r2 = s.enteredAt q r2 := by
      rw [sr_ent]; simp only [hqr, ↓reduceIte, hent0]
    rw [e] at hne ⊢
    obtain ⟨q1, hq1, h1, h2⟩ := hs.entryChain q r2 hq hr hne
    refine ⟨q1, hq1, ?_, ?_⟩
    · rw [hent q1 _ h1]; exact h1
    · rw [hent q1 _ h1]; exact h2

private theorem entryChainStep {s s' : State P V} (hs : TermInv M T s)
    (hst : StepShape M T s s') : EntryChain M T s' := by
  have h0 := hs.entryChain
  have hent := trans_ent M T hs hst
  cases hst <;> try exact h0
  case toPrecommitSome p r v h ht hsm =>
    exact ec_start M T hs h.2.1 h.2.2.1 rfl rfl hent
  case toPrecommitNone p r h ht =>
    exact ec_start M T hs h.2.1 h.2.2.1 rfl rfl hent

/-! ### The precommits and the entries -/

omit [DecidableEq P] in
private theorem new_eq {S : Set (Msg P V)} {a m : Msg P V} (hx : a ∈ S ∪ {m}) (hn : a ∉ S) :
    a = m := by
  rcases hx with hx | hx
  · exact absurd hx hn
  · exact hx

omit [DecidableEq P] in
private theorem pe_new {s s' : State P V} (hs : TermInv M T s)
    (hent : ∀ q r, s.enteredAt q r ≠ OFF → s'.enteredAt q r = s.enteredAt q r)
    (hnew : ∀ q r x, M.Correct q → Msg.precommit q r x ∈ s'.sent →
      Msg.precommit q r x ∉ s.sent → s'.enteredAt q r ≠ OFF) :
    PrecommitEntered M s' := by
  intro q r x hq hx
  by_cases ho : Msg.precommit q r x ∈ s.sent
  · rw [hent q r (hs.precommitEntered q r x hq ho)]
    exact hs.precommitEntered q r x hq ho
  · exact hnew q r x hq hx ho

omit [DecidableEq P] in
private theorem pe_bc {s s' : State P V} {m : Msg P V} (hsent : s'.sent = s.sent ∪ {m})
    (hm : ∀ q r x, M.Correct q → m = Msg.precommit q r x → s'.enteredAt q r ≠ OFF) :
    ∀ q r x, M.Correct q → Msg.precommit q r x ∈ s'.sent →
      Msg.precommit q r x ∉ s.sent → s'.enteredAt q r ≠ OFF := by
  intro q r x hq hx hn
  rw [hsent] at hx
  exact hm q r x hq (new_eq hx hn).symm

private theorem precommitEnteredStep {s s' : State P V} (hs : TermInv M T s)
    (hst : StepShape M T s s') : PrecommitEntered M s' := by
  have hent := trans_ent M T hs hst
  refine pe_new M T hs hent ?_
  have hown : ∀ {p : P} {y : Option V}, M.Correct p →
      ∀ q r x, M.Correct q → Msg.precommit p (s.round p) y = Msg.precommit q r x →
        s.enteredAt q r ≠ OFF := by
    intro p y hp q r x hq h
    have ⟨h1, h2, _⟩ := Msg.precommit.inj h
    subst h1; subst h2
    exact (hs.entryHistory _ hq).1
  cases hst <;> first
    | (intro q r x _ hx hn; exact absurd hx hn)
    | skip
  case propose p v h => exact pe_bc M rfl (fun q r x _ h => by cases h)
  case fresh p v h => exact pe_bc M rfl (hown h.1)
  case reAccUpd p v vr h _ _ => exact pe_bc M rfl (hown h.1)
  case reAccKeep p v vr h _ _ => exact pe_bc M rfl (hown h.1)
  case reRej p v vr h _ => exact pe_bc M rfl (hown h.1)
  case toProposeSend p h _ => exact pe_bc M rfl (hown h.1)
  case faulty p m c h =>
    exact pe_bc M rfl (fun q r x hq hm => absurd (by rw [hm]; rfl) (faulty_sender M T h hq))

omit [DecidableEq P] in
private theorem pss_mono {s s' : State P V} (hs : TermInv M T s) (hg : Grow s s')
    (hr : s'.round = s.round) (hstp : s'.step = s.step) : PrecommitStepSent M s' := by
  intro p hp hst
  rw [hstp] at hst
  obtain ⟨x, hx⟩ := hs.precommitStepSent p hp hst
  exact ⟨x, by rw [hr]; exact hg.sent hx⟩

private theorem pss_pbc {s s' : State P V} (hs : TermInv M T s) (hg : Grow s s') {p : P}
    {y : Option V} (hsent : s'.sent = s.sent ∪ {Msg.precommit p (s.round p) y})
    (hr : s'.round = s.round) (hstp : s'.step = Function.update s.step p .precommit) :
    PrecommitStepSent M s' := by
  intro q hq hst
  by_cases hqp : q = p
  · subst hqp
    exact ⟨y, by rw [hr, hsent]; exact Or.inr rfl⟩
  · rw [hstp, Function.update_of_ne hqp] at hst
    obtain ⟨x, hx⟩ := hs.precommitStepSent q hq hst
    exact ⟨x, by rw [hr]; exact hg.sent hx⟩

private theorem precommitStepSentStep {s s' : State P V} (hs : TermInv M T s)
    (hst : StepShape M T s s') : PrecommitStepSent M s' := by
  have hg := trans_grow M T hst
  cases hst <;> first
    | exact pss_mono M T hs hg rfl rfl
    | exact pss_pbc M T hs hg rfl rfl rfl
    | skip
  case toPrecommitSome p r v h ht hsm =>
    intro q hq hst
    rw [sr_step] at hst
    by_cases hqp : q = p
    · subst hqp; simp only [↓reduceIte] at hst; cases hst
    · simp only [hqp, ↓reduceIte] at hst
      obtain ⟨x, hx⟩ := hs.precommitStepSent q hq hst
      refine ⟨x, ?_⟩
      rw [sr_round]; simp only [hqp, ↓reduceIte]; exact hx
  case toPrecommitNone p r h ht =>
    intro q hq hst
    rw [sr_step] at hst
    by_cases hqp : q = p
    · subst hqp; simp only [↓reduceIte] at hst; cases hst
    · simp only [hqp, ↓reduceIte] at hst
      obtain ⟨x, hx⟩ := hs.precommitStepSent q hq hst
      refine ⟨x, ?_⟩
      rw [sr_round]; simp only [hqp, ↓reduceIte]; exact hx

private theorem pcDoneLeftStep {s s' : State P V} (hs : TermInv M T s)
    (hst : StepShape M T s s') : PcDoneLeft M s' := by
  have h0 := hs.pcDoneLeft
  cases hst <;> try exact h0
  case quorumAny p0 r0 h =>
    intro q r hq hd
    have hd' : Async.setPc s.pc p0 r0 .on q r = .done := hd
    rw [setPc_eq] at hd'
    split at hd'
    · cases hd'
    · exact h0 q r hq hd'
  case decision p0 v h =>
    intro q r hq hd
    rcases h0 q r hq hd with h1 | h1
    · left
      show Function.update s.decision p0 (some v) q ≠ none
      by_cases hqp : q = p0
      · subst hqp; rw [Function.update_self]; exact fun h => by cases h
      · rw [Function.update_of_ne hqp]; exact h1
    · right; exact h1
  case toPrecommitSome p r0 v h ht hsm =>
    intro q r hq hd
    have hd' : Async.setPc s.pc p r0 .done q r = .done := hd
    rw [setPc_eq] at hd'
    by_cases hqr : q = p ∧ r = r0
    · obtain ⟨rfl, rfl⟩ := hqr
      right; rw [sr_round]; simp only [↓reduceIte]; omega
    · simp only [hqr, ↓reduceIte] at hd'
      rcases h0 q r hq hd' with h1 | h1
      · left; exact h1
      · right; exact Nat.lt_of_lt_of_le h1 (sr_round_le M T (Nat.le_succ_of_le ht.1) q)
  case toPrecommitNone p r0 h ht =>
    intro q r hq hd
    have hd' : Async.setPc s.pc p r0 .done q r = .done := hd
    rw [setPc_eq] at hd'
    by_cases hqr : q = p ∧ r = r0
    · obtain ⟨rfl, rfl⟩ := hqr
      right; rw [sr_round]; simp only [↓reduceIte]; omega
    · simp only [hqr, ↓reduceIte] at hd'
      rcases h0 q r hq hd' with h1 | h1
      · left; exact h1
      · right; exact Nat.lt_of_lt_of_le h1 (sr_round_le M T (Nat.le_succ_of_le ht.1) q)
  case toPrecommitNo p r0 w h ht =>
    intro q r hq hd
    have hd' : Async.setPc s.pc p r0 .done q r = .done := hd
    rw [setPc_eq] at hd'
    by_cases hqr : q = p ∧ r = r0
    · obtain ⟨rfl, rfl⟩ := hqr
      by_cases hr : r ≥ s.round q
      · left; exact fun hn => ht ⟨hr, hn⟩
      · right; show s.round q > r; omega
    · simp only [hqr, ↓reduceIte] at hd'
      exact h0 q r hq hd'

omit [DecidableEq P] in
private theorem pap_new {s s' : State P V} (hs : TermInv M T s) (hg : Grow s s')
    (hent : ∀ q r, s.enteredAt q r ≠ OFF → s'.enteredAt q r = s.enteredAt q r)
    (hnew : ∀ q r x, M.Correct q → Msg.precommit q r x ∈ s'.sent →
      Msg.precommit q r x ∉ s.sent →
      (∃ v vr, Spec.ProposalFromProposer M r v vr ∈ s'.sent
        ∧ s'.sentTime (Spec.ProposalFromProposer M r v vr) ≤ s'.sentTime (Msg.precommit q r x))
      ∨ (s'.sentTime (Msg.precommit q r x) : Int) ≥ s'.enteredAt q r + (T.TimeoutPropose r : Int)) :
    PrecommitAfterProposalOrTimeout M T s' := by
  intro q r x hq hx
  by_cases ho : Msg.precommit q r x ∈ s.sent
  · rcases hs.precommitAfterProposalOrTimeout q r x hq ho with ⟨v, vr, h1, h2⟩ | h1
    · left
      refine ⟨v, vr, hg.sent h1, ?_⟩
      rw [hg.sentTime _ h1, hg.sentTime _ ho]; exact h2
    · right
      rw [hent q r (hs.precommitEntered q r x hq ho), hg.sentTime _ ho]; exact h1
  · exact hnew q r x hq hx ho

omit [DecidableEq P] in
private theorem pap_other {s s' : State P V} {m : Msg P V} (hsent : s'.sent = s.sent ∪ {m})
    (hm : ∀ q r x, M.Correct q → m ≠ Msg.precommit q r x) :
    ∀ q r x, M.Correct q → Msg.precommit q r x ∈ s'.sent → Msg.precommit q r x ∉ s.sent →
      (∃ v vr, Spec.ProposalFromProposer M r v vr ∈ s'.sent
        ∧ s'.sentTime (Spec.ProposalFromProposer M r v vr) ≤ s'.sentTime (Msg.precommit q r x))
      ∨ (s'.sentTime (Msg.precommit q r x) : Int) ≥ s'.enteredAt q r + (T.TimeoutPropose r : Int) := by
  intro q r x hq hx hn
  rw [hsent] at hx
  exact absurd (new_eq hx hn).symm (hm q r x hq)

omit [DecidableEq P] in
private theorem pap_own {s s' : State P V} (hs : TermInv M T s) {p : P} {y : Option V}
    (hsent : s'.sent = s.sent ∪ {Msg.precommit p (s.round p) y})
    (htime : s'.sentTime = fun x => if x ∈ s.sent then s.sentTime x else s.now)
    (hent : s'.enteredAt = s.enteredAt)
    (hcase : (∃ v vr, Spec.ProposalFromProposer M (s.round p) v vr ∈ s.sent)
      ∨ (s.now : Int) ≥ s.enteredAt p (s.round p) + (T.TimeoutPropose (s.round p) : Int)) :
    ∀ q r x, M.Correct q → Msg.precommit q r x ∈ s'.sent → Msg.precommit q r x ∉ s.sent →
      (∃ v vr, Spec.ProposalFromProposer M r v vr ∈ s'.sent
        ∧ s'.sentTime (Spec.ProposalFromProposer M r v vr) ≤ s'.sentTime (Msg.precommit q r x))
      ∨ (s'.sentTime (Msg.precommit q r x) : Int) ≥ s'.enteredAt q r + (T.TimeoutPropose r : Int) := by
  intro q r x hq hx hn
  rw [hsent] at hx
  have h := new_eq hx hn
  have h1 : q = p := (Msg.precommit.inj h).1
  have h2 : r = s.round p := (Msg.precommit.inj h).2.1
  subst h1
  subst h2
  have e : s'.sentTime (Msg.precommit q (s.round q) x) = s.now := by
    rw [htime]; simp only [hn, ↓reduceIte]
  rcases hcase with ⟨v, vr, hpf⟩ | ht
  · left
    refine ⟨v, vr, ?_, ?_⟩
    · rw [hsent]; exact Or.inl hpf
    · have e2 : s'.sentTime (Spec.ProposalFromProposer M (s.round q) v vr) =
          s.sentTime (Spec.ProposalFromProposer M (s.round q) v vr) := by
        rw [htime]; simp only [hpf, ↓reduceIte]
      rw [e, e2]; exact hs.sentTimeBounded _ hpf
  · right
    rw [e, hent]; exact ht

private theorem precommitAfterProposalOrTimeoutStep {s s' : State P V} (hs : TermInv M T s)
    (hst : StepShape M T s s') : PrecommitAfterProposalOrTimeout M T s' := by
  have hg := trans_grow M T hst
  have hent := trans_ent M T hs hst
  refine pap_new M T hs hg hent ?_
  cases hst <;> first
    | (intro q r x _ hx hn; exact absurd hx hn)
    | skip
  case propose p v h => exact pap_other M T rfl (fun q r x _ h => by cases h)
  case fresh p v h =>
    exact pap_own M T hs rfl rfl rfl (Or.inl ⟨v, -1, hs.rcvdInSent p h.1 h.2.2⟩)
  case reAccUpd p v vr h _ _ =>
    exact pap_own M T hs rfl rfl rfl (Or.inl ⟨v, vr, hs.rcvdInSent p h.1 h.2.2.1⟩)
  case reAccKeep p v vr h _ _ =>
    exact pap_own M T hs rfl rfl rfl (Or.inl ⟨v, vr, hs.rcvdInSent p h.1 h.2.2.1⟩)
  case reRej p v vr h _ =>
    exact pap_own M T hs rfl rfl rfl (Or.inl ⟨v, vr, hs.rcvdInSent p h.1 h.2.2.1⟩)
  case toProposeSend p h _ =>
    refine pap_own M T hs rfl rfl rfl (Or.inr ?_)
    have h1 := (hs.proposeTimerExact p h.1 h.2.1).2
    have h2 := h.2.2
    omega
  case faulty p m c h =>
    exact pap_other M T rfl (fun q r x hq hm => faulty_sender M T h hq (by rw [hm]; rfl))


theorem initTermInv {s : State P V} (h : Init M T s) : TermInv M T s := by
  have hi := initRefinementInv M T h
  obtain ⟨⟨⟨hr, hstep, hdec, hval, hsent⟩, hpc⟩, hnow, -, hrcvd, hpt, hwt, hpd, hent⟩ := h
  have hv : ∀ p, (s.valid p).round = -1 := fun p => by rw [hval p]; rfl
  have hno : ∀ {X : Prop} {m : Msg P V}, m ∈ s.sent → X := fun hx => (hsent _ hx).elim
  have hoff : ∀ p r, s.pc p r ≠ .off → False := fun p r h => h (hpc p r)
  have hent0 : ∀ p, M.Correct p → ∀ r, r ≠ 0 → s.enteredAt p r = OFF := fun p hp r h => by
    rw [hent p r hp]; simp [h]
  exact
    { tLocalTypeOK := ⟨fun q _ => by rw [hv q]; exact Int.le_refl _, fun p hp => by
        refine ⟨?_, ?_, fun r => ?_⟩
        · rw [hpt p hp]; split
          · exact Int.le_refl _
          · omega
        · rw [hwt p hp]; exact Int.le_refl _
        · rw [hent p r hp]; split
          · omega
          · exact Int.le_refl _⟩
      rcvdInSent := hi.rcvdInSent
      sentTimeBounded := fun m hm => hno hm
      deliveredByDeadline := fun p m _ hm => hno hm
      ownSentRcvd := hi.ownSentRcvd
      correctProposalRound := fun q r v vr _ hm => hno hm
      correctPrecommitRound := fun q r x _ hm => hno hm
      proposeStepFresh := fun q x _ _ hx => hno hx
      voteUnique := fun q r x y _ hx _ => hno hx
      validRcvdQuorum := fun p _ hr0 => by have := hv p; omega
      precommitHasFresh := fun q r v _ hm => hno hm
      validHasFresh := fun p v _ hr0 _ => by have := hv p; omega
      sentFieldTypes := fun m hm => hno hm
      validValueType := fun p _ =>
        ⟨fun hr0 => by have := hv p; omega, fun _ => by rw [hval p]; rfl⟩
      scheduledQuorum := hi.scheduledQuorum
      scheduledQuorumEarly := fun p r _ hne => (hoff p r hne).elim
      decisionInRcvd := fun p v _ hd => by rw [hdec p] at hd; cases hd
      tTimerNotPassed := fun p hp =>
        ⟨fun hne => by
          rw [hpt p hp] at hne ⊢
          rw [hnow]
          by_cases h0 : M.proposer 0 = p
          · simp [h0] at hne
          · simp [h0],
        fun hne => by rw [hwt p hp] at hne; exact absurd rfl hne,
        fun r hon => by rw [hpc p r] at hon; cases hon⟩
      tWaitTimerOwned := fun p hp hne => by rw [hwt p hp] at hne; exact absurd rfl hne
      proposeTimerExact := hi.proposeTimerExact
      waitTimerExact := fun p hp hne => by rw [hwt p hp] at hne; exact absurd rfl hne
      pcDeadlineBound := fun p r _ hon => by rw [hpc p r] at hon; cases hon
      pcDeadlineLower := fun p r _ hne => (hoff p r hne).elim
      entryHistory := fun p hp =>
        ⟨by rw [hr p, hent p 0 hp]; simp [OFF], fun r =>
          ⟨fun hne => by
            rw [hent p r hp] at hne ⊢
            rw [hnow]
            by_cases h0 : r = 0 <;> simp [h0, OFF] at hne ⊢,
          fun hr0 => by
            have : r ≠ 0 := by rw [hr p] at hr0; omega
            exact hent0 p hp r this⟩⟩
      entryChain := fun p r hp hpos hne => by
        have : r ≠ 0 := by omega
        rw [hent0 p hp r this] at hne
        exact absurd rfl hne
      precommitEntered := fun q r x _ hm => hno hm
      validRoundEntered := fun p _ hr0 => by have := hv p; omega
      precommitStepSent := fun p _ hst => by rw [hstep p] at hst; cases hst
      pcDoneLeft := fun p r _ hd => by rw [hpc p r] at hd; cases hd
      precommitAfterProposalOrTimeout := fun q r x _ hm => hno hm }

theorem termInvStep {s s' : State P V} (h : TermInv M T s) (hn : Next M T s s') :
    TermInv M T s' := by
  have hs := h
  have hst := next_trans M T hn
  have hg := trans_grow M T hst
  have hent := trans_ent M T hs hst
  have hvf := validFacts M T hs hg (fun q r h => by rw [hent q r h]; exact h)
    (trans_valid M T hst)
  exact
    { tLocalTypeOK := ⟨localTypeOKStep M T hs hst, timedTypeOKStep M T hs hst⟩
      rcvdInSent := rcvdInSentStep M T hs.rcvdInSent hn
      sentTimeBounded := sentTimeBoundedStep M T hs hst
      deliveredByDeadline := deliveredByDeadlineStep M T hs hst
      ownSentRcvd := ownSentRcvdStep M T hs.ownSentRcvd hn
      correctProposalRound := correctProposalRoundStep M T hs hst
      correctPrecommitRound := correctPrecommitRoundStep M T hs hst
      proposeStepFresh := proposeStepFreshStep M T hs hst
      voteUnique := voteUniqueStep M T hs hst
      validRcvdQuorum := hvf.2.1
      precommitHasFresh := precommitHasFreshStep M T hs hst
      validHasFresh := hvf.2.2.1
      sentFieldTypes := sentFieldTypesStep M T hs hst
      validValueType := hvf.2.2.2.1
      scheduledQuorum := scheduledQuorumStep M T hs.scheduledQuorum hn
      scheduledQuorumEarly := scheduledQuorumEarlyStep M T hs hst
      decisionInRcvd := decisionInRcvdStep M T hs hst
      tTimerNotPassed := tTimerNotPassedStep M T hs hst
      tWaitTimerOwned := tWaitTimerOwnedStep M T hs hst
      proposeTimerExact := proposeTimerExactStep M T hs.proposeTimerExact hn
      waitTimerExact := waitTimerExactStep M T hs hst
      pcDeadlineBound := pcDeadlineBoundStep M T hs hst
      pcDeadlineLower := pcDeadlineLowerStep M T hs hst
      entryHistory := entryHistoryStep M T hs hst
      entryChain := entryChainStep M T hs hst
      precommitEntered := precommitEnteredStep M T hs hst
      validRoundEntered := hvf.2.2.2.2
      precommitStepSent := precommitStepSentStep M T hs hst
      pcDoneLeft := pcDoneLeftStep M T hs hst
      precommitAfterProposalOrTimeout := precommitAfterProposalOrTimeoutStep M T hs hst }

/-- `TermInvThm`: `TermInv` holds in each reachable state. -/
theorem termInvThm {s : State P V} (h : Reachable M T s) : TermInv M T s := by
  induction h with
  | init hi => exact initTermInv M T hi
  | step _ hn ih => exact termInvStep M T ih hn

omit [DecidableEq P] in
/-- `EntryLate`: a correct process enters round `r` at the time `r` or
later. -/
theorem entryLate {s : State P V} (h : TermInv M T s) {p : P} {r : Nat} (hp : M.Correct p)
    (he : s.enteredAt p r ≠ OFF) : (r : Int) ≤ s.enteredAt p r := by
  induction r generalizing p with
  | zero =>
    have := (h.tLocalTypeOK.2 p hp).2.2 0
    have h2 : s.enteredAt p 0 ≠ -1 := he
    omega
  | succ r ih =>
    obtain ⟨q, hq, h1, h2⟩ := h.entryChain p (r + 1) hp (Nat.succ_pos r) he
    have h3 := ih hq h1
    have h4 : T.T0Precommit ≤ T.TimeoutPrecommit r := Nat.le_add_right _ _
    have h5 := T.t0PrecommitPos
    simp only [Nat.add_sub_cancel] at h1 h2
    omega

end FastTendermintLean.Termination
