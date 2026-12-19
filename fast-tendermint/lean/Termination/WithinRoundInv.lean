/-
The proof that `WithinRoundInv` is an invariant while no correct process
decides.
-/
import Termination.WithinRoundFrame

namespace FastTendermintLean.Termination

open FastTendermintLean.PartialSync

open Classical

variable {P V : Type} [DecidableEq P] (M : Model P V) (T : Timing)

/-! ## Helper facts -/

omit [DecidableEq P] in
private theorem tc_pos (r : Nat) : 1 ≤ T.TimeoutPrecommit r := by
  unfold Timing.TimeoutPrecommit; have := T.t0PrecommitPos; omega

omit [DecidableEq P] in
/-- A quorum below `r` with more messages keeps its bound. -/
theorem qbMono {S1 S2 : Set (Msg P V)} {st1 st2 : Msg P V → Nat} {t : Int} {r : Nat}
    {x y : Int} (hsub : SentBy S2 st2 t ⊆ SentBy S1 st1 t) (hxy : x ≤ y)
    (hq : QuorumsBelow M S1 st1 t r x) : QuorumsBelow M S2 st2 t r y :=
  fun rr vv hr hs => Int.le_trans (hq rr vv hr (M.smallIn_mono hsub hs)) hxy

omit [DecidableEq P] in
/-- The bound of `QuorumsBelow` when `x` is `r - 1` or more. -/
theorem qbHigh {S : Set (Msg P V)} {st : Msg P V → Nat} {t : Int} {r : Nat} {x : Int}
    (hx : x ≥ (r : Int) - 1) : QuorumsBelow M S st t r x :=
  fun rr _ hr _ => by omega

omit [DecidableEq P] in
/-- The correct proposer of round `r` has no proposal of round `r` in `rcvd`
when `sent` has none. -/
theorem notProposedOfTermInv {s : State P V} (ht : TermInv M T s) {r : Nat}
    (hc : M.Correct (M.proposer r)) (hnp : NoProposal M s r) :
    ¬ ProposedAmong (s.rcvd (M.proposer r)) (M.proposer r) r := by
  rintro ⟨v, vr, hm⟩
  exact hnp v vr (ht.rcvdInSent _ hc hm)

omit [DecidableEq P] in
/-- The timeout arithmetic of Lemma 6. -/
theorem dueArith {r : Nat} (hg : GoodRound M T r) {F tp : Int} (h1 : F ≤ tp)
    (h2 : tp ≤ F + T.Delta + 1 + T.TimeoutPrecommit r) :
    PrecommitDue T F tp ≥ tp + T.Delta ∧ PrecommitDue T F tp ≥ F + T.Delta + 2
      ∧ PrecommitDue T F tp < F + T.TimeoutPropose r
      ∧ PrecommitDue T F tp < tp + T.TimeoutPrecommit r := by
  have hTc := hg.2.2.1
  have hTp := hg.2.2.2
  have hd := T.deltaPos
  unfold PrecommitDue
  omega

/-- The first entry into round `r` in the next state. -/
theorem firstNext {s s' : State P V} (ht : TermInv M T s) (ht' : TermInv M T s')
    (hn : Next M T s s') {r : Nat} (he' : EnteredIn M s' r) :
    0 ≤ First M s' r ∧ (EnteredIn M s r → First M s' r = First M s r)
      ∧ (¬ EnteredIn M s r → s'.now = s.now ∧ First M s' r = s.now) :=
  ⟨(firstFacts M T ht' he').1, fun he => (firstStable M T ht ht' hn he).2,
    fun he => firstNew M T ht hn he he'⟩

/-- A new proposal of the correct proposer of round `r` is the first one. -/
theorem newProposalFirst {s s' : State P V} (ht : TermInv M T s) (hn : Next M T s s') {r : Nat}
    (hc : M.Correct (M.proposer r)) {v : V} {vr : Int}
    (hm : Spec.ProposalFromProposer M r v vr ∈ s'.sent)
    (hnew : Spec.ProposalFromProposer M r v vr ∉ s.sent) :
    enabled M T (.tPropose (M.proposer r) v) s
      ∧ s' = effect M T (.tPropose (M.proposer r) v) s
      ∧ s.round (M.proposer r) = r ∧ vr = (s.valid (M.proposer r)).round
      ∧ NoProposal M s r := by
  obtain ⟨he, hs, hr, hvr⟩ := newProposal M T hn hc hm hnew
  refine ⟨he, hs, hr.symm, hvr, fun v2 vr2 hm2 => ?_⟩
  have hrcvd := ht.ownSentRcvd _ _ hc hm2 rfl
  exact he.2.1 ⟨v2, vr2, hr ▸ hrcvd⟩

/-- A `tick` changes the clock only. -/
theorem tick_eqs {s s' : State P V} (h : s' = effect M T .tick s) :
    s'.round = s.round ∧ s'.step = s.step ∧ s'.valid = s.valid ∧ s'.decision = s.decision
      ∧ s'.sent = s.sent ∧ s'.pc = s.pc ∧ s'.sentTime = s.sentTime ∧ s'.rcvd = s.rcvd
      ∧ s'.proposeTimer = s.proposeTimer ∧ s'.waitTimer = s.waitTimer
      ∧ s'.pcDeadline = s.pcDeadline ∧ s'.enteredAt = s.enteredAt := by
  subst h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The induction step of each conjunct -/

omit [DecidableEq P] in
theorem initWithinRound {s : State P V} (h : Init M T s) : WithinRoundInv M T s := by
  obtain ⟨⟨⟨-, -, -, -, hsent⟩, -⟩, -, -, -, -, -, -, hent⟩ := h
  have hnot : ∀ r, GoodRound M T r → ¬ EnteredIn M s r := by
    rintro r hg ⟨q, hq, hne⟩
    rw [hent q r hq] at hne
    have : r ≠ 0 := by have := hg.1; omega
    simp [this, OFF] at hne
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q r hq hr hne
    rw [hent q r hq] at hne
    have : r ≠ 0 := by omega
    simp [this, OFF] at hne
  · intro q r v hq hm; exact absurd hm (hsent _)
  all_goals (intro r hg he; exact absurd he (hnot r hg))

theorem entryDeadlineStep {s s' : State P V} (ht : TermInv M T s) (hed : EntryDeadline M s)
    (hn : Next M T s s') : EntryDeadline M s' := by
  intro q r hq hr hne
  have hf := qFrame M T ht hn q
  by_cases hsame : s'.enteredAt q r = s.enteredAt q r
  · rw [hsame] at hne ⊢
    obtain ⟨h1, h2⟩ := hed q r hq hr hne
    obtain ⟨h3, h4⟩ := hf.2.2.1 (r - 1) h1
    exact ⟨h3, by rw [h4]; exact h2⟩
  · obtain ⟨-, hnow, hrnd, hlt⟩ := hf.1 r hsame
    obtain ⟨s0, hs0, hge, hon, hdl, -⟩ := hf.2.1 (by omega)
    have e : s0 = r - 1 := by omega
    subst e
    obtain ⟨h3, h4⟩ := hf.2.2.1 (r - 1) (by rw [hon]; decide)
    exact ⟨h3, by rw [h4, hnow]; exact_mod_cast hdl⟩

theorem precommitFreshEarlyStep {s s' : State P V} (ht : TermInv M T s)
    (hp : PrecommitFreshEarly M s) (hn : Next M T s s') : PrecommitFreshEarly M s' := by
  intro q r v hq hm
  have hf := nextFrame M T hn
  by_cases hold : Msg.precommit q r (some v) ∈ s.sent
  · obtain ⟨rr, hmp, hle⟩ := hp q r v hq hold
    refine ⟨rr, hf.sent_sub hmp, ?_⟩
    rw [hf.sentTime_old _ hmp, hf.sentTime_old _ hold]; exact hle
  · obtain ⟨hrr, hst, hcases⟩ := newPrecommit M T hn hq hm hold
    have hnow : s'.sentTime (Msg.precommit q r (some v)) = s.now := hf.sentTime_new _ hm hold
    subst hrr
    rcases hcases with ⟨v0, hmp, hx⟩ | ⟨v0, vr, hmp, hvr, hs, hx⟩ | ⟨-, -, hx⟩
    · have hv : v0 = v := by
        unfold Spec.freshPayload at hx
        split at hx
        · exact (Option.some.inj hx).symm
        · exact absurd hx (by simp)
      subst hv
      have hsm := ht.rcvdInSent q hq hmp
      refine ⟨s.round q, hf.sent_sub hsm, ?_⟩
      rw [hf.sentTime_old _ hsm, hnow]
      exact ht.sentTimeBounded _ hsm
    · have hv : v0 = v := by
        split at hx
        · exact (Option.some.inj hx).symm
        · exact absurd hx (by simp)
      subst hv
      obtain ⟨mc, hmc, hmcm⟩ := smallIn_correct M hs
      have hmcs := ht.rcvdInSent q hq hmcm
      obtain ⟨rr, hmf, hle⟩ := hp mc vr v0 hmc hmcs
      refine ⟨rr, hf.sent_sub hmf, ?_⟩
      rw [hf.sentTime_old _ hmf, hnow]
      exact Nat.le_trans hle (ht.sentTimeBounded _ hmcs)
    · exact absurd hx (by simp)

theorem entryBoundStep {s s' : State P V} (hc : RCore M T s) (hc' : RCore M T s')
    (hed : EntryDeadline M s) (heb : EntryBound M T s) (hn : Next M T s s') :
    EntryBound M T s' := by
  have ht := hc.1
  have ht' := hc'.1
  intro r hg he' q hq hne
  by_cases he : EnteredIn M s r
  · rw [(firstStable M T ht ht' hn he).2]
    by_cases hsame : s'.enteredAt q r = s.enteredAt q r
    · rw [hsame] at hne ⊢; exact heb r hg he q hq hne
    · obtain ⟨-, hnow, -, hlt⟩ := (qFrame M T ht hn q).1 r hsame
      rw [hnow]
      exact catchUpRound M T hc hed hg he hq hlt
  · obtain ⟨hnt, hF⟩ := firstNew M T ht hn he he'
    have h1 : s.enteredAt q r = OFF := by
      by_cases h : s.enteredAt q r = OFF
      · exact h
      · exact absurd ⟨q, hq, h⟩ he
    have h2 : s'.enteredAt q r ≠ s.enteredAt q r := by rw [h1]; exact hne
    obtain ⟨-, hnow, -, -⟩ := (qFrame M T ht hn q).1 r h2
    rw [hF, hnow]
    omega

theorem proposeByStep {s s' : State P V} (hc : RCore M T s) (hc' : RCore M T s')
    (hed : EntryDeadline M s) (heb : EntryBound M T s) (hpb : ProposeBy M T s)
    (hn : Next M T s s') : ProposeBy M T s' := by
  have ht := hc.1
  have ht' := hc'.1
  intro r hg he' hnp'
  have hnp : NoProposal M s r := fun v vr hm => hnp' v vr ((nextFrame M T hn).sent_sub hm)
  have hTc := hg.2.2.1
  by_cases he : EnteredIn M s r
  · have hF := (firstStable M T ht ht' hn he).2
    rw [hF]
    have hold := hpb r hg he hnp
    rcases now_next M T hn with hnow | ⟨hnow, htick, -⟩
    · rw [hnow]; exact hold
    · rw [hnow]
      push_cast
      by_cases heq : (s.now : Int) = First M s r + T.Delta + 1 + T.TimeoutPrecommit r
      · exfalso
        have hd := T.deltaPos
        have hcor := hg.2.1
        have hall : ∀ q, M.Correct q → r ≤ s.round q := by
          intro q hq
          by_cases hlt : s.round q < r
          · have := catchUpRound M T hc hed hg he hq hlt
            omega
          · omega
        have hp1 := (noHighEarly M T hc hed hpb hg hnp).2 _ hcor
        have hp2 : s.round (M.proposer r) = r := by have := hall _ hcor; omega
        have hnprop := notProposedOfTermInv M T ht hcor hnp
        have hcc := htick.2.1 (M.proposer r) hcor
        have hwt : (s.now : Int) < s.waitTimer (M.proposer r) := by
          by_cases h : (s.now : Int) < s.waitTimer (M.proposer r)
          · exact h
          · exfalso
            apply hcc
            refine Or.inl ⟨by rw [hp2]; exact hnprop, by rw [hp2], ?_⟩
            rw [hp2]
            have hr0 : r ≠ 0 := by have := hg.1; omega
            exact Or.inr (Or.inr (by omega))
        have hne : s.waitTimer (M.proposer r) ≠ OFF := by unfold OFF; omega
        have hex := ht.waitTimerExact _ hcor hne
        rw [hp2] at hex
        have hen : s.enteredAt (M.proposer r) r ≠ OFF := by
          have := (ht.entryHistory _ hcor).1
          rwa [hp2] at this
        have := heb r hg he _ hcor hen
        omega
      · omega
  · obtain ⟨hnt, hF⟩ := firstNew M T ht hn he he'
    rw [hnt, hF]
    omega

theorem waitLearnedStep {s s' : State P V} (hc : RCore M T s) (hc' : RCore M T s')
    (hwl : WaitLearned M T s) (hn : Next M T s s') : WaitLearned M T s' := by
  have ht := hc.1
  have ht' := hc'.1
  intro r hg he' hr' hnp'
  have hcor : M.Correct (M.proposer r) := hg.2.1
  have hnp : NoProposal M s r := fun v vr hm => hnp' v vr ((nextFrame M T hn).sent_sub hm)
  have hnprop := notProposedOfTermInv M T ht hcor hnp
  have hTc := hg.2.2.1
  have hd := T.deltaPos
  have hqf := qFrame M T ht hn (M.proposer r)
  by_cases hr : s.round (M.proposer r) = r
  · have he : EnteredIn M s r :=
      ⟨M.proposer r, hcor, by have := (ht.entryHistory _ hcor).1; rwa [hr] at this⟩
    have hfs := (firstStable M T ht ht' hn he).2
    have hfacts := firstFacts M T ht he
    have hen : s.enteredAt (M.proposer r) r ≠ OFF := by
      have := (ht.entryHistory _ hcor).1; rwa [hr] at this
    obtain ⟨hwne, hwl2⟩ := hwl r hg he hr hnp
    have hex := ht.waitTimerExact _ hcor hwne
    rw [hr] at hex
    have hmin := hfacts.2.2.1 _ hcor hen
    have hgst : (T.GST : Int) < r := by have := hg.1; omega
    rcases now_next M T hn with hnow | ⟨hnow, htick, hs⟩
    · have hf := nextFrame M T hn
      have hwt : s'.waitTimer (M.proposer r) = s.waitTimer (M.proposer r) := by
        by_cases h : s'.waitTimer (M.proposer r) = s.waitTimer (M.proposer r)
        · exact h
        · exfalso
          rcases hqf.2.2.2.1 h with h1 | ⟨v, vr, hm⟩
          · exact h1 (by rw [hr', hr])
          · rw [hr] at hm
            exact hnp' v vr (ht'.rcvdInSent _ hcor hm)
      refine ⟨by rw [hwt]; exact hwne, fun hge => ?_⟩
      rw [hwt, hnow] at hge
      have hold := hwl2 hge
      rw [hfs]
      have hvv : (s.valid (M.proposer r)).round ≤ (s'.valid (M.proposer r)).round := by
        by_cases h : s'.valid (M.proposer r) = s.valid (M.proposer r)
        · rw [h]; exact Int.le_refl _
        · obtain ⟨v, -, -, hle, -⟩ := hqf.2.2.2.2 h
          exact hle
      rcases hold with h1 | h1
      · exact Or.inl (by omega)
      · refine Or.inr (qbMono M ?_ hvv h1)
        intro m hm
        refine ⟨?_, ?_⟩
        · by_cases hms : m ∈ s.sent
          · exact hms
          · exfalso
            have := hf.sentTime_new m hm.1 hms
            have := hm.2
            omega
        · have hms : m ∈ s.sent := by
            by_cases hms : m ∈ s.sent
            · exact hms
            · exfalso
              have := hf.sentTime_new m hm.1 hms
              have := hm.2
              omega
          rw [← hf.sentTime_old m hms]
          exact hm.2
    · obtain ⟨e_round, -, e_valid, -, e_sent, -, e_st, -, -, e_wt, -, e_en⟩ := tick_eqs M T hs
      have hF : First M s' r = First M s r := first_congr M e_en r
      rw [e_wt, e_valid, e_sent, e_st, hF, hnow]
      refine ⟨hwne, fun hge => ?_⟩
      by_cases hge0 : (s.now : Int) ≥ s.waitTimer (M.proposer r)
      · exact hwl2 hge0
      · have heq : s.waitTimer (M.proposer r) = (s.now : Int) + 1 := by
          push_cast at hge; omega
        have hcc := htick.2.1 _ hcor
        by_cases hv : (s.valid (M.proposer r)).round ≥ (r : Int) - 1
        · exact Or.inl hv
        · refine Or.inr (fun rr vv hrr hsm => ?_)
          by_cases hle : (rr : Int) ≤ (s.valid (M.proposer r)).round
          · exact hle
          · exfalso
            have hsub : SentBy s.sent s.sentTime (First M s r + T.Delta + 1) ⊆ s.rcvd (M.proposer r) := by
              intro m hm
              have h1 := deadlineLE T (s := s) (m := m) (t := First M s r + T.Delta + 1) hm.2
                (by omega)
              exact tickDelivered M T htick hcor hm.1 (by omega)
            apply hcc
            refine Or.inr (Or.inl ⟨by rw [hr], ?_, ?_, by omega, by omega, rr, vv, ?_, by omega,
              M.smallIn_mono hsub hsm⟩)
            · rw [hr]; omega
            · rw [hr]; exact hnprop
            · rw [hr]; exact hrr
  · rcases now_next M T hn with hnow | ⟨hnow, htick, hs⟩
    · have hne : s'.round (M.proposer r) ≠ s.round (M.proposer r) := by
        rw [hr']; exact fun h => hr h.symm
      obtain ⟨r0, hr0, -, -, -, -, hw⟩ := hqf.2.1 hne
      have hr0' : r0 + 1 = r := by omega
      subst hr0'
      have hw := hw rfl
      have := tc_pos T (r0 + 1)
      refine ⟨by rw [hw]; unfold OFF; omega, fun hge => ?_⟩
      rw [hw, hnow] at hge
      omega
    · exfalso
      obtain ⟨e_round, -⟩ := tick_eqs M T hs
      apply hr
      rw [← e_round]
      exact hr'

/-- A message of `sent'` that is early in `sent'` is in `sent`, when the clock is late. -/
theorem sentBy_sub {s s' : State P V} (hn : Next M T s s') {x : Int}
    (hnow : x < (s.now : Int)) : SentBy s'.sent s'.sentTime x ⊆ SentBy s.sent s.sentTime x := by
  have hf := nextFrame M T hn
  have key : ∀ m, m ∈ SentBy s'.sent s'.sentTime x → m ∈ s.sent := by
    intro m hm
    by_cases hms : m ∈ s.sent
    · exact hms
    · exfalso
      have := hf.sentTime_new m hm.1 hms
      have := hm.2
      omega
  intro m hm
  have hms := key m hm
  refine ⟨hms, ?_⟩
  rw [← hf.sentTime_old m hms]
  exact hm.2

theorem proposalFactsStep {s s' : State P V} (hc : RCore M T s) (hc' : RCore M T s')
    (hed : EntryDeadline M s) (hwl : WaitLearned M T s) (hpb : ProposeBy M T s) (hpf : ProposalFacts M T s)
    (hn : Next M T s s') : ProposalFacts M T s' := by
  have ht := hc.1
  have ht' := hc'.1
  intro r hg he' v vr hmp'
  dsimp only
  have hf := nextFrame M T hn
  have hcor : M.Correct (M.proposer r) := hg.2.1
  have hTc := hg.2.2.1
  have hd := T.deltaPos
  by_cases hmp : Spec.ProposalFromProposer M r v vr ∈ s.sent
  · have he := hasPropEntered M T ht hcor hmp
    have hF := (firstStable M T ht ht' hn he).2
    have hst := hf.sentTime_old _ hmp
    have hbound := ht.sentTimeBounded _ hmp
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hpf r hg he v vr hmp
    rw [hF, hst]
    have hq : QuorumsBelow M s'.sent s'.sentTime (First M s r + T.Delta + 1) r vr := by
      rcases h4 with h | h
      · exact qbHigh M h
      · exact qbMono M (sentBy_sub M T hn (by omega)) (Int.le_refl _) h5
    refine ⟨h1, h2, h3, h4, hq, fun hv0 => ?_, h7⟩
    refine M.smallIn_mono ?_ (h6 hv0)
    intro m hm
    have hms := ht.rcvdInSent _ hcor hm.1
    refine ⟨hf.rcvd_sub _ hm.1, ?_⟩
    rw [hf.sentTime_old m hms]
    exact hm.2
  · obtain ⟨hen, hs, hrp, hvr, hnp⟩ := newProposalFirst M T ht hn hcor hmp' hmp
    have hnow := hf.sentTime_new _ hmp' hmp
    have he : EnteredIn M s r :=
      ⟨M.proposer r, hcor, by have := (ht.entryHistory _ hcor).1; rwa [hrp] at this⟩
    have hF := (firstStable M T ht ht' hn he).2
    have hfacts := firstFacts M T ht he
    have hen0 : s.enteredAt (M.proposer r) r ≠ OFF := by
      have := (ht.entryHistory _ hcor).1; rwa [hrp] at this
    have hnowle := (ht.entryHistory (M.proposer r) hcor).2 r |>.1 hen0
    have hmin := hfacts.2.2.1 _ hcor hen0
    have hpb1 := hpb r hg he hnp
    obtain ⟨hen1, hen2, hen3, hen4, hen5, hen6⟩ := hen
    obtain ⟨hvt1, hvt2⟩ := ht.validValueType _ hcor
    have hlocal := ht.tLocalTypeOK.1 _ hcor
    have hvalid_lt : (s.valid (M.proposer r)).round < r := by
      by_cases h : (r : Int) ≤ (s.valid (M.proposer r)).round
      · exfalso
        have hq := ht.validRcvdQuorum _ hcor (by omega)
        obtain ⟨mc, hmc, hmcm⟩ := smallIn_correct M hq
        have := (noHighEarly M T hc hed hpb hg hnp).1 mc _ _ hmc (ht.rcvdInSent _ hcor hmcm)
        omega
      · omega
    rw [hF, hnow]
    subst hvr
    have hqb : (s.valid (M.proposer r)).round ≥ (r : Int) - 1
        ∨ ((s.now : Int) > First M s r + T.Delta + 1
          ∧ QuorumsBelow M s.sent s.sentTime (First M s r + T.Delta + 1) r
              (s.valid (M.proposer r)).round) := by
      by_cases h : (s.valid (M.proposer r)).round ≥ (r : Int) - 1
      · exact Or.inl h
      · right
        have hge : (s.now : Int) ≥ s.waitTimer (M.proposer r) := by
          rcases hen4 with h0 | h1 | h2
          · exfalso; rw [hrp] at h0; have := hg.1; omega
          · rw [hrp] at h1; omega
          · exact h2
        obtain ⟨hwne, hwl2⟩ := hwl r hg he hrp hnp
        have hex := ht.waitTimerExact _ hcor hwne
        rw [hrp] at hex
        rcases hwl2 hge with h1 | h2
        · omega
        · exact ⟨by omega, h2⟩
    refine ⟨by omega, by omega, hvalid_lt, ?_, ?_, ?_, ?_⟩
    · rcases hqb with h | h
      · exact Or.inl h
      · exact Or.inr h.1
    · rcases hqb with h | h
      · exact qbHigh M h
      · exact qbMono M (sentBy_sub M T hn h.1) (Int.le_refl _) h.2
    · intro hv0
      have hq := ht.validRcvdQuorum _ hcor hv0
      cases hval : (s.valid (M.proposer r)).value with
      | none => exact absurd hval (hvt1 hv0)
      | some w =>
        rw [hval] at hq
        have hw : v = w := hen6 w hval
        subst hw
        refine M.smallIn_mono ?_ hq
        intro m hm
        have hms := ht.rcvdInSent _ hcor hm
        refine ⟨hf.rcvd_sub _ hm, ?_⟩
        rw [hf.sentTime_old m hms]
        exact_mod_cast ht.sentTimeBounded _ hms
    · intro hv1
      exact hen5 (hvt2 hv1)

/-- The messages that a correct process received by the time `t` stay in its
received set. -/
theorem sentBy_rcvd_mono {s s' : State P V} (ht : TermInv M T s) (hn : Next M T s s') {q : P}
    (hq : M.Correct q) (t : Int) :
    SentBy (s.rcvd q) s.sentTime t ⊆ SentBy (s'.rcvd q) s'.sentTime t := by
  have hf := nextFrame M T hn
  intro m hm
  refine ⟨hf.rcvd_sub _ hm.1, ?_⟩
  rw [hf.sentTime_old m (ht.rcvdInSent q hq hm.1)]
  exact hm.2

theorem validEarlyStep {s s' : State P V} (hc : RCore M T s) (hc' : RCore M T s')
    (hed : EntryDeadline M s) (hve : ValidEarly M T s) (hn : Next M T s s') :
    ValidEarly M T s' := by
  have ht := hc.1
  have ht' := hc'.1
  intro r hg he' q hq hpre h0 hlt
  have hq1 := ht'.validRcvdQuorum q hq h0
  by_cases hnow : (s'.now : Int) ≤ First M s' r + T.Delta + 1
  · refine M.smallIn_mono ?_ hq1
    intro m hm
    exact ⟨hm, by have := ht'.sentTimeBounded m (ht'.rcvdInSent q hq hm); omega⟩
  · have hd := T.deltaPos
    rcases now_next M T hn with hnn | ⟨hnn, htick, hs⟩
    · have hf := nextFrame M T hn
      have he : EnteredIn M s r := by
        by_cases he : EnteredIn M s r
        · exact he
        · exfalso
          obtain ⟨-, hF⟩ := firstNew M T ht hn he he'
          omega
      have hF := (firstStable M T ht ht' hn he).2
      have hr1 : r ≤ s.round q := by
        by_cases h : s.round q < r
        · exfalso
          have := catchUpRound M T hc hed hg he hq h
          rw [hF] at hnow
          omega
        · omega
      have hrr := hf.round_ge q
      obtain ⟨hr3, hst3, hqp⟩ : s'.round q = r ∧ s'.step q = .propose ∧ q ≠ M.proposer r := by
        rcases hpre with h | h
        · omega
        · exact h
      have hrq : s.round q = r := by omega
      have hstq := hf.step_same q (by omega) hst3
      have hvv : s'.valid q = s.valid q := by
        by_cases h : s'.valid q = s.valid q
        · exact h
        · exfalso
          obtain ⟨v, -, -, -, -, hcase⟩ := (qFrame M T ht hn q).2.2.2.2 h
          rcases hcase with ⟨-, h1 | h1 | ⟨h1, -⟩⟩ | ⟨h1, h2⟩
          · rw [hst3] at h1; exact absurd h1 (by decide)
          · omega
          · apply hqp; rw [hrq] at h1; exact h1.symm
          · omega
      have hold := hve r hg he q hq (Or.inr ⟨hrq, hstq, hqp⟩) (by rw [← hvv]; exact h0)
        (by rw [← hvv]; exact hlt)
      rw [hvv, hF]
      exact M.smallIn_mono (sentBy_rcvd_mono M T ht hn hq _) hold
    · obtain ⟨e_round, e_step, e_valid, -, -, -, e_st, e_rcvd, -, -, -, e_en⟩ :=
        tick_eqs M T hs
      have he : EnteredIn M s r := by
        obtain ⟨q1, hq1, hne⟩ := he'
        exact ⟨q1, hq1, by rw [e_en] at hne; exact hne⟩
      have hF : First M s' r = First M s r := first_congr M e_en r
      have hpre' : s.round q < r ∨ (s.round q = r ∧ s.step q = .propose ∧ q ≠ M.proposer r) := by
        rw [e_round, e_step] at hpre; exact hpre
      have hold := hve r hg he q hq hpre' (by rw [e_valid] at h0; exact h0)
        (by rw [e_valid] at hlt; exact hlt)
      rw [e_valid, hF, e_rcvd, e_st]
      exact hold

/-- In a good round, a correct process that did not precommit accepts the
proposal (L28 and L36). -/
theorem validCompatibleStep {s s' : State P V} (hc : RCore M T s) (hc' : RCore M T s')
    (hed : EntryDeadline M s) (hpb : ProposeBy M T s) (hwl : WaitLearned M T s)
    (hpf : ProposalFacts M T s) (hve : ValidEarly M T s) (hvc : ValidCompatible M T s)
    (hopv : OnlyProposalValue M T s) (hapb : AllPrecommitBy M T s)
    (hn : Next M T s s') : ValidCompatible M T s' := by
  have ht := hc.1
  have _ht' := hc'.1
  intro r hg he' v vr hmp' q hq hpre
  have hcor : M.Correct (M.proposer r) := hg.2.1
  have hTc := hg.2.2.1
  have hd := T.deltaPos
  rcases now_next M T hn with hnn | ⟨_, _, hs⟩
  · have hf := nextFrame M T hn
    by_cases hmp : Spec.ProposalFromProposer M r v vr ∈ s.sent
    · have he := hasPropEntered M T ht hcor hmp
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hpf r hg he v vr hmp
      have hdue := dueArith M T hg h1 h2
      have hrg := hf.round_ge q
      have hpre_s : s.round q < r ∨ (s.round q = r ∧ s.step q = .propose) := by
        rcases hpre with h | ⟨h, hst⟩
        · omega
        · by_cases heq : s.round q = r
          · exact Or.inr ⟨heq, hf.step_same q (by omega) hst⟩
          · exact Or.inl (by omega)
      by_cases hv : s'.valid q = s.valid q
      · rw [hv]; exact hvc r hg he v vr hmp q hq hpre_s
      · obtain ⟨v', hval', hnn', hge', hsm, hdis⟩ := (qFrame M T ht hn q).2.2.2.2 hv
        obtain ⟨mc, hmcc, hmcm⟩ := smallIn_correct M hsm
        have hmcs := ht.rcvdInSent q hq hmcm
        have hnow : (s.now : Int) < s.sentTime (Spec.ProposalFromProposer M r v vr)
            + T.TimeoutPrecommit r := by
          rcases hpre_s with hlt | ⟨hr, hst⟩
          · have := catchUpRound M T hc hed hg he hq hlt
            omega
          · by_cases hgt : (s.now : Int) > PrecommitDue T (First M s r)
                (s.sentTime (Spec.ProposalFromProposer M r v vr))
            · exfalso
              obtain ⟨x, hx, -⟩ := hapb r hg he v vr hmp hgt q hq
              exact ht.proposeStepFresh q x hq hst (by rw [hr]; exact hx)
            · omega
        have hnh := noHighLate M T hc hed hpf hg he hmp hnow
        by_cases hgt : (r : Int) < (s'.valid q).round
        · exfalso
          have := hnh.2 mc _ _ hmcc hmcs
          omega
        · by_cases heq : (s'.valid q).round = r
          · right
            have e : (s'.valid q).round.toNat = r := by omega
            rw [e] at hmcs
            have := hopv r hg he v vr hmp mc _ hmcc hmcs
            rw [hval']
            exact this
          · left
            have hrq : s.round q < r := by
              rcases hpre_s with hlt | ⟨hr, hst⟩
              · exact hlt
              · exfalso
                rcases hdis with ⟨hrr, hdd⟩ | ⟨-, hge2⟩
                · have hst' : s'.step q = .propose := by
                    rcases hpre with h | ⟨-, h⟩
                    · omega
                    · exact h
                  rcases hdd with h | h | ⟨hprop, hnp⟩
                  · rw [hst'] at h; exact nomatch h
                  · omega
                  · rw [hr] at hprop hnp
                    have hrc : Msg.proposal (M.proposer r) r v vr ∈ s.rcvd q :=
                      ht.ownSentRcvd q _ hq hmp (by show M.proposer r = q; exact hprop)
                    rw [hprop] at hrc
                    exact hnp ⟨v, vr, hrc⟩
                · omega

            have hnowle := catchUpRound M T hc hed hg he hq hrq
            have hsm2 : M.SmallIn (SentBy s.sent s.sentTime (First M s r + T.Delta + 1))
                (s'.valid q).round.toNat (some v') := by
              refine M.smallIn_mono ?_ hsm
              intro m hm
              have hms := ht.rcvdInSent q hq hm
              exact ⟨hms, by have := ht.sentTimeBounded m hms; omega⟩
            have := h5 (s'.valid q).round.toNat v' (by omega) hsm2
            omega
    · obtain ⟨hen, hs2, hrp, hvr, hnp⟩ := newProposalFirst M T ht hn hcor hmp' hmp
      have e : s'.round = s.round ∧ s'.step = s.step ∧ s'.valid = s.valid := by
        subst hs2; exact ⟨rfl, rfl, rfl⟩
      rw [e.2.2]
      have hpre_s : s.round q < r ∨ (s.round q = r ∧ s.step q = .propose) := by
        rw [e.1, e.2.1] at hpre; exact hpre
      have he : EnteredIn M s r :=
        ⟨M.proposer r, hcor, by have := (ht.entryHistory _ hcor).1; rwa [hrp] at this⟩
      obtain ⟨hen1, hen2, hen3, hen4, hen5, hen6⟩ := hen
      subst hvr
      have hlq := ht.tLocalTypeOK.1 q hq
      have hlp := ht.tLocalTypeOK.1 _ hcor
      by_cases hqp : q = M.proposer r
      · subst hqp; left; exact Int.le_refl _
      · by_cases hneg : (s.valid q).round < 0
        · left; omega
        · by_cases hhigh : (r : Int) ≤ (s.valid q).round
          · exfalso
            have hq1 := ht.validRcvdQuorum q hq (by omega)
            obtain ⟨mc, hmc, hmcm⟩ := smallIn_correct M hq1
            have := (noHighEarly M T hc hed hpb hg hnp).1 mc _ _ hmc (ht.rcvdInSent q hq hmcm)
            omega
          · have hpre2 : s.round q < r
                ∨ (s.round q = r ∧ s.step q = .propose ∧ q ≠ M.proposer r) := by
              rcases hpre_s with h | ⟨h1, h2⟩
              · exact Or.inl h
              · exact Or.inr ⟨h1, h2, hqp⟩
            have hq1 := hve r hg he q hq hpre2 (by omega) (by omega)
            by_cases hvp : (s.valid (M.proposer r)).round ≥ (r : Int) - 1
            · left; omega
            · left
              have hge : (s.now : Int) ≥ s.waitTimer (M.proposer r) := by
                rcases hen4 with h0 | h1 | h2
                · exfalso; rw [hrp] at h0; have := hg.1; omega
                · rw [hrp] at h1; omega
                · exact h2
              obtain ⟨-, hwl2⟩ := hwl r hg he hrp hnp
              have hqb : QuorumsBelow M s.sent s.sentTime (First M s r + T.Delta + 1) r
                  (s.valid (M.proposer r)).round := by
                rcases hwl2 hge with h1 | h2
                · omega
                · exact h2
              obtain ⟨hvt1, -⟩ := ht.validValueType q hq
              cases hval : (s.valid q).value with
              | none => exact absurd hval (hvt1 (by omega))
              | some w =>
                rw [hval] at hq1
                have hq2 : M.SmallIn (SentBy s.sent s.sentTime (First M s r + T.Delta + 1))
                    (s.valid q).round.toNat (some w) := by
                  refine M.smallIn_mono ?_ hq1
                  intro m hm
                  exact ⟨ht.rcvdInSent q hq hm.1, hm.2⟩
                have := hqb _ _ (by omega) hq2
                omega
  · obtain ⟨e_round, e_step, e_valid, -, e_sent, -, -, -, -, -, -, e_en⟩ := tick_eqs M T hs
    have he : EnteredIn M s r := by
      obtain ⟨q1, hq1, hne⟩ := he'
      exact ⟨q1, hq1, by rw [e_en] at hne; exact hne⟩
    have hmp : Spec.ProposalFromProposer M r v vr ∈ s.sent := by
      rw [e_sent] at hmp'; exact hmp'
    have := hvc r hg he v vr hmp q hq (by rw [e_round, e_step] at hpre; exact hpre)
    rw [e_valid]; exact this

/-- In a good round, each correct precommit is for the proposed value
(L20, L28 and L44). -/
theorem onlyProposalValueStep {s s' : State P V} (hc : RCore M T s) (hc' : RCore M T s')
    (hed : EntryDeadline M s) (hpb : ProposeBy M T s) (hpf : ProposalFacts M T s)
    (hvc : ValidCompatible M T s) (hopv : OnlyProposalValue M T s)
    (hapb : AllPrecommitBy M T s) (hn : Next M T s s') : OnlyProposalValue M T s' := by
  have ht := hc.1
  have hcl := hc.2.1
  have _ht' := hc'.1
  intro r hg he' v vr hmp' q x hq hm'
  have hcor : M.Correct (M.proposer r) := hg.2.1
  have hd := T.deltaPos
  rcases now_next M T hn with _ | ⟨_, _, hs⟩
  · by_cases hmp : Spec.ProposalFromProposer M r v vr ∈ s.sent
    · have he := hasPropEntered M T ht hcor hmp
      by_cases hm : Msg.precommit q r x ∈ s.sent
      · exact hopv r hg he v vr hmp q x hq hm
      · obtain ⟨hrr, hst, hcases⟩ := newPrecommit M T hn hq hm' hm
        have hrq : s.round q = r := hrr.symm
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hpf r hg he v vr hmp
        have hv3 := hvc r hg he v vr hmp q hq (Or.inr ⟨hrq, hst⟩)
        have hlq := ht.tLocalTypeOK.1 q hq
        rcases hcases with ⟨v1, hm1, hx⟩ | ⟨v1, vr1, hm1, -, -, hx⟩ | ⟨hne, hge, hx⟩
        · have hm1s := ht.rcvdInSent q hq hm1
          obtain ⟨rfl, rfl⟩ := hcl.proposalUnique (M.proposer r) r v1 (-1) v vr hcor hm1s hmp
          have hval := h7 rfl
          have hcond : M.validate v1 ∧ ((s.valid q).round = -1 ∨ (s.valid q).value = some v1) := by
            refine ⟨hval, ?_⟩
            rcases hv3 with h | h
            · left; omega
            · exact Or.inr h
          rw [hx]
          simp only [Spec.freshPayload, hcond, and_self, ↓reduceIte]
        · have hm1s := ht.rcvdInSent q hq hm1
          obtain ⟨rfl, rfl⟩ := hcl.proposalUnique (M.proposer r) r v1 (vr1 : Int) v vr hcor hm1s hmp
          have hacc : Spec.ReAccepts s.toState q v1 vr1 := hv3
          rw [hx]
          simp only [hacc, ↓reduceIte]
        · exfalso
          obtain ⟨-, hexact⟩ := ht.proposeTimerExact q hq hne
          rw [hrq] at hexact
          have hen0 : s.enteredAt q r ≠ OFF := by
            have := (ht.entryHistory q hq).1; rwa [hrq] at this
          have hff := firstFacts M T ht he
          have hmin := hff.2.2.1 q hq hen0
          have hdue := dueArith M T hg h1 h2
          have hgt : (s.now : Int) > PrecommitDue T (First M s r)
              (s.sentTime (Spec.ProposalFromProposer M r v vr)) := by omega
          obtain ⟨x2, hx2, -⟩ := hapb r hg he v vr hmp hgt q hq
          exact ht.proposeStepFresh q x2 hq hst (by rw [hrq]; exact hx2)
    · obtain ⟨_, hs2, _, _, hnp⟩ := newProposalFirst M T ht hn hcor hmp' hmp
      have hm : Msg.precommit q r x ∈ s.sent := by
        subst hs2
        simp only [effect, broadcast] at hm'
        rcases hm' with h | h
        · exact h
        · have h := (show _ = _ from h); simp at h
      have := (noHighEarly M T hc hed hpb hg hnp).1 q r x hq hm
      omega
  · obtain ⟨-, -, -, -, e_sent, -, -, -, -, -, -, e_en⟩ := tick_eqs M T hs
    have he : EnteredIn M s r := by
      obtain ⟨q1, hq1, hne⟩ := he'
      exact ⟨q1, hq1, by rw [e_en] at hne; exact hne⟩
    rw [e_sent] at hmp' hm'
    exact hopv r hg he v vr hmp' q x hq hm'

/-- In a good round, each correct process precommits by `PrecommitDue`. -/
theorem allPrecommitByStep {s s' : State P V} (hc : RCore M T s) (hc' : RCore M T s')
    (hed : EntryDeadline M s) (hpf : ProposalFacts M T s) (hapb : AllPrecommitBy M T s)
    (hn : Next M T s s') : AllPrecommitBy M T s' := by
  have ht := hc.1
  have _ht' := hc'.1
  intro r hg he' v vr hmp'
  dsimp only
  intro hgt' q hq
  have hcor : M.Correct (M.proposer r) := hg.2.1
  have hd := T.deltaPos
  rcases now_next M T hn with hnn | ⟨hnn, htick, hs⟩
  · have hf := nextFrame M T hn
    by_cases hmp : Spec.ProposalFromProposer M r v vr ∈ s.sent
    · have he := hasPropEntered M T ht hcor hmp
      have hF := (firstStable M T ht _ht' hn he).2
      have hst := hf.sentTime_old _ hmp
      rw [hnn, hF, hst] at hgt'
      rw [hF, hst]
      obtain ⟨x, hx, hxt⟩ := hapb r hg he v vr hmp hgt' q hq
      exact ⟨x, hf.sent_sub hx, by rw [hf.sentTime_old _ hx]; exact hxt⟩
    · have hnow := hf.sentTime_new _ hmp' hmp
      exfalso
      rw [hnow, hnn] at hgt'
      unfold PrecommitDue at hgt'
      omega
  · obtain ⟨e_round, e_step, -, -, e_sent, -, e_st, e_rcvd, -, -, -, e_en⟩ := tick_eqs M T hs
    have he : EnteredIn M s r := by
      obtain ⟨q1, hq1, hne⟩ := he'
      exact ⟨q1, hq1, by rw [e_en] at hne; exact hne⟩
    have hmp : Spec.ProposalFromProposer M r v vr ∈ s.sent := by
      rw [e_sent] at hmp'; exact hmp'
    have hF : First M s' r = First M s r := first_congr M e_en r
    rw [e_st, hF] at hgt'
    rw [e_st, hF, e_sent]
    rw [hnn] at hgt'
    by_cases hgt : (s.now : Int) > PrecommitDue T (First M s r)
        (s.sentTime (Spec.ProposalFromProposer M r v vr))
    · obtain ⟨x, hx, hxt⟩ := hapb r hg he v vr hmp hgt q hq
      exact ⟨x, hx, hxt⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hpf r hg he v vr hmp
      have hdue := dueArith M T hg h1 h2
      have hff := firstFacts M T ht he
      have hnd : (s.now : Int) = PrecommitDue T (First M s r)
          (s.sentTime (Spec.ProposalFromProposer M r v vr)) := by omega
      suffices hsuff : ∃ x, Msg.precommit q r x ∈ s.sent by
        obtain ⟨x, hx⟩ := hsuff
        refine ⟨x, hx, ?_⟩
        have := ht.sentTimeBounded _ hx
        omega
      have hq1 : r ≤ s.round q := by
        by_cases hlt : s.round q < r
        · have := catchUpRound M T hc hed hg he hq hlt
          omega
        · omega
      have hnow : (s.now : Int) < s.sentTime (Spec.ProposalFromProposer M r v vr)
          + T.TimeoutPrecommit r := by omega
      have hq2 := (noHighLate M T hc hed hpf hg he hmp hnow).1 q hq
      have hrq : s.round q = r := by omega
      have hnc := htick.2.1 q hq
      cases hstq : s.step q with
      | precommit =>
        obtain ⟨x, hx⟩ := ht.precommitStepSent q hq hstq
        exact ⟨x, by rw [hrq] at hx; exact hx⟩
      | propose =>
        exfalso
        have hgst : (T.GST : Int) ≤ s.sentTime (Spec.ProposalFromProposer M r v vr) := by
          have := hg.1; have := hff.2.2.2.2; omega
        have hdelivered : ∀ m, m ∈ s.sent → (s.sentTime m : Int)
            ≤ s.sentTime (Spec.ProposalFromProposer M r v vr) → m ∈ s.rcvd q := by
          intro m hm hmt
          have := deadlineLE T hmt hgst
          exact tickDelivered M T htick hq hm (by omega)
        have hmpq : Spec.ProposalFromProposer M r v vr ∈ s.rcvd q :=
          hdelivered _ hmp (Int.le_refl _)
        apply hnc
        by_cases hv : vr = -1
        · subst hv
          refine Or.inr (Or.inr (Or.inl ⟨hstq, v, ?_⟩))
          rw [hrq]; exact hmpq
        · have hwf : -1 ≤ vr := ht.sentFieldTypes _ hmp
          have hv0 : 0 ≤ vr := by omega
          have hsm := h6 hv0
          have hsub : SentBy (s.rcvd (M.proposer r)) s.sentTime
              (s.sentTime (Spec.ProposalFromProposer M r v vr)) ⊆ s.rcvd q := by
            intro m hm
            exact hdelivered m (ht.rcvdInSent _ hcor hm.1) hm.2
          have hsm2 := M.smallIn_mono hsub hsm
          have e : ((vr.toNat : Nat) : Int) = vr := by omega
          have hmr : Spec.ProposalFromProposer M (s.round q) v ((vr.toNat : Nat) : Int)
              ∈ s.rcvd q := by
            rw [hrq, e]; exact hmpq
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hstq, v, vr.toNat, hmr, by omega, hsm2⟩)))

/-- In a good round with a proposal, the clock is at most `Delta` after
`PrecommitDue` (L36). -/
theorem decideByStep {s s' : State P V} (hc : RCore M T s) (hc' : RCore M T s')
    (hpf : ProposalFacts M T s) (hopv : OnlyProposalValue M T s) (hapb : AllPrecommitBy M T s)
    (hpfe : PrecommitFreshEarly M s) (hdb : DecideBy M T s)
    (hn : Next M T s s') : DecideBy M T s' := by
  have ht := hc.1
  have hnd := hc.2.2.2
  have _ht' := hc'.1
  intro r hg he' v vr hmp'
  have hcor : M.Correct (M.proposer r) := hg.2.1
  have hd := T.deltaPos
  rcases now_next M T hn with hnn | ⟨hnn, htick, hs⟩
  · have hf := nextFrame M T hn
    by_cases hmp : Spec.ProposalFromProposer M r v vr ∈ s.sent
    · have he := hasPropEntered M T ht hcor hmp
      have hF := (firstStable M T ht _ht' hn he).2
      rw [hnn, hF, hf.sentTime_old _ hmp]
      exact hdb r hg he v vr hmp
    · have hnow := hf.sentTime_new _ hmp' hmp
      rw [hnow, hnn]
      unfold PrecommitDue
      omega
  · obtain ⟨-, -, -, -, e_sent, -, e_st, e_rcvd, -, -, -, e_en⟩ := tick_eqs M T hs
    have he : EnteredIn M s r := by
      obtain ⟨q1, hq1, hne⟩ := he'
      exact ⟨q1, hq1, by rw [e_en] at hne; exact hne⟩
    have hmp : Spec.ProposalFromProposer M r v vr ∈ s.sent := by
      rw [e_sent] at hmp'; exact hmp'
    have hF : First M s' r = First M s r := first_congr M e_en r
    rw [hnn, e_st, hF]
    have hbd := hdb r hg he v vr hmp
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hpf r hg he v vr hmp
    have hdue := dueArith M T hg h1 h2
    have hff := firstFacts M T ht he
    obtain ⟨X, hX⟩ : ∃ X, X = PrecommitDue T (First M s r)
        (s.sentTime (Spec.ProposalFromProposer M r v vr)) := ⟨_, rfl⟩
    rw [← hX] at hbd hdue ⊢
    by_cases hlt : (s.now : Int) < X + T.Delta
    · omega
    · exfalso
      have hnow : (s.now : Int) = X + T.Delta := by omega
      obtain ⟨hfc, -, hfe⟩ := M.processesFacts
      obtain ⟨q0, hq0⟩ : ∃ q0, M.Correct q0 :=
        M.exists_of_card_pos (S := M.Correct) (by
          have := M.resilience; unfold Model.n at *; omega)
      have hall : ∀ q, M.Correct q → ∃ x, Msg.precommit q r x ∈ s.sent
          ∧ (s.sentTime (Msg.precommit q r x) : Int) ≤ X := by
        intro q hq
        obtain ⟨x, hx, hxt⟩ := hapb r hg he v vr hmp (by omega) q hq
        exact ⟨x, hx, by omega⟩
      have hgst : (T.GST : Int) ≤ X := by
        have := hg.1; have := hff.2.2.2.2; omega
      have hdel : ∀ m, m ∈ s.sent → (s.sentTime m : Int) ≤ X → m ∈ s.rcvd q0 := by
        intro m hm hmt
        have := deadlineLE T hmt hgst
        exact tickDelivered M T htick hq0 hm (by omega)
      have hval : ∀ q x, M.Correct q → Msg.precommit q r x ∈ s.sent → x = some v :=
        fun q x hq hm => hopv r hg he v vr hmp q x hq hm
      have hlarge : M.LargeIn (s.rcvd q0) r (some v) := by
        have hsub := M.card_mono (S := M.Correct)
          (T := Model.SendersIn (s.rcvd q0) r (some v)) (fun q hq => by
            obtain ⟨x, hx, hxt⟩ := hall q hq
            have := hdel _ hx hxt
            rw [hval q x hq hx] at this
            exact this)
        unfold Model.LargeIn
        omega
      obtain ⟨x0, hx0, hxt0⟩ := hall q0 hq0
      have hx0v := hval q0 x0 hq0 hx0
      subst hx0v
      obtain ⟨rr, hmf, hmft⟩ := hpfe q0 r v hq0 hx0
      have hmfr : Spec.ProposalFromProposer M rr v (-1) ∈ s.rcvd q0 :=
        hdel _ hmf (by omega)
      have hnc := htick.2.1 q0 hq0
      apply hnc
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))
      refine ⟨v, ?_, ⟨rr, hmfr⟩, ⟨r, hlarge⟩⟩
      intro h
      rw [hnd q0 hq0] at h
      exact nomatch h

/-- The invariant of a good round holds after a step, while no correct process
decides. -/
theorem withinRoundStep {s s' : State P V} (hc : RCore M T s) (hc' : RCore M T s')
    (hw : WithinRoundInv M T s) (hn : Next M T s s') : WithinRoundInv M T s' where
  entryDeadline := entryDeadlineStep M T hc.1 hw.entryDeadline hn
  precommitFreshEarly := precommitFreshEarlyStep M T hc.1 hw.precommitFreshEarly hn
  entryBound := entryBoundStep M T hc hc' hw.entryDeadline hw.entryBound hn
  proposeBy := proposeByStep M T hc hc' hw.entryDeadline hw.entryBound hw.proposeBy hn
  waitLearned := waitLearnedStep M T hc hc' hw.waitLearned hn
  proposalFacts := proposalFactsStep M T hc hc' hw.entryDeadline hw.waitLearned hw.proposeBy
    hw.proposalFacts hn
  validEarly := validEarlyStep M T hc hc' hw.entryDeadline hw.validEarly hn
  validCompatible := validCompatibleStep M T hc hc' hw.entryDeadline hw.proposeBy
    hw.waitLearned hw.proposalFacts hw.validEarly hw.validCompatible hw.onlyProposalValue
    hw.allPrecommitBy hn
  onlyProposalValue := onlyProposalValueStep M T hc hc' hw.entryDeadline hw.proposeBy
    hw.proposalFacts hw.validCompatible hw.onlyProposalValue hw.allPrecommitBy hn
  allPrecommitBy := allPrecommitByStep M T hc hc' hw.entryDeadline hw.proposalFacts
    hw.allPrecommitBy hn
  decideBy := decideByStep M T hc hc' hw.proposalFacts hw.onlyProposalValue hw.allPrecommitBy
    hw.precommitFreshEarly hw.decideBy hn

end FastTendermintLean.Termination
