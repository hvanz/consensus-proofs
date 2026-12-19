/-
Lemma 5 of the paper (design, Sections 4.2, 5.2 items 3 and 4, and 6.1.1): the effect
of an honest leader. The formal text splits the lemma in two.

* Lemma 5a: let Lₕ be honest. If Lₕ entered h by time t, and t > GST, then each honest
  process entered h+1 by time t+2δ.
* Lemma 5b: let Lₕ be honest. If Lₕ entered h at time t, and t > GST, then by time
  t+3δ the view of each honest process has a finalized blockchain of height h, and its
  block at height h is the block that Lₕ proposed for h.

The proof of Lemma 5a has the two cases of the paper. At the end of the time t+δ,
either some honest process is in an iteration h+1 or later, and Lemma 4 gives the
claim, or each honest process is in h. In the second case, each honest process
checked the proposal of Lₕ, by the guard of `tick`, and it voted for it. At the end of
the time t+2δ, each honest process has a notarization for the block of the proposal.
Thus it could enter h+1, and the guard of `tick` excludes that it is still in h.

The proof of Lemma 5b uses Lemma 5a, and the hypothesis that the entry of Lₕ is
at most δ after each other entry into h. Then no honest timer of h fires by time
t+2δ, so each honest process sends ⟨finalize, h⟩ when it enters h+1. Lemma 3 shows
that the notarized blockchain that a process forwarded when it entered h+1 has the
block of the proposal of Lₕ at height h. Thus this blockchain is the proposal.

The core lemmas hold for t ≥ GST. The core of Lemma 5b is the form that Theorems 3, 4a
and 5 use.
-/
import Liveness.Lemma4

namespace SimplexLean.Liveness

open PartialSync

variable {Process Tx : Type} [DecidableEq Process] [DecidableEq Tx] {T : Timing}
  {C : Config Process} {ρ : Run Process Tx T C}

/-! ## Lemma 5a -/

/-- The core of Lemma 5a, in the snapshot of the time t+2δ. Let Lₕ be honest, let
GST ≤ t, and let Lₕ enter h by time t. Then each honest process entered h+1 by time
t+2δ. -/
theorem lemma5a_snap {h t j2 : Nat} {q : Process} (hL : C.Honest (C.Leader h))
    (hgst : T.gst ≤ t) (hent : ρ.By t (fun s => EnteredBy s (C.Leader h) h t))
    (hs2 : ρ.IsSnap (t + 2 * T.delta) j2) (hq : C.Honest q) :
    EnteredBy (ρ j2) q (h + 1) (t + 2 * T.delta) := by
  -- The snapshot of the time t+δ.
  obtain ⟨j1, hj1, hs1⟩ :=
    ρ.snap_exists (τ := t + T.delta) (i := j2 + 1) (by have := hs2.2; omega)
  have hj12 : j1 ≤ j2 := by omega
  have hm12 := ρ.mono hj12
  have hT1 := ρ.timeInv j1
  have hL1 : EnteredBy (ρ j1) (C.Leader h) h t := Run.enteredBy_of_by hent (by omega) hs1
  by_cases hcase : ∃ q0, C.Honest q0 ∧ h + 1 ≤ (ρ j1).iteration q0
  · -- Case 2 of the paper: an honest process is in iteration h+1 or later.
    obtain ⟨q0, hq0, hit0⟩ := hcase
    obtain ⟨e0, he0⟩ := hT1.entered_ex q0 (h + 1) (by omega) hit0
    have hnow1 := hs1.1
    have hq0' : EnteredBy (ρ j2) q0 (h + 1) (t + T.delta) :=
      EnteredBy.mono hm12
        ⟨e0, he0, by have := (hT1.entered_le q0 (h + 1) e0 he0).2.2; omega⟩
    exact lemma4_snap hq0' (by omega) hs2 hq
  · -- Case 1 of the paper: each honest process is in iteration h.
    have hcase' : ∀ q0, C.Honest q0 → (ρ j1).iteration q0 < h + 1 := by
      intro q0 hq0
      by_cases hh : h + 1 ≤ (ρ j1).iteration q0
      · exact absurd ⟨q0, hq0, hh⟩ hcase
      · omega
    have hr1 := Refinement.PartialSyncToAsync.reachable_toStateNF (ρ.reachable j1)
    have hr2 := Refinement.PartialSyncToAsync.reachable_toStateNF (ρ.reachable j2)
    have hall : ∀ q0, C.Honest q0 → (ρ j1).iteration q0 = h := by
      intro q0 hq0
      obtain ⟨e0, he0, _⟩ := lemma4_snap hL1 (by omega) hs1 hq0
      have := (hT1.entered_le q0 h e0 he0).2.1
      have := hcase' q0 hq0
      omega
    -- The proposal of Lₕ.
    obtain ⟨eL, heL, heLt⟩ := hL1
    obtain ⟨chain0, S0, hm0, hst0⟩ := (ρ.entryInv j1).proposed (C.Leader h) h eL heL rfl hL
    obtain ⟨_, hp1, _, hpp⟩ := Async.propInv_of_reachable hr1 _ _ _ _ hm0
    -- Each honest process voted for the block of this proposal.
    have hvote : ∀ q0, C.Honest q0 →
        Message.vote ⟨q0, h, chain0.getLastD .genesis⟩ ∈ (ρ j1).sent := by
      intro q0 hq0
      have hv0 : Message.propose (C.Leader h) h chain0 S0 ∈ (ρ j1).view q0 :=
        hs1.delivered hq0 hm0 (by omega)
      have hchk : (ρ j1).checkedProposal q0 h = true := by
        cases hc : (ρ j1).checkedProposal q0 h with
        | true => rfl
        | false =>
          exfalso
          have hg := hs1.noCheck hq0 chain0 S0
          rw [hall q0 hq0] at hg
          exact hg ⟨hv0, h, chain0, S0, by omega, Nat.le_of_eq (hall q0 hq0).symm, hc, rfl⟩
      obtain ⟨chain1, S1, hv1, hvt⟩ := Async.checkedInv_of_reachable hr1 q0 h hchk
      have hm1 : Message.propose (C.Leader h) h chain1 S1 ∈ (ρ j1).sent :=
        Async.lemma1_noForgeryNF hr1 hq0 hv1 hL
      obtain ⟨rfl, rfl⟩ := Async.propUnique_of_reachable hr1 hm0 hm1
      exact hvt hpp
    -- At the end of the time t+2δ, each honest process has a notarization for it.
    have hnow1 : (ρ j1).now = t + T.delta := hs1.1
    obtain ⟨Q, hQ, hQh⟩ := Config.exists_honest_quorum C
    have hnotar : ∀ q', C.Honest q' →
        HasNotarization C ((ρ j2).view q') h (chain0.getLastD .genesis) := by
      intro q' hq'
      refine ⟨Q, hQ, fun r hr => ?_⟩
      have hs' := hvote r (hQh r hr)
      refine hs2.delivered hq' (hm12.sent_sub hs') ?_
      rw [hm12.sentTime_eq _ hs']
      have := hT1.sentTime_le _ hs'
      omega
    have hprop : ∀ q', C.Honest q' →
        Message.propose (C.Leader h) h chain0 S0 ∈ (ρ j2).view q' :=
      fun q' hq' => hm12.view_sub q' (hs1.delivered hq' hm0 (by omega))
    have hnc : NotarizedChain C ((ρ j2).view q) chain0 :=
      Async.notarizedChain_of_proposal hr2 hpp (hprop q hq) (hnotar q hq)
    have hT2 := ρ.timeInv j2
    by_cases hit2 : h + 1 ≤ (ρ j2).iteration q
    · obtain ⟨e', he'⟩ := hT2.entered_ex q (h + 1) (by omega) hit2
      exact ⟨e', he', by have := (hT2.entered_le q (h + 1) e' he').2.2; have := hs2.1; omega⟩
    · exfalso
      have hge := hm12.iter_le q
      have := hall q hq
      have hlen := hpp.2.1
      exact hs2.noNext hq chain0 chain0 ⟨hnc, by omega, fun _ => ⟨hnc, by omega⟩⟩

/-- The core of Lemma 5a in the form "by time t+2δ". -/
theorem lemma5a_by {h t : Nat} {q : Process} (hq : C.Honest q) (hL : C.Honest (C.Leader h))
    (hgst : T.gst ≤ t) (hent : ρ.By t (fun s => EnteredBy s (C.Leader h) h t)) :
    ρ.By (t + 2 * T.delta) (fun s => EnteredBy s q (h + 1) (t + 2 * T.delta)) :=
  Run.by_of_snap (fun _ _ hm hs => hs.mono hm) (fun _ hs => lemma5a_snap hL hgst hent hs hq)

/-- Lemma 5a: let Lₕ be honest. If Lₕ entered h by time t, and t > GST, then each honest
process entered h+1 by time t+2δ. -/
theorem lemma5a_nextIteration {h t : Nat} {q : Process} (hq : C.Honest q)
    (hL : C.Honest (C.Leader h)) (hgst : T.gst < t) (hent : ρ.Entered (C.Leader h) h t) :
    ρ.By (t + 2 * T.delta) (fun s => EnteredBy s q (h + 1) (t + 2 * T.delta)) :=
  lemma5a_by hq hL (Nat.le_of_lt hgst) (Run.by_of_entered hent)

/-! ## The entry of the leader is not much later than another entry -/

/-- Let Lₕ enter h at time e, and let an honest process q enter h at time e′. Then
e ≤ e′ + δ, if GST < e or GST ≤ e′. This is Lemma 4 for q and Lₕ. -/
theorem entry_early {h e e' i0 i : Nat} {q : Process} (hL : C.Honest (C.Leader h))
    (h0 : (ρ i0).enteredAt (C.Leader h) h = some e)
    (h1 : (ρ i).enteredAt q h = some e') (hg : T.gst < e ∨ T.gst ≤ e') :
    e ≤ e' + T.delta := by
  by_cases hle : e ≤ e' + T.delta
  · exact hle
  · exfalso
    have hmax : max T.gst (e' + T.delta) < e := by omega
    have hnow := (ρ.timeInv i0).entered_le (C.Leader h) h e h0
    have hb := lemma4_syncIterations (ρ := ρ) (p := q) (q := C.Leader h) hL
      ⟨i, e', h1, Nat.le_refl _⟩ i0 (by omega)
    obtain ⟨e'', he'', hle''⟩ := hb
    rw [h0] at he''
    have := Option.some.inj he''
    omega

/-! ## Lemma 5b -/

/-- The core of Lemma 5b, in the snapshot of the time e+3δ. Let Lₕ be honest, let Lₕ
enter h at time e ≥ GST, and let e ≤ e′ + δ for each entry e′ of an honest process
into h. Then the proposal of Lₕ for h is in the pool, with the send time e, and it is
a finalized blockchain of the view of each honest process. -/
theorem lemma5b_snap {h e j3 : Nat} (hL : C.Honest (C.Leader h)) (hgst : T.gst ≤ e)
    (hent : ∃ i, (ρ i).enteredAt (C.Leader h) h = some e)
    (hearly : ∀ i q e', C.Honest q → (ρ i).enteredAt q h = some e' → e ≤ e' + T.delta)
    (hs3 : ρ.IsSnap (e + 3 * T.delta) j3) :
    ∃ chain S, Message.propose (C.Leader h) h chain S ∈ (ρ j3).sent
      ∧ (ρ j3).sentTime (Message.propose (C.Leader h) h chain S) = e
      ∧ ∀ q, C.Honest q → FinalizedChain C ((ρ j3).view q) chain ∧ chain.length = h + 1 := by
  obtain ⟨i0, hi0⟩ := hent
  have hent_by : ρ.By e (fun s => EnteredBy s (C.Leader h) h e) :=
    Run.by_of_entered ⟨i0, e, hi0, Nat.le_refl _⟩
  -- The snapshot of the time e+2δ.
  obtain ⟨j2, hj2, hs2⟩ :=
    ρ.snap_exists (τ := e + 2 * T.delta) (i := j3 + 1) (by have := hs3.2; omega)
  have hj23 : j2 ≤ j3 := by omega
  have hm23 := ρ.mono hj23
  have hr2 := Refinement.PartialSyncToAsync.reachable_toStateNF (ρ.reachable j2)
  have hr3 := Refinement.PartialSyncToAsync.reachable_toStateNF (ρ.reachable j3)
  have hT2 := ρ.timeInv j2
  -- Lemma 5a: each honest process entered h+1 by the time e+2δ.
  have h5a : ∀ q, C.Honest q → EnteredBy (ρ j2) q (h + 1) (e + 2 * T.delta) :=
    fun q hq => lemma5a_snap hL hgst hent_by hs2 hq
  have hLe : (ρ j2).enteredAt (C.Leader h) h = some e := ρ.entered_snap hi0 (by omega) hs2
  -- The proposal of Lₕ.
  obtain ⟨chain0, S0, hm0, hst0⟩ := (ρ.entryInv j2).proposed (C.Leader h) h e hLe rfl hL
  obtain ⟨_, hp1, _, hpp⟩ := Async.propInv_of_reachable hr2 _ _ _ _ hm0
  -- Each honest process sent ⟨finalize, h⟩ when it entered h+1.
  have hfin : ∀ q, C.Honest q → Message.finalize q h ∈ (ρ j2).sent
      ∧ (ρ j2).sentTime (Message.finalize q h) ≤ e + 2 * T.delta := by
    intro q hq
    obtain ⟨e', he', het'⟩ := h5a q hq
    obtain ⟨e'', he''⟩ := hT2.entered_ex q h hp1
      (by have := (hT2.entered_le q (h + 1) e' he').2.1; omega)
    have hlt : e' < e'' + 3 * T.timerDelta := by
      have := hearly j2 q e'' hq he''
      have := T.deltaLt
      omega
    obtain ⟨hmem, hst⟩ := (ρ.entryInv j2).finalized q h e'' e' he'' he' hlt
    exact ⟨hmem, by omega⟩
  -- At the end of the time e+3δ, each honest process has a finalization for h.
  obtain ⟨Q, hQ, hQh⟩ := Config.exists_honest_quorum C
  have hfinal : ∀ q', C.Honest q' → HasFinalization C ((ρ j3).view q') h := by
    intro q' hq'
    refine ⟨Q, hQ, fun r hr => ?_⟩
    obtain ⟨hmem, hst⟩ := hfin r (hQh r hr)
    refine hs3.delivered hq' (hm23.sent_sub hmem) ?_
    rw [hm23.sentTime_eq _ hmem]
    omega
  -- A blockchain of length h+1 that an honest process forwarded.
  obtain ⟨q1, hq1⟩ := Config.exists_honest C
  obtain ⟨e1, he1, het1⟩ := h5a q1 hq1
  obtain ⟨c1, S1, hm1, hst1, hlen1⟩ :=
    (ρ.entryInv j2).forwarded q1 (h + 1) e1 he1 (by omega)
  have hnc1 : ∀ q', C.Honest q' → NotarizedChain C ((ρ j3).view q') c1 := by
    intro q' hq'
    have hm1' := hm23.sent_sub hm1
    have hv1 : Message.notarized q1 c1 S1 ∈ (ρ j3).view q' := by
      refine hs3.delivered hq' hm1' ?_
      rw [hm23.sentTime_eq _ hm1]
      omega
    exact Async.notarizedChain_of_forwarded hr3 hm1' hv1
  -- The last block of this blockchain is the block of the proposal of Lₕ.
  have hlast : c1.getLastD .genesis = chain0.getLastD .genesis := by
    have hnc := hnc1 q1 hq1
    have hn : HasNotarization C ((ρ j3).view q1) h (c1.getLastD .genesis) := by
      have := hnc.2 h (by omega) hp1
      rwa [← getLastD_eq_getElem_of_length hlen1] at this
    have hnd : c1.getLastD .genesis ≠ .dummy h := by
      intro hd
      have hf := HasFinalization.mono (view_subset_honestView (s := (ρ j3).toState) hq1)
        (hfinal q1 hq1)
      refine Async.lemma3_noDummyNotarizationNF hr3 hf ?_
      rw [hd] at hn
      exact HasNotarization.mono (view_subset_honestView (s := (ρ j3).toState) hq1) hn
    obtain ⟨Q', hQ', hv'⟩ := hn
    obtain ⟨r, hrQ, hrh⟩ := Config.quorum_has_honest C hQ'
    have hvr : Message.vote ⟨r, h, c1.getLastD .genesis⟩ ∈ (ρ j3).sent :=
      Async.lemma1_honestView hr3 (view_subset_honestView (s := (ρ j3).toState) hq1
        (hv' r hrQ)) hrh
    obtain ⟨chain2, S2, hv2, _, hb2⟩ := Async.voteSrc_of_reachable hr3 r h _ hvr hnd
    have hm2 : Message.propose (C.Leader h) h chain2 S2 ∈ (ρ j3).sent :=
      Async.lemma1_noForgeryNF hr3 hrh hv2 hL
    obtain ⟨rfl, rfl⟩ := Async.propUnique_of_reachable hr3 (hm23.sent_sub hm0) hm2
    exact hb2
  obtain ⟨n, par, txs, hbl⟩ := last_is_block hpp.1 hpp.2.1 hp1 hpp.2.2.1
  have hchain : c1 = chain0 :=
    chain_eq_of_last (hnc1 q1 hq1).1 hpp.1 (by have := hpp.2.1; omega) (by omega) hlast
      ⟨n, par, txs, by rw [hlast]; exact hbl⟩
  refine ⟨chain0, S0, hm23.sent_sub hm0, by rw [hm23.sentTime_eq _ hm0]; exact hst0,
    fun q' hq' => ⟨Or.inr ⟨?_, by have := hpp.2.1; omega, ?_⟩, hpp.2.1⟩⟩
  · exact hchain ▸ hnc1 q' hq'
  · have : chain0.length - 1 = h := by have := hpp.2.1; omega
    rw [this]
    exact hfinal q' hq'

/-- The core of Lemma 5b in the form "by time e+3δ". -/
theorem lemma5b_by {h e : Nat} (hL : C.Honest (C.Leader h)) (hgst : T.gst ≤ e)
    (hent : ∃ i, (ρ i).enteredAt (C.Leader h) h = some e)
    (hearly : ∀ i q e', C.Honest q → (ρ i).enteredAt q h = some e' → e ≤ e' + T.delta) :
    ρ.By (e + 3 * T.delta) (fun s => ∃ chain S,
      Message.propose (C.Leader h) h chain S ∈ s.sent
      ∧ s.sentTime (Message.propose (C.Leader h) h chain S) = e
      ∧ ∀ q, C.Honest q → FinalizedChain C (s.view q) chain ∧ chain.length = h + 1) := by
  refine Run.by_of_snap (fun s s' hm => ?_) (fun j hs => lemma5b_snap hL hgst hent hearly hs)
  rintro ⟨chain, S, hmem, hst, hf⟩
  refine ⟨chain, S, hm.sent_sub hmem, by rw [hm.sentTime_eq _ hmem]; exact hst, ?_⟩
  intro q hq
  exact ⟨FinalizedChain.mono C (hm.view_sub q) (hf q hq).1, (hf q hq).2⟩

/-- Lemma 5b: let Lₕ be honest. If Lₕ entered h at time t, and t > GST, then by time
t+3δ the view of each honest process has a finalized blockchain of height h. The block
at height h of this blockchain is the block that Lₕ proposed for h. -/
theorem lemma5b_finalized {h t : Nat} (hL : C.Honest (C.Leader h)) (hgst : T.gst < t)
    (hent : ∃ i, (ρ i).enteredAt (C.Leader h) h = some t) :
    ρ.By (t + 3 * T.delta) (fun s => ∃ chain S,
      Message.propose (C.Leader h) h chain S ∈ s.sent
      ∧ ∀ q, C.Honest q → FinalizedChain C (s.view q) chain ∧ chain.length = h + 1) := by
  obtain ⟨i0, hi0⟩ := hent
  have hearly : ∀ i q e', C.Honest q → (ρ i).enteredAt q h = some e' → t ≤ e' + T.delta :=
    fun i q e' _ h1 => entry_early hL hi0 h1 (Or.inl hgst)
  intro i hi
  obtain ⟨chain, S, hmem, _, hf⟩ :=
    lemma5b_by hL (Nat.le_of_lt hgst) ⟨i0, hi0⟩ hearly i hi
  exact ⟨chain, S, hmem, hf⟩

end SimplexLean.Liveness
