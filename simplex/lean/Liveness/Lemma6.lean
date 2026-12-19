/-
Lemma 6 of the paper (design, Sections 4.2 and 5.2 item 3): the effect of a faulty
leader. Let each honest process enter h by time t, and let t > GST. Then each honest
process enters h+1 by time t+3Δ+δ.

The proof has the two cases of the paper. At the end of the time t+3Δ, either some
honest process is in an iteration h+1 or later, and Lemma 4 gives the claim, or each
honest process is in h. In the second case, the timer of each honest process fired,
because it entered h by time t. Thus each honest process voted for ⊥ₕ. At the end of
the time t+3Δ+δ, each honest process has a notarization for ⊥ₕ. Thus it could enter
h+1, and the guard of `tick` excludes that it is still in h.

The core lemma holds for t ≥ GST.
-/
import Liveness.Lemma4

namespace SimplexLean.Liveness

open PartialSync

variable {Process Tx : Type} [DecidableEq Process] [DecidableEq Tx] {T : Timing}
  {C : Config Process} {ρ : Run Process Tx T C}

/-- The core of Lemma 6, in the snapshot of the time t+3Δ+δ. Let GST ≤ t, and let each
honest process enter h by time t. Then each honest process entered h+1 by time
t+3Δ+δ. -/
theorem lemma6_snap {h t j2 : Nat} {q : Process} (hq : C.Honest q) (hgst : T.gst ≤ t)
    (hent : ρ.By t (fun s => ∀ p, C.Honest p → EnteredBy s p h t))
    (hs2 : ρ.IsSnap (t + 3 * T.timerDelta + T.delta) j2) :
    EnteredBy (ρ j2) q (h + 1) (t + 3 * T.timerDelta + T.delta) := by
  -- The snapshot of the time t+3Δ.
  obtain ⟨j1, hj1, hs1⟩ :=
    ρ.snap_exists (τ := t + 3 * T.timerDelta) (i := j2 + 1) (by have := hs2.2; omega)
  have hj12 : j1 ≤ j2 := by omega
  have hm12 := ρ.mono hj12
  have hT1 := ρ.timeInv j1
  have hnow1 : (ρ j1).now = t + 3 * T.timerDelta := hs1.1
  have hen1 : ∀ p, C.Honest p → EnteredBy (ρ j1) p h t :=
    fun p hp => Run.enteredBy_of_by (p := p) (fun i hi => hent i hi p hp) (by omega) hs1
  by_cases hcase : ∃ q0, C.Honest q0 ∧ h + 1 ≤ (ρ j1).iteration q0
  · -- Case 2 of the paper: an honest process is in iteration h+1 or later.
    obtain ⟨q0, hq0, hit0⟩ := hcase
    obtain ⟨e0, he0⟩ := hT1.entered_ex q0 (h + 1) (by omega) hit0
    have hq0' : EnteredBy (ρ j2) q0 (h + 1) (t + 3 * T.timerDelta) :=
      EnteredBy.mono hm12
        ⟨e0, he0, by have := (hT1.entered_le q0 (h + 1) e0 he0).2.2; omega⟩
    exact lemma4_snap hq0' (by omega) hs2 hq
  · -- Case 1 of the paper: each honest process is in iteration h.
    have hall : ∀ q0, C.Honest q0 → (ρ j1).iteration q0 = h := by
      intro q0 hq0
      obtain ⟨e0, he0, _⟩ := hen1 q0 hq0
      have h1 := (hT1.entered_le q0 h e0 he0).2.1
      have h2 : (ρ j1).iteration q0 < h + 1 := by
        by_cases hh : h + 1 ≤ (ρ j1).iteration q0
        · exact absurd ⟨q0, hq0, hh⟩ hcase
        · omega
      omega
    have hr1 := Refinement.PartialSyncToAsync.reachable_toStateNF (ρ.reachable j1)
    have hr2 := Refinement.PartialSyncToAsync.reachable_toStateNF (ρ.reachable j2)
    -- The timer of each honest process fired, and it voted for ⊥ₕ.
    have hdummy : ∀ q0, C.Honest q0 →
        Message.vote ⟨q0, h, .dummy h⟩ ∈ (ρ j1).sent := by
      intro q0 hq0
      obtain ⟨e0, he0, het0⟩ := hen1 q0 hq0
      obtain ⟨e1, he1, hexp⟩ := hT1.expiry q0
      rw [hall q0 hq0] at he1
      have he01 : e0 = e1 := Option.some.inj (he0.symm.trans he1)
      have hfired := hs1.timerFired hq0 (by omega)
      have hv := Async.timerVote_of_reachable hr1 q0 hfired
      rwa [hall q0 hq0] at hv
    -- At the end of the time t+3Δ+δ, the view of q has a notarization for ⊥ₕ.
    obtain ⟨Q, hQ, hQh⟩ := Config.exists_honest_quorum C
    have hnotar : HasNotarization C ((ρ j2).view q) h (.dummy h) := by
      refine ⟨Q, hQ, fun r hr => ?_⟩
      have hs' := hdummy r (hQh r hr)
      refine hs2.delivered hq (hm12.sent_sub hs') ?_
      rw [hm12.sentTime_eq _ hs']
      have := hT1.sentTime_le _ hs'
      omega
    obtain ⟨c, hc, hlen⟩ := Async.iterChain_of_reachable hr2 q
    have hT2 := ρ.timeInv j2
    by_cases hit2 : h + 1 ≤ (ρ j2).iteration q
    · obtain ⟨e', he'⟩ := hT2.entered_ex q (h + 1) (by omega) hit2
      exact ⟨e', he', by have := (hT2.entered_le q (h + 1) e' he').2.2; have := hs2.1; omega⟩
    · exfalso
      have hge := hm12.iter_le q
      have hqh := hall q hq
      have hn : HasNotarization C ((ρ j2).view q) c.length (.dummy c.length) := by
        have : c.length = h := by omega
        rw [this]
        exact hnotar
      have hnc := NotarizedChain.append_dummy C hc hn
      exact hs2.noNext hq (c ++ [.dummy c.length]) (c ++ [.dummy c.length])
        ⟨hnc, by simp; omega, fun _ => ⟨hnc, by simp; omega⟩⟩

/-- The core of Lemma 6 in the form "by time t+3Δ+δ". -/
theorem lemma6_by {h t : Nat} {q : Process} (hq : C.Honest q) (hgst : T.gst ≤ t)
    (hent : ρ.By t (fun s => ∀ p, C.Honest p → EnteredBy s p h t)) :
    ρ.By (t + 3 * T.timerDelta + T.delta)
      (fun s => EnteredBy s q (h + 1) (t + 3 * T.timerDelta + T.delta)) :=
  Run.by_of_snap (fun _ _ hm hs => hs.mono hm) (fun _ hs => lemma6_snap hq hgst hent hs)

/-- Lemma 6: let each honest process enter h by time t, and let t > GST. Then each honest
process enters h+1 by time t+3Δ+δ. -/
theorem lemma6_faultyLeader {h t : Nat} {q : Process} (hq : C.Honest q) (hgst : T.gst < t)
    (hent : ∀ p, C.Honest p → ρ.Entered p h t) :
    ρ.By (t + 3 * T.timerDelta + T.delta)
      (fun s => EnteredBy s q (h + 1) (t + 3 * T.timerDelta + T.delta)) :=
  lemma6_by hq (Nat.le_of_lt hgst) (fun i hi p hp => Run.by_of_entered (hent p hp) i hi)

end SimplexLean.Liveness
