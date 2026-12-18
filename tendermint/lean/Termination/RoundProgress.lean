/-
Round progress: for each bound `b`, eventually an honest validator decides,
or eventually the time is after GST and an honest validator is above round
`b`.

Assume the contrary. Then no honest validator decides, and each honest round
stays at or below `b + gst`. `Work` then gives an index after which no honest
validator takes a computation step, so no honest validator can compute. The
honest local states and timers stay. After the sent messages of that index
reach each honest validator, the deadlock lemma gives a live honest timer. The
clock then reaches its deadline, and the timeout action is enabled. This is a
contradiction.
-/
import Termination.Clock

namespace TendermintLean.Termination

open TendermintLean.PartialSync TendermintLean.Temporal
open TendermintLean.Byzantine (Context FaultModel)
open TendermintLean.Async (Weighting)

variable {Validator Value : Type} [ctx : Context Validator Value]
  [DecidableEq Validator] [DecidableEq Value]

variable {T : Timing} {W : Weighting Validator} {σ : Nat → State Validator Value}

/-- Round progress. For each bound `b`, eventually an honest validator decides,
or eventually the time is after GST and an honest validator is above round
`b`. -/
theorem progressBeyond_of_spec (hfin : ∀ p, p ∉ W.faulty → p ∈ W.weights.map Prod.fst)
    (h : Spec T W σ) : ProgressBeyond T W σ := by
  intro b
  by_cases hdec : ∃ i, SomeCorrectDecided W (σ i)
  · exact Or.inl hdec
  right
  have hnd : ∀ i c, c ∉ W.faulty → ((σ i).locals c).decision = none := fun i c hc =>
    Classical.byContradiction fun hne => hdec ⟨i, c, hc, hne⟩
  by_cases habove : ∃ i c, c ∉ W.faulty ∧ b + T.gst < ((σ i).locals c).round
  · obtain ⟨i, c, hc, hlt⟩ := habove
    have hrn := (roundClock_of_reachable (reachable_of_spec h i) c).1
    exact ⟨i, by omega, c, hc, by omega⟩
  exfalso
  have hb : ∀ k, 0 ≤ k → ∀ c, c ∉ W.faulty → ((σ k).locals c).round ≤ b + T.gst :=
    fun k _ c hc => Nat.le_of_not_lt fun hlt => habove ⟨k, c, hc, hlt⟩
  obtain ⟨i0, _, hnc⟩ := eventually_no_compStep hfin h hb
  -- After `i0`, no honest validator can compute.
  have hquiet : ∀ k, i0 ≤ k → ∀ d, d ∉ W.faulty → ¬ canCompute T W.toFaultModel d (σ k) := by
    intro k hk d hd hcomp
    obtain ⟨k', hkk', hcs⟩ := compStep_eventually h hd hcomp
    exact hnc k' (by omega) d hd hcs
  -- After `i0`, the honest local states and timers stay.
  have hfrozen : ∀ k, i0 ≤ k → ∀ d, d ∉ W.faulty →
      (σ k).locals d = (σ i0).locals d ∧ (σ k).timer d = (σ i0).timer d := by
    intro k hk d hd
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      obtain ⟨h1, h2, _⟩ := frozen_of_not_compStep hd (h.2.1 (i0 + n))
        (hnc (i0 + n) (by omega) d hd)
      have ih' := ih (by omega)
      exact ⟨h1.trans ih'.1, h2.trans ih'.2⟩
  -- The sent messages of `i0` reach each honest validator at one index `K`.
  obtain ⟨k1, hk1⟩ := exists_common_index (W.weights.map Prod.fst)
    (fun c k => c ∉ W.faulty → sent (σ i0) ⊆ (σ (i0 + k)).rcvd c)
    (fun c k₁ k₂ hk hp hc => fun _ hm => rcvd_mono h c (by omega) (hp hc hm))
    (fun c _ => by
      by_cases hc : c ∈ W.faulty
      · exact ⟨0, fun hn => absurd hc hn⟩
      · obtain ⟨k, hk, hsub⟩ := deliver_eventually h hc (fun _ hm => hm)
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
        exact ⟨n, fun _ => hsub⟩)
  have hK : ∀ c, c ∉ W.faulty → sent (σ i0) ⊆ (σ (i0 + k1)).rcvd c := fun c hc =>
    hk1 c (hfin c hc) hc
  obtain ⟨c, hc, hcomp | hlive⟩ := deadlock hfin (reachable_of_spec h i0)
    (fun d hd => (hfrozen (i0 + k1) (by omega) d hd).1)
    (fun d hd => (hfrozen (i0 + k1) (by omega) d hd).2) hK (hnd i0)
  · exact hquiet (i0 + k1) (by omega) c hc hcomp
  · obtain ⟨kind, t, ht, _, hl⟩ := hlive
    have hlive' : ∀ k, i0 + k1 ≤ k → (σ k).timer c kind = some t ∧ timerLive (σ k) c kind := by
      intro k hk
      have e := hfrozen k (by omega) c hc
      have e' := hfrozen (i0 + k1) (by omega) c hc
      refine ⟨by rw [e.2, ← e'.2]; exact ht, ?_⟩
      have hst : ((σ k).locals c).step = ((σ (i0 + k1)).locals c).step := by
        rw [e.1, e'.1]
      cases kind <;> simp only [timerLive] at hl ⊢ <;> rw [hst] <;> exact hl
    obtain ⟨k2, hk2, hge⟩ := clock_reaches hfin h (k1 := i0 + k1)
      (fun k hk => hquiet k (by omega)) hc hlive'
    obtain ⟨ht2, hl2⟩ := hlive' k2 hk2
    exact hquiet k2 (by omega) c hc (canCompute_of_expired ht2 hge hl2)


/-- If no honest validator ever decides, then the clock passes each bound and
stays above it. -/
theorem clockUnbounded (hfin : ∀ p, p ∉ W.faulty → p ∈ W.weights.map Prod.fst)
    (h : Spec T W σ) (hnd : ∀ i, ¬ SomeCorrectDecided W (σ i)) (b : Nat) :
    EventuallyAlways σ (fun s => b < s.now) := by
  rcases progressBeyond_of_spec hfin h b with ⟨i, hi⟩ | ⟨i, _, c, _, hc⟩
  · exact absurd hi (hnd i)
  · have := (roundClock_of_reachable (reachable_of_spec h i) c).1
    exact ⟨i, fun j hj => Nat.lt_of_lt_of_le (by omega) (now_mono h hj)⟩

end TendermintLean.Termination
