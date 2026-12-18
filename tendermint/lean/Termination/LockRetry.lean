/-
The lock retry: if good rounds occur at an index at or after each index, an
honest validator eventually decides.

Each good round gives a decision or a blocking lock. A blocking lock is at a
round at or below `delta + gst`, and it is dated after the entry into its good
round. An honest validator sends at most one precommit in each round, so a good
round after each bound uses a new pair of an honest validator and a low round.
The count of the used pairs has a bound, so the blocking locks stop.
-/
import Termination.Selection

namespace TendermintLean.Termination

open TendermintLean.PartialSync TendermintLean.Temporal
open TendermintLean.Byzantine (Context FaultModel)
open TendermintLean.Async (Weighting)

variable {Validator Value : Type} [ctx : Context Validator Value]
  [DecidableEq Validator] [DecidableEq Value]

variable {T : Timing} {W : Weighting Validator} {σ : Nat → State Validator Value}

/-- This definition is `LockCeiling`: the highest round of a blocking lock. -/
def lockCeiling (T : Timing) : Nat :=
  T.delta + T.gst

/-- The honest validator `c` sent a precommit for a value at round `lr`. -/
def UsedPair (c : Validator) (lr : Nat) (s : State Validator Value) : Prop :=
  ∃ w, precommitMsg c lr (some w) ∈ sent s

/-- The count of the used pairs of an honest validator in the list of the
weights and a round at or below `lockCeiling`. -/
noncomputable def usedCount (T : Timing) (W : Weighting Validator) (s : State Validator Value) :
    Nat :=
  lsum (W.weights.map Prod.fst) fun c =>
    lsum (List.range (lockCeiling T + 1)) fun lr => ind (c ∉ W.faulty ∧ UsedPair c lr s)

omit ctx [DecidableEq Validator] [DecidableEq Value] in
/-- The count of the used pairs has a bound. -/
theorem usedCount_le (s : State Validator Value) :
    usedCount T W s ≤ (W.weights.map Prod.fst).length * (lockCeiling T + 1) := by
  have h1 : ∀ c, lsum (List.range (lockCeiling T + 1))
      (fun lr => ind (c ∉ W.faulty ∧ UsedPair c lr s)) ≤ lockCeiling T + 1 := by
    intro c
    have := lsum_le (L := List.range (lockCeiling T + 1))
      (f := fun lr => ind (c ∉ W.faulty ∧ UsedPair c lr s)) (g := fun _ => 1)
      (fun _ _ => ind_le_one _)
    have h2 : ∀ n, lsum (List.range n) (fun _ => (1 : Nat)) = n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        unfold lsum at ih ⊢
        rw [List.range_succ, List.map_append, List.sum_append, ih]
        simp
    rw [h2] at this
    exact this
  have := lsum_le (L := W.weights.map Prod.fst) (g := fun _ => lockCeiling T + 1) fun c _ => h1 c
  have h3 : ∀ L : List Validator, lsum L (fun _ => lockCeiling T + 1) = L.length * (lockCeiling T + 1) := by
    intro L
    induction L with
    | nil => simp [lsum]
    | cons a as ih =>
      simp only [lsum, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      rw [ih, Nat.succ_mul]
      omega
  rw [h3] at this
  exact this

/-- The round of a blocking lock is at or below `lockCeiling`. -/
theorem blocking_round_low {s : State Validator Value} (hs : Reachable T W.toFaultModel s)
    {p : Validator} {r e : Nat} (ho : RoundOrigin T W p r e s)
    (hb : BlockingLockDuring W p r s) :
    ∃ c w lr t, c ∉ W.faulty ∧ lr ≤ lockCeiling T
      ∧ s.sentTime (precommitMsg c lr (some w)) = some t ∧ e ≤ t := by
  obtain ⟨_, w, _, c, hc, lr, _, _, hlr, _, hvp, hd⟩ := hb
  obtain ⟨t, ht⟩ := sentTime_of_sent hvp
  have het := hd e ho.2.1 t ht
  refine ⟨c, w, lr, t, hc, ?_, ht, het⟩
  have hpc : lr + 1 ≤ T.precommit lr := by
    have := T.t0PrecommitPos
    have := T.tDeltaPos
    have : lr ≤ lr * T.tDelta := Nat.le_mul_of_pos_right lr T.tDeltaPos
    simp only [Timing.precommit]
    omega
  rcases lateValueLockWindow_of_reachable hs c w lr p r e t hc hlr ho.2.1 ho.2.2.1 ht het with
    h1 | h1
  · unfold lockCeiling; omega
  · unfold lockCeiling; omega

/-- This theorem is `LockRetryDecides`: if good rounds occur at an index at or
after each index, an honest validator eventually decides. -/
theorem lockRetryDecides_of_spec (hfin : ∀ p, p ∉ W.faulty → p ∈ W.weights.map Prod.fst)
    (h : Spec T W σ) (hinf : InfOften σ (GoodRoundExists T W)) :
    ∃ i, SomeCorrectDecided W (σ i) := by
  apply Classical.byContradiction
  intro hno
  have hnd : ∀ i, ¬ SomeCorrectDecided W (σ i) := fun i hi => hno ⟨i, hi⟩
  -- The count of the used pairs grows.
  have hgrow : ∀ k0, ∃ k1, k0 ≤ k1 ∧ usedCount T W (σ k0) < usedCount T W (σ k1) := by
    intro k0
    obtain ⟨kb, hkb⟩ := clockUnbounded hfin h hnd (σ k0).now
    obtain ⟨i, hi, p, hp, r, hh⟩ := hinf (k0 + kb)
    have hei : (σ k0).now < (σ i).now := hkb i (by omega)
    obtain ⟨j, hij, hj⟩ := lemma5OrBlockingLock_of_spec hfin h p hp r i hh
    have hb : BlockingLockDuring W p r (σ j) := hj.resolve_left (hnd j)
    have ho : RoundOrigin T W p r (σ i).now (σ j) :=
      spec_latch h (roundOrigin_of_lemma5Hyp hh) (fun k _ a _ he hs hq => by
        rw [hs]; exact roundOrigin_step (reachable_of_spec h k) he hq) j hij
    obtain ⟨c, w, lr, t, hc, hlr, ht, het⟩ := blocking_round_low (reachable_of_spec h j) ho hb
    refine ⟨j, by omega, ?_⟩
    apply lsum_lt (y := c) _ (hfin c hc)
    · -- The pair of `c` and `lr` is new.
      apply lsum_lt (y := lr) _ (List.mem_range.mpr (by omega))
      · apply ind_lt ⟨hc, w, by show ((σ j).sentTime _).isSome = true; rw [ht]; rfl⟩
        rintro ⟨_, w', hw'⟩
        obtain ⟨t', ht'⟩ := sentTime_of_sent hw'
        have hle := sentTimeLeNow_of_reachable (reachable_of_spec h k0) _ t' ht'
        have hw'j := sentTime_stable_spec h j (by omega) _ _ ht'
        have hww : some w' = some w := precommitOncePerRound_of_reachable
          (reachable_of_spec h j) c hc lr (some w') (some w)
          (by show ((σ j).sentTime _).isSome = true; rw [hw'j]; rfl)
          (by show ((σ j).sentTime _).isSome = true; rw [ht]; rfl)
        simp only [Option.some.injEq] at hww
        subst hww
        rw [ht] at hw'j
        cases hw'j
        omega
      · intro lr' _
        apply ind_mono
        rintro ⟨hc', w', hw'⟩
        exact ⟨hc', w', sent_mono h (by omega) hw'⟩
    · intro c' _
      apply lsum_le
      intro lr' _
      apply ind_mono
      rintro ⟨hc', w', hw'⟩
      exact ⟨hc', w', sent_mono h (by omega) hw'⟩
  -- The count passes its bound.
  have hstair : ∀ n, ∃ k, n ≤ usedCount T W (σ k) := by
    intro n
    induction n with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨k1, _, hk1⟩ := hgrow k
      exact ⟨k1, by omega⟩
  obtain ⟨k, hk⟩ := hstair ((W.weights.map Prod.fst).length * (lockCeiling T + 1) + 1)
  have := usedCount_le (T := T) (W := W) (σ k)
  omega

/-- This theorem is `LockRetryTerminates`. -/
theorem lockRetryTerminates_of_spec
    (hfin : ∀ p, p ∉ W.faulty → p ∈ W.weights.map Prod.fst) (h : Spec T W σ) :
    LockRetryTerminates T W σ :=
  fun ⟨hinf, _⟩ => lockRetryDecides_of_spec hfin h hinf

end TendermintLean.Termination
