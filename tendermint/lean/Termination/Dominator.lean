/-
The dominator: if no honest validator ever decides, then some honest validator
`d` eventually dominates at each fresh entry after GST. Its valid round is then at
or above each honest lock round.

In the high case, an honest lock round is above `domCeiling` at some index. Lemma
6 then gives each honest validator a valid round at or above each honest lock at
each later fresh entry. In the low case, no honest lock round is ever above
`domCeiling`. If no honest validator is a stable dominator, each failure of the
holder of the highest lock gives a higher lock, so the lock rounds pass
`domCeiling`.
-/
import Termination.CrossRound

namespace TendermintLean.Termination

open TendermintLean.PartialSync TendermintLean.Temporal
open TendermintLean.Byzantine (Context FaultModel)
open TendermintLean.Async (Weighting)

variable {Validator Value : Type} [ctx : Context Validator Value]
  [DecidableEq Validator] [DecidableEq Value]

variable {T : Timing} {W : Weighting Validator} {σ : Nat → State Validator Value}

/-- The lock round of a validator does not decrease along a behavior. -/
theorem lockRound_mono_spec (h : Spec T W σ) (c : Validator) {i : Nat} :
    ∀ k, i ≤ k → RoundLeOpt ((σ i).locals c).locked.round ((σ k).locals c).locked.round :=
  spec_latch h (Q := fun s => RoundLeOpt ((σ i).locals c).locked.round (s.locals c).locked.round)
    (roundLeOpt_refl _) fun k _ a _ he hs hq => by
      rw [hs]; exact roundLeOpt_trans hq (lockRound_mono (reachable_of_spec h k) he c)

/-- The valid round of a validator does not decrease along a behavior. -/
theorem validRound_mono_spec (h : Spec T W σ) (c : Validator) {i : Nat} :
    ∀ k, i ≤ k → RoundLeOpt ((σ i).locals c).valid.round ((σ k).locals c).valid.round :=
  spec_latch h (Q := fun s => RoundLeOpt ((σ i).locals c).valid.round (s.locals c).valid.round)
    (roundLeOpt_refl _) fun k _ a _ _ hs hq => by
      rw [hs]; exact roundLeOpt_trans hq (validRound_mono (reachable_of_spec h k) c)

/-- In a reachable state with no honest decision and an honest lock above
`domCeiling`, each honest validator dominates at each fresh entry after GST. -/
theorem highLock_dominates {s : State Validator Value} (hs : Reachable T W.toFaultModel s)
    (hnd : ¬ SomeCorrectDecided W s) {c : Validator} (hc : c ∉ W.faulty) {L : Nat}
    (hL : (s.locals c).locked.round = some L) (hLd : domCeiling T < L) {d : Validator}
    (hd : d ∉ W.faulty) : EntryDominator T W d s := by
  intro r ⟨hgst, ⟨p, _, hent, _, _⟩, hlocks⟩
  -- A high lock below `r` reaches `d`.
  have hreach : ∀ c' L', c' ∉ W.faulty → (s.locals c').locked.round = some L' →
      domCeiling T < L' → ∃ y ∈ (s.locals d).valid.round, L' ≤ y := by
    intro c' L' hc' hL' hLd'
    obtain ⟨w, _, hm⟩ := lockBackedByPrecommit_of_reachable hs c' L' hL'
    obtain ⟨sc, hsc⟩ := sentTime_of_sent hm
    have hlt : L' < r := hlocks c' hc' L' hL'
    have hpc := (timeoutsSufficientBeyond T L' (by unfold domCeiling at hLd'; omega)).2.2
    rcases lateValueLockGap_of_reachable hs c' w L' p r s.now sc hc' hlt hent hgst hsc with
      h1 | h1
    · rcases highLockCatchUp_of_reachable hs c' hc' L' w ⟨hm, hLd', sc, hsc, by omega⟩ d hd with
        h2 | h2
      · exact h2
      · exact absurd ⟨d, hd, h2⟩ hnd
    · unfold domCeiling at hLd'; omega
  intro c' hc'
  cases hL' : (s.locals c').locked.round with
  | none => simp [RoundLeOpt]
  | some L' =>
    by_cases hhigh : domCeiling T < L'
    · obtain ⟨y, hy, hle⟩ := hreach c' L' hc' hL' hhigh
      rw [hy]
      simp only [RoundLeOpt]
      exact hle
    · obtain ⟨y, hy, hle⟩ := hreach c L hc hL hLd
      rw [hy]
      simp only [RoundLeOpt]
      omega

omit ctx [DecidableEq Validator] [DecidableEq Value] in
/-- A failure of `q` to dominate gives an honest lock above the valid round of
`q`. -/
theorem lock_above_of_not_dominator {s : State Validator Value} {q : Validator}
    (hf : ¬ EntryDominator T W q s) :
    ∃ c, c ∉ W.faulty ∧ ¬ RoundLeOpt (s.locals c).locked.round (s.locals q).valid.round := by
  apply Classical.byContradiction
  intro hno
  apply hf
  intro r _ c hc
  exact Classical.byContradiction fun h => hno ⟨c, hc, h⟩

/-- A predicate that is not true from some index on fails at an index at or after
each index. -/
theorem fails_often {S : Type} {σ' : Nat → S} {P : S → Prop}
    (h : ¬ EventuallyAlways σ' P) (i : Nat) : ∃ k, i ≤ k ∧ ¬ P (σ' k) := by
  apply Classical.byContradiction
  intro hno
  exact h ⟨i, fun k hk => Classical.byContradiction fun hp => hno ⟨k, hk, hp⟩⟩

/-- This theorem is `DominatorExists`. -/
theorem dominatorExists_of_spec (h : Spec T W σ) : DominatorExists T W σ := by
  intro hnd _
  by_cases high : ∃ i c L, c ∉ W.faulty ∧ ((σ i).locals c).locked.round = some L
      ∧ domCeiling T < L
  · obtain ⟨i, c, L, hc, hL, hLd⟩ := high
    refine ⟨c, hc, i, fun k hk => ?_⟩
    have hmono := lockRound_mono_spec h c k hk
    rw [hL] at hmono
    cases hLk : ((σ k).locals c).locked.round with
    | none => rw [hLk] at hmono; simp [RoundLeOpt] at hmono
    | some L' =>
      rw [hLk] at hmono
      simp only [RoundLeOpt] at hmono
      exact highLock_dominates (reachable_of_spec h k) (hnd k) hc hLk (by omega) hc
  · apply Classical.byContradiction
    intro hns
    have hnot : ∀ d, d ∉ W.faulty → ¬ EventuallyAlways σ (EntryDominator T W d) :=
      fun d hd hev => hns ⟨d, hd, hev⟩
    -- The staircase: for each `j`, an honest lock round reaches `j`.
    have stair : ∀ j, ∃ k c m, c ∉ W.faulty ∧ ((σ k).locals c).locked.round = some m
        ∧ j ≤ m := by
      intro j
      induction j with
      | zero =>
        obtain ⟨d, hd⟩ := W.honestNonEmpty
        obtain ⟨k, _, hk⟩ := fails_often (hnot d hd) 0
        obtain ⟨c, hc, hnl⟩ := lock_above_of_not_dominator hk
        cases hl : ((σ k).locals c).locked.round with
        | none => rw [hl] at hnl; simp [RoundLeOpt] at hnl
        | some m => exact ⟨k, c, m, hc, hl, Nat.zero_le _⟩
      | succ j ih =>
        obtain ⟨k0, q, m, hq, hm, hjm⟩ := ih
        -- The valid round of `q` is at or above `m` from `k0` on.
        have hlv := lockedLeValid_of_reachable (reachable_of_spec h k0) q
        rw [hm] at hlv
        obtain ⟨k1, hk01, hk1⟩ := fails_often (hnot q hq) k0
        obtain ⟨c, hc, hnl⟩ := lock_above_of_not_dominator hk1
        have hvm := validRound_mono_spec h q k1 hk01
        cases hv0 : ((σ k0).locals q).valid.round with
        | none => rw [hv0] at hlv; simp [RoundLeOpt] at hlv
        | some v0 =>
          rw [hv0] at hlv hvm
          simp only [RoundLeOpt] at hlv
          cases hv1 : ((σ k1).locals q).valid.round with
          | none => rw [hv1] at hvm; simp [RoundLeOpt] at hvm
          | some v1 =>
            rw [hv1] at hvm hnl
            simp only [RoundLeOpt] at hvm
            cases hl : ((σ k1).locals c).locked.round with
            | none => rw [hl] at hnl; simp [RoundLeOpt] at hnl
            | some m' =>
              rw [hl] at hnl
              simp only [RoundLeOpt] at hnl
              exact ⟨k1, c, m', hc, hl, by omega⟩
    obtain ⟨k, c, m, hc, hm, hle⟩ := stair (domCeiling T + 1)
    exact high ⟨k, c, m, hc, hm, by omega⟩

end TendermintLean.Termination
