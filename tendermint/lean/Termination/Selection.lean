/-
The selection of good rounds: if no honest validator ever decides, good rounds
occur at an index at or after each index.

The stable dominator `d` is the proposer of a round `b` above each bound. Round
progress moves an honest validator above `b`, so some honest validator enters
`b`. The first step that enters `b` gives a fresh entry, and the hypothesis of
the round lemma holds there.
-/
import Termination.Dominator

namespace TendermintLean.Termination

open TendermintLean.PartialSync TendermintLean.Temporal
open TendermintLean.Byzantine (Context FaultModel)
open TendermintLean.Async (Weighting)

variable {Validator Value : Type} [ctx : Context Validator Value]
  [DecidableEq Validator] [DecidableEq Value]

section Entered

variable {T : Timing} {W : Weighting Validator}

/-- If an honest validator is above round `b`, an honest validator entered
`b`. -/
def EnteredBeforeAbove (W : Weighting Validator) (s : State Validator Value) : Prop :=
  ∀ b c, c ∉ W.faulty → b < (s.locals c).round →
    ∃ c', c' ∉ W.faulty ∧ s.enteredAt c' b ≠ none

/-- `EnteredBeforeAbove` holds in each reachable state. -/
theorem enteredBeforeAbove_of_reachable {s : State Validator Value}
    (h : Reachable T W.toFaultModel s) : EnteredBeforeAbove W s := by
  induction h with
  | @init s hi =>
    intro b c _ hb
    rw [hi.1 c] at hb
    simp [Byzantine.LocalState.init] at hb
  | @step s a hs hl he ih =>
    intro b c hc hb
    have hkeep : ∀ c', c' ∉ W.faulty → s.enteredAt c' b ≠ none →
        ∃ c'', c'' ∉ W.faulty ∧ (effect T a s).enteredAt c'' b ≠ none := by
      intro c' hc' hne
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hne
      refine ⟨c', hc', ?_⟩
      rw [enteredAt_stable he (enteredAtLeRound_of_reachable hs c' b t ht), ht]
      simp
    by_cases hold : b < (s.locals c).round
    · obtain ⟨c', hc', hne⟩ := ih b c hc hold
      exact hkeep c' hc' hne
    by_cases h1 : a = .onTimeoutPrecommit c
    · subst h1
      have hr : (s.locals c).round = b := by
        have : ((effect T (.onTimeoutPrecommit c) s).locals c).round = (s.locals c).round + 1 := by
          simp [effect, State.setEnteredAt, State.setTimers, State.setLocal]
        omega
      have := enteredCurrentRound_of_reachable hs c
      rw [hr] at this
      exact hkeep c hc this
    by_cases h2 : ∃ r', a = .skipRound c r'
    · obtain ⟨r', rfl⟩ := h2
      have hr' : b < r' := by
        have : ((effect T (.skipRound c r') s).locals c).round = r' := by
          simp [effect, State.setEnteredAt, State.setTimers, State.setLocal]
        omega
      obtain ⟨W', hW, hWs⟩ := he.2.1
      obtain ⟨y, hyW, hyf⟩ := W.toFaultModel.weakQuorumHasHonest W' hW
      obtain ⟨m, hm, hms, hmr⟩ := exists_msg_of_mem_sendersOfAnyMessageAt (hWs hyW)
      have hry := ((sentInv_of_reachable hs) m (rcvdSubsetSent_of_reachable hs _ hm) y hms hyf).1
      rw [hmr] at hry
      obtain ⟨c', hc', hne⟩ := ih b y hyf (by omega)
      exact hkeep c' hc' hne
    · rw [effect_round_of_not_enter a s h1 fun r' hr => h2 ⟨r', hr⟩] at hb
      exact absurd hb hold

/-- A step that gives `c` its first entry time of round `b` is an entry of `c`
into `b`, now. -/
theorem entered_effect_new {a : Action Validator Value} {s : State Validator Value}
    {c : Validator} {b t : Nat} (h0 : s.enteredAt c b = none)
    (h1 : (effect T a s).enteredAt c b = some t) :
    t = s.now ∧ ((effect T a s).locals c).round = b ∧ (effect T a s).now = s.now
      ∧ (¬ ∃ prop, a = .onPrevoteQuorumValueFirstTime c prop) ∧ a.agent = some c := by
  by_cases h3 : a = .onTimeoutPrecommit c
  · subst h3
    simp only [effect, State.setEnteredAt, State.setTimers, State.setLocal,
      Function.update_self] at h1
    rw [Function.update_apply] at h1
    split at h1
    · rename_i hb
      cases h1
      refine ⟨rfl, ?_, rfl, (fun ⟨_, h⟩ => by cases h), rfl⟩
      simp [effect, State.setEnteredAt, State.setTimers, State.setLocal, hb]
    · rw [h0] at h1; cases h1
  by_cases h4 : ∃ r, a = .skipRound c r
  · obtain ⟨r, rfl⟩ := h4
    simp only [effect, State.setEnteredAt, State.setTimers, State.setLocal,
      Function.update_self] at h1
    rw [Function.update_apply] at h1
    split at h1
    · rename_i hb
      cases h1
      refine ⟨rfl, ?_, rfl, (fun ⟨_, h⟩ => by cases h), rfl⟩
      simp [effect, State.setEnteredAt, State.setTimers, State.setLocal, hb]
    · rw [h0] at h1; cases h1
  rw [effect_enteredAt_of_not_enter a s h3 fun r hr => h4 ⟨r, hr⟩, h0] at h1
  cases h1

end Entered

/-- A predicate on the indices that is false at `m` and true at `k1 ≥ m` changes
from false to true at some step between them. -/
theorem exists_first_change {P : Nat → Prop} {m k1 : Nat} (hm : ¬ P m) (hk1 : P k1)
    (hle : m ≤ k1) : ∃ k, m ≤ k ∧ k < k1 ∧ ¬ P k ∧ P (k + 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction n with
  | zero => exact absurd hk1 hm
  | succ n ih =>
    by_cases hp : P (m + n)
    · obtain ⟨k, h1, h2, h3, h4⟩ := ih hp (Nat.le_add_right m n)
      exact ⟨k, h1, by omega, h3, h4⟩
    · exact ⟨m + n, Nat.le_add_right m n, by omega, hp, hk1⟩

section Good

variable {T : Timing} {W : Weighting Validator} {σ : Nat → State Validator Value}

/-- The first honest entry into a round `b` of the dominator `d`, after GST and
at or above `2 * delta`, gives a good round. -/
theorem good_at_first_entry (h : Spec T W σ) {d : Validator} (hd : d ∉ W.faulty) {b : Nat}
    (hpb : ctx.proposer b = d) (hbg : T.gst < b) (hbd : 2 * T.delta ≤ b) {k : Nat}
    (hnone : ¬ ∃ c, c ∉ W.faulty ∧ (σ k).enteredAt c b ≠ none)
    (hsome : ∃ c, c ∉ W.faulty ∧ (σ (k + 1)).enteredAt c b ≠ none)
    (hdom : EntryDominator T W d (σ (k + 1))) : GoodRoundExists T W (σ (k + 1)) := by
  have hs := reachable_of_spec h k
  -- Each honest round is below `b` before the step.
  have hlow : ∀ c, c ∉ W.faulty → ((σ k).locals c).round < b := by
    intro c hc
    rcases Nat.lt_trichotomy ((σ k).locals c).round b with h1 | h1 | h1
    · exact h1
    · exfalso
      have := enteredCurrentRound_of_reachable hs c
      rw [h1] at this
      exact hnone ⟨c, hc, this⟩
    · exfalso
      exact hnone (enteredBeforeAbove_of_reachable hs b c hc h1)
  obtain ⟨c, hc, hne⟩ := hsome
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨a, hl, he, hstep⟩ : ∃ a, legal W.toFaultModel a ∧ enabled T W.toFaultModel a (σ k)
      ∧ σ (k + 1) = effect T a (σ k) := by
    rcases h.2.1 k with hn | hstep
    · exact hn
    · exfalso
      rw [hstep] at ht
      exact hnone ⟨c, hc, by rw [ht]; simp⟩
  have ht0 : (σ k).enteredAt c b = none := by
    apply Classical.byContradiction
    intro hne
    exact hnone ⟨c, hc, hne⟩
  rw [hstep] at ht
  obtain ⟨htn, hrb, hnow, hnf, hag⟩ := entered_effect_new ht0 ht
  rw [← hstep] at hrb hnow ht
  have hs' := reachable_of_spec h (k + 1)
  -- The other honest validators keep their local states and their entry times.
  have hother : ∀ c', c' ≠ c →
      (σ (k + 1)).locals c' = (σ k).locals c' ∧ (σ (k + 1)).enteredAt c' = (σ k).enteredAt c' := by
    intro c' hne
    have hag' : a.agent ≠ some c' := by
      rw [hag]; intro h'; exact hne (Option.some.inj h').symm
    rw [hstep]
    exact ⟨effect_locals_of_ne a _ hag', effect_enteredAt_of_ne a _ hag'⟩
  have hgst : T.gst < (σ (k + 1)).now := by
    have := (roundClock_of_reachable hs' c).1
    omega
  have hfirst : FirstToEnter W c b (σ (k + 1)) := by
    refine ⟨by rw [ht, htn, ← hnow], fun c' hc' => ?_, fun c' hc' t' ht' => ?_⟩
    · by_cases hcc : c' = c
      · subst hcc; omega
      · rw [(hother c' hcc).1]
        exact Nat.le_of_lt (hlow c' hc')
    · by_cases hcc : c' = c
      · subst hcc
        rw [ht] at ht'
        cases ht'
        omega
      · rw [(hother c' hcc).2] at ht'
        exact absurd ⟨c', hc', by rw [ht']; simp⟩ hnone
  have hlocks : ∀ c', c' ∉ W.faulty → ((σ (k + 1)).locals c').locked.RoundLt b := by
    intro c' hc' x hx
    have hlk : ((σ (k + 1)).locals c').locked = ((σ k).locals c').locked := by
      by_cases hcc : c' = c
      · subst hcc
        rw [hstep]
        exact effect_locked_of_not_lock a _ hnf
      · rw [(hother c' hcc).1]
    rw [hlk] at hx
    have h1 := lockedLeValid_of_reachable hs c'
    have h2 := validBelowRound_of_reachable hs c'
    have h3 := hlow c' hc'
    rw [hx] at h1
    cases hv : ((σ k).locals c').valid.round with
    | none => rw [hv] at h1; simp [RoundLeOpt] at h1
    | some y =>
      rw [hv] at h1
      have := h2 y hv
      simp only [RoundLeOpt] at h1
      omega
  have hsel := hdom b ⟨hgst, ⟨c, hc, hfirst⟩, hlocks⟩
  -- The late entry.
  have hlate : T.gst + T.precommit (b - 1) ≤ (σ (k + 1)).now := by
    obtain ⟨a', ha', Q, hQ, hx⟩ := crossingBacked_of_reachable hs' c b (b - 1) _ hfirst.1
      (by omega)
    obtain ⟨y, hy, hyf⟩ := exists_honest_of_byz hQ
    obtain ⟨v, ty, hty, hle⟩ := hx y hy
    have := roundLeSendTime_of_reachable hs' _ y ty hyf rfl hty
    simp only [precommitMsg, Message.round] at this
    omega
  refine ⟨c, hc, b, hgst, hlate, by omega, hfirst, by rw [hpb]; exact hd,
    fun c' hc' => by rw [hpb]; exact hsel c' hc', timeoutsSufficientBeyond T b hbd⟩


/-- This theorem is `GoodRoundRecurrence`. -/
theorem goodRoundRecurrence_of_spec (h : Spec T W σ) : GoodRoundRecurrence T W σ := by
  intro hPR hTS hPB
  by_cases hdec : ∃ i, SomeCorrectDecided W (σ i)
  · exact Or.inl hdec
  right
  have hnd : ∀ i, ¬ SomeCorrectDecided W (σ i) := fun i hi => hdec ⟨i, hi⟩
  obtain ⟨d, hd, id, hdom⟩ := dominatorExists_of_spec h hnd hTS
  intro n
  obtain ⟨b, hbB, hpb⟩ := hPR d hd ((σ (n + id)).now + 2 * T.delta + T.gst)
  have hms := reachable_of_spec h (n + id)
  -- No honest validator entered `b` yet.
  have hnone : ¬ ∃ c, c ∉ W.faulty ∧ (σ (n + id)).enteredAt c b ≠ none := by
    rintro ⟨c, _, hne⟩
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hne
    have := enteredAtLeRound_of_reachable hms c b t ht
    have := (roundClock_of_reachable hms c).1
    omega
  rcases hPB b with ⟨i, hi⟩ | ⟨k1, _, c1, hc1, hb1⟩
  · exact absurd hi (hnd i)
  have hk1 : n + id ≤ k1 := by
    apply Nat.le_of_not_lt
    intro hlt
    have h1 := (roundClock_of_reachable (reachable_of_spec h k1) c1).1
    have h2 := now_mono h (Nat.le_of_lt hlt)
    omega
  have hsome1 := enteredBeforeAbove_of_reachable (reachable_of_spec h k1) b c1 hc1 hb1
  obtain ⟨k, hmk, _, hnk, hsk⟩ := exists_first_change
    (P := fun k => ∃ c, c ∉ W.faulty ∧ (σ k).enteredAt c b ≠ none) hnone hsome1 hk1
  exact ⟨k + 1, by omega, good_at_first_entry h hd hpb (by omega) (by omega) hnk hsk
    (hdom (k + 1) (by omega))⟩

end Good

end TendermintLean.Termination
