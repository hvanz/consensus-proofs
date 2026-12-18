/-
The clock argument of round progress.

Assume that from some index on no honest validator can compute, and that an
honest timer stays live while the clock is below its deadline `t`. Then the
clock reaches `t`.

At one clock value, the count of the honest validators with an old pending
message does not grow: a new message is sent now, so it is not old. The weak
fairness of the deliveries removes the old pending messages, and then the weak
fairness of `tick` advances the clock.
-/
import Termination.Work
import Termination.Propagation
import Termination.Quiescence

namespace TendermintLean.Termination

open TendermintLean.PartialSync TendermintLean.Temporal
open TendermintLean.Byzantine (Context FaultModel)
open TendermintLean.Async (Weighting)

variable {Validator Value : Type} [ctx : Context Validator Value]
  [DecidableEq Validator] [DecidableEq Value]

/-- The validator `c` has not received a message that was sent before now. -/
def OldPending (c : Validator) (s : State Validator Value) : Prop :=
  ∃ m ∈ sent s, m ∉ s.rcvd c ∧ ∃ tm, s.sentTime m = some tm ∧ tm < s.now

/-- The count of the honest validators in the list of the weights that have
an old pending message. -/
noncomputable def oldCount (W : Weighting Validator) (s : State Validator Value) : Nat :=
  lsum (W.weights.map Prod.fst) (fun c => ind (c ∉ W.faulty ∧ OldPending c s))

section Step

variable {T : Timing} {F : FaultModel Validator}

/-- A message that an action sends has the send time `now`. -/
theorem sentTime_of_new {a : Action Validator Value} {s : State Validator Value}
    {m : Message Validator Value} (hm : m ∉ sent s) {t : Nat}
    (ht : (effect T a s).sentTime m = some t) : t = s.now := by
  have key : ∀ (p : Validator) (M : Message Validator Value),
      (s.broadcast p M).sentTime m = some t → t = s.now := by
    intro p M h
    by_cases hmM : m = M
    · subst hmM
      have h' : Function.update s.sentTime m (some s.now) m = some t := h
      rw [Function.update_self] at h'
      cases h'; rfl
    · have h' : Function.update s.sentTime M (some s.now) m = some t := h
      rw [Function.update_of_ne hmM] at h'
      exact absurd (show (s.sentTime m).isSome = true by rw [h']; rfl) hm
  have hnone : ∀ t', s.sentTime m = some t' → False := fun t' h =>
    hm (show (s.sentTime m).isSome = true by rw [h]; rfl)
  cases a with
  | propose p v | onTimeoutPropose p | onProposalNoPOL p _ | onProposalWithPOL p _
  | onPrevoteQuorumValueFirstTime p _ | onPrevoteQuorumNil p | onTimeoutPrevote p =>
    exact key p _ ht
  | faultyStep p M c => exact key c M ht
  | _ => exact (hnone t ht).elim

/-- A step from a reachable state that keeps the clock does not create an old
pending message. -/
theorem oldPending_of_step {s s' : State Validator Value} (hs : Reachable T F s)
    (hstep : Next T F s s') (hnow : s'.now = s.now) {c : Validator}
    (h : OldPending c s') : OldPending c s := by
  obtain ⟨m, hm, hmr, tm, htm, hlt⟩ := h
  by_cases hold : m ∈ sent s
  · obtain ⟨t0, ht0⟩ : ∃ t0, s.sentTime m = some t0 := by
      have : (s.sentTime m).isSome = true := hold
      cases hx : s.sentTime m with
      | none => rw [hx] at this; cases this
      | some t0 => exact ⟨t0, rfl⟩
    have := sentTime_stable_of_next hs hstep ht0
    rw [htm] at this
    cases this
    obtain ⟨a, _, _, rfl⟩ := hstep
    exact ⟨m, hold, fun h => hmr (rcvd_subset_effect a s c h), tm, ht0, by omega⟩
  · obtain ⟨a, _, _, rfl⟩ := hstep
    have := sentTime_of_new hold htm
    omega

/-- After a delivery to `c`, `c` has no old pending message. -/
theorem not_oldPending_deliver (s : State Validator Value) (c : Validator) :
    ¬ OldPending c (effect T (.deliver c) s) := by
  rintro ⟨m, hm, hmr, tm, htm, hlt⟩
  apply hmr
  show m ∈ Function.update s.rcvd c (s.rcvd c ∪ available s c) c
  rw [Function.update_self]
  by_cases hin : m ∈ s.rcvd c
  · exact Or.inl hin
  · refine Or.inr ⟨hm, hin, fun t ht => ?_⟩
    have : s.sentTime m = some tm := htm
    rw [this] at ht
    cases ht
    exact Nat.le_of_lt hlt

end Step

section Behavior

variable {T : Timing} {W : Weighting Validator} {σ : Nat → State Validator Value}

/-- `tick` is enabled in a reachable state with a live honest timer, no honest
validator that can compute, and no old pending message of an honest
validator. -/
theorem tick_enabled {s : State Validator Value} (hs : Reachable T W.toFaultModel s)
    {c : Validator} (hc : c ∉ W.faulty) (hlive : LiveTimer s c)
    (hquiet : ∀ d, d ∉ W.faulty → ¬ canCompute T W.toFaultModel d s)
    (hold : ∀ d, d ∉ W.faulty → ¬ OldPending d s) : enabled T W.toFaultModel .tick s := by
  obtain ⟨k, t, ht, hlt, hl⟩ := hlive
  refine ⟨Or.inr ⟨c, hc, k, t, ht, hlt, hl⟩, fun ⟨d, hd, hcd⟩ =>
    hquiet d hd ((canCompute_iff T _ d s).2 hcd), fun pm hpm => ?_⟩
  obtain ⟨hd, hm, hmr⟩ := hpm
  obtain ⟨tm, htm⟩ : ∃ tm, s.sentTime pm.2 = some tm := by
    have : (s.sentTime pm.2).isSome = true := hm
    cases hx : s.sentTime pm.2 with
    | none => rw [hx] at this; cases this
    | some tm => exact ⟨tm, rfl⟩
  have hle := sentTimeLeNow_of_reachable hs pm.2 tm htm
  have hge : s.now ≤ tm := Nat.le_of_not_lt fun hlt' =>
    hold pm.1 hd ⟨pm.2, hm, hmr, tm, htm, hlt'⟩
  have := T.deltaPos
  simp only [deliveryDeadline, htm, Option.getD_some]
  split <;> omega

/-- The clock advances. Assume that from index `k1` on no honest validator can
compute, that the honest timers stay, and that an honest timer of `c` with the
deadline `t` belongs to the step of `c`. Then from each index at or after
`k1` with the clock below `t`, the clock grows. -/
theorem clock_advances (hfin : ∀ p, p ∉ W.faulty → p ∈ W.weights.map Prod.fst)
    (h : Spec T W σ) {k1 : Nat}
    (hquiet : ∀ k, k1 ≤ k → ∀ d, d ∉ W.faulty → ¬ canCompute T W.toFaultModel d (σ k))
    {c : Validator} (hc : c ∉ W.faulty) {kind : TimerKind} {t : Nat}
    (htimer : ∀ k, k1 ≤ k → (σ k).timer c kind = some t ∧ timerLive (σ k) c kind)
    {k : Nat} (hk : k1 ≤ k) (hlt : (σ k).now < t) :
    ∃ k', k ≤ k' ∧ (σ k).now < (σ k').now := by
  apply Classical.byContradiction
  intro hno
  have hconst : ∀ j, k ≤ j → (σ j).now = (σ k).now := fun j hj =>
    Nat.le_antisymm (Nat.le_of_not_lt fun hgt => hno ⟨j, hj, hgt⟩) (now_mono h hj)
  -- No step after `k` is a computation step or a tick.
  have hstepk : ∀ j, k ≤ j → (σ (j + 1)).now = (σ j).now := fun j hj => by
    rw [hconst j hj, hconst (j + 1) (by omega)]
  -- The old count does not grow after `k`.
  obtain ⟨k3, hk3, hc3⟩ := eventually_const (w := fun j => oldCount W (σ j)) (i := k)
    (fun j hj => by
      apply lsum_le
      intro d _
      apply ind_mono
      rintro ⟨hd, hp⟩
      refine ⟨hd, ?_⟩
      rcases h.2.1 j with hn | heq
      · exact oldPending_of_step (reachable_of_spec h j) hn (hstepk j hj) hp
      · rw [heq] at hp; exact hp)
  have hlive : ∀ j, k ≤ j → LiveTimer (σ j) c := fun j hj => by
    obtain ⟨h1, h2⟩ := htimer j (Nat.le_trans hk hj)
    exact ⟨kind, t, h1, by rw [hconst j hj]; exact hlt, h2⟩
  by_cases hsome : ∃ d, d ∉ W.faulty ∧ OldPending d (σ k3)
  · -- A delivery to `d` would decrease the old count.
    obtain ⟨d, hd, hpd⟩ := hsome
    have hpers : ∀ n, OldPending d (σ (k3 + n)) := by
      intro n
      induction n with
      | zero => exact hpd
      | succ n ih =>
        apply Classical.byContradiction
        intro hnp
        have hlt' : oldCount W (σ (k3 + n + 1)) < oldCount W (σ (k3 + n)) := by
          apply lsum_lt (y := d) _ (hfin d hd)
          · exact ind_lt ⟨hd, ih⟩ fun ⟨_, hp⟩ => hnp hp
          · intro e _
            apply ind_mono
            rintro ⟨he, hp⟩
            refine ⟨he, ?_⟩
            rcases h.2.1 (k3 + n) with hn | heq
            · exact oldPending_of_step (reachable_of_spec h _) hn
                (hstepk _ (by omega)) hp
            · rw [heq] at hp; exact hp
        have e1 := hc3 (k3 + n) (by omega)
        have e2 := hc3 (k3 + n + 1) (by omega)
        omega
    have hen : EventuallyAlways σ (FamEnabled T W.toFaultModel (.deliver d)) := by
      refine ⟨k3, fun j hj => ?_⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
      obtain ⟨m, hm, hmr, tm, htm, hlt'⟩ := hpers n
      have havail : m ∈ available (σ (k3 + n)) d :=
        ⟨hm, hmr, fun t' ht' => by rw [htm] at ht'; cases ht'; exact Nat.le_of_lt hlt'⟩
      refine ⟨.deliver d, rfl, fun p hp => by cases hp; exact hd, ⟨m, havail⟩,
        fun heq => ?_⟩
      have := not_oldPending_deliver (T := T) (σ (k3 + n)) d
      rw [heq] at this
      exact this (hpers n)
    obtain ⟨j, hj, a, hfa, _, _, hs, _⟩ := h.2.2 (.deliver d)
      (fun p hp => by cases hp; exact hd) hen k3
    rw [eq_deliver_of_familyOf hfa] at hs
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
    have := hpers (n + 1)
    rw [← Nat.add_assoc, hs] at this
    exact not_oldPending_deliver _ d this
  · -- No honest validator has an old pending message. Thus `tick` is enabled,
    -- and a tick advances the clock.
    have hzero : ∀ j, k3 ≤ j → ∀ d, d ∉ W.faulty → ¬ OldPending d (σ j) := by
      intro j hj d hd hp
      have hpos : 0 < oldCount W (σ j) :=
        lsum_pos (hfin d hd) (by rw [ind_pos ⟨hd, hp⟩]; exact Nat.one_pos)
      have hz : oldCount W (σ k3) = 0 :=
        lsum_eq_zero fun e _ => ind_neg fun ⟨he, hpe⟩ => hsome ⟨e, he, hpe⟩
      have e1 := hc3 j hj
      omega
    have hen : EventuallyAlways σ (FamEnabled T W.toFaultModel .tick) := by
      refine ⟨k3, fun j hj => ?_⟩
      refine ⟨.tick, rfl, (fun p hp => nomatch hp),
        tick_enabled (reachable_of_spec h j) hc (hlive j (by omega))
          (hquiet j (by omega)) (hzero j hj), fun heq => ?_⟩
      have := congrArg State.now heq
      simp [effect] at this
    obtain ⟨j, hj, a, hfa, _, _, hs, _⟩ := h.2.2 .tick (fun p hp => nomatch hp) hen k3
    have ha : a = .tick := by cases a <;> simp_all [familyOf]
    subst ha
    have := hstepk j (by omega)
    rw [hs] at this
    simp [effect] at this

/-- The clock reaches the deadline `t` of a live honest timer, under the
assumptions of `clock_advances`. -/
theorem clock_reaches (hfin : ∀ p, p ∉ W.faulty → p ∈ W.weights.map Prod.fst)
    (h : Spec T W σ) {k1 : Nat}
    (hquiet : ∀ k, k1 ≤ k → ∀ d, d ∉ W.faulty → ¬ canCompute T W.toFaultModel d (σ k))
    {c : Validator} (hc : c ∉ W.faulty) {kind : TimerKind} {t : Nat}
    (htimer : ∀ k, k1 ≤ k → (σ k).timer c kind = some t ∧ timerLive (σ k) c kind) :
    ∃ k, k1 ≤ k ∧ t ≤ (σ k).now := by
  suffices key : ∀ n, ∀ k, k1 ≤ k → t - (σ k).now = n → ∃ k', k1 ≤ k' ∧ t ≤ (σ k').now from
    key _ k1 (Nat.le_refl _) rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k hk hn
    by_cases hlt : (σ k).now < t
    · obtain ⟨k', hkk', hgt⟩ := clock_advances hfin h hquiet hc htimer hk hlt
      exact ih (t - (σ k').now) (by omega) k' (Nat.le_trans hk hkk') rfl
    · exact ⟨k, hk, Nat.le_of_not_lt hlt⟩

end Behavior

end TendermintLean.Termination
