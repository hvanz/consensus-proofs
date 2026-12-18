/-
The safety base of the termination proof: facts about one step of
`PartialSync`, and the state invariants that the later modules cite.

Each state invariant is a theorem about each reachable state.
`reachable_of_spec` carries it to each index of a behavior that satisfies
`Spec`. Each step fact is about a `Next` step, and the behavior forms cover a
stutter too.
-/
import Termination.Spec
import Async.Invariants

namespace TendermintLean.Termination

open TendermintLean.PartialSync TendermintLean.Temporal
open TendermintLean.Byzantine (Context FaultModel)
open TendermintLean.Async (Weighting)

variable {Validator Value : Type} [ctx : Context Validator Value]
  [DecidableEq Validator] [DecidableEq Value]

/-! ## The behavior bridge -/

/-- Each state of a behavior that satisfies `Spec` is reachable. -/
theorem reachable_of_spec {T : Timing} {W : Weighting Validator}
    {σ : Nat → State Validator Value} (h : Spec T W σ) :
    ∀ i, Reachable T W.toFaultModel (σ i)
  | 0 => .init h.1
  | i + 1 => by
    cases h.2.1 i with
    | inl hn =>
      obtain ⟨a, hl, he, hs⟩ := hn
      rw [hs]
      exact .step (reachable_of_spec h i) hl he
    | inr heq =>
      rw [heq]
      exact reachable_of_spec h i

/-- A fact that each `Next` step keeps, and that a stutter keeps, holds
between each index and each later index. -/
theorem spec_step_induction {T : Timing} {W : Weighting Validator}
    {σ : Nat → State Validator Value} (h : Spec T W σ)
    (R : State Validator Value → State Validator Value → Prop)
    (hrefl : ∀ s, R s s) (htrans : ∀ s₁ s₂ s₃, R s₁ s₂ → R s₂ s₃ → R s₁ s₃)
    (hnext : ∀ s s', Next T W.toFaultModel s s' → R s s') :
    ∀ i j, i ≤ j → R (σ i) (σ j) := by
  intro i j hij
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => exact hrefl _
  | succ k ih =>
    have hstep : R (σ (i + k)) (σ (i + k + 1)) := by
      cases h.2.1 (i + k) with
      | inl hn => exact hnext _ _ hn
      | inr heq => rw [heq]; exact hrefl _
    exact htrans _ _ _ (ih (Nat.le_add_right i k)) hstep

/-! ## Facts about one step -/

section Step

variable {T : Timing} {F : FaultModel Validator}

/-- The clock does not go back in one action. -/
theorem now_le_effect (a : Action Validator Value) (s : State Validator Value) :
    s.now ≤ (effect T a s).now := by
  cases a <;> simp [effect, State.broadcast, State.setLocal, State.setStep, State.setTimer,
    State.setTimers, State.setEnteredAt, State.setDecidedRound, State.receiveAvailable]

/-- The clock does not go back in one step. -/
theorem now_le_of_next {s s' : State Validator Value} (h : Next T F s s') :
    s.now ≤ s'.now := by
  obtain ⟨a, _, _, rfl⟩ := h
  exact now_le_effect a s

omit ctx in
/-- A broadcast keeps each sent message sent. -/
theorem sent_subset_broadcast (s : State Validator Value) (p : Validator)
    (m : Message Validator Value) : sent s ⊆ sent (s.broadcast p m) := by
  intro m' hm'
  show (Function.update s.sentTime m (some s.now) m').isSome
  by_cases hm : m' = m
  · subst hm; simp
  · rw [Function.update_of_ne hm]; exact hm'

/-- No action removes a sent message. -/
theorem sent_subset_effect (a : Action Validator Value) (s : State Validator Value) :
    sent s ⊆ sent (effect T a s) := by
  cases a with
  | propose p v => exact sent_subset_broadcast s p _
  | onTimeoutPropose p => exact sent_subset_broadcast s p _
  | onProposalNoPOL p prop => exact sent_subset_broadcast s p _
  | onProposalWithPOL p prop => exact sent_subset_broadcast s p _
  | onPrevoteQuorumValueFirstTime p prop => exact sent_subset_broadcast s p _
  | onPrevoteQuorumNil p => exact sent_subset_broadcast s p _
  | onTimeoutPrevote p => exact sent_subset_broadcast s p _
  | faultyStep p m c => exact sent_subset_broadcast s c _
  | _ => exact fun _ h => h

/-- No step removes a sent message. -/
theorem sent_subset_of_next {s s' : State Validator Value} (h : Next T F s s') :
    sent s ⊆ sent s' := by
  obtain ⟨a, _, _, rfl⟩ := h
  exact sent_subset_effect a s

omit ctx [DecidableEq Value] in
/-- An update of one received set by a union keeps each received set. -/
theorem rcvd_subset_update (r : Validator → Set (Message Validator Value))
    (p q : Validator) (X : Set (Message Validator Value)) :
    r q ⊆ Function.update r p (r p ∪ X) q := by
  by_cases hq : q = p
  · subst hq; simp
  · rw [Function.update_of_ne hq]

/-- No action removes a received message. -/
theorem rcvd_subset_effect (a : Action Validator Value) (s : State Validator Value)
    (q : Validator) : s.rcvd q ⊆ (effect T a s).rcvd q := by
  cases a with
  | propose p v => exact rcvd_subset_update s.rcvd p q _
  | onTimeoutPropose p => exact rcvd_subset_update s.rcvd p q _
  | onProposalNoPOL p prop => exact rcvd_subset_update s.rcvd p q _
  | onProposalWithPOL p prop => exact rcvd_subset_update s.rcvd p q _
  | onPrevoteQuorumValueFirstTime p prop => exact rcvd_subset_update s.rcvd p q _
  | onPrevoteQuorumNil p => exact rcvd_subset_update s.rcvd p q _
  | onTimeoutPrevote p => exact rcvd_subset_update s.rcvd p q _
  | deliver p => exact rcvd_subset_update s.rcvd p q _
  | faultyStep p m c => exact rcvd_subset_update s.rcvd c q _
  | _ => exact fun _ h => h

/-- No step removes a received message. -/
theorem rcvd_subset_of_next {s s' : State Validator Value} (h : Next T F s s')
    (q : Validator) : s.rcvd q ⊆ s'.rcvd q := by
  obtain ⟨a, _, _, rfl⟩ := h
  exact rcvd_subset_effect a s q

/-- An enabled action does not change a decision. -/
theorem decision_stable_effect {a : Action Validator Value} {s : State Validator Value}
    (he : enabled T F a s) (q : Validator) (hq : (s.locals q).decision ≠ none) :
    ((effect T a s).locals q).decision = (s.locals q).decision := by
  cases a with
  | onPrecommitQuorumValue p prop =>
    by_cases hqp : q = p
    · subst hqp; exact absurd he.1 hq
    · simp [effect, State.setLocal, State.setDecidedRound, hqp]
  | _ =>
    simp only [effect, State.broadcast, State.setLocal, State.setStep, State.setTimer,
      State.setTimers, State.setEnteredAt, State.receiveAvailable, Function.update_apply]
    try split
    all_goals simp_all

/-- No step changes a decision. -/
theorem decision_stable_of_next {s s' : State Validator Value} (h : Next T F s s')
    (q : Validator) (hq : (s.locals q).decision ≠ none) :
    (s'.locals q).decision = (s.locals q).decision := by
  obtain ⟨a, _, he, rfl⟩ := h
  exact decision_stable_effect he q hq

end Step

/-! ## The step facts over a behavior -/

section Behavior

variable {T : Timing} {W : Weighting Validator} {σ : Nat → State Validator Value}

/-- The clock does not go back along a behavior. -/
theorem now_mono (h : Spec T W σ) {i j : Nat} (hij : i ≤ j) : (σ i).now ≤ (σ j).now :=
  spec_step_induction h (fun s s' => s.now ≤ s'.now) (fun _ => Nat.le_refl _)
    (fun _ _ _ h₁ h₂ => Nat.le_trans h₁ h₂) (fun _ _ hn => now_le_of_next hn) i j hij

/-- A sent message stays sent along a behavior. -/
theorem sent_mono (h : Spec T W σ) {i j : Nat} (hij : i ≤ j) : sent (σ i) ⊆ sent (σ j) :=
  spec_step_induction h (fun s s' => sent s ⊆ sent s') (fun _ _ h => h)
    (fun _ _ _ h₁ h₂ _ hm => h₂ (h₁ hm)) (fun _ _ hn => sent_subset_of_next hn) i j hij

/-- A received message stays received along a behavior. -/
theorem rcvd_mono (h : Spec T W σ) (q : Validator) {i j : Nat} (hij : i ≤ j) :
    (σ i).rcvd q ⊆ (σ j).rcvd q :=
  spec_step_induction h (fun s s' => s.rcvd q ⊆ s'.rcvd q) (fun _ _ h => h)
    (fun _ _ _ h₁ h₂ _ hm => h₂ (h₁ hm)) (fun _ _ hn => rcvd_subset_of_next hn q) i j hij

/-- A decision stays the same along a behavior. -/
theorem decision_mono (h : Spec T W σ) (q : Validator) {i j : Nat} (hij : i ≤ j)
    (hq : ((σ i).locals q).decision ≠ none) :
    ((σ j).locals q).decision = ((σ i).locals q).decision := by
  have := spec_step_induction h
    (fun s s' => (s.locals q).decision ≠ none →
      (s'.locals q).decision = (s.locals q).decision)
    (fun _ _ => rfl)
    (fun _ _ _ h₁ h₂ hne => by
      have e₁ := h₁ hne
      rw [h₂ (by rw [e₁]; exact hne), e₁])
    (fun _ _ hn hne => decision_stable_of_next hn q hne) i j hij
  exact this hq

end Behavior


/-! ## Simple invariants -/

/-- This tactic unfolds an effect into updates of the fields of the state. The
modules of `Termination/` use it, so it is not local to this module. -/
syntax "unfold_effect" : tactic
macro_rules
  | `(tactic| unfold_effect) =>
    `(tactic| simp only [effect, State.broadcast, State.setLocal, State.setStep, State.setTimer,
      State.setTimers, State.setEnteredAt, State.setDecidedRound, State.receiveAvailable,
      Function.update_apply] at *)

/-- An action changes the local state only of its own validator. -/
theorem effect_locals_of_ne {T : Timing} (a : Action Validator Value)
    (s : State Validator Value) {q : Validator} (h : a.agent ≠ some q) :
    (effect T a s).locals q = s.locals q := by
  cases a <;> simp only [Action.agent, ne_eq, Option.some.injEq] at h <;> unfold_effect <;>
    simp [Ne.symm h]

/-- An action changes the timers only of its own validator. -/
theorem effect_timer_of_ne {T : Timing} (a : Action Validator Value)
    (s : State Validator Value) {q : Validator} (h : a.agent ≠ some q) :
    (effect T a s).timer q = s.timer q := by
  cases a <;> simp only [Action.agent, ne_eq, Option.some.injEq] at h <;> unfold_effect <;>
    simp [Ne.symm h]

/-- Only a decision of `q` changes the decision round of `q`. -/
theorem effect_decidedRound_of_not_decide {T : Timing} (a : Action Validator Value)
    (s : State Validator Value) {q : Validator}
    (h : ¬ ∃ prop, a = .onPrecommitQuorumValue q prop) :
    (effect T a s).decidedRound q = s.decidedRound q := by
  cases a with
  | onPrecommitQuorumValue p prop =>
    have hqp : q ≠ p := fun hqp => h ⟨prop, by rw [hqp]⟩
    simp [effect, State.setDecidedRound, State.setLocal, hqp]
  | _ => rfl

/-- This tactic takes an action `a` and a hypothesis `h : Action.agent a = some
q`. It makes one goal for each constructor of `a`, with `q` as the validator of
the action, and it unfolds the effect. The modules of `Termination/` use it, so
it is not local to this module. -/
syntax "agent_split" ident ident : tactic
macro_rules
  | `(tactic| agent_split $a $h) =>
    `(tactic| (cases $a:ident <;> simp only [Action.agent, Option.some.injEq, reduceCtorEq] at $h:ident <;> subst $h:ident <;> unfold_effect <;> (try simp only [eq_self_iff_true, ite_true] at *)))

/-- Only a decision of `q` changes the decision of `q`. -/
theorem effect_decision_of_not_decide {T : Timing} (a : Action Validator Value)
    (s : State Validator Value) {q : Validator}
    (h : ¬ ∃ prop, a = .onPrecommitQuorumValue q prop) :
    ((effect T a s).locals q).decision = (s.locals q).decision := by
  by_cases hag : Action.agent a = some q
  · agent_split a hag
    all_goals first
      | rfl
      | exact absurd ⟨_, rfl⟩ h
  · rw [effect_locals_of_ne a s hag]

/-- Only the two actions that enter a round change the round of `q`. -/
theorem effect_round_of_not_enter {T : Timing} (a : Action Validator Value)
    (s : State Validator Value) {q : Validator} (h1 : a ≠ .onTimeoutPrecommit q)
    (h2 : ∀ r, a ≠ .skipRound q r) :
    ((effect T a s).locals q).round = (s.locals q).round := by
  by_cases hag : Action.agent a = some q
  · agent_split a hag
    all_goals first
      | rfl
      | exact absurd rfl h1
      | exact absurd rfl (h2 _)
  · rw [effect_locals_of_ne a s hag]

omit [DecidableEq Validator] [DecidableEq Value] ctx in
/-- A lock round at or below a valid round that is at or below `r` is at or
below `r`. -/
theorem roundLeOpt_of_le {l v : Option Nat} {r : Nat} (hl : RoundLeOpt l v)
    (hv : ∀ x ∈ v, x ≤ r) : RoundLeOpt l (some r) := by
  cases l <;> cases v <;> simp_all [RoundLeOpt, Option.mem_def]
  omega

section Simple

variable {T : Timing} {F : FaultModel Validator}

/-- Each received message is a sent message. -/
def RcvdSubsetSent (s : State Validator Value) : Prop :=
  ∀ q, s.rcvd q ⊆ sent s

omit ctx in
/-- A broadcast keeps each received set inside the sent messages. -/
theorem rcvdSubsetSent_broadcast {s : State Validator Value} (h : RcvdSubsetSent s)
    (p : Validator) (m : Message Validator Value) : RcvdSubsetSent (s.broadcast p m) := by
  intro q m' hm'
  show (Function.update s.sentTime m (some s.now) m').isSome = true
  by_cases hmm : m' = m
  · subst hmm; simp
  · rw [Function.update_of_ne hmm]
    have hq : m' ∈ Function.update s.rcvd p (s.rcvd p ∪ {m}) q := hm'
    rw [Function.update_apply] at hq
    split at hq
    · rcases hq with hq | hq
      · exact h _ hq
      · exact absurd hq hmm
    · exact h q hq

/-- Each received set is a subset of the sent messages, in each reachable
state. -/
theorem rcvdSubsetSent_of_reachable {s : State Validator Value} (h : Reachable T F s) :
    RcvdSubsetSent s := by
  induction h with
  | init hi =>
    intro q m hm
    rw [hi.2.2.1 q] at hm
    exact absurd hm (Set.notMem_empty m)
  | @step s a _ _ _ ih =>
    cases a with
    | propose p v => exact rcvdSubsetSent_broadcast ih p _
    | onTimeoutPropose p => exact rcvdSubsetSent_broadcast ih p _
    | onProposalNoPOL p prop => exact rcvdSubsetSent_broadcast ih p _
    | onProposalWithPOL p prop => exact rcvdSubsetSent_broadcast ih p _
    | onPrevoteQuorumValueFirstTime p prop => exact rcvdSubsetSent_broadcast ih p _
    | onPrevoteQuorumNil p => exact rcvdSubsetSent_broadcast ih p _
    | onTimeoutPrevote p => exact rcvdSubsetSent_broadcast ih p _
    | faultyStep p m c => exact rcvdSubsetSent_broadcast ih c _
    | deliver p =>
      intro q m hm
      have hq : m ∈ Function.update s.rcvd p (s.rcvd p ∪ available s p) q := hm
      rw [Function.update_apply] at hq
      split at hq
      · rcases hq with hq | hq
        · exact ih _ hq
        · exact hq.1
      · exact ih q hq
    | _ => exact ih

/-- Each send time is at or below the clock. -/
def SentTimeLeNow (s : State Validator Value) : Prop :=
  ∀ m t, s.sentTime m = some t → t ≤ s.now

/-- Each send time is at or below the clock, in each reachable state. -/
theorem sentTimeLeNow_of_reachable {s : State Validator Value} (h : Reachable T F s) :
    SentTimeLeNow s := by
  induction h with
  | init hi =>
    intro m t hm
    rw [hi.2.1 m] at hm
    cases hm
  | @step s a _ _ _ ih =>
    intro m t hm
    cases a <;> unfold_effect <;>
      first
      | exact ih m t hm
      | omega
      | (have := ih m t hm; omega)
      | (split at hm
         · cases hm; exact Nat.le_refl _
         · exact ih m t hm)

/-- Each decision is a valid value. -/
theorem validity_of_reachable {s : State Validator Value} (h : Reachable T F s) :
    ∀ q v, (s.locals q).decision = some v → ctx.valid v := by
  induction h with
  | init hi =>
    intro q v hv
    rw [hi.1 q] at hv
    cases hv
  | @step s a _ _ he ih =>
    intro q v hv
    cases a with
    | onPrecommitQuorumValue p prop =>
      unfold_effect
      split at hv
      · cases hv; exact he.2.2.2
      · exact ih q v hv
    | _ =>
      unfold_effect
      first
      | exact ih q v hv
      | (split at hv
         · exact ih _ v hv
         · exact ih q v hv)

/-- A validator in the step `decided` has decided. -/
def DecidedStep (s : State Validator Value) : Prop :=
  ∀ q, (s.locals q).decision = none → (s.locals q).step ≠ .decided

/-- A validator in the step `decided` has decided, in each reachable state. -/
theorem decidedStep_of_reachable {s : State Validator Value} (h : Reachable T F s) :
    DecidedStep s := by
  induction h with
  | init hi =>
    intro q _
    rw [hi.1 q]
    simp [Byzantine.LocalState.init]
  | @step s a _ _ _ ih =>
    intro q hq
    cases a <;> unfold_effect <;>
      first
      | exact ih q hq
      | (split at hq <;> split <;> simp_all [DecidedStep])
      | (split <;> simp_all [DecidedStep])

/-- A validator in the step `propose` has a propose timer. -/
def ProposeTimerArmed (s : State Validator Value) : Prop :=
  ∀ q, (s.locals q).step = .propose → s.timer q .propose ≠ none

/-- A validator in the step `propose` has a propose timer, in each reachable
state. -/
theorem proposeTimerArmed_of_reachable {s : State Validator Value} (h : Reachable T F s) :
    ProposeTimerArmed s := by
  induction h with
  | init hi =>
    intro q _
    rw [hi.2.2.2.1 q]
    simp
  | @step s a _ _ _ ih =>
    intro q hq
    cases a <;> unfold_effect <;> (try split at hq) <;> (try split) <;>
      simp_all [ProposeTimerArmed, resetTimers]

/-- The valid round of a validator is at or below its round. -/
def ValidBelowRound (s : State Validator Value) : Prop :=
  ∀ q, ∀ x ∈ (s.locals q).valid.round, x ≤ (s.locals q).round

/-- The valid round of a validator is at or below its round, in each reachable
state. -/
theorem validBelowRound_of_reachable {s : State Validator Value} (h : Reachable T F s) :
    ValidBelowRound s := by
  induction h with
  | init hi =>
    intro q x hx
    rw [hi.1 q] at hx
    cases hx
  | @step s a _ _ he ih =>
    intro q x hx
    by_cases hag : Action.agent a = some q
    · agent_split a hag
      all_goals
        simp only [enabled] at he
        (try dsimp only at hx ⊢)
        first
        | exact ih _ x hx
        | (cases hx; exact Nat.le_refl _)
        | (have := ih _ x hx; omega)
        | (have := ih _ x hx; have := he.2.2; omega)
    · rw [effect_locals_of_ne a s hag] at hx ⊢
      exact ih q x hx


/-- The lock round of a validator is at or below its valid round. -/
def LockedLeValid (s : State Validator Value) : Prop :=
  ∀ q, RoundLeOpt (s.locals q).locked.round (s.locals q).valid.round

/-- The lock round of a validator is at or below its valid round, in each
reachable state. -/
theorem lockedLeValid_of_reachable {s : State Validator Value} (h : Reachable T F s) :
    LockedLeValid s := by
  induction h with
  | init hi =>
    intro q
    rw [hi.1 q]
    simp [Byzantine.LocalState.init, LockState.unset, RoundLeOpt]
  | @step s a hs _ _ ih =>
    intro q
    by_cases hag : Action.agent a = some q
    · have hv := validBelowRound_of_reachable hs q
      have hl := ih q
      agent_split a hag
      all_goals
        (try dsimp only)
        first
        | exact hl
        | exact roundLeOpt_of_le hl hv
        | (simp [RoundLeOpt]; done)
    · rw [effect_locals_of_ne a s hag]
      exact ih q

/-- A validator in the step `prevote` holds its own prevote of its round, and
a validator in the step `precommit` holds its own precommit of its round. -/
def SelfVoteEvidence (s : State Validator Value) : Prop :=
  ∀ q, ((s.locals q).step = .prevote → ∃ v, prevoteMsg q (s.locals q).round v ∈ s.rcvd q)
    ∧ ((s.locals q).step = .precommit →
        ∃ v, precommitMsg q (s.locals q).round v ∈ s.rcvd q)

/-- `SelfVoteEvidence` holds in each reachable state. -/
theorem selfVoteEvidence_of_reachable {s : State Validator Value} (h : Reachable T F s) :
    SelfVoteEvidence s := by
  induction h with
  | init hi =>
    intro q
    rw [hi.1 q]
    simp [Byzantine.LocalState.init]
  | @step s a _ _ _ ih =>
    intro q
    have hsub := rcvd_subset_effect (T := T) a s q
    by_cases hag : Action.agent a = some q
    · have ihq := ih q
      agent_split a hag
      all_goals
        (try dsimp only at hsub ⊢)
        refine ⟨fun hst => ?_, fun hst => ?_⟩
        all_goals first
          | exact ⟨_, Or.inr rfl⟩
          | (simp at hst; done)
          | (obtain ⟨v, hv⟩ := ihq.1 hst; exact ⟨v, hsub hv⟩)
          | (obtain ⟨v, hv⟩ := ihq.2 hst; exact ⟨v, hsub hv⟩)
    · rw [effect_locals_of_ne a s hag]
      exact ⟨fun hst => (ih q).1 hst |>.elim fun v hv => ⟨v, hsub hv⟩,
        fun hst => (ih q).2 hst |>.elim fun v hv => ⟨v, hsub hv⟩⟩

/-- A validator has a decision round if and only if it has decided. -/
def DecidedRoundConsistent (s : State Validator Value) : Prop :=
  ∀ q, s.decidedRound q = none ↔ (s.locals q).decision = none

/-- `DecidedRoundConsistent` holds in each reachable state. -/
theorem decidedRoundConsistent_of_reachable {s : State Validator Value}
    (h : Reachable T F s) : DecidedRoundConsistent s := by
  induction h with
  | init hi =>
    intro q
    rw [hi.1 q, hi.2.2.2.2.2.2 q]
    simp [Byzantine.LocalState.init]
  | @step s a _ _ he ih =>
    intro q
    by_cases hd : ∃ prop, a = .onPrecommitQuorumValue q prop
    · obtain ⟨prop, rfl⟩ := hd
      simp [effect, State.setDecidedRound, State.setLocal]
    · rw [effect_decidedRound_of_not_decide a s hd, effect_decision_of_not_decide a s hd]
      exact ih q

/-- A decision round of `q` has a precommit quorum for the decision of `q` in
`rcvd q`, and a proposal for that decision from the proposer of that round in
`rcvd q`. -/
def DecidedBacked (F : FaultModel Validator) (s : State Validator Value) : Prop :=
  ∀ q r, s.decidedRound q = some r →
    Byzantine.ExistsPrecommitQuorum F (s.rcvd q) (s.locals q).decision r
    ∧ ∃ prop ∈ Byzantine.proposalsFromProposerAt (s.rcvd q) r,
        (s.locals q).decision = some prop.value

/-- `DecidedBacked` holds in each reachable state. -/
theorem decidedBacked_of_reachable {s : State Validator Value} (h : Reachable T F s) :
    DecidedBacked F s := by
  induction h with
  | init hi =>
    intro q r hr
    rw [hi.2.2.2.2.2.2 q] at hr
    cases hr
  | @step s a hs _ he ih =>
    intro q r hr
    by_cases hd : ∃ prop, a = .onPrecommitQuorumValue q prop
    · obtain ⟨prop, rfl⟩ := hd
      simp [effect, State.setDecidedRound, State.setLocal] at hr ⊢
      subst hr
      exact ⟨he.2.2.1, prop, he.2.1, rfl⟩
    · rw [effect_decidedRound_of_not_decide a s hd] at hr
      have hn : (s.locals q).decision ≠ none := fun hn =>
        absurd ((decidedRoundConsistent_of_reachable hs q).2 hn) (by rw [hr]; simp)
      have hsub := rcvd_subset_effect (T := T) a s q
      rw [effect_decision_of_not_decide a s hd]
      obtain ⟨hq, prop, hp, hv⟩ := ih q r hr
      exact ⟨Async.existsPrecommitQuorum_mono F hsub _ r hq, prop,
        Async.proposalsFromProposerAt_mono hsub r hp, hv⟩

/-- A decision round does not change in a step. -/
theorem decidedRound_stable_of_next {s s' : State Validator Value} (hs : Reachable T F s)
    (h : Next T F s s') {q : Validator} {r : Nat} (hr : s.decidedRound q = some r) :
    s'.decidedRound q = some r := by
  obtain ⟨a, _, he, rfl⟩ := h
  by_cases hd : ∃ prop, a = .onPrecommitQuorumValue q prop
  · obtain ⟨prop, rfl⟩ := hd
    have hn : (s.locals q).decision ≠ none := fun hn =>
      absurd ((decidedRoundConsistent_of_reachable hs q).2 hn) (by rw [hr]; simp)
    exact absurd he.1 hn
  · rw [effect_decidedRound_of_not_decide a s hd]
    exact hr

end Simple

/-! ## Sent messages and the round clock -/

/-- This function orders the steps of a round. -/
def stepRank : Step → Nat
  | .propose => 0
  | .prevote => 1
  | .precommit => 2
  | .decided => 3

/-- The local state `l'` is at or after `l`: its round is at or above the
round of `l`, and in the same round its step is at or after the step of
`l`. -/
def LocalAdvance (l l' : Byzantine.LocalState Value) : Prop :=
  l.round ≤ l'.round ∧ (l'.round = l.round → stepRank l.step ≤ stepRank l'.step)

section Sent

variable {T : Timing} {F : FaultModel Validator}

/-- An enabled action moves each local state forward. -/
theorem localAdvance_effect {a : Action Validator Value} {s : State Validator Value}
    (he : enabled T F a s) (q : Validator) :
    LocalAdvance (s.locals q) ((effect T a s).locals q) := by
  by_cases hag : Action.agent a = some q
  · agent_split a hag
    all_goals
      simp only [enabled] at he
      unfold LocalAdvance
      (try dsimp only)
      first
      | exact ⟨Nat.le_refl _, fun _ => Nat.le_refl _⟩
      | (refine ⟨Nat.le_succ _, fun h => ?_⟩; omega)
      | (refine ⟨Nat.le_of_lt he.2.2, fun h => ?_⟩; omega)
      | (refine ⟨Nat.le_refl _, fun _ => ?_⟩
         cases hst : (s.locals _).step <;> simp_all [stepRank])
  · rw [effect_locals_of_ne a s hag]
    exact ⟨Nat.le_refl _, fun _ => Nat.le_refl _⟩

/-- An honest sent message is at or below the round of its sender. A prevote
of the round of its sender means that the sender left the step `propose`. A
precommit of the round of its sender means that the sender is in the step
`precommit` or `decided`. -/
def HonestSentOK (F : FaultModel Validator) (s : State Validator Value)
    (m : Message Validator Value) : Prop :=
  ∀ p, m.sender = some p → p ∉ F.faulty →
    m.round ≤ (s.locals p).round
    ∧ (∀ v, m = .vote v → v.kind = .prevote → v.round = (s.locals p).round →
        (s.locals p).step ≠ .propose)
    ∧ (∀ v, m = .vote v → v.kind = .precommit → v.round = (s.locals p).round →
        (s.locals p).step = .precommit ∨ (s.locals p).step = .decided)

/-- Each sent message satisfies `HonestSentOK`. -/
def SentInv (F : FaultModel Validator) (s : State Validator Value) : Prop :=
  ∀ m ∈ sent s, HonestSentOK F s m

omit [DecidableEq Validator] [DecidableEq Value] ctx in
/-- `HonestSentOK` stays true when each local state moves forward. -/
theorem honestSentOK_mono {s s' : State Validator Value}
    (hadv : ∀ q, LocalAdvance (s.locals q) (s'.locals q)) {m : Message Validator Value}
    (h : HonestSentOK F s m) : HonestSentOK F s' m := by
  intro p hp hf
  obtain ⟨h1, h2, h3⟩ := h p hp hf
  obtain ⟨hr, hst⟩ := hadv p
  refine ⟨Nat.le_trans h1 hr, fun v hv hk hr' => ?_, fun v hv hk hr' => ?_⟩
  · subst hv
    have heq : (s'.locals p).round = (s.locals p).round := by
      simp only [Message.round] at h1; omega
    have hrank := hst heq
    have hne := h2 v rfl hk (by omega)
    revert hrank hne
    cases (s.locals p).step <;> cases (s'.locals p).step <;> simp [stepRank]
  · subst hv
    have heq : (s'.locals p).round = (s.locals p).round := by
      simp only [Message.round] at h1; omega
    have hrank := hst heq
    have hpc := h3 v rfl hk (by omega)
    revert hrank hpc
    cases (s.locals p).step <;> cases (s'.locals p).step <;> simp [stepRank]

omit ctx in
/-- A message sent after a broadcast of `M` was sent before, or is `M`. -/
theorem mem_sent_broadcast {s : State Validator Value} {p : Validator}
    {M m : Message Validator Value} (hm : m ∈ sent (s.broadcast p M)) :
    m ∈ sent s ∨ m = M := by
  by_cases hmM : m = M
  · exact Or.inr hmM
  · left
    have h : (Function.update s.sentTime M (some s.now) m).isSome = true := hm
    rw [Function.update_of_ne hmM] at h
    exact h

/-- Each sent message satisfies `HonestSentOK`, in each reachable state. -/
theorem sentInv_of_reachable {s : State Validator Value} (h : Reachable T F s) :
    SentInv F s := by
  induction h with
  | @init s hi =>
    intro m hm
    have h0 : (s.sentTime m).isSome = true := hm
    rw [hi.2.1 m] at h0
    cases h0
  | @step s a _ hl he ih =>
    intro m hm
    by_cases hold : m ∈ sent s
    · exact honestSentOK_mono (localAdvance_effect he) (ih m hold)
    · cases a with
      | faultyStep p M c =>
        obtain rfl := (mem_sent_broadcast (p := c) hm).resolve_left hold
        intro p' hs hf
        rw [he.1] at hs
        cases hs
        exact absurd hl hf
      | propose p v | onTimeoutPropose p | onProposalNoPOL p _ | onProposalWithPOL p _
      | onPrevoteQuorumValueFirstTime p _ | onPrevoteQuorumNil p | onTimeoutPrevote p =>
        obtain rfl := (mem_sent_broadcast (p := p) hm).resolve_left hold
        intro p' hs _
        simp only [Byzantine.proposalMsg, prevoteMsg, precommitMsg, Message.sender,
          Option.some.injEq] at hs
        subst hs
        simp only [enabled] at he
        unfold_effect
        simp_all [Byzantine.proposalMsg, prevoteMsg, precommitMsg, Message.round]
      | _ => exact absurd hm hold

/-- A send time does not change in an action from a reachable state. An
honest broadcast sends a new message, by its guard and `SentInv`, and a faulty
step sends a new message by its guard. -/
theorem sentTime_stable_effect {a : Action Validator Value} {s : State Validator Value}
    (hs : Reachable T F s) (hl : legal F a) (he : enabled T F a s)
    {m : Message Validator Value} {t : Nat} (hm : s.sentTime m = some t) :
    (effect T a s).sentTime m = some t := by
  have hinv := sentInv_of_reachable hs
  have hsent : m ∈ sent s := by
    show (s.sentTime m).isSome = true
    rw [hm]; rfl
  have key : ∀ (p : Validator) (M : Message Validator Value), m ≠ M →
      (s.broadcast p M).sentTime m = some t := fun p M hne => by
    show Function.update s.sentTime M (some s.now) m = some t
    rw [Function.update_of_ne hne]
    exact hm
  cases a with
  | propose p v =>
    apply key p
    rintro rfl
    exact he.2.2.1 ⟨_, ⟨hsent, rfl⟩, rfl⟩
  | onTimeoutPropose p | onProposalNoPOL p _ | onProposalWithPOL p _ =>
    apply key p
    rintro rfl
    exact (hinv _ hsent p rfl (hl p rfl)).2.1 _ rfl rfl rfl he.1
  | onPrevoteQuorumValueFirstTime p _ | onPrevoteQuorumNil p | onTimeoutPrevote p =>
    apply key p
    rintro rfl
    rcases (hinv _ hsent p rfl (hl p rfl)).2.2 _ rfl rfl rfl with h | h <;>
      rw [he.1] at h <;> cases h
  | faultyStep p M c =>
    apply key c
    rintro rfl
    rw [he.2.1] at hm
    cases hm
  | _ => exact hm

/-- A send time does not change in a step from a reachable state. -/
theorem sentTime_stable_of_next {s s' : State Validator Value} (hs : Reachable T F s)
    (h : Next T F s s') {m : Message Validator Value} {t : Nat}
    (hm : s.sentTime m = some t) : s'.sentTime m = some t := by
  obtain ⟨a, hl, he, rfl⟩ := h
  exact sentTime_stable_effect hs hl he hm

omit [DecidableEq Validator] [DecidableEq Value] ctx in
/-- A sender of a message of round `r` in a pool has a message of round `r` in
the pool. -/
theorem exists_msg_of_mem_sendersOfAnyMessageAt {X : Set (Message Validator Value)}
    {r : Nat} {c : Validator} (h : c ∈ Byzantine.sendersOfAnyMessageAt X r) :
    ∃ m ∈ X, m.sender = some c ∧ m.round = r := by
  rcases h with (⟨pr, ⟨hpr, hr⟩, hs⟩ | ⟨v, ⟨hv, _⟩, hr, hs⟩) | ⟨v, ⟨hv, _⟩, hr, hs⟩
  · exact ⟨.prop pr, hpr, hs, hr⟩
  · exact ⟨.vote v, hv, by rw [← hs]; rfl, hr⟩
  · exact ⟨.vote v, hv, by rw [← hs]; rfl, hr⟩

/-- Each round is at or below the clock, and each precommit timer is above
the round of its validator. -/
def RoundClock (s : State Validator Value) : Prop :=
  ∀ q, (s.locals q).round ≤ s.now
    ∧ ∀ t, s.timer q .precommit = some t → (s.locals q).round + 1 ≤ t

/-- `RoundClock` holds in each reachable state. -/
theorem roundClock_of_reachable {s : State Validator Value} (h : Reachable T F s) :
    RoundClock s := by
  induction h with
  | init hi =>
    intro q
    rw [hi.1 q, hi.2.2.2.1 q, hi.2.2.2.2.1]
    simp [Byzantine.LocalState.init]
  | @step s a hs _ he ih =>
    intro q
    have hnow := now_le_effect (T := T) a s
    have hpc : ∀ r, 1 ≤ T.precommit r := fun r => by
      have := T.t0PrecommitPos
      simp only [Timing.precommit]
      omega
    have hskip : ∀ p r, Byzantine.ExistsWeakQuorumAt F (s.rcvd p) r → r ≤ s.now := by
      rintro p r ⟨W, hW, hsub⟩
      obtain ⟨c, hcW, hcf⟩ := F.weakQuorumHasHonest W hW
      obtain ⟨m, hm, hms, hmr⟩ := exists_msg_of_mem_sendersOfAnyMessageAt (hsub hcW)
      have h1 := ((sentInv_of_reachable hs) m (rcvdSubsetSent_of_reachable hs p hm) c hms hcf).1
      have h2 := (ih c).1
      omega
    by_cases hag : Action.agent a = some q
    · have ihq := ih q
      agent_split a hag
      all_goals
        simp only [enabled] at he
        (try dsimp only at *)
        obtain ⟨h1, h2⟩ := ihq
        first
        -- The actions that keep the round, the clock and the precommit timer.
        | exact ⟨h1, h2⟩
        -- The actions that keep the round and the clock, and change another
        -- timer. `scheduleTimeoutPrecommit` sets the precommit timer to
        -- `now + precommit round`, which is above the round by `hpc`.
        | (refine ⟨h1, fun t ht => ?_⟩
           simp at ht
           first
           | exact h2 t ht
           | (rw [← ht]; exact Nat.add_le_add h1 (hpc _)))
        -- The two actions that enter a round, and reset the timers.
        -- `onTimeoutPrecommit` enters `round + 1`, at or below its expired
        -- precommit timer. `skipRound` enters `r`, which `hskip` bounds.
        | (refine ⟨?_, fun t ht => ?_⟩
           · first
             | (obtain ⟨t', ht', hle⟩ := he.2; have := h2 t' ht'; omega)
             | exact hskip _ _ he.2.1
           · simp [resetTimers] at ht)
    · rw [effect_locals_of_ne a s hag, effect_timer_of_ne a s hag]
      obtain ⟨h1, h2⟩ := ih q
      exact ⟨Nat.le_trans h1 hnow, h2⟩

end Sent

end TendermintLean.Termination
