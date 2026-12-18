/-
The computation steps of an honest validator.

If an honest validator can compute, then it eventually takes a computation
step. Until it does, no other step changes its local state or its timers,
each guard of a computation action only grows with `rcvd`, `now` and the sent
messages of other senders, and the family of the action stays enabled. Weak
fairness then gives the step.
-/
import Termination.Base

namespace TendermintLean.Termination

open TendermintLean.PartialSync TendermintLean.Temporal
open TendermintLean.Byzantine (Context FaultModel)
open TendermintLean.Async (Weighting)

variable {Validator Value : Type} [ctx : Context Validator Value]
  [DecidableEq Validator] [DecidableEq Value]

section Steps

variable {T : Timing} {F : FaultModel Validator}

/-- A family of computation actions: each family other than the deliveries
and `tick`. -/
def Family.isComputation : Family Validator → Prop
  | .deliver _ | .tick => False
  | _ => True

omit ctx [DecidableEq Validator] [DecidableEq Value] in
/-- The family of an action has the agent of the action. -/
theorem familyOf_agent {a : Action Validator Value} {f : Family Validator}
    (h : familyOf a = some f) : f.agent = a.agent := by
  cases a <;> simp only [familyOf, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

omit ctx [DecidableEq Validator] [DecidableEq Value] in
/-- An action is a computation action if and only if its family is a family of
computation actions. -/
theorem isComputation_iff_familyOf {a : Action Validator Value} {f : Family Validator}
    (h : familyOf a = some f) : a.isComputation ↔ f.isComputation := by
  cases a <;> simp only [familyOf, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    exact Iff.rfl

/-- A computation step of `c` from `s` to `s'`. -/
def CompStep (T : Timing) (F : FaultModel Validator) (c : Validator)
    (s s' : State Validator Value) : Prop :=
  ∃ a, a.isComputation ∧ a.agent = some c ∧ legal F a ∧ enabled T F a s ∧ s' = effect T a s

/-- An enabled computation action changes the state. -/
theorem effect_ne_of_computation {a : Action Validator Value} {s : State Validator Value}
    (ha : a.isComputation) (he : enabled T F a s) : effect T a s ≠ s := by
  intro heq
  have hloc := fun p => congrArg (fun x : State Validator Value => x.locals p) heq
  have htim := fun p k => congrArg (fun x : State Validator Value => x.timer p k) heq
  cases a with
  | propose p v =>
    have hst := congrArg (fun x : State Validator Value =>
      x.sentTime (Byzantine.proposalMsg p (s.locals p).round v (s.locals p).valid.round)) heq
    simp [effect, State.broadcast] at hst
    have hin : Byzantine.proposalMsg p (s.locals p).round v (s.locals p).valid.round
        ∈ sent s := by
      show (s.sentTime _).isSome = true
      rw [← hst]; rfl
    exact he.2.2.1 ⟨⟨some p, (s.locals p).round, v, (s.locals p).valid.round⟩,
      ⟨hin, rfl⟩, rfl⟩
  | onTimeoutPropose p | onProposalNoPOL p _ | onProposalWithPOL p _ =>
    have := hloc p
    simp [effect, State.broadcast, State.setStep, State.setLocal, State.setTimer,
      State.setTimers] at this
    have h2 := congrArg Byzantine.LocalState.step this
    rw [he.1] at h2
    cases h2
  | scheduleTimeoutPrevote p =>
    have := htim p .prevote
    simp [effect, State.setTimer, State.setTimers, he.2.1] at this
  | onPrevoteQuorumValueFirstTime p _ | onPrevoteQuorumNil p | onTimeoutPrevote p =>
    have := hloc p
    simp [effect, State.broadcast, State.setStep, State.setLocal, State.setTimer,
      State.setTimers] at this
    have h2 := congrArg Byzantine.LocalState.step this
    rw [he.1] at h2
    cases h2
  | onPrevoteQuorumValueLateUpdate p _ =>
    have := hloc p
    simp [effect, State.setLocal] at this
    have h2 := congrArg (fun l => l.valid.round) this
    simp only at h2
    have := he.2.1 _ (by rw [← h2]; rfl)
    omega
  | scheduleTimeoutPrecommit p =>
    have := htim p .precommit
    simp [effect, State.setTimer, State.setTimers, he.2.1] at this
  | onPrecommitQuorumValue p _ =>
    have := hloc p
    simp [effect, State.setLocal, State.setDecidedRound] at this
    have h2 := congrArg Byzantine.LocalState.decision this
    rw [he.1] at h2
    cases h2
  | onTimeoutPrecommit p =>
    have := hloc p
    simp [effect, State.setLocal, State.setTimers, State.setEnteredAt] at this
    have h2 := congrArg Byzantine.LocalState.round this
    simp at h2
  | skipRound p r =>
    have := hloc p
    simp [effect, State.setLocal, State.setTimers, State.setEnteredAt] at this
    have h2 := congrArg Byzantine.LocalState.round this
    simp only at h2
    have := he.2.2
    omega
  | deliver _ | faultyStep _ _ _ | tick => exact ha.elim

omit [DecidableEq Validator] [DecidableEq Value] in
/-- A computation guard of `c` stays true when the local state and the timers
of `c` stay, `rcvd c` and the clock grow, and no new message of `c` is
sent. -/
theorem enabled_mono {a : Action Validator Value} {c : Validator}
    {s s' : State Validator Value} (ha : a.isComputation) (hag : a.agent = some c)
    (hloc : s'.locals c = s.locals c) (htim : s'.timer c = s.timer c)
    (hrcvd : s.rcvd c ⊆ s'.rcvd c) (hnow : s.now ≤ s'.now)
    (hown : ∀ m ∈ sent s', m.sender = some c → m ∈ sent s)
    (he : enabled T F a s) : enabled T F a s' := by
  have hag' : ∀ p, a.agent = some p → p = c := fun p hp => by rw [hag] at hp; cases hp; rfl
  cases a with
  | deliver _ | faultyStep _ _ _ | tick => exact ha.elim
  | propose p v =>
    obtain rfl := hag' p rfl
    obtain ⟨h1, h2, h3, h4⟩ := he
    refine ⟨by rw [hloc]; exact h1, by rw [hloc]; exact h2, ?_, by rw [hloc]; exact h4⟩
    rw [hloc]
    exact fun ⟨m, hm, hms⟩ => h3 ⟨m, ⟨hown _ hm.1 hms, hm.2⟩, hms⟩
  | onTimeoutPropose p | onTimeoutPrevote p | onTimeoutPrecommit p =>
    obtain rfl := hag' p rfl
    obtain ⟨h1, t, ht, hle⟩ := he
    exact ⟨by rw [hloc]; exact h1, t, by rw [htim]; exact ht, Nat.le_trans hle hnow⟩
  | onProposalNoPOL p prop =>
    obtain rfl := hag' p rfl
    obtain ⟨h1, h2, h3⟩ := he
    refine ⟨by rw [hloc]; exact h1, ?_, h3⟩
    rw [hloc]; exact Async.proposalsFromProposerAt_mono hrcvd _ h2
  | onProposalWithPOL p prop =>
    obtain rfl := hag' p rfl
    obtain ⟨h1, h2, vr, hvr, hlt, hq⟩ := he
    refine ⟨by rw [hloc]; exact h1, ?_, vr, hvr, by rw [hloc]; exact hlt,
      Async.existsPrevoteQuorum_mono F hrcvd _ _ hq⟩
    rw [hloc]; exact Async.proposalsFromProposerAt_mono hrcvd _ h2
  | scheduleTimeoutPrevote p =>
    obtain rfl := hag' p rfl
    obtain ⟨h1, h2, h3⟩ := he
    refine ⟨by rw [hloc]; exact h1, by rw [htim]; exact h2, ?_⟩
    rw [hloc]; exact Async.existsAnyPrevoteQuorum_mono F hrcvd _ h3
  | onPrevoteQuorumValueFirstTime p prop =>
    obtain rfl := hag' p rfl
    obtain ⟨h1, h2, h3, h4⟩ := he
    simp only [enabled]
    rw [hloc]
    exact ⟨h1, Async.proposalsFromProposerAt_mono hrcvd _ h2,
      Async.existsPrevoteQuorum_mono F hrcvd _ _ h3, h4⟩
  | onPrevoteQuorumValueLateUpdate p prop =>
    obtain rfl := hag' p rfl
    obtain ⟨h1, h2, h3, h4, h5⟩ := he
    simp only [enabled]
    rw [hloc]
    exact ⟨h1, h2, Async.proposalsFromProposerAt_mono hrcvd _ h3,
      Async.existsPrevoteQuorum_mono F hrcvd _ _ h4, h5⟩
  | onPrevoteQuorumNil p =>
    obtain rfl := hag' p rfl
    obtain ⟨h1, h2⟩ := he
    simp only [enabled]
    rw [hloc]
    exact ⟨h1, Async.existsPrevoteQuorum_mono F hrcvd _ _ h2⟩
  | scheduleTimeoutPrecommit p =>
    obtain rfl := hag' p rfl
    obtain ⟨h1, h2, h3⟩ := he
    refine ⟨by rw [hloc]; exact h1, by rw [htim]; exact h2, ?_⟩
    rw [hloc]; exact Async.existsAnyPrecommitQuorum_mono F hrcvd _ h3
  | onPrecommitQuorumValue p prop =>
    obtain rfl := hag' p rfl
    obtain ⟨h1, h2, h3, h4⟩ := he
    refine ⟨by rw [hloc]; exact h1, Async.proposalsFromProposerAt_mono hrcvd _ h2,
      Async.existsPrecommitQuorum_mono F hrcvd _ _ h3, h4⟩
  | skipRound p r =>
    obtain rfl := hag' p rfl
    obtain ⟨h1, h2, h3⟩ := he
    simp only [enabled]
    rw [hloc]
    exact ⟨h1, Async.existsWeakQuorumAt_mono F hrcvd _ h2, h3⟩

/-- A message that an enabled action adds to the sent messages has the agent
of the action as its sender. -/
theorem sender_of_mem_sent_effect {a : Action Validator Value} {s : State Validator Value}
    (he : enabled T F a s) {m : Message Validator Value} (hm : m ∈ sent (effect T a s)) :
    m ∈ sent s ∨ m.sender = a.agent := by
  cases a with
  | propose p v | onTimeoutPropose p | onProposalNoPOL p _ | onProposalWithPOL p _
  | onPrevoteQuorumValueFirstTime p _ | onPrevoteQuorumNil p | onTimeoutPrevote p =>
    rcases mem_sent_broadcast (p := p) hm with h | h
    · exact Or.inl h
    · subst h; exact Or.inr rfl
  | faultyStep p M c =>
    rcases mem_sent_broadcast (p := c) hm with h | h
    · exact Or.inl h
    · subst h; exact Or.inr he.1
  | _ => exact Or.inl hm

/-- An action that is not a computation action of the honest validator `c`
keeps the local state and the timers of `c`, grows `rcvd c` and the clock, and
sends no new message of `c`. -/
theorem frozen_effect {c : Validator} (hc : c ∉ F.faulty) {a : Action Validator Value}
    {s : State Validator Value} (hl : legal F a) (he : enabled T F a s)
    (hnc : ¬ (a.isComputation ∧ a.agent = some c)) :
    (effect T a s).locals c = s.locals c ∧ (effect T a s).timer c = s.timer c
      ∧ s.rcvd c ⊆ (effect T a s).rcvd c ∧ s.now ≤ (effect T a s).now
      ∧ ∀ m ∈ sent (effect T a s), m.sender = some c → m ∈ sent s := by
  by_cases hag : a.agent = some c
  · have hcomp : ¬ a.isComputation := fun h => hnc ⟨h, hag⟩
    cases a with
    | deliver p =>
      simp only [Action.agent, Option.some.injEq] at hag
      subst hag
      exact ⟨rfl, rfl, rcvd_subset_effect _ s _, Nat.le_refl _, fun m hm _ => hm⟩
    | faultyStep p _ _ =>
      simp only [Action.agent, Option.some.injEq] at hag
      subst hag
      exact absurd hl hc
    | tick => simp [Action.agent] at hag
    | _ => exact absurd trivial hcomp
  · refine ⟨effect_locals_of_ne a s hag, effect_timer_of_ne a s hag,
      rcvd_subset_effect a s c, now_le_effect a s, fun m hm hms => ?_⟩
    rcases sender_of_mem_sent_effect he hm with h | h
    · exact h
    · rw [hms] at h; exact absurd h.symm hag

/-- A step that is not a computation step of the honest validator `c` keeps
the local state and the timers of `c`, grows `rcvd c` and the clock, and sends
no new message of `c`. -/
theorem frozen_of_not_compStep {c : Validator} (hc : c ∉ F.faulty)
    {s s' : State Validator Value} (hstep : Next T F s s' ∨ s' = s)
    (hnc : ¬ CompStep T F c s s') :
    s'.locals c = s.locals c ∧ s'.timer c = s.timer c ∧ s.rcvd c ⊆ s'.rcvd c
      ∧ s.now ≤ s'.now ∧ ∀ m ∈ sent s', m.sender = some c → m ∈ sent s := by
  rcases hstep with ⟨a, hl, he, rfl⟩ | rfl
  · exact frozen_effect hc hl he fun ⟨h1, h2⟩ => hnc ⟨a, h1, h2, hl, he, rfl⟩
  · exact ⟨rfl, rfl, fun _ h => h, Nat.le_refl _, fun m hm _ => hm⟩

end Steps

/-! ## The computation step of an honest validator -/

section Behavior

variable {T : Timing} {W : Weighting Validator} {σ : Nat → State Validator Value}

/-- An honest validator that can compute eventually takes a computation
step. -/
theorem compStep_eventually (h : Spec T W σ) {c : Validator} (hc : c ∉ W.faulty)
    {j : Nat} (hcomp : canCompute T W.toFaultModel c (σ j)) :
    ∃ k, j ≤ k ∧ CompStep T W.toFaultModel c (σ k) (σ (k + 1)) := by
  obtain ⟨a, ha, hag, he⟩ := hcomp
  apply Classical.byContradiction
  intro hno
  have hnc : ∀ k, j ≤ k → ¬ CompStep T W.toFaultModel c (σ k) (σ (k + 1)) :=
    fun k hk hs => hno ⟨k, hk, hs⟩
  -- The guard of `a` stays true from `j` on.
  have hen : ∀ n, enabled T W.toFaultModel a (σ (j + n)) := by
    intro n
    induction n with
    | zero => exact he
    | succ n ih =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := frozen_of_not_compStep hc (h.2.1 (j + n))
        (hnc (j + n) (Nat.le_add_right j n))
      exact enabled_mono ha hag h1 h2 h3 h4 h5 ih
  have hfam : ∃ f, familyOf a = some f := by
    cases a <;> first | exact ⟨_, rfl⟩ | exact ha.elim
  obtain ⟨f, hf⟩ := hfam
  have hlegal : legal W.toFaultModel a := by
    cases a <;> first
      | exact ha.elim
      | (intro p hp; rw [hag] at hp; cases hp; exact hc)
  have hfagent : ∀ p ∈ f.agent, p ∉ W.faulty := by
    intro p hp
    rw [familyOf_agent hf, hag] at hp
    cases hp
    exact hc
  obtain ⟨k, hk, a', hfa', hl', he', hs', _⟩ := h.2.2 f hfagent
    ⟨j, fun k hk => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
      exact ⟨a, hf, hlegal, hen n, effect_ne_of_computation ha (hen n)⟩⟩ j
  -- The fair step is a computation step of `c`.
  have hcomp' : a'.isComputation ∧ a'.agent = some c :=
    ⟨(isComputation_iff_familyOf hfa').2 ((isComputation_iff_familyOf hf).1 ha),
      by rw [← familyOf_agent hfa', familyOf_agent hf, hag]⟩
  exact hnc k hk ⟨a', hcomp'.1, hcomp'.2, hl', he', hs'⟩

end Behavior

end TendermintLean.Termination
