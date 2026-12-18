/-
The measure `Work b` of round progress.

While each honest round stays at or below `b`, each computation step of an
honest validator decreases `Work b`, and no other step changes it. `Work b`
is a sum, over the list of the validator weights, of a measure for each honest
validator. The measure of a validator reads only its own local state, its own
timers and its own proposals, so a step of another validator does not change
it.
-/
import Termination.Steps

namespace TendermintLean.Termination

open TendermintLean.PartialSync TendermintLean.Temporal
open TendermintLean.Byzantine (Context FaultModel)
open TendermintLean.Async (Weighting)

variable {Validator Value : Type} [ctx : Context Validator Value]
  [DecidableEq Validator] [DecidableEq Value]

/-! ## Sums over a list -/

/-- The sum of `f` over the list `L`. -/
def lsum {α : Type} (L : List α) (f : α → Nat) : Nat :=
  (L.map f).sum

/-- A sum over a list does not grow when no term grows. -/
theorem lsum_le {α : Type} {L : List α} {f g : α → Nat} (h : ∀ x ∈ L, f x ≤ g x) :
    lsum L f ≤ lsum L g := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    simp only [lsum, List.map_cons, List.sum_cons] at ih ⊢
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (ih fun x hx => h x (List.mem_cons_of_mem a hx))

/-- A sum over a list decreases when no term grows and one term decreases. -/
theorem lsum_lt {α : Type} {L : List α} {f g : α → Nat} (h : ∀ x ∈ L, f x ≤ g x)
    {y : α} (hy : y ∈ L) (hlt : f y < g y) : lsum L f < lsum L g := by
  induction L with
  | nil => exact nomatch hy
  | cons a as ih =>
    simp only [lsum, List.map_cons, List.sum_cons] at ih ⊢
    have hle := lsum_le (L := as) fun x hx => h x (List.mem_cons_of_mem a hx)
    simp only [lsum] at hle
    cases List.mem_cons.mp hy with
    | inl hya => subst hya; omega
    | inr hyas =>
      have := ih (fun x hx => h x (List.mem_cons_of_mem a hx)) hyas
      have := h a (List.mem_cons_self ..)
      omega

/-- A sum of zeros is zero. -/
theorem lsum_eq_zero {α : Type} {L : List α} {f : α → Nat} (h : ∀ x ∈ L, f x = 0) :
    lsum L f = 0 := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [lsum, List.map_cons, List.sum_cons] at ih ⊢
    rw [h a (List.mem_cons_self ..), ih fun x hx => h x (List.mem_cons_of_mem a hx)]

/-- A sum over a list with a positive term at an element of the list is
positive. -/
theorem lsum_pos {α : Type} {L : List α} {f : α → Nat} {y : α} (hy : y ∈ L)
    (h : 0 < f y) : 0 < lsum L f := by
  induction L with
  | nil => exact nomatch hy
  | cons a as ih =>
    simp only [lsum, List.map_cons, List.sum_cons] at ih ⊢
    cases List.mem_cons.mp hy with
    | inl hya => subst hya; omega
    | inr hyas => have := ih hyas; omega

/-! ## The measure of one validator -/

open Classical in
/-- The indicator of a proposition: 1 if it is true, and 0 if not. -/
noncomputable def ind (P : Prop) : Nat :=
  if P then 1 else 0

theorem ind_le_one (P : Prop) : ind P ≤ 1 := by
  unfold ind; split <;> omega

theorem ind_pos {P : Prop} (h : P) : ind P = 1 := by
  unfold ind; simp [h]

theorem ind_neg {P : Prop} (h : ¬ P) : ind P = 0 := by
  unfold ind; simp [h]

theorem ind_congr {P Q : Prop} (h : P ↔ Q) : ind P = ind Q := by
  rw [propext h]

/-- The work that a step leaves, for each step of a round. -/
def stepBudget : Step → Nat
  | .propose => 3
  | .prevote => 2
  | .precommit => 1
  | .decided => 0

theorem stepBudget_le (st : Step) : stepBudget st ≤ 3 := by
  cases st <;> simp [stepBudget]

/-- The validator `c` has sent a proposal of its round. -/
def OwnProposal (c : Validator) (s : State Validator Value) : Prop :=
  ∃ m ∈ Byzantine.proposalsAt (sent s) (s.locals c).round, m.sender = some c

/-- The work of `c` that remains in its round and step: a proposal that it
owes, a prevote timer and a precommit timer that it has not set, and a valid
round below its round. -/
noncomputable def bottom (c : Validator) (s : State Validator Value) : Nat :=
  ind ((s.locals c).step = .propose ∧ ¬ OwnProposal c s)
  + ind ((s.locals c).step = .prevote ∧ s.timer c .prevote = none)
  + ind ((s.locals c).step ≠ .decided ∧ s.timer c .precommit = none)
  + ind ((s.locals c).valid.RoundLt (s.locals c).round)

omit ctx [DecidableEq Validator] [DecidableEq Value] in
/-- The bottom work is at most 4. -/
theorem bottom_le (c : Validator) (s : State Validator Value) : bottom c s ≤ 4 := by
  unfold bottom
  have := ind_le_one ((s.locals c).step = .propose ∧ ¬ OwnProposal c s)
  have := ind_le_one ((s.locals c).step = .prevote ∧ s.timer c .prevote = none)
  have := ind_le_one ((s.locals c).step ≠ .decided ∧ s.timer c .precommit = none)
  have := ind_le_one ((s.locals c).valid.RoundLt (s.locals c).round)
  omega

theorem ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  unfold ind
  by_cases hp : P
  · simp [hp, h hp]
  · simp only [hp, ite_false]; omega

theorem ind_lt {P Q : Prop} (hq : Q) (hp : ¬ P) : ind P < ind Q := by
  rw [ind_neg hp, ind_pos hq]; omega

omit ctx [DecidableEq Validator] [DecidableEq Value] in
/-- The bottom work decreases when each of its four parts can only turn off,
and one part turns off. -/
theorem bottom_lt {c : Validator} {s s' : State Validator Value}
    (h1 : ((s'.locals c).step = .propose ∧ ¬ OwnProposal c s')
      → ((s.locals c).step = .propose ∧ ¬ OwnProposal c s))
    (h2 : ((s'.locals c).step = .prevote ∧ s'.timer c .prevote = none)
      → ((s.locals c).step = .prevote ∧ s.timer c .prevote = none))
    (h3 : ((s'.locals c).step ≠ .decided ∧ s'.timer c .precommit = none)
      → ((s.locals c).step ≠ .decided ∧ s.timer c .precommit = none))
    (h4 : (s'.locals c).valid.RoundLt (s'.locals c).round
      → (s.locals c).valid.RoundLt (s.locals c).round)
    (hs : (((s.locals c).step = .propose ∧ ¬ OwnProposal c s)
          ∧ ¬ ((s'.locals c).step = .propose ∧ ¬ OwnProposal c s'))
      ∨ (((s.locals c).step = .prevote ∧ s.timer c .prevote = none)
          ∧ ¬ ((s'.locals c).step = .prevote ∧ s'.timer c .prevote = none))
      ∨ (((s.locals c).step ≠ .decided ∧ s.timer c .precommit = none)
          ∧ ¬ ((s'.locals c).step ≠ .decided ∧ s'.timer c .precommit = none))
      ∨ ((s.locals c).valid.RoundLt (s.locals c).round
          ∧ ¬ (s'.locals c).valid.RoundLt (s'.locals c).round)) :
    bottom c s' < bottom c s := by
  unfold bottom
  have := ind_mono h1
  have := ind_mono h2
  have := ind_mono h3
  have := ind_mono h4
  rcases hs with ⟨hq, hp⟩ | ⟨hq, hp⟩ | ⟨hq, hp⟩ | ⟨hq, hp⟩
  · have := ind_lt hq hp; omega
  · have := ind_lt hq hp; omega
  · have := ind_lt hq hp; omega
  · have := ind_lt hq hp; omega

/-- The measure of `c` below the round bound `b`: the rounds that remain, the
step budget, and the bottom work, in this order. -/
noncomputable def mu (b : Nat) (c : Validator) (s : State Validator Value) : Nat :=
  ((b + 1 - (s.locals c).round) * 4 + stepBudget (s.locals c).step) * 5 + bottom c s

omit ctx [DecidableEq Validator] [DecidableEq Value] in
/-- The measure decreases when the round increases and stays at or below the
bound. -/
theorem mu_lt_of_round {b : Nat} {c : Validator} {s s' : State Validator Value}
    (hr : (s.locals c).round < (s'.locals c).round) (hb : (s'.locals c).round ≤ b) :
    mu b c s' < mu b c s := by
  unfold mu
  have := stepBudget_le (s'.locals c).step
  have := bottom_le c s'
  omega

omit ctx [DecidableEq Validator] [DecidableEq Value] in
/-- The measure decreases when the round stays and the step budget
decreases. -/
theorem mu_lt_of_step {b : Nat} {c : Validator} {s s' : State Validator Value}
    (hr : (s'.locals c).round = (s.locals c).round)
    (hst : stepBudget (s'.locals c).step < stepBudget (s.locals c).step) :
    mu b c s' < mu b c s := by
  unfold mu
  have := bottom_le c s'
  rw [hr]
  have : (b + 1 - (s.locals c).round) * 4 + stepBudget (s'.locals c).step + 1
      ≤ (b + 1 - (s.locals c).round) * 4 + stepBudget (s.locals c).step := by omega
  have := Nat.mul_le_mul_right 5 this
  rw [Nat.add_mul] at this
  omega

omit ctx [DecidableEq Validator] [DecidableEq Value] in
/-- The measure decreases when the round and the step stay and the bottom work
decreases. -/
theorem mu_lt_of_bottom {b : Nat} {c : Validator} {s s' : State Validator Value}
    (hr : (s'.locals c).round = (s.locals c).round)
    (hst : (s'.locals c).step = (s.locals c).step) (hbot : bottom c s' < bottom c s) :
    mu b c s' < mu b c s := by
  unfold mu
  rw [hr, hst]
  omega


section Decrease

variable {T : Timing} {F : FaultModel Validator}

/-- Each computation action of `c` from a reachable state decreases the
measure of `c`, while the round of `c` stays at or below the bound. -/
theorem mu_lt_of_computation {s : State Validator Value} (hs : Reachable T F s)
    {a : Action Validator Value} {c : Validator} (ha : a.isComputation)
    (hag : a.agent = some c) (he : enabled T F a s) {b : Nat}
    (hb : ((effect T a s).locals c).round ≤ b) : mu b c (effect T a s) < mu b c s := by
  cases a with
  | deliver _ | faultyStep _ _ _ | tick => exact ha.elim
  | onTimeoutPrecommit p =>
    simp only [Action.agent, Option.some.injEq] at hag; subst hag
    exact mu_lt_of_round (by simp [effect, State.setEnteredAt, State.setTimers,
      State.setLocal]) hb
  | skipRound p r =>
    simp only [Action.agent, Option.some.injEq] at hag; subst hag
    exact mu_lt_of_round (by simpa [effect, State.setEnteredAt, State.setTimers,
      State.setLocal] using he.2.2) hb
  | onTimeoutPropose p | onProposalNoPOL p _ | onProposalWithPOL p _ =>
    simp only [Action.agent, Option.some.injEq] at hag; subst hag
    apply mu_lt_of_step
    · simp [effect, State.broadcast, State.setStep, State.setLocal, State.setTimer,
        State.setTimers]
    · simp [effect, State.broadcast, State.setStep, State.setLocal, State.setTimer,
        State.setTimers, he.1, stepBudget]
  | onPrevoteQuorumValueFirstTime p _ | onPrevoteQuorumNil p | onTimeoutPrevote p =>
    simp only [Action.agent, Option.some.injEq] at hag; subst hag
    apply mu_lt_of_step
    · simp [effect, State.broadcast, State.setStep, State.setLocal, State.setTimer,
        State.setTimers]
    · simp [effect, State.broadcast, State.setStep, State.setLocal, State.setTimer,
        State.setTimers, he.1, stepBudget]
  | onPrecommitQuorumValue p _ =>
    simp only [Action.agent, Option.some.injEq] at hag; subst hag
    have hst := decidedStep_of_reachable hs p he.1
    apply mu_lt_of_step
    · simp [effect, State.setDecidedRound, State.setLocal]
    · simp only [effect, State.setDecidedRound, State.setLocal, Function.update_self]
      revert hst
      cases (s.locals p).step <;> simp [stepBudget]
  | propose p v =>
    simp only [Action.agent, Option.some.injEq] at hag; subst hag
    have hown : ¬ (((effect T (.propose p v) s).locals p).step = .propose
        ∧ ¬ OwnProposal p (effect T (.propose p v) s)) := by
      rintro ⟨_, hno⟩
      apply hno
      refine ⟨⟨some p, (s.locals p).round, v, (s.locals p).valid.round⟩, ⟨?_, rfl⟩, rfl⟩
      show (Function.update s.sentTime
        (Byzantine.proposalMsg p (s.locals p).round v (s.locals p).valid.round) (some s.now)
        (Byzantine.proposalMsg p (s.locals p).round v (s.locals p).valid.round)).isSome = true
      rw [Function.update_self]; rfl
    refine mu_lt_of_bottom (by rfl) (by rfl) (bottom_lt (fun h => absurd h hown) id id id
      (Or.inl ⟨⟨he.1, he.2.2.1⟩, hown⟩))
  | scheduleTimeoutPrevote p =>
    simp only [Action.agent, Option.some.injEq] at hag; subst hag
    have hoff : ¬ (((effect T (.scheduleTimeoutPrevote p) s).locals p).step = .prevote
        ∧ (effect T (.scheduleTimeoutPrevote p) s).timer p .prevote = none) := by
      simp [effect, State.setTimer, State.setTimers]
    refine mu_lt_of_bottom (by rfl) (by rfl) (bottom_lt id (fun h => absurd h hoff)
      (fun h => by simpa [effect, State.setTimer, State.setTimers, Function.update_apply]
        using h) id (Or.inr (Or.inl ⟨⟨he.1, he.2.1⟩, hoff⟩)))
  | scheduleTimeoutPrecommit p =>
    simp only [Action.agent, Option.some.injEq] at hag; subst hag
    have hoff : ¬ (((effect T (.scheduleTimeoutPrecommit p) s).locals p).step ≠ .decided
        ∧ (effect T (.scheduleTimeoutPrecommit p) s).timer p .precommit = none) := by
      simp [effect, State.setTimer, State.setTimers]
    refine mu_lt_of_bottom (by rfl) (by rfl) (bottom_lt id
      (fun h => by simpa [effect, State.setTimer, State.setTimers, Function.update_apply]
        using h) (fun h => absurd h hoff) id (Or.inr (Or.inr (Or.inl ⟨⟨he.1, he.2.1⟩, hoff⟩))))
  | onPrevoteQuorumValueLateUpdate p prop =>
    simp only [Action.agent, Option.some.injEq] at hag; subst hag
    have hoff : ¬ ((effect T (.onPrevoteQuorumValueLateUpdate p prop) s).locals p).valid.RoundLt
        ((effect T (.onPrevoteQuorumValueLateUpdate p prop) s).locals p).round := by
      simp [effect, State.setLocal, LockState.RoundLt]
    refine mu_lt_of_bottom (by simp [effect, State.setLocal]) (by simp [effect, State.setLocal])
      (bottom_lt (fun h => by simpa [effect, State.setLocal, OwnProposal, sent] using h)
        (fun h => by simpa [effect, State.setLocal] using h)
        (fun h => by simpa [effect, State.setLocal] using h)
        (fun h => absurd h hoff) (Or.inr (Or.inr (Or.inr ⟨he.2.1, hoff⟩))))


omit ctx [DecidableEq Validator] [DecidableEq Value] in
/-- The measure of `c` stays when its local state and timers stay, the sent
messages grow, and no new message of `c` is sent. -/
theorem mu_eq_of_frozen {b : Nat} {c : Validator} {s s' : State Validator Value}
    (hloc : s'.locals c = s.locals c) (htim : s'.timer c = s.timer c)
    (hsent : sent s ⊆ sent s') (hown : ∀ m ∈ sent s', m.sender = some c → m ∈ sent s) :
    mu b c s' = mu b c s := by
  have hop : OwnProposal c s' ↔ OwnProposal c s := by
    unfold OwnProposal
    rw [hloc]
    constructor
    · rintro ⟨m, ⟨hm, hr⟩, hms⟩
      exact ⟨m, ⟨hown _ hm hms, hr⟩, hms⟩
    · rintro ⟨m, ⟨hm, hr⟩, hms⟩
      exact ⟨m, ⟨hsent hm, hr⟩, hms⟩
  unfold mu bottom
  rw [hloc, htim, ind_congr (show _ ↔ _ from and_congr Iff.rfl (not_congr hop))]

/-! ## The sum over the honest validators -/

open Classical in
/-- This definition is `Work b`: the sum of the measures of the honest
validators in the list of the weights. -/
noncomputable def work (W : Weighting Validator) (b : Nat) (s : State Validator Value) :
    Nat :=
  lsum (W.weights.map Prod.fst) (fun c => if c ∈ W.faulty then 0 else mu b c s)

/-- A step from a reachable state does not increase `Work b`, while each honest
round stays at or below `b`. -/
theorem work_le_of_step {W : Weighting Validator} {b : Nat} {s s' : State Validator Value}
    (hs : Reachable T W.toFaultModel s) (hstep : Next T W.toFaultModel s s' ∨ s' = s)
    (hb : ∀ c, c ∉ W.faulty → (s'.locals c).round ≤ b) : work W b s' ≤ work W b s := by
  rcases hstep with ⟨a, hl, he, rfl⟩ | rfl
  · apply lsum_le
    intro c _
    by_cases hc : c ∈ W.faulty
    · simp [hc]
    · simp only [hc, ite_false]
      by_cases hcomp : a.isComputation ∧ a.agent = some c
      · exact Nat.le_of_lt (mu_lt_of_computation hs hcomp.1 hcomp.2 he (hb c hc))
      · obtain ⟨h1, h2, _, _, h5⟩ := frozen_effect (T := T) (F := W.toFaultModel) hc hl he hcomp
        exact Nat.le_of_eq (mu_eq_of_frozen h1 h2 (sent_subset_effect a s) h5)
  · exact Nat.le_refl _

/-- A computation step of an honest validator in the list decreases `Work b`,
while each honest round stays at or below `b`. -/
theorem work_lt_of_compStep {W : Weighting Validator} {b : Nat}
    (hfin : ∀ p, p ∉ W.faulty → p ∈ W.weights.map Prod.fst)
    {s s' : State Validator Value} (hs : Reachable T W.toFaultModel s) {c : Validator}
    (hc : c ∉ W.faulty) (hcs : CompStep T W.toFaultModel c s s')
    (hb : ∀ c, c ∉ W.faulty → (s'.locals c).round ≤ b) : work W b s' < work W b s := by
  have hle := work_le_of_step hs (by
    obtain ⟨a, _, _, hl, he, hs'⟩ := hcs
    exact Or.inl ⟨a, hl, he, hs'⟩) hb
  obtain ⟨a, ha, hag, hl, he, rfl⟩ := hcs
  apply lsum_lt (y := c) _ (hfin c hc)
  · simp only [hc, ite_false]
    exact mu_lt_of_computation hs ha hag he (hb c hc)
  · intro d _
    by_cases hd : d ∈ W.faulty
    · simp [hd]
    · simp only [hd, ite_false]
      by_cases hcomp : a.isComputation ∧ a.agent = some d
      · exact Nat.le_of_lt (mu_lt_of_computation hs hcomp.1 hcomp.2 he (hb d hd))
      · obtain ⟨h1, h2, _, _, h5⟩ := frozen_effect (T := T) (F := W.toFaultModel) hd hl he hcomp
        exact Nat.le_of_eq (mu_eq_of_frozen h1 h2 (sent_subset_effect a s) h5)

end Decrease

/-! ## The end of the computation steps -/

/-- A sequence of natural numbers that does not increase after `i` is constant
after some index. -/
theorem eventually_const {w : Nat → Nat} {i : Nat}
    (hmono : ∀ k, i ≤ k → w (k + 1) ≤ w k) :
    ∃ i0, i ≤ i0 ∧ ∀ k, i0 ≤ k → w k = w i0 := by
  have hle : ∀ k j, i ≤ k → k ≤ j → w j ≤ w k := by
    intro k j hk hkj
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hkj
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => exact Nat.le_trans (hmono (k + n) (by omega)) (ih (by omega))
  suffices key : ∀ n, ∀ k, i ≤ k → w k = n → ∃ i0, k ≤ i0 ∧ ∀ j, i0 ≤ j → w j = w i0 by
    obtain ⟨i0, hi0, h⟩ := key (w i) i (Nat.le_refl i) rfl
    exact ⟨i0, hi0, h⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k hk hkn
    by_cases hdrop : ∃ j, k ≤ j ∧ w j < w k
    · obtain ⟨j, hkj, hj⟩ := hdrop
      obtain ⟨i0, hji0, h⟩ := ih (w j) (by omega) j (Nat.le_trans hk hkj) rfl
      exact ⟨i0, Nat.le_trans hkj hji0, h⟩
    · refine ⟨k, Nat.le_refl k, fun j hj => ?_⟩
      exact Nat.le_antisymm (hle k j hk hj) (Nat.le_of_not_lt fun h => hdrop ⟨j, hj, h⟩)

variable {T : Timing} {W : Weighting Validator} {σ : Nat → State Validator Value}

/-- While each honest round stays at or below `b` from index `i` on, the
computation steps of the honest validators stop at some index. -/
theorem eventually_no_compStep
    (hfin : ∀ p, p ∉ W.faulty → p ∈ W.weights.map Prod.fst) (h : Spec T W σ) {b i : Nat}
    (hb : ∀ k, i ≤ k → ∀ c, c ∉ W.faulty → ((σ k).locals c).round ≤ b) :
    ∃ i0, i ≤ i0 ∧ ∀ k, i0 ≤ k → ∀ c, c ∉ W.faulty →
      ¬ CompStep T W.toFaultModel c (σ k) (σ (k + 1)) := by
  obtain ⟨i0, hi0, hconst⟩ := eventually_const (w := fun k => work W b (σ k)) (i := i)
    (fun k hk => work_le_of_step (reachable_of_spec h k) (h.2.1 k)
      (hb (k + 1) (Nat.le_succ_of_le hk)))
  refine ⟨i0, hi0, fun k hk c hc hcs => ?_⟩
  have hlt := work_lt_of_compStep hfin (reachable_of_spec h k) hc hcs
    (hb (k + 1) (by omega))
  have e1 := hconst k hk
  have e2 := hconst (k + 1) (by omega)
  omega

end TendermintLean.Termination
