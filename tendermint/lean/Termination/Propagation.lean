/-
The propagation of a decision: one honest decision leads to the decision of
each honest validator.

A decided honest validator holds a proposal and a precommit quorum for its
decision. These messages are sent, so the weak fairness of the delivery to
each honest validator gives them to that validator in one step. The weak
fairness of its decision action then gives its decision. The honest
validators are in a finite list, so one index has all the decisions.
-/
import Termination.Base

namespace TendermintLean.Termination

open TendermintLean.PartialSync TendermintLean.Temporal
open TendermintLean.Byzantine (Context FaultModel)
open TendermintLean.Async (Weighting)

variable {Validator Value : Type} [ctx : Context Validator Value]
  [DecidableEq Validator] [DecidableEq Value]

variable {T : Timing} {W : Weighting Validator} {σ : Nat → State Validator Value}

/-- A step of a behavior that satisfies `Spec` keeps each sent message sent. -/
theorem sent_step (h : Spec T W σ) (i : Nat) : sent (σ i) ⊆ sent (σ (i + 1)) :=
  sent_mono h (Nat.le_succ i)

omit ctx [DecidableEq Validator] [DecidableEq Value] in
/-- The family of an action is the delivery family of `c` only for the
delivery to `c`. -/
theorem eq_deliver_of_familyOf {a : Action Validator Value} {c : Validator}
    (h : familyOf a = some (.deliver c)) : a = .deliver c := by
  cases a <;> simp [familyOf] at h
  subst h; rfl

omit ctx [DecidableEq Validator] [DecidableEq Value] in
/-- The family of an action is the decision family of `c` only for a decision
of `c`. -/
theorem eq_decide_of_familyOf {a : Action Validator Value} {c : Validator}
    (h : familyOf a = some (.onPrecommitQuorumValue c)) :
    ∃ prop, a = .onPrecommitQuorumValue c prop := by
  cases a <;> simp [familyOf] at h
  subst h; exact ⟨_, rfl⟩

/-- A set of sent messages eventually reaches each honest validator. -/
theorem deliver_eventually (h : Spec T W σ) {c : Validator} (hc : c ∉ W.faulty)
    {X : Set (Message Validator Value)} {i : Nat} (hX : X ⊆ sent (σ i)) :
    ∃ j, i ≤ j ∧ X ⊆ (σ j).rcvd c := by
  by_cases hin : X ⊆ (σ i).rcvd c
  · exact ⟨i, Nat.le_refl i, hin⟩
  have hl : LeadsTo σ (fun s => X ⊆ sent s ∧ ¬ X ⊆ s.rcvd c) (fun s => X ⊆ s.rcvd c) := by
    apply LeadsTo.wf1 (En := FamEnabled T W.toFaultModel (.deliver c))
      (A := FamStep T W.toFaultModel (.deliver c))
    · intro k ⟨hk, _⟩
      by_cases hr : X ⊆ (σ (k + 1)).rcvd c
      · exact Or.inr hr
      · exact Or.inl ⟨fun _ hm => sent_step h k (hk hm), hr⟩
    · intro k ⟨hk, _⟩ ⟨a, hfa, _, _, hs, _⟩
      rw [eq_deliver_of_familyOf hfa] at hs
      intro m hm
      rw [hs]
      show m ∈ Function.update (σ k).rcvd c ((σ k).rcvd c ∪ available (σ k) c) c
      rw [Function.update_self]
      by_cases hmr : m ∈ (σ k).rcvd c
      · exact Or.inl hmr
      · refine Or.inr ⟨hk hm, hmr, fun t ht => ?_⟩
        exact sentTimeLeNow_of_reachable (reachable_of_spec h k) m t ht
    · intro k ⟨hk, hnot⟩
      obtain ⟨m, hmX, hmr⟩ := Set.not_subset.mp hnot
      have havail : m ∈ available (σ k) c :=
        ⟨hk hmX, hmr, fun t ht => sentTimeLeNow_of_reachable (reachable_of_spec h k) m t ht⟩
      refine ⟨.deliver c, rfl, fun p hp => ?_, ⟨m, havail⟩, fun heq => ?_⟩
      · cases hp; exact hc
      · have hm' : m ∈ (effect T (.deliver c) (σ k)).rcvd c := by
          show m ∈ Function.update (σ k).rcvd c ((σ k).rcvd c ∪ available (σ k) c) c
          rw [Function.update_self]
          exact Or.inr havail
        rw [heq] at hm'
        exact hmr hm'
    · exact h.2.2 (.deliver c) (fun p hp => by cases hp; exact hc)
  exact hl i ⟨hX, hin⟩

/-- This definition is a certificate for `c`: a proposal of the proposer of
its round, and a precommit quorum for its valid value, in `rcvd c`. -/
def Cert (F : FaultModel Validator) (c : Validator) (prop : Proposal Validator Value)
    (s : State Validator Value) : Prop :=
  prop ∈ Byzantine.proposalsFromProposerAt (s.rcvd c) prop.round
  ∧ Byzantine.ExistsPrecommitQuorum F (s.rcvd c) (some prop.value) prop.round
  ∧ ctx.valid prop.value

/-- A certificate in `rcvd c` stays there. -/
theorem cert_mono (h : Spec T W σ) {c : Validator} {prop : Proposal Validator Value}
    {i j : Nat} (hij : i ≤ j) (hc : Cert W.toFaultModel c prop (σ i)) :
    Cert W.toFaultModel c prop (σ j) := by
  have hsub := rcvd_mono h c hij
  exact ⟨Async.proposalsFromProposerAt_mono hsub _ hc.1,
    Async.existsPrecommitQuorum_mono _ hsub _ _ hc.2.1, hc.2.2⟩

/-- An honest validator with a certificate eventually decides. -/
theorem decide_eventually (h : Spec T W σ) {c : Validator} (hc : c ∉ W.faulty)
    {prop : Proposal Validator Value} {i : Nat} (hcert : Cert W.toFaultModel c prop (σ i)) :
    ∃ j, i ≤ j ∧ HasDecided c (σ j) := by
  by_cases hd : HasDecided c (σ i)
  · exact ⟨i, Nat.le_refl i, hd⟩
  have hl : LeadsTo σ
      (fun s => Cert W.toFaultModel c prop s ∧ (s.locals c).decision = none)
      (HasDecided c) := by
    apply LeadsTo.wf1 (En := FamEnabled T W.toFaultModel (.onPrecommitQuorumValue c))
      (A := FamStep T W.toFaultModel (.onPrecommitQuorumValue c))
    · intro k ⟨hk, _⟩
      by_cases hr : HasDecided c (σ (k + 1))
      · exact Or.inr hr
      · exact Or.inl ⟨cert_mono h (Nat.le_succ k) hk, Classical.byContradiction hr⟩
    · intro k _ ⟨a, hfa, _, _, hs, _⟩
      obtain ⟨prop', rfl⟩ := eq_decide_of_familyOf hfa
      rw [hs]
      simp [HasDecided, effect, State.setDecidedRound, State.setLocal]
    · intro k ⟨hk, hn⟩
      refine ⟨.onPrecommitQuorumValue c prop, rfl, fun p hp => ?_,
        ⟨hn, hk.1, hk.2.1, hk.2.2⟩, fun heq => ?_⟩
      · cases hp; exact hc
      · have hd' : ((effect T (.onPrecommitQuorumValue c prop) (σ k)).locals c).decision
            = some prop.value := by
          simp [effect, State.setDecidedRound, State.setLocal]
        rw [heq, hn] at hd'
        cases hd'
    · exact h.2.2 (.onPrecommitQuorumValue c) (fun p hp => by cases hp; exact hc)
  exact hl i ⟨hcert, Classical.byContradiction hd⟩

/-- One honest decision leads to the decision of each honest validator. The
honest validators are in the list of the weights. -/
theorem decisionPropagates_of_spec
    (hfin : ∀ p, p ∉ W.faulty → p ∈ W.weights.map Prod.fst) (h : Spec T W σ) :
    DecisionPropagates W σ := by
  intro i ⟨d, hd, hdec⟩
  have hreach := reachable_of_spec h i
  obtain ⟨v, hv⟩ : ∃ v, ((σ i).locals d).decision = some v := by
    cases hx : ((σ i).locals d).decision with
    | none => exact absurd hx hdec
    | some v => exact ⟨v, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, (σ i).decidedRound d = some r := by
    cases hx : (σ i).decidedRound d with
    | none => exact absurd ((decidedRoundConsistent_of_reachable hreach d).1 hx) hdec
    | some r => exact ⟨r, rfl⟩
  obtain ⟨hq, prop, hprop, hpv⟩ := decidedBacked_of_reachable hreach d r hr
  have hvalid : ctx.valid prop.value :=
    validity_of_reachable hreach d prop.value (by rw [← hpv])
  have hround : prop.round = r := hprop.1.2
  have hX : (σ i).rcvd d ⊆ sent (σ i) := rcvdSubsetSent_of_reachable hreach d
  -- Each honest validator eventually decides.
  have hall : ∀ c, c ∉ W.faulty → ∃ k, i ≤ k ∧ HasDecided c (σ k) := by
    intro c hc
    obtain ⟨j, hij, hj⟩ := deliver_eventually h hc hX
    have hcert : Cert W.toFaultModel c prop (σ j) := by
      refine ⟨?_, ?_, hvalid⟩
      · rw [hround]; exact Async.proposalsFromProposerAt_mono hj r hprop
      · rw [hround, ← hpv]; exact Async.existsPrecommitQuorum_mono _ hj _ r hq
    obtain ⟨k, hjk, hk⟩ := decide_eventually h hc hcert
    exact ⟨k, Nat.le_trans hij hjk, hk⟩
  -- One index has all the decisions.
  obtain ⟨k, hk⟩ := exists_common_index (W.weights.map Prod.fst)
    (fun c k => c ∉ W.faulty → i ≤ k ∧ HasDecided c (σ k))
    (fun c k₁ k₂ hk hp hc => by
      obtain ⟨hik, hdk⟩ := hp hc
      refine ⟨Nat.le_trans hik hk, ?_⟩
      show ((σ k₂).locals c).decision ≠ none
      rw [decision_mono h c hk hdk]
      exact hdk)
    (fun c _ => by
      by_cases hc : c ∈ W.faulty
      · exact ⟨0, fun hn => absurd hc hn⟩
      · obtain ⟨k, hk⟩ := hall c hc
        exact ⟨k, fun _ => hk⟩)
  refine ⟨i + k, Nat.le_add_right i k, fun c hc => ?_⟩
  obtain ⟨_, hdk⟩ := hk c (hfin c hc) hc
  show ((σ (i + k)).locals c).decision ≠ none
  rw [decision_mono h c (Nat.le_add_left k i) hdk]
  exact hdk

end TendermintLean.Termination
