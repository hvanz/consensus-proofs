/-
The refinement proof that `Async` refines `Byzantine`.

`Async` is `Byzantine` with a per-validator received pool. The refinement
mapping drops that pool and keeps the rest, so it is a field drop and not a
translation. Nothing needs renaming, and the two layers share their local
state, their message language and their vote rules.

The whole refinement proof rests on one invariant and one family of lemmas.
`RcvdSubsetSent` says that a validator holds no message that nobody
broadcast. The monotonicity lemmas of `Async/Invariants.lean` say that every
pool projection and every quorum predicate grows with the pool. Together they
lift each of the eleven guards that read `rcvd p` to the same guard at
`sent`. The negated conjunct of `propose` reads `sent` already, so
monotonicity never has to lift it. That is why the `Async` layer did not
replace `sent` by `rcvd p` in it.

`deliver` maps to no `Byzantine` action. It writes `rcvd` only, so the
mapped state does not move, and the step stutters for every delivered set.
-/
import Async.Invariants

namespace TendermintLean.Refinement.AsyncToByzantine

open TendermintLean.Byzantine

variable {Validator Value : Type}

/-! ## The refinement mapping -/

/-- The abstract state drops the received pools. -/
def proj (s : Async.State Validator Value) : Byzantine.State Validator Value :=
  { locals := s.locals, sent := s.sent }

@[simp] theorem proj_locals (s : Async.State Validator Value) :
    (proj s).locals = s.locals := rfl

@[simp] theorem proj_sent (s : Async.State Validator Value) :
    (proj s).sent = s.sent := rfl

/-! ## The action map -/

/-- The 12 shared actions keep their arguments. `deliver` maps to nothing,
because it is a stuttering step. -/
def refineAction : Async.Action Validator Value →
    Option (Byzantine.Action Validator Value)
  | .propose p v => some (.propose p v)
  | .prevoteNil p => some (.prevoteNil p)
  | .onProposalNoPOL p q => some (.onProposalNoPOL p q)
  | .onProposalWithPOL p q => some (.onProposalWithPOL p q)
  | .onPrevoteQuorumValueFirstTime p q =>
      some (.onPrevoteQuorumValueFirstTime p q)
  | .onPrevoteQuorumValueLateUpdate p q =>
      some (.onPrevoteQuorumValueLateUpdate p q)
  | .onPrevoteQuorumNil p => some (.onPrevoteQuorumNil p)
  | .precommitNil p => some (.precommitNil p)
  | .onPrecommitQuorumValue p q => some (.onPrecommitQuorumValue p q)
  | .advanceRound p => some (.advanceRound p)
  | .skipRound p r => some (.skipRound p r)
  | .faultyStep p m => some (.faultyStep p m)
  | .deliver _ _ => none

/-- The map keeps the acting validator, which is what carries `legal`
across. -/
theorem agent_refineAction {a : Async.Action Validator Value}
    {b : Byzantine.Action Validator Value} (hb : refineAction a = some b) :
    b.agent = a.agent := by
  cases a <;> simp [refineAction] at hb <;> subst hb <;> rfl

/-- A legal `Async` action maps to a legal `Byzantine` action. -/
theorem legal_transfer {F : FaultModel Validator}
    {a : Async.Action Validator Value}
    {b : Byzantine.Action Validator Value} (hb : refineAction a = some b)
    (hl : Async.legal F a) : Byzantine.legal F b := by
  cases a <;> simp [refineAction] at hb <;> subst hb <;>
    simpa [Byzantine.legal, Async.legal, Byzantine.Action.agent,
      Async.Action.agent] using hl

/-! ## The guards and the effects transfer -/

section Transfer

variable [ctx : Context Validator Value]

/-- Every mapped guard implies the matching `Byzantine` guard on the
mapped state.

The only hypothesis is that the acting validator's received pool is a subset
of the global pool. Eleven guards need a monotonicity lemma, and the twelfth,
`propose`, transfers unchanged, because its pool read is already global. -/
theorem guard_transfer (F : FaultModel Validator)
    {a : Async.Action Validator Value} {s : Async.State Validator Value}
    (hsub : s.rcvd a.agent ⊆ s.sent)
    {b : Byzantine.Action Validator Value} (hb : refineAction a = some b)
    (he : Async.enabled F a s) : Byzantine.enabled F b (proj s) := by
  cases a <;> simp [refineAction] at hb <;> subst hb <;>
    first
      | exact he
      | (obtain ⟨h1, h2, h3⟩ := he
         exact ⟨h1, Async.proposalsFromProposerAt_mono hsub _ h2, h3⟩)
      | (obtain ⟨h1, h2, h3⟩ := he
         exact ⟨h1, Async.existsWeakQuorumAt_mono F hsub _ h2, h3⟩)
      | (obtain ⟨h1, h2⟩ := he
         exact ⟨h1, Async.existsPrevoteQuorum_mono F hsub _ _ h2⟩)
      | (obtain ⟨h1, h2, vr, hvr, hlt, h3⟩ := he
         exact ⟨h1, Async.proposalsFromProposerAt_mono hsub _ h2, vr, hvr, hlt,
           Async.existsPrevoteQuorum_mono F hsub _ _ h3⟩)
      | (obtain ⟨h1, h2, h3, h4⟩ := he
         exact ⟨h1, Async.proposalsFromProposerAt_mono hsub _ h2,
           Async.existsPrevoteQuorum_mono F hsub _ _ h3, h4⟩)
      | (obtain ⟨h1, h2, h3, h4⟩ := he
         exact ⟨h1, Async.proposalsFromProposerAt_mono hsub _ h2,
           Async.existsPrecommitQuorum_mono F hsub _ _ h3, h4⟩)
      | (obtain ⟨h1, h2, h3, h4, h5⟩ := he
         exact ⟨h1, h2, Async.proposalsFromProposerAt_mono hsub _ h3,
           Async.existsPrevoteQuorum_mono F hsub _ _ h4, h5⟩)

variable [DecidableEq Validator] [DecidableEq Value]

/-- Every mapped action has the same effect on the mapped state. -/
theorem effect_transfer {a : Async.Action Validator Value}
    {s : Async.State Validator Value}
    {b : Byzantine.Action Validator Value} (hb : refineAction a = some b) :
    proj (Async.effect a s) = Byzantine.effect b (proj s) := by
  cases a <;> simp [refineAction] at hb <;> subst hb <;> rfl

/-- `deliver` is a stuttering step under the refinement mapping, for every
delivered set and not only for the empty one. -/
theorem deliver_stutters (p : Validator)
    (ms : Set (Message Validator Value)) (s : Async.State Validator Value) :
    proj (Async.effect (.deliver p ms) s) = proj s := rfl

end Transfer

/-! ## The step lemma -/

section Simulation

variable [ctx : Context Validator Value] [DecidableEq Validator]
  [DecidableEq Value] {F : FaultModel Validator}
  {s : Async.State Validator Value}

/-- This definition gives what one concrete step has to show. -/
def stepOrStutter (F : FaultModel Validator)
    (a : Async.Action Validator Value) (s : Async.State Validator Value) :
    Prop :=
  match refineAction a with
  | none => proj (Async.effect a s) = proj s
  | some b =>
      Byzantine.legal F b ∧ Byzantine.enabled F b (proj s)
        ∧ proj (Async.effect a s) = Byzantine.effect b (proj s)

/-- This theorem is the step lemma, over all 13 actions.

`RcvdSubsetSent` is the one invariant it reads. It needs no other invariant,
because the refinement mapping changes no field that a guard reads. -/
theorem sim {a : Async.Action Validator Value}
    (hr : Async.RcvdSubsetSent s) (hl : Async.legal F a)
    (he : Async.enabled F a s) : stepOrStutter F a s := by
  unfold stepOrStutter
  rcases hb : refineAction a with _ | b
  · cases a <;> simp [refineAction] at hb
    exact deliver_stutters _ _ s
  · exact ⟨legal_transfer hb hl, guard_transfer F (hr a.agent) hb he,
      effect_transfer hb⟩

omit ctx [DecidableEq Validator] [DecidableEq Value] in
/-- The refinement mapping takes an initial state to an initial `Byzantine`
state. -/
theorem init_proj (h : Async.Init s) : Byzantine.Init (proj s) :=
  ⟨h.1, h.2.1⟩

/-- The refinement proof transfers reachability. -/
theorem reachable_proj (h : Async.Reachable F s) :
    Byzantine.Reachable F (proj s) := by
  induction h with
  | init hi => exact .init (init_proj hi)
  | @step t a hs hl he ih =>
      have hstep := sim (Async.rcvdSubsetSent_of_reachable hs) hl he
      unfold stepOrStutter at hstep
      rcases hb : refineAction a with _ | b
      · rw [hb] at hstep
        rw [hstep]
        exact ih
      · rw [hb] at hstep
        obtain ⟨hlb, heb, hef⟩ := hstep
        rw [hef]
        exact ih.step hlb heb

end Simulation

end TendermintLean.Refinement.AsyncToByzantine
