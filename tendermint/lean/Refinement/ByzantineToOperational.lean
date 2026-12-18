/-
The refinement proof that `Byzantine` refines `Operational`.

The abstract layers take their validators from a `Model`, so the honest scope
is a value. `honestModel` builds the abstract `Model` from the Byzantine
`Context` and `FaultModel`, and its `validators` field is `F.Honest`.

The refinement mapping has real content here, unlike the refinement mapping
above it.

* A Byzantine proposal has `sender = some p`, and an abstract proposal has
  `sender = none`, so the map sets the sender to `none`.
* Faulty votes are dropped from the pool. The abstract layer is all-honest,
  and its one vote per round guard would not survive a double vote. Faulty
  proposals are kept: the abstract `Propose` is leaderless and permissive, so
  an injected proposal is an ordinary abstract proposal.
-/
import Byzantine.Spec
import Refinement.OperationalToVoting

namespace TendermintLean.Refinement.ByzantineToOperational

open TendermintLean.Abstract TendermintLean.Byzantine

variable {Validator Value : Type}

/-! ## The message map -/

/-- This function gives a message of the Byzantine layer, as an abstract
one. A proposal loses its sender, because an abstract proposal names no
proposer. A vote does not change. -/
def strip : Message Validator Value → Message Validator Value
  | .prop p => .prop { p with sender := none }
  | .vote v => .vote v

/-- This definition identifies the messages that survive the map: every
proposal, and the votes of the honest validators. -/
def Kept (F : FaultModel Validator) :
    Message Validator Value → Prop
  | .prop _ => True
  | .vote v => v.sender ∉ F.faulty

/-- This definition builds the abstract pool. -/
def projSent (F : FaultModel Validator)
    (sent : Set (Message Validator Value)) :
    Set (Message Validator Value) :=
  {n | ∃ m ∈ sent, Kept F m ∧ strip m = n}

/-! ## The refinement mapping -/

/-- This definition is the refinement mapping. The five per-validator fields of
the Byzantine record become the five per-validator functions of the abstract
state. -/
def proj (F : FaultModel Validator) (s : Byzantine.State Validator Value) :
    Operational.State Validator Value where
  sent := projSent F s.sent
  locked := fun p => (s.locals p).locked
  decision := fun p => (s.locals p).decision
  round := fun p => (s.locals p).round
  step := fun p => (s.locals p).step
  valid := fun p => (s.locals p).valid

@[simp] theorem proj_sent (F : FaultModel Validator)
    (s : Byzantine.State Validator Value) : (proj F s).sent = projSent F s.sent :=
  rfl

@[simp] theorem proj_locked (F : FaultModel Validator)
    (s : Byzantine.State Validator Value) (p : Validator) :
    (proj F s).locked p = (s.locals p).locked := rfl

@[simp] theorem proj_decision (F : FaultModel Validator)
    (s : Byzantine.State Validator Value) (p : Validator) :
    (proj F s).decision p = (s.locals p).decision := rfl

@[simp] theorem proj_round (F : FaultModel Validator)
    (s : Byzantine.State Validator Value) (p : Validator) :
    (proj F s).round p = (s.locals p).round := rfl

@[simp] theorem proj_step (F : FaultModel Validator)
    (s : Byzantine.State Validator Value) (p : Validator) :
    (proj F s).step p = (s.locals p).step := rfl

@[simp] theorem proj_valid (F : FaultModel Validator)
    (s : Byzantine.State Validator Value) (p : Validator) :
    (proj F s).valid p = (s.locals p).valid := rfl

/-! ## The constant substitution

The substituted constants satisfy the assumptions of the abstract `Model`. The
proof fields of `honestModel` show this. -/

/-- This definition gives the abstract quorums: a Byzantine quorum,
restricted to the honest validators. -/
def honestQuorums (F : FaultModel Validator) : Set (Set Validator) :=
  {Q | ∃ B ∈ F.byzQuorum, Q = B ∩ F.Honest}

/-- This function gives the abstract `Model` that the Byzantine constants
build. -/
def honestModel (Validator Value : Type) [ctx : Context Validator Value]
    (F : FaultModel Validator) : Model Validator Value where
  validators := F.Honest
  valid := ctx.valid
  quorum := honestQuorums F
  validatorsNonEmpty := F.honestNonEmpty
  validNonEmpty := ctx.validNonEmpty
  quorumSub := by
    rintro Q ⟨B, _, rfl⟩
    exact Set.inter_subset_right
  quorumIntersection := by
    rintro Q₁ ⟨B₁, hB₁, rfl⟩ Q₂ ⟨B₂, hB₂, rfl⟩
    obtain ⟨p, hp₁, hp₂, hp₃⟩ := F.byzQuorumIntersection B₁ hB₁ B₂ hB₂
    exact ⟨p, ⟨hp₁, hp₃⟩, hp₂, hp₃⟩

/-! ## Reading the abstract pool -/

section Pool

variable {F : FaultModel Validator} {sent : Set (Message Validator Value)}

/-- A kept message reaches the abstract pool. -/
theorem projSent_union_of_kept {m : Message Validator Value}
    (h : Kept F m) :
    projSent F (sent ∪ {m}) = projSent F sent ∪ {strip m} := by
  ext n
  simp only [projSent, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨m', hm', hk, rfl⟩
    rcases hm' with hm' | hm'
    · exact Or.inl ⟨m', hm', hk, rfl⟩
    · subst hm'; exact Or.inr rfl
  · rintro (⟨m', hm', hk, rfl⟩ | rfl)
    · exact ⟨m', Or.inl hm', hk, rfl⟩
    · exact ⟨m, Or.inr rfl, h, rfl⟩

/-- A dropped message does not reach the abstract pool. -/
theorem projSent_union_of_not_kept {m : Message Validator Value}
    (h : ¬ Kept F m) : projSent F (sent ∪ {m}) = projSent F sent := by
  ext n
  simp only [projSent, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨m', hm', hk, rfl⟩
    rcases hm' with hm' | hm'
    · exact ⟨m', hm', hk, rfl⟩
    · subst hm'; exact absurd hk h
  · rintro ⟨m', hm', hk, rfl⟩
    exact ⟨m', Or.inl hm', hk, rfl⟩

/-- Every proposal reaches the abstract pool. -/
theorem mem_sentProposals_proj {pr : Proposal Validator Value}
    (h : Message.prop pr ∈ sent) :
    { pr with sender := none } ∈ Abstract.sentProposals (projSent F sent) :=
  ⟨.prop pr, h, trivial, rfl⟩

/-- An honest vote reaches the abstract pool. -/
theorem mem_sentVotes_proj {v : Vote Validator Value} {k : VoteKind}
    (h : Message.vote v ∈ sent) (hh : v.sender ∉ F.faulty)
    (hk : v.kind = k) :
    v ∈ Abstract.sentVotes (projSent F sent) k :=
  ⟨⟨.vote v, h, hh, rfl⟩, hk⟩

/-- An honest sender of a vote reaches the abstract sender set. -/
theorem voteSendersFor_proj {k : VoteKind} {v : Option Value} {r : Nat}
    {q : Validator} (hq : q ∉ F.faulty)
    (h : q ∈ Byzantine.voteSendersFor sent k v r) :
    q ∈ Abstract.voteSendersFor (projSent F sent) k v r := by
  obtain ⟨m, hm, hms⟩ := h
  exact ⟨m, ⟨mem_sentVotes_proj hm.1.1 (hms ▸ hq) hm.1.2, hm.2.1,
    hm.2.2⟩, hms⟩

/-- A Byzantine polka maps to an abstract polka. -/
theorem existsPrevoteQuorum_proj [Context Validator Value] {v : Option Value}
    {r : Nat} (h : Byzantine.ExistsPrevoteQuorum F sent v r) :
    Abstract.ExistsPrevoteQuorum (honestModel Validator Value F)
      (projSent F sent) v r := by
  obtain ⟨B, hB, hsub⟩ := h
  refine ⟨B ∩ F.Honest, ⟨B, hB, rfl⟩, ?_⟩
  rintro q ⟨hqB, hqH⟩
  exact voteSendersFor_proj hqH (hsub hqB)

/-- A Byzantine commit maps to an abstract commit. -/
theorem existsPrecommitQuorum_proj [Context Validator Value] {v : Option Value}
    {r : Nat} (h : Byzantine.ExistsPrecommitQuorum F sent v r) :
    Abstract.ExistsPrecommitQuorum (honestModel Validator Value F)
      (projSent F sent) v r := by
  obtain ⟨B, hB, hsub⟩ := h
  refine ⟨B ∩ F.Honest, ⟨B, hB, rfl⟩, ?_⟩
  rintro q ⟨hqB, hqH⟩
  exact voteSendersFor_proj hqH (hsub hqB)

/-- The guard of the Byzantine `SkipRound` gives the guard of the abstract
one. A weak quorum holds an honest validator, and that validator sent a
message at the round, which the map keeps. -/
theorem existsMessageAt_proj {r : Nat}
    (h : Byzantine.ExistsWeakQuorumAt F sent r) :
    Abstract.ExistsMessageAt (projSent F sent) r := by
  obtain ⟨W, hW, hsub⟩ := h
  obtain ⟨q, hqW, hqf⟩ := F.weakQuorumHasHonest W hW
  rcases hsub hqW with (hp | hv) | hv
  · obtain ⟨m, hm, _⟩ := hp
    exact ⟨.prop { m with sender := none }, ⟨.prop m, hm.1, trivial, rfl⟩, hm.2⟩
  · obtain ⟨m, hm, hmr, hms⟩ := hv
    exact ⟨.vote m, ⟨.vote m, hm.1,
      by show m.sender ∉ F.faulty; rw [hms]; exact hqf, rfl⟩, hmr⟩
  · obtain ⟨m, hm, hmr, hms⟩ := hv
    exact ⟨.vote m, ⟨.vote m, hm.1,
      by show m.sender ∉ F.faulty; rw [hms]; exact hqf, rfl⟩, hmr⟩

end Pool

/-! ## Reading the abstract state after one update -/

section Update

variable (F : FaultModel Validator) (s : Byzantine.State Validator Value)

/-- A kept message enlarges the abstract pool and changes nothing else. -/
theorem proj_broadcast_of_kept {m : Message Validator Value}
    (h : Kept F m) :
    proj F (s.broadcast m)
      = { proj F s with sent := (proj F s).sent ∪ {strip m} } :=
  Operational.State.ext (projSent_union_of_kept h) rfl rfl rfl rfl rfl

/-- A dropped message changes nothing. -/
theorem proj_broadcast_of_not_kept {m : Message Validator Value}
    (h : ¬ Kept F m) : proj F (s.broadcast m) = proj F s :=
  Operational.State.ext (projSent_union_of_not_kept h) rfl rfl rfl rfl rfl

variable [DecidableEq Validator] (p : Validator)

/-- This theorem models a step change. -/
theorem proj_setStep (st : Step) :
    proj F (s.setStep p st)
      = { proj F s with step := Function.update (proj F s).step p st } := by
  refine Operational.State.ext rfl ?_ ?_ ?_ ?_ ?_ <;>
    funext q <;> by_cases hq : q = p <;>
      simp [proj, Byzantine.State.setStep, hq]

/-- This theorem models locking and precommitting, lines 38 to 43 of
Algorithm 1. -/
theorem proj_lockAndPrecommit (v : Value) (r : Nat) :
    proj F (s.setLocal p
        { s.locals p with
          step := .precommit,
          locked := ⟨some v, some r⟩,
          valid := ⟨some v, some r⟩ })
      = { proj F s with
            locked := Function.update (proj F s).locked p ⟨some v, some r⟩,
            valid := Function.update (proj F s).valid p ⟨some v, some r⟩,
            step := Function.update (proj F s).step p .precommit } := by
  refine Operational.State.ext rfl ?_ ?_ ?_ ?_ ?_ <;>
    funext q <;> by_cases hq : q = p <;>
      simp [proj, hq]

/-- This theorem models refreshing the valid record, lines 42 to 43 of
Algorithm 1. -/
theorem proj_setValid (v : Value) (r : Nat) :
    proj F (s.setLocal p { s.locals p with valid := ⟨some v, some r⟩ })
      = { proj F s with
            valid := Function.update (proj F s).valid p ⟨some v, some r⟩ } := by
  refine Operational.State.ext rfl ?_ ?_ ?_ ?_ ?_ <;>
    funext q <;> by_cases hq : q = p <;>
      simp [proj, hq]

/-- This theorem models deciding, line 51 of Algorithm 1. -/
theorem proj_decide (v : Value) :
    proj F (s.setLocal p { s.locals p with decision := some v, step := .decided })
      = { proj F s with
            decision := Function.update (proj F s).decision p (some v),
            step := Function.update (proj F s).step p .decided } := by
  refine Operational.State.ext rfl ?_ ?_ ?_ ?_ ?_ <;>
    funext q <;> by_cases hq : q = p <;>
      simp [proj, hq]

/-- This theorem models starting a new round, lines 56 and 67 of Algorithm 1.
-/
theorem proj_setRound (r : Nat) :
    proj F (s.setLocal p { s.locals p with round := r, step := .propose })
      = { proj F s with
            round := Function.update (proj F s).round p r,
            step := Function.update (proj F s).step p .propose } := by
  refine Operational.State.ext rfl ?_ ?_ ?_ ?_ ?_ <;>
    funext q <;> by_cases hq : q = p <;>
      simp [proj, hq]

end Update

/-! ## The two vote rules agree -/

section VoteRules

variable [DecidableEq Value] {valid : Value → Bool}
  {l : Byzantine.LocalState Value} {v : Value}

/-- The rule of line 23 of Algorithm 1 is the same at both layers. -/
theorem voteForFresh_proj :
    Operational.voteForFresh valid l.locked v = Byzantine.voteForFresh valid l v :=
  rfl

/-- The rule of line 29 of Algorithm 1 is the same at both layers. The lock
round comparison holds of the unset lock at both layers, because `none` passes
`RoundLe`. -/
theorem voteForPOL_proj {vr : Nat} :
    Operational.voteForPOL valid l.locked v vr = Byzantine.voteForPOL valid l v vr :=
  rfl

end VoteRules

/-! ## The action map and the step lemma -/

/-- This definition is the action map. `none` is a stuttering step.

The 11 honest actions map one to one. A faulty step that injects a proposal
maps to the abstract `Propose`, which is leaderless and permissive. A faulty
step that injects a vote stutters: the map drops that vote. -/
def refineAction : Byzantine.Action Validator Value →
    Byzantine.State Validator Value →
      Option (Operational.Action Validator Value)
  | .propose p v, s =>
      some (.propose (s.locals p).round v (s.locals p).valid.round)
  | .prevoteNil p, _ => some (.prevoteNil p)
  | .onProposalNoPOL p prop, _ => some (.onProposalNoPOL p { prop with sender := none })
  | .onProposalWithPOL p prop, _ =>
      some (.onProposalWithPOL p { prop with sender := none })
  | .onPrevoteQuorumValueFirstTime p prop, _ =>
      some (.onPrevoteQuorumValueFirstTime p { prop with sender := none })
  | .onPrevoteQuorumValueLateUpdate p prop, _ =>
      some (.onPrevoteQuorumValueLateUpdate p { prop with sender := none })
  | .onPrevoteQuorumNil p, _ => some (.onPrevoteQuorumNil p)
  | .precommitNil p, _ => some (.precommitNil p)
  | .onPrecommitQuorumValue p prop, _ =>
      some (.onPrecommitQuorumValue p { prop with sender := none })
  | .advanceRound p, _ => some (.advanceRound p)
  | .skipRound p r, _ => some (.skipRound p r)
  | .faultyStep _ m, _ =>
      match m with
      | .prop pr => some (.propose pr.round pr.value pr.polRound)
      | .vote _ => none

section Simulation

variable [ctx : Context Validator Value] [DecidableEq Validator]
  [DecidableEq Value] {F : FaultModel Validator}
  {s : Byzantine.State Validator Value}

/-- This definition gives what one concrete step has to show. -/
def stepOrStutter (F : FaultModel Validator)
    (a : Byzantine.Action Validator Value)
    (s : Byzantine.State Validator Value) : Prop :=
  match refineAction a s with
  | none => proj F (Byzantine.effect a s) = proj F s
  | some b =>
      Operational.legal (honestModel Validator Value F) b
        ∧ Operational.enabled (honestModel Validator Value F) b (proj F s)
        ∧ proj F (Byzantine.effect a s)
            = Operational.effect (honestModel Validator Value F) b (proj F s)

/-- This theorem is the step lemma.

The two layers encode rounds in the same way, so no step has a round
conversion obligation. `VoteStepProgress` is not needed in this refinement
proof: the concrete guards already carry the step discipline. -/
theorem sim {a : Byzantine.Action Validator Value}
    (hl : Byzantine.legal F a) (he : Byzantine.enabled F a s) :
    stepOrStutter F a s := by
  cases a with
  | propose p v =>
      exact ⟨trivial, trivial,
        Operational.State.ext (projSent_union_of_kept trivial)
          rfl rfl rfl rfl rfl⟩
  | prevoteNil p =>
      refine ⟨hl, he, Operational.State.ext ?_ ?_ ?_ ?_ ?_ ?_⟩
      · simp only [proj_sent, Byzantine.effect, Operational.effect,
          Byzantine.State.setStep, Byzantine.State.setLocal,
          Byzantine.State.broadcast]
        exact projSent_union_of_kept hl
      all_goals funext q
      all_goals by_cases hq : q = p <;>
        simp [Byzantine.effect, Byzantine.State.setStep, Operational.effect,
          hq]
  | onProposalNoPOL p prop =>
      obtain ⟨hst, hprop, hpol⟩ := he
      refine ⟨hl, ⟨hst, ⟨mem_sentProposals_proj hprop.1.1, hprop.1.2⟩, hpol⟩,
        Operational.State.ext ?_ ?_ ?_ ?_ ?_ ?_⟩
      · simp only [proj_sent, proj_locked, Byzantine.effect, Operational.effect,
          Byzantine.State.setStep, Byzantine.State.setLocal,
          Byzantine.State.broadcast, voteForFresh_proj]
        exact projSent_union_of_kept hl
      all_goals funext q
      all_goals by_cases hq : q = p <;>
        simp [Byzantine.effect, Byzantine.State.setStep, Operational.effect,
          hq]
  | onProposalWithPOL p prop =>
      obtain ⟨hst, hprop, vr, hvr, hlt, hpolka⟩ := he
      refine ⟨hl, ⟨hst, ⟨mem_sentProposals_proj hprop.1.1, hprop.1.2⟩,
        vr, hvr, hlt, existsPrevoteQuorum_proj hpolka⟩,
        Operational.State.ext ?_ ?_ ?_ ?_ ?_ ?_⟩
      · simp only [proj_sent, proj_locked, Byzantine.effect, Operational.effect,
          Byzantine.State.setStep, Byzantine.State.setLocal,
          Byzantine.State.broadcast, voteForPOL_proj]
        exact projSent_union_of_kept hl
      all_goals funext q
      all_goals by_cases hq : q = p <;>
        simp [Byzantine.effect, Byzantine.State.setStep, Operational.effect,
          hq]
  | onPrevoteQuorumValueFirstTime p prop =>
      obtain ⟨hst, hprop, hpolka, hvalid⟩ := he
      refine ⟨hl, ⟨hst, ⟨mem_sentProposals_proj hprop.1.1, hprop.1.2⟩,
        existsPrevoteQuorum_proj hpolka, hvalid⟩,
        Operational.State.ext ?_ ?_ ?_ ?_ ?_ ?_⟩
      · simp only [proj_sent, Byzantine.effect, Operational.effect,
          Byzantine.State.setLocal, Byzantine.State.broadcast]
        exact projSent_union_of_kept hl
      all_goals funext q
      all_goals by_cases hq : q = p <;>
        simp [Byzantine.effect, Operational.effect, hq]
  | onPrevoteQuorumValueLateUpdate p prop =>
      obtain ⟨hstep, hvr, hprop, hpolka, hvalid⟩ := he
      refine ⟨hl, ⟨hstep, hvr, ⟨mem_sentProposals_proj hprop.1.1, hprop.1.2⟩,
        existsPrevoteQuorum_proj hpolka, hvalid⟩,
        Operational.State.ext rfl ?_ ?_ ?_ ?_ ?_⟩
      all_goals funext q
      all_goals by_cases hq : q = p <;>
        simp [Byzantine.effect, Operational.effect, hq]
  | onPrevoteQuorumNil p =>
      obtain ⟨hst, hpolka⟩ := he
      refine ⟨hl, ⟨hst, existsPrevoteQuorum_proj hpolka⟩,
        Operational.State.ext ?_ ?_ ?_ ?_ ?_ ?_⟩
      · simp only [proj_sent, Byzantine.effect, Operational.effect,
          Byzantine.State.setStep, Byzantine.State.setLocal,
          Byzantine.State.broadcast]
        exact projSent_union_of_kept hl
      all_goals funext q
      all_goals by_cases hq : q = p <;>
        simp [Byzantine.effect, Byzantine.State.setStep, Operational.effect,
          hq]
  | precommitNil p =>
      refine ⟨hl, he, Operational.State.ext ?_ ?_ ?_ ?_ ?_ ?_⟩
      · simp only [proj_sent, Byzantine.effect, Operational.effect,
          Byzantine.State.setStep, Byzantine.State.setLocal,
          Byzantine.State.broadcast]
        exact projSent_union_of_kept hl
      all_goals funext q
      all_goals by_cases hq : q = p <;>
        simp [Byzantine.effect, Byzantine.State.setStep, Operational.effect,
          hq]
  | onPrecommitQuorumValue p prop =>
      obtain ⟨hdec, hprop, hcommit, hvalid⟩ := he
      refine ⟨hl, ⟨hdec, ⟨mem_sentProposals_proj hprop.1.1, rfl⟩,
        existsPrecommitQuorum_proj hcommit, hvalid⟩,
        Operational.State.ext rfl ?_ ?_ ?_ ?_ ?_⟩
      all_goals funext q
      all_goals by_cases hq : q = p <;>
        simp [Byzantine.effect, Operational.effect, hq]
  | advanceRound p =>
      refine ⟨hl, he, Operational.State.ext rfl ?_ ?_ ?_ ?_ ?_⟩
      all_goals funext q
      all_goals by_cases hq : q = p <;>
        simp [Byzantine.effect, Operational.effect, hq]
  | skipRound p r =>
      obtain ⟨hst, hweak, hgt⟩ := he
      refine ⟨hl, ⟨hst, existsMessageAt_proj hweak, hgt⟩,
        Operational.State.ext rfl ?_ ?_ ?_ ?_ ?_⟩
      all_goals funext q
      all_goals by_cases hq : q = p <;>
        simp [Byzantine.effect, Operational.effect, hq]
  | faultyStep p m =>
      cases m with
      | prop pr =>
          exact ⟨trivial, trivial,
            Operational.State.ext (projSent_union_of_kept trivial)
              rfl rfl rfl rfl rfl⟩
      | vote v =>
          refine proj_broadcast_of_not_kept F s ?_
          have hs : v.sender = p := Option.some.inj he
          show ¬ (v.sender ∉ F.faulty)
          rw [hs]
          exact not_not_intro hl

omit ctx [DecidableEq Validator] [DecidableEq Value] in
/-- The refinement mapping takes an initial state to an initial `Operational`
state. -/
theorem init_proj (h : Byzantine.Init s) : Operational.Init (proj F s) := by
  refine ⟨?_, fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_⟩
  · ext n
    simp [projSent, h.2]
  all_goals simp [h.1 p, Byzantine.LocalState.init]

/-- The refinement proof transfers reachability. -/
theorem reachable_proj (h : Byzantine.Reachable F s) :
    Operational.Reachable (honestModel Validator Value F) (proj F s) := by
  induction h with
  | init hi => exact .init (init_proj hi)
  | @step t a hs hl he ih =>
      have hstep := sim hl he
      unfold stepOrStutter at hstep
      rcases hr : refineAction a t with _ | b
      · rw [hr] at hstep
        rw [hstep]
        exact ih
      · rw [hr] at hstep
        obtain ⟨hlb, heb, hef⟩ := hstep
        rw [hef]
        exact ih.step hlb heb

end Simulation

end TendermintLean.Refinement.ByzantineToOperational