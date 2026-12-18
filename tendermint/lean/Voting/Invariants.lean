/-
The seven inductive invariants of the `Voting` layer.

The seven invariants are the fields of one structure `Inv`. Five of the seven
need others in their proofs, and one induction then does the case analysis on
the six actions once. The seven corollaries at the end give one theorem for
each invariant.
-/
import Voting.Spec
import Prelude.Compat

namespace TendermintLean.Voting

open TendermintLean.Abstract

variable {Validator Value : Type}

/-! ## Reading a state update -/

namespace State

@[simp] theorem broadcast_sent (s : State Validator Value)
    (m : Message Validator Value) : (s.broadcast m).sent = s.sent ∪ {m} := rfl

@[simp] theorem broadcast_locked (s : State Validator Value)
    (m : Message Validator Value) : (s.broadcast m).locked = s.locked := rfl

@[simp] theorem broadcast_decision (s : State Validator Value)
    (m : Message Validator Value) : (s.broadcast m).decision = s.decision := rfl

variable [DecidableEq Validator]

@[simp] theorem setLocked_sent (s : State Validator Value) (p : Validator)
    (l : LockState Value) : (s.setLocked p l).sent = s.sent := rfl

@[simp] theorem setLocked_decision (s : State Validator Value) (p : Validator)
    (l : LockState Value) : (s.setLocked p l).decision = s.decision := rfl

@[simp] theorem setLocked_locked_apply (s : State Validator Value)
    (p q : Validator) (l : LockState Value) :
    (s.setLocked p l).locked q = if q = p then l else s.locked q := by
  simp [State.setLocked, Function.update_apply]

@[simp] theorem setDecision_sent (s : State Validator Value) (p : Validator)
    (v : Option Value) : (s.setDecision p v).sent = s.sent := rfl

@[simp] theorem setDecision_locked (s : State Validator Value) (p : Validator)
    (v : Option Value) : (s.setDecision p v).locked = s.locked := rfl

@[simp] theorem setDecision_decision_apply (s : State Validator Value)
    (p q : Validator) (v : Option Value) :
    (s.setDecision p v).decision q = if q = p then v else s.decision q := by
  simp [State.setDecision, Function.update_apply]

end State

/-! ## Monotonicity

The pool only grows, and a proposal changes no vote, lock or decision. Every
field of the preservation theorem uses these two facts, together with
`ExistsPrevoteQuorum.mono`. -/

section Monotone

variable [DecidableEq Validator]

/-- Every action either keeps the pool or adds one message to it. -/
theorem sentGrows (a : Action Validator Value) (s : State Validator Value) :
    s.sent ⊆ (effect a s).sent := by
  cases a <;> simp [effect]

/-- A proposal leaves both vote sets, the locks and the decisions
untouched. -/
theorem proposeKeepsState (r : Nat) (v : Value) (vr : Option Nat)
    (s : State Validator Value) (k : VoteKind) :
    sentVotes (effect (Action.propose r v vr) s).sent k = sentVotes s.sent k
      ∧ (effect (Action.propose r v vr) s).locked = s.locked
      ∧ (effect (Action.propose r v vr) s).decision = s.decision :=
  ⟨sentVotes_union_prop _ _, rfl, rfl⟩

end Monotone

/-! ## The invariant -/

/-- This structure holds the seven invariants of the `Voting` layer. -/
structure Inv (M : Model Validator Value) (s : State Validator Value) : Prop where
  -- A decided value has a commit at some round.
  decisionHasCommit : ∀ p : Validator, ∀ v : Value, s.decision p = some v →
    ∃ r, ExistsPrecommitQuorum M s.sent (some v) r
  -- A precommit for a value has a polka for that value at its round.
  precommitHasPolka : ∀ m ∈ sentVotes s.sent .precommit, m.valueID ≠ none →
    ExistsPrevoteQuorum M s.sent m.valueID m.round
  -- A lock round has a locked value, and a polka for that value at that round.
  lockedHasPolka : ∀ p : Validator, ∀ lr ∈ (s.locked p).round,
    (s.locked p).value ≠ none ∧ ExistsPrevoteQuorum M s.sent (s.locked p).value lr
  -- A validator sends at most one vote of each kind at each round.
  voteUniqueness : ∀ k : VoteKind, ∀ m₁ ∈ sentVotes s.sent k,
    ∀ m₂ ∈ sentVotes s.sent k, m₁.sender = m₂.sender → m₁.round = m₂.round →
      m₁ = m₂
  -- A validator that precommitted a value at a round is locked at that round
  -- or above.
  precommitBelowLock : ∀ m ∈ sentVotes s.sent .precommit, m.valueID ≠ none →
    (s.locked m.sender).RoundGe m.round
  -- At its lock round, a validator precommitted its locked value.
  lockedHasWitness : ∀ p : Validator, ∀ lr ∈ (s.locked p).round,
    ∃ m ∈ votesAt s.sent .precommit (s.locked p).value lr, m.sender = p
  -- Let a validator precommit a value and prevote a value at a higher round.
  -- Then the two values are equal, or the pool has a polka for the prevoted
  -- value at a round `vr` with `pc.round ≤ vr < pv.round`.
  prevoteJustified : ∀ pc ∈ sentVotes s.sent .precommit,
    ∀ pv ∈ sentVotes s.sent .prevote, pc.sender = pv.sender →
      pc.valueID ≠ none → pv.valueID ≠ none → pc.round < pv.round →
        pc.valueID = pv.valueID ∨ ∃ vr, pc.round ≤ vr ∧ vr < pv.round
          ∧ ExistsPrevoteQuorum M s.sent pv.valueID vr

/-! ## Preservation -/

section Preservation

variable {M : Model Validator Value} {s : State Validator Value}

/-- The initial state satisfies the seven invariants. -/
theorem inv_init (h : Init s) : Inv M s := by
  obtain ⟨hsent, hlocked, hdec⟩ := h
  have hempty : ∀ (k : VoteKind) (m : Vote Validator Value),
      m ∉ sentVotes s.sent k := by
    intro k m hm
    rw [hsent] at hm
    simp [sentVotes] at hm
  have hround : ∀ (p : Validator) (lr : Nat), lr ∉ (s.locked p).round := by
    intro p lr hlr
    rw [hlocked p] at hlr
    simp [LockState.unset] at hlr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p v hv; rw [hdec p] at hv; exact absurd hv (by simp)
  · intro m hm; exact absurd hm (hempty _ m)
  · intro p lr hlr; exact absurd hlr (hround p lr)
  · intro k m₁ hm₁; exact absurd hm₁ (hempty k m₁)
  · intro m hm; exact absurd hm (hempty _ m)
  · intro p lr hlr; exact absurd hlr (hround p lr)
  · intro pc hpc; exact absurd hpc (hempty _ pc)

/-- This theorem is the lock analysis behind the `prevoteValue` case of
`prevoteJustified`.

A validator that value-precommitted and now value-prevotes `v` at round `r`
either precommitted `v`, or the lock rule hands over a polka for `v` strictly
below `r` and at or above the precommit round.

The theorem does not assume that the precommit round is below `r`. The guard
`NoPrecommitAtOrAboveRound` already places every earlier precommit of this
validator strictly below `r`. -/
theorem prevoteValue_justified {p : Validator} {r : Nat} {v : Value}
    (h : Inv M s) (hnp : NoPrecommitAtOrAboveRound s.sent p r)
    (hlock : (s.locked p).round = none ∨ (s.locked p).value = some v
      ∨ ∃ vr, vr < r ∧ ExistsPrevoteQuorum M s.sent (some v) vr
          ∧ (s.locked p).RoundLe vr)
    {pc : Vote Validator Value} (hpc : pc ∈ sentVotes s.sent .precommit)
    (hs : pc.sender = p) (hv : pc.valueID ≠ none) :
    pc.valueID = some v
      ∨ ∃ vr, pc.round ≤ vr ∧ vr < r ∧ ExistsPrevoteQuorum M s.sent (some v) vr := by
  -- The precommit sits at or below the lock round.
  obtain ⟨lr, hlr, hpclr⟩ := h.precommitBelowLock pc hpc hv
  rw [hs] at hlr
  rcases hlock with hnone | hval | ⟨vr, hvr, hpolka, hle⟩
  · -- Never locked: the precommit contradicts it.
    rw [hnone] at hlr
    simp at hlr
  · -- Locked on the prevoted value. The lock round carries a precommit of
    -- this validator, at or above the precommit round.
    obtain ⟨m, ⟨hm, hmr, hmv⟩, hms⟩ := h.lockedHasWitness p lr hlr
    rcases eq_or_lt_of_le hpclr with heq | hlt
    · -- Same round: vote uniqueness identifies the two precommits.
      left
      have hpm : pc = m :=
        h.voteUniqueness .precommit pc hpc m hm (by rw [hs, hms])
          (by rw [← heq] at hmr; rw [hmr])
      rw [hpm, hmv, hval]
    · -- Strictly below: the lock round carries a polka for the value.
      right
      refine ⟨lr, le_of_lt hlt, ?_, ?_⟩
      · apply Classical.byContradiction
        intro hcon
        exact hnp ⟨m, hm, hms, by rw [hmr]; omega⟩
      · have hpolka := (h.lockedHasPolka p lr hlr).2
        rwa [hval] at hpolka
  · -- The proof of lock disjunct hands over the witness polka.
    right
    exact ⟨vr, le_trans hpclr (hle lr hlr), hvr, hpolka⟩

/-- This theorem is preservation for an action that adds one vote and touches
nothing else.

Three of the six actions have this shape: `prevoteNil`, `prevoteValue` and
`precommitNil`. The four hypotheses are what their guards supply. -/
theorem inv_broadcast_vote (h : Inv M s) {x : Vote Validator Value}
    (hfresh : ∀ m ∈ sentVotes s.sent x.kind, m.sender = x.sender →
      x.round ≠ m.round)
    (hnil : x.kind = .precommit → x.valueID = none)
    (hjust : x.kind = .prevote → x.valueID ≠ none →
      ∀ pc ∈ sentVotes s.sent .precommit, pc.sender = x.sender →
        pc.valueID ≠ none → pc.round < x.round →
          pc.valueID = x.valueID ∨ ∃ vr, pc.round ≤ vr ∧ vr < x.round
            ∧ ExistsPrevoteQuorum M s.sent x.valueID vr) :
    Inv M (s.broadcast (Message.vote x)) := by
  have hsub : s.sent ⊆ (s.broadcast (Message.vote x)).sent :=
    Set.subset_union_left
  have hmem : ∀ (k : VoteKind) (m : Vote Validator Value),
      m ∈ sentVotes (s.broadcast (Message.vote x)).sent k ↔
        m ∈ sentVotes s.sent k ∨ (m = x ∧ m.kind = k) := by
    intro k m
    rw [State.broadcast_sent, mem_sentVotes_union_singleton]
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q w hw
    obtain ⟨r, hr⟩ := h.decisionHasCommit q w hw
    exact ⟨r, hr.mono hsub⟩
  · intro m hm hv
    rcases (hmem _ m).1 hm with hm' | ⟨e, hk⟩
    · exact (h.precommitHasPolka m hm' hv).mono hsub
    · subst e; exact absurd (hnil hk) hv
  · intro q lr hlr
    exact ⟨(h.lockedHasPolka q lr hlr).1,
      (h.lockedHasPolka q lr hlr).2.mono hsub⟩
  · -- The guard forbids a second vote of this kind at this round.
    intro k m₁ hm₁ m₂ hm₂ hsd hrd
    rcases (hmem k m₁).1 hm₁ with h₁ | ⟨e₁, hk₁⟩ <;>
      rcases (hmem k m₂).1 hm₂ with h₂ | ⟨e₂, hk₂⟩
    · exact h.voteUniqueness k m₁ h₁ m₂ h₂ hsd hrd
    · subst e₂
      exact absurd hrd.symm (hfresh m₁ (by rw [← hk₂] at h₁; exact h₁) hsd)
    · subst e₁
      exact absurd hrd (hfresh m₂ (by rw [← hk₁] at h₂; exact h₂) hsd.symm)
    · rw [e₁, e₂]
  · intro m hm hv
    rcases (hmem _ m).1 hm with hm' | ⟨e, hk⟩
    · exact h.precommitBelowLock m hm' hv
    · subst e; exact absurd (hnil hk) hv
  · intro q lr hlr
    obtain ⟨m, hm, hms⟩ := h.lockedHasWitness q lr hlr
    refine ⟨m, ?_, hms⟩
    rw [State.broadcast_sent, mem_votesAt_union_singleton]
    exact Or.inl hm
  · intro pc hpc pv hpv hsd hpcv hpvv hr
    rcases (hmem _ pc).1 hpc with hpc' | ⟨e, hk⟩
    · rcases (hmem _ pv).1 hpv with hpv' | ⟨e2, hk2⟩
      · rcases h.prevoteJustified pc hpc' pv hpv' hsd hpcv hpvv hr with
          heq | ⟨vr, h1, h2, h3⟩
        · exact Or.inl heq
        · exact Or.inr ⟨vr, h1, h2, h3.mono hsub⟩
      · subst e2
        rcases hjust hk2 hpvv pc hpc' hsd hpcv hr with heq | ⟨vr, h1, h2, h3⟩
        · exact Or.inl heq
        · exact Or.inr ⟨vr, h1, h2, h3.mono hsub⟩
    · subst e; exact absurd (hnil hk) hpcv

variable [DecidableEq Validator]

/-- Every legal, enabled action preserves the seven invariants.

`propose` adds a proposal, which no field reads, so it needs monotonicity
alone. Three actions add one vote and use `inv_broadcast_vote`.
`precommitValue` adds a vote and writes the lock, which is the coupling that
`lockedHasPolka`, `precommitBelowLock` and `lockedHasWitness` all rest on.
`decide` writes the decision only. -/
theorem inv_effect {a : Action Validator Value} (h : Inv M s) (hl : legal M a)
    (he : enabled M a s) : Inv M (effect a s) := by
  have hsub : s.sent ⊆ (effect a s).sent := sentGrows a s
  cases a with
  | propose r v vr =>
      have hsent : (effect (Action.propose r v vr) s).sent
          = s.sent ∪ {proposalMsg r v vr} := rfl
      have hvotes : ∀ k, sentVotes (effect (Action.propose r v vr) s).sent k
          = sentVotes s.sent k := fun k => sentVotes_union_prop _ k
      have hva : ∀ (k : VoteKind) (w : Option Value) (r' : Nat),
          votesAt (effect (Action.propose r v vr) s).sent k w r'
            = votesAt s.sent k w r' := fun _ _ _ => votesAt_union_prop _ _ _ _
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro q w hw
        obtain ⟨r', hr'⟩ := h.decisionHasCommit q w hw
        exact ⟨r', hr'.mono hsub⟩
      · intro m hm hv
        rw [hvotes] at hm
        exact (h.precommitHasPolka m hm hv).mono hsub
      · intro q lr hlr
        exact ⟨(h.lockedHasPolka q lr hlr).1,
          (h.lockedHasPolka q lr hlr).2.mono hsub⟩
      · intro k m₁ hm₁ m₂ hm₂
        rw [hvotes] at hm₁ hm₂
        exact h.voteUniqueness k m₁ hm₁ m₂ hm₂
      · intro m hm hv
        rw [hvotes] at hm
        exact h.precommitBelowLock m hm hv
      · intro q lr hlr
        obtain ⟨m, hm, hms⟩ := h.lockedHasWitness q lr hlr
        exact ⟨m, by rw [hva]; exact hm, hms⟩
      · intro pc hpc pv hpv hsd hpcv hpvv hr
        rw [hvotes] at hpc hpv
        rcases h.prevoteJustified pc hpc pv hpv hsd hpcv hpvv hr with
          heq | ⟨vr', h1, h2, h3⟩
        · exact Or.inl heq
        · exact Or.inr ⟨vr', h1, h2, h3.mono hsub⟩
  | prevoteNil p r =>
      obtain ⟨hnp, _⟩ := he
      refine inv_broadcast_vote (x := ⟨.prevote, p, r, none⟩) h ?_ (by simp)
        (by simp)
      intro m hm hms hcon
      exact hnp ⟨m, hm, hms, le_of_eq hcon⟩
  | prevoteValue p r v =>
      obtain ⟨hnp, hnpc, _, _, hlock⟩ := he
      refine inv_broadcast_vote (x := ⟨.prevote, p, r, some v⟩) h ?_
        (by simp) ?_
      · intro m hm hms hcon
        exact hnp ⟨m, hm, hms, le_of_eq hcon⟩
      · intro _ _ pc hpc hsd hpcv _
        exact prevoteValue_justified h hnpc hlock hpc hsd hpcv
  | precommitNil p r =>
      obtain ⟨hnpc, _⟩ := he
      refine inv_broadcast_vote (x := ⟨.precommit, p, r, none⟩) h ?_
        (fun _ => rfl) (by simp)
      intro m hm hms hcon
      exact hnpc ⟨m, hm, hms, le_of_eq hcon⟩
  | precommitValue p r v =>
      obtain ⟨hnpc, hnhp, _, hpolka⟩ := he
      have hsent : (effect (Action.precommitValue p r v) s).sent
          = s.sent ∪ {Message.vote ⟨.precommit, p, r, some v⟩} := rfl
      have hlocked : ∀ q, (effect (Action.precommitValue p r v) s).locked q
          = if q = p then (⟨some v, some r⟩ : LockState Value)
            else s.locked q := by
        intro q; simp [effect]
      have hdec : (effect (Action.precommitValue p r v) s).decision
          = s.decision := rfl
      have hmem : ∀ (k : VoteKind) (m : Vote Validator Value),
          m ∈ sentVotes (effect (Action.precommitValue p r v) s).sent k ↔
            m ∈ sentVotes s.sent k
              ∨ (m = ⟨.precommit, p, r, some v⟩ ∧ m.kind = k) := by
        intro k m
        rw [hsent, mem_sentVotes_union_singleton]
        simp
      -- The guard puts every earlier precommit of `p` strictly below `r`.
      have hbelow : ∀ m ∈ sentVotes s.sent VoteKind.precommit, m.sender = p →
          m.round < r := by
        intro m hm hms
        apply Classical.byContradiction
        intro hcon
        exact hnpc ⟨m, hm, hms, by omega⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro q w hw
        rw [hdec] at hw
        obtain ⟨r', hr'⟩ := h.decisionHasCommit q w hw
        exact ⟨r', hr'.mono hsub⟩
      · intro m hm hv
        rcases (hmem _ m).1 hm with hm' | ⟨e, _⟩
        · exact (h.precommitHasPolka m hm' hv).mono hsub
        · subst e; exact hpolka.mono hsub
      · intro q lr hlr
        by_cases hq : q = p
        · rw [hlocked q, ite_eq_left hq] at hlr ⊢
          obtain rfl : lr = r := by simpa using hlr.symm
          exact ⟨by simp, hpolka.mono hsub⟩
        · rw [hlocked q, ite_eq_right hq] at hlr ⊢
          exact ⟨(h.lockedHasPolka q lr hlr).1,
            (h.lockedHasPolka q lr hlr).2.mono hsub⟩
      · intro k m₁ hm₁ m₂ hm₂ hsd hrd
        rcases (hmem k m₁).1 hm₁ with h₁ | ⟨e₁, hk₁⟩ <;>
          rcases (hmem k m₂).1 hm₂ with h₂ | ⟨e₂, hk₂⟩
        · exact h.voteUniqueness k m₁ h₁ m₂ h₂ hsd hrd
        · subst e₂
          have hlt := hbelow m₁ (by rw [← hk₂] at h₁; exact h₁) hsd
          have hrd' : m₁.round = r := hrd
          exact absurd hrd' (by omega)
        · subst e₁
          have hlt := hbelow m₂ (by rw [← hk₁] at h₂; exact h₂) hsd.symm
          have hrd' : r = m₂.round := hrd
          exact absurd hrd' (by omega)
        · rw [e₁, e₂]
      · intro m hm hv
        rcases (hmem _ m).1 hm with hm' | ⟨e, _⟩
        · by_cases hq : m.sender = p
          · rw [hlocked m.sender, ite_eq_left hq]
            exact ⟨r, rfl, le_of_lt (hbelow m hm' hq)⟩
          · rw [hlocked m.sender, ite_eq_right hq]
            exact h.precommitBelowLock m hm' hv
        · subst e
          show ((effect (Action.precommitValue p r v) s).locked p).RoundGe r
          rw [hlocked p, ite_eq_left rfl]
          exact ⟨r, rfl, le_refl r⟩
      · intro q lr hlr
        by_cases hq : q = p
        · subst hq
          rw [hlocked q, ite_eq_left rfl] at hlr ⊢
          obtain rfl : lr = r := by simpa using hlr.symm
          refine ⟨⟨.precommit, q, lr, some v⟩, ?_, rfl⟩
          rw [hsent, mem_votesAt_union_singleton]
          exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
        · rw [hlocked q, ite_eq_right hq] at hlr ⊢
          obtain ⟨m, hm, hms⟩ := h.lockedHasWitness q lr hlr
          refine ⟨m, ?_, hms⟩
          rw [hsent, mem_votesAt_union_singleton]
          exact Or.inl hm
      · intro pc hpc pv hpv hsd hpcv hpvv hr
        have hpv' : pv ∈ sentVotes s.sent VoteKind.prevote := by
          rcases (hmem _ pv).1 hpv with h' | ⟨e2, hk2⟩
          · exact h'
          · subst e2; exact absurd hk2 (by simp)
        rcases (hmem _ pc).1 hpc with hpc' | ⟨e, _⟩
        · rcases h.prevoteJustified pc hpc' pv hpv' hsd hpcv hpvv hr with
            heq | ⟨vr, h1, h2, h3⟩
          · exact Or.inl heq
          · exact Or.inr ⟨vr, h1, h2, h3.mono hsub⟩
        · subst e
          exact absurd ⟨pv, hpv', hsd.symm, hr⟩ hnhp
  | decide p v =>
      obtain ⟨_, _, r, hcommit⟩ := he
      have hdec : ∀ q, (effect (Action.decide p v) s).decision q
          = if q = p then some v else s.decision q := by
        intro q; simp [effect]
      refine ⟨?_, h.precommitHasPolka, h.lockedHasPolka,
        h.voteUniqueness, h.precommitBelowLock, h.lockedHasWitness,
        h.prevoteJustified⟩
      intro q w hw
      rw [hdec q] at hw
      by_cases hq : q = p
      · rw [ite_eq_left hq] at hw
        obtain rfl : w = v := by simpa using hw.symm
        exact ⟨r, hcommit.mono hsub⟩
      · rw [ite_eq_right hq] at hw
        obtain ⟨r', hr'⟩ := h.decisionHasCommit q w hw
        exact ⟨r', hr'.mono hsub⟩

/-- The seven invariants hold in every reachable state. -/
theorem reachable_inv (h : Reachable M s) : Inv M s := by
  induction h with
  | init hi => exact inv_init hi
  | step _ hl he ih => exact inv_effect ih hl he

end Preservation

/-! ## The seven invariants, one theorem each

This section gives one corollary per field, so that each invariant has a
theorem of its own. -/

section Corollaries

variable [DecidableEq Validator] {M : Model Validator Value}
  {s : State Validator Value}

/-- In every reachable state, a decided value has a commit at some round. -/
theorem decisionHasCommit_of_reachable (h : Reachable M s) :
    ∀ p : Validator, ∀ v : Value, s.decision p = some v →
      ∃ r, ExistsPrecommitQuorum M s.sent (some v) r :=
  (reachable_inv h).decisionHasCommit

/-- In every reachable state, a precommit for a value has a polka for that
value at its round. -/
theorem precommitHasPolka_of_reachable (h : Reachable M s) :
    ∀ m ∈ sentVotes s.sent .precommit, m.valueID ≠ none →
      ExistsPrevoteQuorum M s.sent m.valueID m.round :=
  (reachable_inv h).precommitHasPolka

/-- In every reachable state, a lock round has a locked value, and a polka for
that value at that round. -/
theorem lockedHasPolka_of_reachable (h : Reachable M s) :
    ∀ p : Validator, ∀ lr ∈ (s.locked p).round,
      (s.locked p).value ≠ none
        ∧ ExistsPrevoteQuorum M s.sent (s.locked p).value lr :=
  (reachable_inv h).lockedHasPolka

/-- In every reachable state, a validator has at most one vote of each kind at
each round. -/
theorem voteUniqueness_of_reachable (h : Reachable M s) :
    ∀ k : VoteKind, ∀ m₁ ∈ sentVotes s.sent k, ∀ m₂ ∈ sentVotes s.sent k,
      m₁.sender = m₂.sender → m₁.round = m₂.round → m₁ = m₂ :=
  (reachable_inv h).voteUniqueness

/-- In every reachable state, a validator that precommitted a value at a round
is locked at that round or above. -/
theorem precommitBelowLock_of_reachable (h : Reachable M s) :
    ∀ m ∈ sentVotes s.sent .precommit, m.valueID ≠ none →
      (s.locked m.sender).RoundGe m.round :=
  (reachable_inv h).precommitBelowLock

/-- In every reachable state, a validator precommitted its locked value at its
lock round. -/
theorem lockedHasWitness_of_reachable (h : Reachable M s) :
    ∀ p : Validator, ∀ lr ∈ (s.locked p).round,
      ∃ m ∈ votesAt s.sent .precommit (s.locked p).value lr, m.sender = p :=
  (reachable_inv h).lockedHasWitness

/-- In every reachable state, a value prevote above a value precommit of the
same validator has the same value, or a polka justifies it. -/
theorem prevoteJustified_of_reachable (h : Reachable M s) :
    ∀ pc ∈ sentVotes s.sent .precommit, ∀ pv ∈ sentVotes s.sent .prevote,
      pc.sender = pv.sender → pc.valueID ≠ none → pv.valueID ≠ none →
        pc.round < pv.round →
          pc.valueID = pv.valueID ∨ ∃ vr, pc.round ≤ vr ∧ vr < pv.round
            ∧ ExistsPrevoteQuorum M s.sent pv.valueID vr :=
  (reachable_inv h).prevoteJustified

end Corollaries

end TendermintLean.Voting
