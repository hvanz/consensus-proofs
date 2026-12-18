/-
The effects of the steps of `Async` in a closed form.

A multicast step of an honest process `p` adds a set `M` of messages to the pool
and `expand M` to the view of `p`. It also changes the local flags of `p`. The
lemmas below give this form for the three steps that multicast. The safety
invariants of `Safety/Pool.lean` and `Safety/Votes.lean` read these forms, and
they need no case split on the `if` of the effects.
-/
import Async.Spec

namespace SimplexLean.Async

/-! ## Facts about sets and updates -/

section Sets

variable {Process Tx : Type}

/-- The votes inside a union of messages are the union of the votes. -/
theorem expand_union (A B : Set (Message Process Tx)) :
    expand (A ∪ B) = expand A ∪ expand B := by
  apply Set.ext; intro x
  constructor
  · intro h
    rcases h with h | ⟨m, hm, v, hv, hx⟩
    · rcases h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
    · rcases hm with hm | hm
      · exact Or.inl (Or.inr ⟨m, hm, v, hv, hx⟩)
      · exact Or.inr (Or.inr ⟨m, hm, v, hv, hx⟩)
  · rintro (h | h)
    · rcases h with h | ⟨m, hm, v, hv, hx⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨m, Or.inl hm, v, hv, hx⟩
    · rcases h with h | ⟨m, hm, v, hv, hx⟩
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨m, Or.inr hm, v, hv, hx⟩

/-- No message has no votes inside. -/
theorem expand_empty : expand (∅ : Set (Message Process Tx)) = ∅ := by
  apply Set.ext; intro x
  constructor
  · rintro (h | ⟨m, hm, _⟩)
    · exact h
    · exact hm
  · intro h
    exact h.elim

/-- A set stays the same when the empty set is added. -/
theorem union_empty {α : Type} (a : Set α) : a ∪ ∅ = a := by
  apply Set.ext; intro x
  constructor
  · rintro (h | h)
    · exact h
    · exact h.elim
  · intro h
    exact Or.inl h

/-- The union of sets is associative. -/
theorem union_assoc {α : Type} (a b c : Set α) : a ∪ b ∪ c = a ∪ (b ∪ c) := by
  apply Set.ext; intro x
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

/-- Two updates of the same argument are one update. -/
theorem update_update_same {α β : Type} [DecidableEq α] (f : α → β) (a : α)
    (v w : β) :
    Function.update (Function.update f a v) a w = Function.update f a w := by
  funext x
  by_cases h : x = a <;> simp [h]

end Sets

/-! ## The messages of a step -/

section Messages

variable {Process Tx : Type} [DecidableEq Process] [DecidableEq Tx]
  (C : Config Process)

/-- The messages that `checkProposal p m` multicasts: the vote of `p` for the
last block of the proposal, if the proposal passes the checks of step 3. -/
def checkMsgs (p : Process) : Message Process Tx → Set (Message Process Tx)
  | .propose _ h chain S =>
      {x | ProposalPasses C h chain S ∧ x = .vote ⟨p, h, chain.getLastD .genesis⟩}
  | _ => ∅

/-- The message that `fireTimer p` multicasts: the vote of `p` for the dummy
block of its iteration. -/
def timerMsg (s : State Process Tx) (p : Process) : Message Process Tx :=
  .vote ⟨p, s.iteration p, .dummy (s.iteration p)⟩

/-- The messages that `nextIteration p c c'` multicasts: the forwarded chain, the
finalize vote if the timer did not fire, and the proposal if `p` is the leader of
the next iteration. -/
def nextMsgs (s : State Process Tx) (p : Process) (c c' : List (Block Tx)) :
    Set (Message Process Tx) :=
  {x | x = .notarized p c (votesFor (s.view p) c)
     ∨ (s.timerFired p = false ∧ x = .finalize p (s.iteration p))
     ∨ (p = C.Leader (s.iteration p + 1) ∧ x = newProposal s p c')}

/-! ## The closed forms -/

/-- The effect of step 3, as a function of its set of messages. -/
theorem effect_checkProposal (s : State Process Tx) (p : Process)
    (m0 : Message Process Tx) :
    effect C (.checkProposal p m0) s =
      { s with checkedProposal := Function.update s.checkedProposal p true,
               view := Function.update s.view p (s.view p ∪ expand (checkMsgs C p m0)),
               sent := s.sent ∪ checkMsgs C p m0 } := by
  cases m0 with
  | propose sdr h chain S =>
    by_cases hp : ProposalPasses C h chain S
    · have hM : checkMsgs C p (.propose sdr h chain S)
          = {Message.vote ⟨p, h, chain.getLastD .genesis⟩} := by
        apply Set.ext; intro x
        simp [checkMsgs, hp]
      rw [hM]
      simp [effect, checkProposalEffect, hp, State.multicast]
    · have hM : checkMsgs C p (.propose sdr h chain S) = ∅ := by
        apply Set.ext; intro x
        simp [checkMsgs, hp]
      rw [hM, expand_empty, union_empty, union_empty, Function.update_eq_self]
      simp [effect, checkProposalEffect, hp]
  | vote v =>
    have hM : checkMsgs C p (Message.vote v : Message Process Tx) = ∅ := rfl
    rw [hM, expand_empty, union_empty, union_empty, Function.update_eq_self]
    rfl
  | finalize q h =>
    have hM : checkMsgs C p (Message.finalize q h : Message Process Tx) = ∅ := rfl
    rw [hM, expand_empty, union_empty, union_empty, Function.update_eq_self]
    rfl
  | notarized q chain S =>
    have hM : checkMsgs C p (Message.notarized q chain S : Message Process Tx) = ∅ :=
      rfl
    rw [hM, expand_empty, union_empty, union_empty, Function.update_eq_self]
    rfl

/-- The effect of step 2, when the timer fires. -/
theorem effect_fireTimer (s : State Process Tx) (p : Process) :
    effect C (.fireTimer p) s =
      { s with timerFired := Function.update s.timerFired p true,
               view := Function.update s.view p (s.view p ∪ expand {timerMsg s p}),
               sent := s.sent ∪ {timerMsg s p} } := rfl

/-- The effect of step 4, followed by steps 1 and 2 for the next iteration. -/
theorem effect_nextIteration (s : State Process Tx) (p : Process)
    (c c' : List (Block Tx)) :
    effect C (.nextIteration p c c') s =
      { s with iteration := Function.update s.iteration p (s.iteration p + 1),
               timerFired := Function.update s.timerFired p false,
               checkedProposal := Function.update s.checkedProposal p false,
               view := Function.update s.view p (s.view p ∪ expand (nextMsgs C s p c c')),
               sent := s.sent ∪ nextMsgs C s p c c' } := by
  by_cases ht : s.timerFired p = true <;> by_cases hl : p = C.Leader (s.iteration p + 1)
  · have hM : nextMsgs C s p c c'
        = {Message.notarized p c (votesFor (s.view p) c)} ∪ {newProposal s p c'} := by
      apply Set.ext; intro x
      simp only [nextMsgs, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, ht,
        eq_true hl]
      simp
    rw [hM]
    simp only [effect, nextIterationEffect, ht, eq_true hl, ite_true, State.multicast,
      State.enterNext, expand_union, update_update_same, Function.update_self,
      union_assoc]
  · have hM : nextMsgs C s p c c' = {Message.notarized p c (votesFor (s.view p) c)} := by
      apply Set.ext; intro x
      simp only [nextMsgs, Set.mem_ofPred_eq, Set.mem_singleton_iff, ht, eq_false hl]
      simp
    rw [hM]
    simp only [effect, nextIterationEffect, ht, eq_false hl, ite_true, ite_false,
      State.multicast, State.enterNext, update_update_same, Function.update_self,
      union_assoc]
  · have ht' : s.timerFired p = false := by simpa using ht
    have hM : nextMsgs C s p c c'
        = {Message.notarized p c (votesFor (s.view p) c)}
          ∪ {Message.finalize p (s.iteration p)} ∪ {newProposal s p c'} := by
      apply Set.ext; intro x
      simp only [nextMsgs, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, ht',
        eq_true hl]
      simp [or_assoc]
    rw [hM]
    simp only [effect, nextIterationEffect, ht', eq_true hl, ite_true, Bool.false_eq_true,
      ite_false, State.multicast, State.enterNext, expand_union, update_update_same,
      Function.update_self, union_assoc]
  · have ht' : s.timerFired p = false := by simpa using ht
    have hM : nextMsgs C s p c c'
        = {Message.notarized p c (votesFor (s.view p) c)}
          ∪ {Message.finalize p (s.iteration p)} := by
      apply Set.ext; intro x
      simp only [nextMsgs, Set.mem_ofPred_eq, ht', eq_false hl]
      simp
    rw [hM]
    simp only [effect, nextIterationEffect, ht', eq_false hl, Bool.false_eq_true, ite_false,
      State.multicast, State.enterNext, expand_union, update_update_same,
      Function.update_self, union_assoc]

end Messages

end SimplexLean.Async
