/-
The invariants of the safety proofs of the untimed specification. Definitions
only.

Each operator that takes a round or a value also takes the parts of the state
that it reads. Then the same operator gives the value in the state after a
step.
-/
import Spec.Spec

namespace FastTendermintLean.Spec

variable {P V : Type} (M : Model P V)

/-! ## The escape bound -/

/-- The correct processes that precommitted a payload other than `v` in round
`r`. `nil` is such a payload. A correct process precommits one time in a
round, so none of them can precommit `v` there. -/
def OtherVoters (S : Set (Msg P V)) (r : Nat) (v : V) : P → Prop :=
  fun q => M.Correct q ∧ ∃ x, Msg.precommit q r x ∈ S ∧ x ≠ some v

/-- `v` can still get `n - f` precommits in round `r`. When it is false, it
stays false, because `S` only grows. -/
def CanCommit (S : Set (Msg P V)) (r : Nat) (v : V) : Prop :=
  M.card (OtherVoters M S r v) ≤ M.f

/-- The correct processes that did not pass round `r`. -/
def Below (rnd : P → Nat) (r : Nat) : P → Prop :=
  fun q => M.Correct q ∧ rnd q ≤ r

/-- The correct processes that passed round `r` with a valid round below `r`.
While `v` can commit in round `r`, only a process that left through the quorum
of a higher round can be one. Through the quorum of round `r`, L48 gives the
process a valid round of `r` or more. -/
def Escaped (rnd : P → Nat) (vld : P → ValidPair V) (r : Nat) : P → Prop :=
  fun q => M.Correct q ∧ rnd q > r ∧ (vld q).round < r

/-- The correct processes that precommitted a value other than `v` in a round
above `r`. A `nil` precommit does not count. -/
def OtherAbove (S : Set (Msg P V)) (r : Nat) (v : V) : P → Prop :=
  fun q => M.Correct q ∧ ∃ r2 w, r2 > r ∧ w ≠ v ∧ Msg.precommit q r2 (some w) ∈ S

/-- `Escaped` together with `OtherAbove`. -/
def Tainted (S : Set (Msg P V)) (rnd : P → Nat) (vld : P → ValidPair V) (r : Nat)
    (v : V) : P → Prop :=
  fun q => Escaped M rnd vld r q ∨ OtherAbove M S r v q

/-- While `v` can commit in round `r`, no correct process is tainted, or the
tainted processes and the correct processes at or below round `r` are `f` or
fewer together. The first process that skips round `r` sees `n - f`
precommits of a higher round. From then on, at most `f` correct processes are
at or below round `r`. -/
def EscapeBound (S : Set (Msg P V)) (rnd : P → Nat) (vld : P → ValidPair V) (r : Nat)
    (v : V) : Prop :=
  CanCommit M S r v →
    (∀ q, ¬ Tainted M S rnd vld r v q)
    ∨ M.card (fun q => Tainted M S rnd vld r v q ∨ Below M rnd r q) ≤ M.f

/-- The escape bound for each round and each value. -/
def EscapeInv (s : State P V) : Prop :=
  ∀ r v, EscapeBound M s.sent s.round s.valid r v

/-! ## Helper invariants -/

/-- The valid round of a correct process is `-1` or a round. The Lean types
give the other parts of the type of the state. -/
def LocalTypeOK (s : State P V) : Prop :=
  ∀ q, M.Correct q → -1 ≤ (s.valid q).round

/-- A correct process precommits only in its round or in a lower round. -/
def CorrectPrecommitRound (s : State P V) : Prop :=
  ∀ q r x, M.Correct q → Msg.precommit q r x ∈ s.sent → r ≤ s.round q

/-- A correct process in the step `propose` did not precommit in its round. -/
def ProposeStepFresh (s : State P V) : Prop :=
  ∀ q x, M.Correct q → s.step q = .propose → Msg.precommit q (s.round q) x ∉ s.sent

/-- A correct process sends at most one precommit in a round. -/
def VoteUnique (s : State P V) : Prop :=
  ∀ q r x y, M.Correct q → Msg.precommit q r x ∈ s.sent → Msg.precommit q r y ∈ s.sent →
    x = y

/-- A valid round other than `-1` has `2f + 1` precommits for the valid
value. -/
def ValidHasQuorum (s : State P V) : Prop :=
  ∀ q, M.Correct q → (s.valid q).round ≠ -1 →
    ∃ v, (s.valid q).value = some v ∧ M.SmallIn s.sent (s.valid q).round.toNat (some v)

/-- A decided value has `n - f` precommits in some round. -/
def DecisionHasQuorum (s : State P V) : Prop :=
  ∀ q v, M.Correct q → s.decision q = some v → ∃ r, M.LargeIn s.sent r (some v)

/-- The helper invariants. -/
structure Helpers (s : State P V) : Prop where
  localTypeOK : LocalTypeOK M s
  correctPrecommitRound : CorrectPrecommitRound M s
  proposeStepFresh : ProposeStepFresh M s
  voteUnique : VoteUnique M s
  validHasQuorum : ValidHasQuorum M s
  decisionHasQuorum : DecisionHasQuorum M s

/-! ## Consequences -/

/-- The statement of the proof of Lemma 2 of the paper. -/
def NoConflictingPolka (s : State P V) : Prop :=
  ∀ r1 r2 v w, r2 ≥ r1 → M.LargeIn s.sent r1 (some v) → M.SmallIn s.sent r2 (some w) →
    v = w

/-! ## Two more safety properties -/

/-- `valid_p.round ≤ round_p`. L40 has the bound `r < round_p`, and L49
writes the round of the timeout, which is below the next round. -/
def ValidBounded (s : State P V) : Prop :=
  ∀ p, M.Correct p → (s.valid p).round ≤ s.round p

/-- Theorem 4 of the paper: a correct process precommits a value only if
`validate()` accepts it. L20 checks `validate()`. L28 needs `2f + 1` earlier
precommits, so a correct process precommitted the value before. -/
def PrecommitValid (s : State P V) : Prop :=
  ∀ q r v, M.Correct q → Msg.precommit q r (some v) ∈ s.sent → M.validate v

/-- The invariant of the proof of Validity. -/
def ValidityInv (s : State P V) : Prop :=
  PrecommitValid M s ∧ Validity M s

end FastTendermintLean.Spec
