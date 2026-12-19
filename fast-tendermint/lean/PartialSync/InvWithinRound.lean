/-
The invariants of the proof of Lemmas 5 and 6 of the paper, for a good
round. Definitions only.
-/
import PartialSync.InvRound

namespace FastTendermintLean.PartialSync

open Classical

variable {P V : Type} (M : Model P V) (T : Timing)

/-- The round `r` is good: it is after `GST`, its precommit timeout is longer
than the time to deliver a message, and its proposer is correct. -/
def Good (r : Nat) : Prop :=
  r > T.GST + 1 ∧ r > 2 * T.Delta + T.T0Precommit ∧ M.Correct (M.proposer r)

/-- The conditions on the round `r` of Lemmas 5 and 6. -/
def GoodRound (r : Nat) : Prop :=
  r > T.GST ∧ M.Correct (M.proposer r)
  ∧ T.TimeoutPrecommit r ≥ 2 * T.Delta + 2
  ∧ T.TimeoutPropose r ≥ T.TimeoutPrecommit r + 2 * T.Delta + 2

/-- A correct process entered round `r`. -/
def EnteredIn (s : State P V) (r : Nat) : Prop :=
  ∃ q, M.Correct q ∧ s.enteredAt q r ≠ OFF

/-- The time `t` is the first entry of a correct process into round `r`. -/
def IsFirst (s : State P V) (r : Nat) (t : Int) : Prop :=
  (∃ q, M.Correct q ∧ s.enteredAt q r ≠ OFF ∧ s.enteredAt q r = t)
  ∧ ∀ q, M.Correct q → s.enteredAt q r ≠ OFF → t ≤ s.enteredAt q r

/-- The first time when a correct process entered round `r`. Its value is
used only when a correct process entered round `r`. -/
noncomputable def First (s : State P V) (r : Nat) : Int :=
  if h : ∃ t, IsFirst M s r t then Classical.choose h else 0

/-- Each quorum of `2f + 1` precommits for a value in a round below `r`, in the
messages that became available at or before `t`, is in a round at or below
`x`. -/
def QuorumsBelow (S : Set (Msg P V)) (st : Msg P V → Nat) (t : Int) (r : Nat) (x : Int) : Prop :=
  ∀ (rr : Nat) (vv : V), rr < r → M.SmallIn (SentBy S st t) rr (some vv) → (rr : Int) ≤ x

/-- The time when each correct process precommits in a good round, for the
first entry `F` and the proposal sent at `t`. -/
def PrecommitDue (F t : Int) : Int :=
  max (t + T.Delta) (F + T.Delta + 2)

/-- The proposer of round `r` did not propose in round `r`. -/
def NoProposal (s : State P V) (r : Nat) : Prop :=
  ∀ v vr, Spec.ProposalFromProposer M r v vr ∉ s.sent

/-- A correct process entered round `r > 0` through its precommit timer of
round `r - 1`, at or after its deadline. -/
def EntryDeadline (s : State P V) : Prop :=
  ∀ q r, M.Correct q → 0 < r → s.enteredAt q r ≠ OFF →
    s.pc q (r - 1) ≠ .off ∧ (s.pcDeadline q (r - 1) : Int) ≤ s.enteredAt q r

/-- A correct precommit for a value comes after a proposal of that value with
no valid round. -/
def PrecommitFreshEarly (s : State P V) : Prop :=
  ∀ q r v, M.Correct q → Msg.precommit q r (some v) ∈ s.sent →
    ∃ rr, Spec.ProposalFromProposer M rr v (-1) ∈ s.sent
      ∧ s.sentTime (Spec.ProposalFromProposer M rr v (-1)) ≤ s.sentTime (Msg.precommit q r (some v))

/-- In a good round, each correct process enters at most `Delta + 1` after the
first entry. -/
def EntryBound (s : State P V) : Prop :=
  ∀ r, GoodRound M T r → EnteredIn M s r →
    ∀ q, M.Correct q → s.enteredAt q r ≠ OFF → s.enteredAt q r ≤ First M s r + T.Delta + 1

/-- In a good round, the proposer proposes before the end of its wait. -/
def ProposeBy (s : State P V) : Prop :=
  ∀ r, GoodRound M T r → EnteredIn M s r → NoProposal M s r →
    (s.now : Int) ≤ First M s r + T.Delta + 1 + T.TimeoutPrecommit r

/-- In a good round, the wait of the proposer ends with a valid round that is
at least each quorum that was available when all correct processes had
entered. -/
def WaitLearned (s : State P V) : Prop :=
  ∀ r, GoodRound M T r → EnteredIn M s r → s.round (M.proposer r) = r → NoProposal M s r →
    s.waitTimer (M.proposer r) ≠ OFF
    ∧ ((s.now : Int) ≥ s.waitTimer (M.proposer r) →
        (s.valid (M.proposer r)).round ≥ (r : Int) - 1
        ∨ QuorumsBelow M s.sent s.sentTime (First M s r + T.Delta + 1) r
            (s.valid (M.proposer r)).round)

/-- The facts of the proposal of a good round. -/
def ProposalFacts (s : State P V) : Prop :=
  ∀ r, GoodRound M T r → EnteredIn M s r → ∀ v vr,
    Spec.ProposalFromProposer M r v vr ∈ s.sent →
    let t := (s.sentTime (Spec.ProposalFromProposer M r v vr) : Int)
    First M s r ≤ t
    ∧ t ≤ First M s r + T.Delta + 1 + T.TimeoutPrecommit r
    ∧ vr < r
    ∧ (vr ≥ (r : Int) - 1 ∨ t > First M s r + T.Delta + 1)
    ∧ QuorumsBelow M s.sent s.sentTime (First M s r + T.Delta + 1) r vr
    ∧ (0 ≤ vr → M.SmallIn (SentBy (s.rcvd (M.proposer r)) s.sentTime t) vr.toNat (some v))
    ∧ (vr = -1 → M.validate v)

/-- In a good round, the valid value of each correct process that did not
precommit has `2f + 1` precommits that it received by the time when all
correct processes had entered. -/
def ValidEarly (s : State P V) : Prop :=
  ∀ r, GoodRound M T r → EnteredIn M s r → ∀ q, M.Correct q →
    (s.round q < r ∨ (s.round q = r ∧ s.step q = .propose ∧ q ≠ M.proposer r)) →
    0 ≤ (s.valid q).round → (s.valid q).round < r →
    M.SmallIn (SentBy (s.rcvd q) s.sentTime (First M s r + T.Delta + 1))
      (s.valid q).round.toNat (s.valid q).value

/-- In a good round, each correct process that did not precommit accepts the
proposal. -/
def ValidCompatible (s : State P V) : Prop :=
  ∀ r, GoodRound M T r → EnteredIn M s r → ∀ v vr,
    Spec.ProposalFromProposer M r v vr ∈ s.sent → ∀ q, M.Correct q →
    (s.round q < r ∨ (s.round q = r ∧ s.step q = .propose)) →
    (s.valid q).round ≤ vr ∨ (s.valid q).value = some v

/-- In a good round, each correct precommit is for the proposed value. -/
def OnlyProposalValue (s : State P V) : Prop :=
  ∀ r, GoodRound M T r → EnteredIn M s r → ∀ v vr,
    Spec.ProposalFromProposer M r v vr ∈ s.sent → ∀ q x, M.Correct q →
    Msg.precommit q r x ∈ s.sent → x = some v

/-- In a good round, each correct process precommits by `PrecommitDue`. -/
def AllPrecommitBy (s : State P V) : Prop :=
  ∀ r, GoodRound M T r → EnteredIn M s r → ∀ v vr,
    Spec.ProposalFromProposer M r v vr ∈ s.sent →
    let d := PrecommitDue T (First M s r) (s.sentTime (Spec.ProposalFromProposer M r v vr))
    (s.now : Int) > d →
    ∀ q, M.Correct q → ∃ x, Msg.precommit q r x ∈ s.sent
      ∧ (s.sentTime (Msg.precommit q r x) : Int) ≤ d

/-- In a good round with a proposal, the clock is at most `Delta` after
`PrecommitDue` while no correct process decides. -/
def DecideBy (s : State P V) : Prop :=
  ∀ r, GoodRound M T r → EnteredIn M s r → ∀ v vr,
    Spec.ProposalFromProposer M r v vr ∈ s.sent →
    (s.now : Int)
      ≤ PrecommitDue T (First M s r) (s.sentTime (Spec.ProposalFromProposer M r v vr)) + T.Delta

/-- The invariant of Lemmas 5 and 6. -/
structure WithinRoundInv (s : State P V) : Prop where
  entryDeadline : EntryDeadline M s
  precommitFreshEarly : PrecommitFreshEarly M s
  entryBound : EntryBound M T s
  proposeBy : ProposeBy M T s
  waitLearned : WaitLearned M T s
  proposalFacts : ProposalFacts M T s
  validEarly : ValidEarly M T s
  validCompatible : ValidCompatible M T s
  onlyProposalValue : OnlyProposalValue M T s
  allPrecommitBy : AllPrecommitBy M T s
  decideBy : DecideBy M T s

/-- The bound on the time from the first entry into a good round to the first
decision. -/
def DecisionBound (r : Nat) : Nat := T.TimeoutPrecommit r + 3 * T.Delta + 1

end FastTendermintLean.PartialSync
