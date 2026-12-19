/-
The invariants of the timed specification. Definitions only.

`TermInv` has the basic facts of the timed specification. The refinement
proof uses four of them, in `RefinementInv`. `ClockInv` has the facts that
the proof of the progress of the clock adds.
-/
import PartialSync.Spec
import Spec.Inv

namespace FastTendermintLean.PartialSync

variable {P V : Type} (M : Model P V) (T : Timing)

/-- A correct process receives only messages that are available. -/
def RcvdInSent (s : State P V) : Prop :=
  ∀ p, M.Correct p → s.rcvd p ⊆ s.sent

/-- A correct process receives each message that it sends. -/
def OwnSentRcvd (s : State P V) : Prop :=
  ∀ p m, M.Correct p → m ∈ s.sent → m.sender = p → m ∈ s.rcvd p

/-- A propose timer that is set belongs to a process that is not the
proposer of its round, and its deadline is `timeoutPropose` after the start of
the round. -/
def ProposeTimerExact (s : State P V) : Prop :=
  ∀ p, M.Correct p → s.proposeTimer p ≠ OFF →
    M.proposer (s.round p) ≠ p
    ∧ s.proposeTimer p = s.enteredAt p (s.round p) + (T.TimeoutPropose (s.round p) : Int)

/-- If L34 fired for `p` in round `r`, then `p` received `n - f` precommits of
round `r`. -/
def ScheduledQuorum (s : State P V) : Prop :=
  ∀ p r, M.Correct p → s.pc p r ≠ .off → M.LargeAnyIn (s.rcvd p) r

/-- The values of the timers are `OFF` or natural numbers. The Lean types give
the other parts of the type of the state. -/
def TimedTypeOK (s : State P V) : Prop :=
  ∀ p, M.Correct p → -1 ≤ s.proposeTimer p ∧ -1 ≤ s.waitTimer p ∧ ∀ r, -1 ≤ s.enteredAt p r

/-- The type invariants of the local variables and of the timed variables. -/
def TLocalTypeOK (s : State P V) : Prop :=
  Spec.LocalTypeOK M s.toState ∧ TimedTypeOK M s

/-- The proposal of round `r` from the proposer of `r` with the value `v` and
no valid round is in `S`. -/
def FreshProposalIn (S : Set (Msg P V)) (v : V) : Prop :=
  ∃ r, Spec.ProposalFromProposer M r v (-1) ∈ S

/-- The messages of `E` that became available at or before the time `t`. -/
def SentBy (E : Set (Msg P V)) (st : Msg P V → Nat) (t : Int) : Set (Msg P V) :=
  fun m => m ∈ E ∧ (st m : Int) ≤ t

/-- No message became available after the current time. -/
def SentTimeBounded (s : State P V) : Prop :=
  ∀ m, m ∈ s.sent → s.sentTime m ≤ s.now

/-- Each correct process received each message after its delivery
deadline. -/
def DeliveredByDeadline (s : State P V) : Prop :=
  ∀ p m, M.Correct p → m ∈ s.sent → s.now > DeliveryDeadline T s m → m ∈ s.rcvd p

/-- A correct process proposes only in its round or in a lower round. -/
def CorrectProposalRound (s : State P V) : Prop :=
  ∀ q r v vr, M.Correct q → Msg.proposal q r v vr ∈ s.sent → r ≤ s.round q

/-- The valid value of a correct process has `2f + 1` precommits in the
messages that it received. -/
def ValidRcvdQuorum (s : State P V) : Prop :=
  ∀ p, M.Correct p → 0 ≤ (s.valid p).round →
    M.SmallIn (s.rcvd p) (s.valid p).round.toNat (s.valid p).value

/-- A correct precommit for a value comes after a proposal of that value
with no valid round. -/
def PrecommitHasFresh (s : State P V) : Prop :=
  ∀ q r v, M.Correct q → Msg.precommit q r (some v) ∈ s.sent → FreshProposalIn M s.sent v

/-- The valid value of a correct process has a proposal with no valid
round. -/
def ValidHasFresh (s : State P V) : Prop :=
  ∀ p v, M.Correct p → 0 ≤ (s.valid p).round → (s.valid p).value = some v →
    FreshProposalIn M s.sent v

/-- The fields of each available message have their types. -/
def SentFieldTypes (s : State P V) : Prop :=
  ∀ m, m ∈ s.sent → m.WellFormed

/-- A valid round other than `-1` has a value, and the valid round `-1` has
none. -/
def ValidValueType (s : State P V) : Prop :=
  ∀ p, M.Correct p →
    (0 ≤ (s.valid p).round → (s.valid p).value ≠ none)
    ∧ ((s.valid p).round = -1 → (s.valid p).value = none)

/-- If L34 fired for `p` in round `r`, then `p` received `n - f` precommits of
round `r` that were available at the time when L34 fired. -/
def ScheduledQuorumEarly (s : State P V) : Prop :=
  ∀ p r, M.Correct p → s.pc p r ≠ .off →
    M.LargeAnyIn (SentBy (s.rcvd p) s.sentTime
      ((s.pcDeadline p r : Int) - (T.TimeoutPrecommit r : Int))) r

/-- A correct process that decided received the messages of L36. -/
def DecisionInRcvd (s : State P V) : Prop :=
  ∀ p v, M.Correct p → s.decision p = some v →
    FreshProposalIn M (s.rcvd p) v ∧ ∃ r, M.LargeIn (s.rcvd p) r (some v)

/-- No timer that is set has a deadline in the past. -/
def TTimerNotPassed (s : State P V) : Prop :=
  ∀ p, M.Correct p →
    (s.proposeTimer p ≠ OFF → (s.now : Int) ≤ s.proposeTimer p)
    ∧ (s.waitTimer p ≠ OFF → (s.now : Int) ≤ s.waitTimer p)
    ∧ (∀ r, s.pc p r = .on → s.now ≤ s.pcDeadline p r)

/-- A wait timer that is set belongs to the proposer of its round, after
round 0 and before the proposal. -/
def TWaitTimerOwned (s : State P V) : Prop :=
  ∀ p, M.Correct p → s.waitTimer p ≠ OFF →
    M.proposer (s.round p) = p ∧ 0 < s.round p ∧ ¬ ProposedAmong (s.rcvd p) p (s.round p)

/-- The deadline of a wait timer that is set is `timeoutPrecommit` after the
start of the round. -/
def WaitTimerExact (s : State P V) : Prop :=
  ∀ p, M.Correct p → s.waitTimer p ≠ OFF →
    s.waitTimer p = s.enteredAt p (s.round p) + (T.TimeoutPrecommit (s.round p) : Int)

/-- The deadline of a precommit timer that runs is at most `timeoutPrecommit`
after the current time. -/
def PcDeadlineBound (s : State P V) : Prop :=
  ∀ p r, M.Correct p → s.pc p r = .on → s.pcDeadline p r ≤ s.now + T.TimeoutPrecommit r

/-- The deadline of a precommit timer of round `r` is at least
`timeoutPrecommit(r)` after the first entry of a correct process into
round `r`. -/
def PcDeadlineLower (s : State P V) : Prop :=
  ∀ p r, M.Correct p → s.pc p r ≠ .off →
    ∃ q, M.Correct q ∧ s.enteredAt q r ≠ OFF
      ∧ s.enteredAt q r + (T.TimeoutPrecommit r : Int) ≤ s.pcDeadline p r

/-- The history of the entries into rounds. -/
def EntryHistory (s : State P V) : Prop :=
  ∀ p, M.Correct p →
    s.enteredAt p (s.round p) ≠ OFF
    ∧ ∀ r, (s.enteredAt p r ≠ OFF → s.enteredAt p r ≤ s.now)
      ∧ (r > s.round p → s.enteredAt p r = OFF)

/-- An entry into round `r > 0` is at least `timeoutPrecommit(r - 1)` after an
entry of a correct process into round `r - 1`. -/
def EntryChain (s : State P V) : Prop :=
  ∀ p r, M.Correct p → 0 < r → s.enteredAt p r ≠ OFF →
    ∃ q, M.Correct q ∧ s.enteredAt q (r - 1) ≠ OFF
      ∧ s.enteredAt q (r - 1) + (T.TimeoutPrecommit (r - 1) : Int) ≤ s.enteredAt p r

/-- A correct process precommits only in a round that it entered. -/
def PrecommitEntered (s : State P V) : Prop :=
  ∀ q r x, M.Correct q → Msg.precommit q r x ∈ s.sent → s.enteredAt q r ≠ OFF

/-- A correct process entered the valid round of each correct process. -/
def ValidRoundEntered (s : State P V) : Prop :=
  ∀ p, M.Correct p → 0 ≤ (s.valid p).round →
    ∃ q, M.Correct q ∧ s.enteredAt q (s.valid p).round.toNat ≠ OFF

/-- A correct process in the step `precommit` precommitted in its round. -/
def PrecommitStepSent (s : State P V) : Prop :=
  ∀ p, M.Correct p → s.step p = .precommit → ∃ x, Msg.precommit p (s.round p) x ∈ s.sent

/-- A precommit timer that expired belongs to a process that decided or that
left its round. -/
def PcDoneLeft (s : State P V) : Prop :=
  ∀ p r, M.Correct p → s.pc p r = .done → s.decision p ≠ none ∨ s.round p > r

/-- A correct precommit comes after the proposal of its round, or after the
propose timeout of its round. -/
def PrecommitAfterProposalOrTimeout (s : State P V) : Prop :=
  ∀ q r x, M.Correct q → Msg.precommit q r x ∈ s.sent →
    (∃ v vr, Spec.ProposalFromProposer M r v vr ∈ s.sent
      ∧ s.sentTime (Spec.ProposalFromProposer M r v vr) ≤ s.sentTime (Msg.precommit q r x))
    ∨ (s.sentTime (Msg.precommit q r x) : Int) ≥ s.enteredAt q r + (T.TimeoutPropose r : Int)

/-- The invariant of the termination proof. -/
structure TermInv (s : State P V) : Prop where
  tLocalTypeOK : TLocalTypeOK M s
  rcvdInSent : RcvdInSent M s
  sentTimeBounded : SentTimeBounded s
  deliveredByDeadline : DeliveredByDeadline M T s
  ownSentRcvd : OwnSentRcvd M s
  correctProposalRound : CorrectProposalRound M s
  correctPrecommitRound : Spec.CorrectPrecommitRound M s.toState
  proposeStepFresh : Spec.ProposeStepFresh M s.toState
  voteUnique : Spec.VoteUnique M s.toState
  validRcvdQuorum : ValidRcvdQuorum M s
  precommitHasFresh : PrecommitHasFresh M s
  validHasFresh : ValidHasFresh M s
  sentFieldTypes : SentFieldTypes s
  validValueType : ValidValueType M s
  scheduledQuorum : ScheduledQuorum M s
  scheduledQuorumEarly : ScheduledQuorumEarly M T s
  decisionInRcvd : DecisionInRcvd M s
  tTimerNotPassed : TTimerNotPassed M s
  tWaitTimerOwned : TWaitTimerOwned M s
  proposeTimerExact : ProposeTimerExact M T s
  waitTimerExact : WaitTimerExact M T s
  pcDeadlineBound : PcDeadlineBound M T s
  pcDeadlineLower : PcDeadlineLower M T s
  entryHistory : EntryHistory M s
  entryChain : EntryChain M T s
  precommitEntered : PrecommitEntered M s
  validRoundEntered : ValidRoundEntered M s
  precommitStepSent : PrecommitStepSent M s
  pcDoneLeft : PcDoneLeft M s
  precommitAfterProposalOrTimeout : PrecommitAfterProposalOrTimeout M T s

/-! ## The invariant of the progress of the clock -/

/-- A correct process in the step `propose` that is not the proposer has a
propose timer. -/
def ProposeStepTimer (s : State P V) : Prop :=
  ∀ p, M.Correct p → s.step p = .propose → M.proposer (s.round p) ≠ p → s.proposeTimer p ≠ OFF

/-- A correct proposal with a valid round has `2f + 1` precommits in the
messages that its sender received. -/
def ProposalBacked (s : State P V) : Prop :=
  ∀ q r v (vr : Nat), M.Correct q → Msg.proposal q r v vr ∈ s.sent →
    M.SmallIn (s.rcvd q) vr (some v)

/-- A correct precommit for a value comes after a proposal of that value in
its round, with a valid round below its round. -/
def PrecommitHasProposal (s : State P V) : Prop :=
  ∀ q r v, M.Correct q → Msg.precommit q r (some v) ∈ s.sent →
    ∃ vr, Spec.ProposalFromProposer M r v vr ∈ s.sent ∧ vr < r

/-- A correct process sends at most one proposal in a round. -/
def ProposalUnique (s : State P V) : Prop :=
  ∀ q r v1 vr1 v2 vr2, M.Correct q → Msg.proposal q r v1 vr1 ∈ s.sent →
    Msg.proposal q r v2 vr2 ∈ s.sent → v1 = v2 ∧ vr1 = vr2

/-- A correct process left each round below its round through the precommit
timer of that round. -/
def RoundEnteredByTimer (s : State P V) : Prop :=
  ∀ p, M.Correct p → 0 < s.round p → s.pc p (s.round p - 1) ≠ .off

/-- The invariant of the proof of the progress of the clock. -/
structure ClockInv (s : State P V) : Prop where
  proposeStepTimer : ProposeStepTimer M s
  proposalBacked : ProposalBacked M s
  precommitHasProposal : PrecommitHasProposal M s
  proposalUnique : ProposalUnique M s
  roundEnteredByTimer : RoundEnteredByTimer M s

/-- No correct process decided. -/
def NoDecision (s : State P V) : Prop :=
  ∀ p, M.Correct p → s.decision p = none

/-- The invariant of the refinement proof. -/
structure RefinementInv (s : State P V) : Prop where
  rcvdInSent : RcvdInSent M s
  ownSentRcvd : OwnSentRcvd M s
  proposeTimerExact : ProposeTimerExact M T s
  scheduledQuorum : ScheduledQuorum M s

end FastTendermintLean.PartialSync
