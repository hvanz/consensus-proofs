------------- MODULE FastTendermintPartialSyncRefinement -------------
(***************************************************************************)
(* The timed specification refines FastTendermintAsync. Thus Agreement     *)
(* holds for the timed specification.                                      *)
(*                                                                         *)
(* The refinement mapping is the identity on the variables of              *)
(* FastTendermintAsync: round, step, valid, decision, sent and pc. Each    *)
(* lemma below gives the FastTendermintAsync step of one timed action.     *)
(*                                                                         *)
(* The guards of FastTendermintAsync read sent, and the timed guards read  *)
(* rcvd[p]. The invariant TermInv gives rcvd[p] \subseteq sent, thus each  *)
(* timed guard implies the FastTendermintAsync guard. TermInv also gives   *)
(* two more facts. OwnSentRcvd gives the guard of line 5 of                *)
(* FastTendermintAsync.                                                    *)
(* ProposeTimerExact gives the guard "Proposer[round[p]] # p" of           *)
(* OnTimeoutPropose.                                                       *)
(*                                                                         *)
(* The theorem TSpec => []Agreement has the name TimedAgreementThm. The    *)
(* name AgreementThm is not available, because FastTendermintProofs has    *)
(* a theorem with that name. This module extends that module through       *)
(* FastTendermintAsyncProofs, thus it must use a different name.           *)
(*                                                                         *)
(* tlapm checks only the proofs of the root module. The proofs of the      *)
(* extended modules have their own gates in the Makefile.                  *)
(*                                                                         *)
(* NO PROOF HERE UNFOLDS Messages, Proposals OR Precommits.                *)
(***************************************************************************)
EXTENDS FastTendermintPartialSyncTerminationBase, FastTendermintAsyncProofs

\* A quorum in rcvd[p] is a quorum in sent.
LEMMA RcvdQuorum ==
  ASSUME TermInv, NEW p \in Correct, NEW r, NEW v
  PROVE  /\ SmallAmong(rcvd[p], r, v) => SmallQuorum(r, v)
         /\ LargeAmong(rcvd[p], r, v) => LargeQuorum(r, v)
<1>1. rcvd[p] \subseteq sent /\ \A m \in sent : m.sender \in Processes
  BY DEF TermInv, RcvdInSent, SentSenders
<1>2. /\ SmallAmong(sent, r, v) <=> SmallQuorum(r, v)
      /\ LargeAmong(sent, r, v) <=> LargeQuorum(r, v)
  BY DEF SmallAmong, LargeAmong, SendersAmong, SmallQuorum, LargeQuorum, PrecommitSenders
<1>3. QED
  BY <1>1, <1>2, AmongMono

\* Line 5: a proposal of p in sent is also in rcvd[p].
LEMMA RcvdProposed ==
  ASSUME TermInv, NEW p \in Correct, ~ ProposedAmong(rcvd[p], p, round[p])
  PROVE  ~ Proposed(p, round[p])
BY DEF TermInv, OwnSentRcvd, Proposed, ProposedAmong

LEMMA RefineTPropose ==
  ASSUME TermInv, NEW p \in Correct, TPropose(p)
  PROVE  ProposeAsync(p)
<1>1. ~ Proposed(p, round[p])
  BY RcvdProposed DEF TPropose
<1>2. QED
  BY <1>1 DEF TPropose, TBroadcast, ProposeAsync

LEMMA RefineTWaitForValidStep ==
  ASSUME TermInv, NEW p \in Correct, TWaitForValidStep(p)
  PROVE  WaitForValidStep(p)
<1>1. ~ Proposed(p, round[p])
  BY RcvdProposed DEF TWaitForValidStep
<1>2. \A r, v : SmallAmong(rcvd[p], r, v) => SmallQuorum(r, v)
  BY RcvdQuorum
<1>3. QED
  BY <1>1, <1>2 DEF TWaitForValidStep, WaitForValidStep

LEMMA RefineTFreshProposal ==
  ASSUME TermInv, NEW p \in Correct, TFreshProposal(p)
  PROVE  FreshProposal(p) /\ UNCHANGED pc
<1>1. ProposalsFromProposerAmong(rcvd[p], round[p]) \subseteq ProposalsFromProposerAt(round[p])
  BY DEF TermInv, RcvdInSent, ProposalsFromProposerAmong, ProposalsFromProposerAt
<1>2. QED
  BY <1>1 DEF TFreshProposal, TBroadcast, FreshProposal

LEMMA RefineTReProposal ==
  ASSUME TermInv, NEW p \in Correct, TReProposal(p)
  PROVE  ReProposal(p) /\ UNCHANGED pc
<1>1. ProposalsFromProposerAmong(rcvd[p], round[p]) \subseteq ProposalsFromProposerAt(round[p])
  BY DEF TermInv, RcvdInSent, ProposalsFromProposerAmong, ProposalsFromProposerAt
<1>2. \A r, v : SmallAmong(rcvd[p], r, v) => SmallQuorum(r, v)
  BY RcvdQuorum
<1>3. QED
  BY <1>1, <1>2 DEF TReProposal, TBroadcast, ReProposal

LEMMA RefineTObservation ==
  ASSUME TermInv, NEW p \in Correct, TObservation(p)
  PROVE  Observation(p) /\ UNCHANGED pc
<1>1. \A r, v : SmallAmong(rcvd[p], r, v) => SmallQuorum(r, v)
  BY RcvdQuorum
<1>2. QED
  BY <1>1 DEF TObservation, Observation

LEMMA RefineTQuorumAny ==
  ASSUME TermInv, NEW p \in Correct, NEW r \in Rounds, TQuorumAny(p, r)
  PROVE  QuorumAny(p, r)
<1> DEFINE E == PrecommitsAmong(rcvd[p], r)
<1>1. E \in SUBSET { m \in sent : /\ m.type  = "PRECOMMIT"
                                  /\ m.round = r }
  BY DEF TermInv, RcvdInSent, PrecommitsAmong
<1>2. QED
  BY <1>1 DEF TQuorumAny, QuorumAny

LEMMA RefineTDecision ==
  ASSUME TermInv, NEW p \in Correct, NEW v \in Values, TDecision(p, v)
  PROVE  Decision(p, v) /\ UNCHANGED pc
<1>1. \A r : ProposalsFromProposerAmong(rcvd[p], r) \subseteq ProposalsFromProposerAt(r)
  BY DEF TermInv, RcvdInSent, ProposalsFromProposerAmong, ProposalsFromProposerAt
<1>2. \A rp : LargeAmong(rcvd[p], rp, v) => LargeQuorum(rp, v)
  BY RcvdQuorum
<1>3. QED
  BY <1>1, <1>2 DEF TDecision, Decision

\* Line 42 when the step is not "propose" changes only the timer.
LEMMA RefineTOnTimeoutPropose ==
  ASSUME TermInv, NEW p \in Correct, TOnTimeoutPropose(p)
  PROVE  \/ OnTimeoutPropose(p) /\ UNCHANGED pc
         \/ UNCHANGED asyncVars
<1>1. Proposer[round[p]] # p
  BY DEF TOnTimeoutPropose, TermInv, ProposeTimerExact
<1>2. CASE step[p] = "propose"
  <2>1. OnTimeoutPropose(p) /\ UNCHANGED pc
    BY <1>1, <1>2 DEF TOnTimeoutPropose, TBroadcast, OnTimeoutPropose
  <2>2. QED
    BY <2>1
<1>3. CASE step[p] # "propose"
  <2>1. UNCHANGED asyncVars
    BY <1>3 DEF TOnTimeoutPropose, asyncVars
  <2>2. QED
    BY <2>1
<1>4. QED
  BY <1>2, <1>3

\* L48 reads E = PrecommitsAmong(rcvd[p], r). ScheduledQuorum gives the
\* n - f precommits of L34 in E.
LEMMA RefineTOnTimeoutPrecommit ==
  ASSUME TermInv, NEW p \in Correct, NEW r \in Rounds, TOnTimeoutPrecommit(p, r)
  PROVE  OnTimeoutPrecommitAt(p, r)
<1> DEFINE E == PrecommitsAmong(rcvd[p], r)
<1>1. E \in SUBSET { m \in sent : /\ m.type  = "PRECOMMIT"
                                  /\ m.round = r }
  BY DEF TermInv, RcvdInSent, PrecommitsAmong
<1>2. LargeAnyAmong(E, r)
  <2>1. AnySendersAmong(E, r) = AnySendersAmong(rcvd[p], r)
    BY DEF AnySendersAmong, PrecommitsAmong
  <2>2. LargeAnyAmong(rcvd[p], r)
    BY DEF TOnTimeoutPrecommit, TermInv, ScheduledQuorum
  <2>3. QED
    BY <2>1, <2>2 DEF LargeAnyAmong
<1>3. QED
  BY <1>1, <1>2 DEF TOnTimeoutPrecommit, TStartRound, OnTimeoutPrecommitAt

LEMMA RefineTFaultyStep ==
  ASSUME TermInv, NEW p \in Faulty, TFaultyStep(p)
  PROVE  FaultyStep(p) /\ UNCHANGED pc
BY DEF TFaultyStep, FaultyStep

\* Deliver and Tick are stuttering steps of FastTendermintAsync.
LEMMA RefineDeliverTick ==
  ASSUME Tick \/ \E p \in Correct : Deliver(p)
  PROVE  UNCHANGED asyncVars
BY DEF Tick, Deliver, asyncVars

LEMMA RefineStep ==
  ASSUME TermInv, [TNext]_tvars
  PROVE  [NextAsync]_asyncVars
<1>1. CASE UNCHANGED tvars
  BY <1>1 DEF tvars, asyncVars
<1>2. ASSUME NEW p \in Correct, TCorrectStep(p) PROVE [NextAsync]_asyncVars
  <2>1. CASE TPropose(p)
    BY <2>1, RefineTPropose DEF NextAsync
  <2>2. CASE TWaitForValidStep(p)
    BY <2>2, RefineTWaitForValidStep DEF NextAsync
  <2>3. CASE TFreshProposal(p)
    BY <2>3, RefineTFreshProposal DEF NextAsync
  <2>4. CASE TReProposal(p)
    BY <2>4, RefineTReProposal DEF NextAsync
  <2>5. CASE TObservation(p)
    BY <2>5, RefineTObservation DEF NextAsync
  <2>6. CASE \E r \in Rounds : TQuorumAny(p, r)
    BY <2>6, RefineTQuorumAny DEF NextAsync
  <2>7. CASE \E v \in Values : TDecision(p, v)
    BY <2>7, RefineTDecision DEF NextAsync
  <2>8. CASE TOnTimeoutPropose(p)
    BY <2>8, RefineTOnTimeoutPropose DEF NextAsync
  <2>9. CASE \E r \in Rounds : TOnTimeoutPrecommit(p, r)
    BY <2>9, RefineTOnTimeoutPrecommit DEF NextAsync
  <2>10. QED
    BY <1>2, <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9 DEF TCorrectStep
<1>3. ASSUME NEW p \in Correct, Deliver(p) PROVE [NextAsync]_asyncVars
  BY <1>3, RefineDeliverTick
<1>4. ASSUME NEW p \in Faulty, TFaultyStep(p) PROVE [NextAsync]_asyncVars
  BY <1>4, RefineTFaultyStep DEF NextAsync
<1>5. CASE Tick
  BY <1>5, RefineDeliverTick
<1>6. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF TNext

\* The step lemma under []. This lemma has no TSpec in its context,
\* because PTL can fail when TSpec is in the context.
LEMMA RefineBox ==
  []TermInv /\ [][TNext]_tvars => [][NextAsync]_asyncVars
<1>1. TermInv /\ [TNext]_tvars => [NextAsync]_asyncVars
  BY RefineStep
<1>2. QED
  BY <1>1, PTL

THEOREM RefinementThm == TSpec => SpecAsync
<1>1. TInit => InitAsync
  BY DEF TInit
<1>2. TSpec => []TermInv /\ [][TNext]_tvars
  BY TermInvThm DEF TSpec
<1>3. QED
  BY <1>1, <1>2, RefineBox, PTL DEF TSpec, SpecAsync

THEOREM TimedAgreementThm == TSpec => []Agreement
BY RefinementThm, AsyncAgreementThm, PTL
=============================================================================
