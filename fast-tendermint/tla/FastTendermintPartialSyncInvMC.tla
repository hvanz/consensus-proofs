--------------- MODULE FastTendermintPartialSyncInvMC ----------------
(***************************************************************************)
(* TLC harness for FastTendermintPartialSyncInv,                           *)
(* FastTendermintPartialSyncInvRound and                                   *)
(* FastTendermintPartialSyncInvWithinRound. No protocol content.           *)
(* The constants, the round bound and MCNextPS come from                   *)
(* FastTendermintPartialSyncMC.                                            *)
(***************************************************************************)
EXTENDS FastTendermintPartialSyncInvWithinRound, FastTendermintPartialSyncMC

(***************************************************************************)
(* CLOCK PROGRESS. Each property here must hold.                           *)
(***************************************************************************)

MCWork     == Work(round, step, valid, pc, rcvd, proposeTimer, now)
MCWorkNext == Work(round', step', valid', pc', rcvd', proposeTimer', now)

\* At a fixed clock, no step adds an item of work. A correct step that
\* changes the state and keeps NoDecision removes an item.
MCWorkDecreases ==
  [][ now' = now =>
        /\ MCWorkNext \subseteq MCWork
        /\ ((/\ \E p \in Correct : TCorrectStep(p)
             /\ tvars' # tvars
             /\ NoDecision') => MCWorkNext # MCWork) ]_tvars

\* At a fixed clock, a step that is not a correct step adds no process to
\* Undelivered.
MCUndeliveredMono ==
  [][ (now' = now /\ ~ (\E p \in Correct : TCorrectStep(p))) =>
        Undelivered(sent', sentTime', rcvd', now)
          \subseteq Undelivered(sent, sentTime, rcvd, now) ]_tvars

\* If no correct process decided or can compute, an event depends on time.
\* If, in addition, each old message and each correct message is
\* delivered, then Tick is enabled.
MCQuiescentUseful ==
  NoDecision /\ (\A p \in Correct : ~ CanCompute(p)) => TickUseful

MCQuiescentTick ==
  (/\ NoDecision
   /\ \A p \in Correct : ~ CanCompute(p)
   /\ Undelivered(sent, sentTime, rcvd, now) = {}) => ENABLED Tick

(***************************************************************************)
(* ONE GOOD ROUND. The first two properties must hold. The other           *)
(* properties are controls and probes, and each one MUST FAIL.             *)
(***************************************************************************)

\* The invariants of one good round, under NoDecision. ~NoDecision is
\* stable, so a state with NoDecision has only such states before it.
MCWithinRound == NoDecision => WithinRoundInv

\* The bound of GoodRoundDecides: with no decision, the clock does not pass
\* F + DecisionBound(r) in a good round.
MCDecideBound ==
  NoDecision =>
    \A r \in Rounds :
      GoodRound(r) /\ EnteredIn(enteredAt, r) =>
        now <= First(enteredAt, r) + DecisionBound(r)

\* THE CONTROL. The same bound at round 1, with no hypothesis GoodRound(1).
\* With the gap timeouts, it MUST FAIL.
MCDecideBoundAt1 ==
  NoDecision =>
    (EnteredIn(enteredAt, 1) => now <= First(enteredAt, 1) + DecisionBound(1))

\* MCNextPS with no faulty message. It is a sub-relation of TNext, so a
\* violation that it finds is a behaviour of the timed specification.
MCNextSilent ==
  /\ MCNextPS
  /\ \A m \in sent' \ sent : m.sender \in Correct

\* PROBES. Each one MUST FAIL, or the premises of the invariants are never
\* TRUE in the model.
\* A correct process enters round 1.
MCNoRound1 == ~ EnteredIn(enteredAt, 1)
\* The proposer of round 1 proposes.
MCNoProposal1 == ProposalsFromProposerAmong(sent, 1) = {}
\* The wait of the proposer of round 1 ends before its proposal.
MCNoWaitEnd ==
  ~ /\ round[Proposer[1]] = 1
    /\ ProposalsFromProposerAmong(sent, 1) = {}
    /\ waitTimer[Proposer[1]] # OFF
    /\ now >= waitTimer[Proposer[1]]
\* A correct process decides on n - f precommits of round 1.
MCNoDecisionRound1 ==
  \A q \in Correct : decision[q] = nil \/ ~ LargeAmong(rcvd[q], 1, decision[q])
=============================================================================
