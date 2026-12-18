----------------- MODULE FastTendermintPartialSyncMC -----------------
(***************************************************************************)
(* Model-checking harness for FastTendermintPartialSync.                   *)
(*                                                                         *)
(* The constants, the round bound and the proposer rotation come from      *)
(* FastTendermintMC. MaxTime bounds the clock, so the state graph          *)
(* is finite.                                                              *)
(***************************************************************************)

EXTENDS FastTendermintPartialSync, FastTendermintMC

CONSTANT MaxTime   \* The highest value of the clock in a model

(***************************************************************************)
(* THE ROUND BOUND                                                         *)
(*                                                                         *)
(* TOnTimeoutPrecommit(p, MaxRound) calls TStartRound(p, MaxRound + 1),    *)
(* and that action reads Proposer[MaxRound + 1] and writes                 *)
(* enteredAt[p][MaxRound + 1]. TLC also evaluates this step inside ENABLED *)
(* in CanComputeExact and NoStall. So the timed models set Rounds to       *)
(* 0..MaxRound + 1, and MCNextPS cuts at MaxRound. Each function over      *)
(* Rounds then has the round MaxRound + 1, and MCNextPS rejects the step   *)
(* that enters it.                                                         *)
(*                                                                         *)
(* A proposer function on 0..MaxRound + 1 is not sufficient. The ASSUME    *)
(* ProposerType of FastTendermint is then FALSE, because Proposer must be  *)
(* in [Rounds -> Processes].                                               *)
(*                                                                         *)
(* MCNextPS also rejects a new message with a round above MaxRound. Only a *)
(* faulty process can send one, so the faulty steps are as before.         *)
(***************************************************************************)
MCRoundsPS == 0..(MaxRound + 1)

\* The rotation of MCProposer, on MCRoundsPS.
MCProposerPS ==
  [r \in MCRoundsPS |->
     CASE r % 6 = 0 -> p1
       [] r % 6 = 1 -> p2
       [] r % 6 = 2 -> p3
       [] r % 6 = 3 -> p4
       [] r % 6 = 4 -> p5
       [] OTHER     -> p6]

\* Keeps the round and the messages at or below MaxRound, and the clock at
\* or below MaxTime.
MCNextPS ==
  /\ TNext
  /\ \A p \in Correct : round'[p] <= MaxRound
  /\ \A m \in sent' \ sent :
       /\ m.round <= MaxRound
       /\ m.type = "PROPOSAL" => m.vr <= MaxRound
  /\ now' <= MaxTime

\* The bound that MCNextPS keeps. The model FastTendermintPartialSyncBound
\* checks it, because Rounds also holds the round MaxRound + 1.
MCRoundBounded == \A p \in Correct : round[p] <= MaxRound

(***************************************************************************)
(* COVERAGE. This check must FAIL, or a clean Agreement run is empty.      *)
(***************************************************************************)

\* No correct process decides. TLC must find a state that breaks it.
MCNoDecision == \A p \in Correct : decision[p] = nil

\* No correct process leaves round 0. TLC must find a state that breaks it,
\* or no check covers TOnTimeoutPrecommit with a round change.
MCNoRoundChange == \A p \in Correct : round[p] = 0

\* No proposal is above round 0. TLC must find a state that breaks it, or no
\* check covers TPropose after the wait of L10.
MCNoLaterProposal ==
  \A m \in sent : m.type = "PROPOSAL" => m.round = 0

(***************************************************************************)
(* Invariants of the timed module. Each one must hold.                     *)
(***************************************************************************)

\* CanCompute is exactly the condition that a correct action of p can
\* change the state.
CanComputeExact ==
  \A p \in Correct : CanCompute(p) <=> ENABLED <<TCorrectStep(p)>>_tvars

\* The clock does not stop while an event depends on time. If no correct
\* process can compute and no message is available, then Tick is enabled.
NoStall ==
  \/ ENABLED Tick
  \/ \E p \in Correct : CanCompute(p) \/ Available(p) # {}
  \/ ~ TickUseful

\* Only the proposer of a round above 0 that did not propose waits.
WaitTimerOwned ==
  \A p \in Correct :
    waitTimer[p] # OFF =>
      /\ Proposer[round[p]] = p
      /\ round[p] > 0
      /\ ~ Proposed(p, round[p])

\* The clock is at or below the deadline of each live timer.
TimerNotPassed ==
  \A p \in Correct :
    /\ proposeTimer[p] # OFF => now <= proposeTimer[p]
    /\ waitTimer[p] # OFF => now <= waitTimer[p]
    /\ \A r \in Rounds : pc[p][r] = "on" => now <= pcDeadline[p][r]

(***************************************************************************)
(* valid_p.round <= round_p. This invariant MUST HOLD.                     *)
(*                                                                         *)
(* L40 has the bound r < round_p, and L49 writes the round of              *)
(* the timer in the step that enters the next round.                       *)
(***************************************************************************)
MCValidAboveRound == \A p \in Correct : valid[p].round <= round[p]

(***************************************************************************)
(* Each timed step is a FastTendermintAsync step or a stuttering step of   *)
(* asyncVars.                                                              *)
(***************************************************************************)
RefinesAsync == [][TNext => NextAsync \/ UNCHANGED asyncVars]_tvars

(***************************************************************************)
(* THE GAP MODEL.                                                          *)
(*                                                                         *)
(* MCNextGap is MCNextPS with three more conjuncts, so it is a             *)
(* sub-relation of TNext. A violation that it finds is a behaviour of the  *)
(* timed specification. The conjuncts:                                     *)
(*                                                                         *)
(* 1. No TFaultyStep. The faulty process is silent.                        *)
(* 2. Deliver(p) occurs only when each available message is due at p, or   *)
(*    when an available message is at its delivery deadline.               *)
(* 3. Tick occurs only when no correct process has its messages due.       *)
(*                                                                         *)
(* A message is due 9 time units after it is sent, for a proposal to a     *)
(* process that is not its sender, and for a precommit of round r to the   *)
(* proposer of round r + 1. Each other message is due when it is sent.     *)
(* All delays are below Delta = 10.                                        *)
(*                                                                         *)
(* WHY GapForced. Deliver is batched. A process can hold a message that is *)
(* at its deadline, together with a delayed message that is not due. Then  *)
(* GapDue is FALSE and the deadline blocks Tick, so the script stops. In   *)
(* the measured run, this occurs at p4 at time 179. GapForced then lets    *)
(* the process receive the delayed message early.                          *)
(***************************************************************************)
GapTime(p, m) ==
  IF \/ /\ m.type = "PROPOSAL"
        /\ p # m.sender
     \/ /\ m.type = "PRECOMMIT"
        /\ p = Proposer[m.round + 1]
  THEN sentTime[m] + 9
  ELSE sentTime[m]

GapDue(p) ==
  /\ Available(p) # {}
  /\ \A m \in Available(p) : now >= GapTime(p, m)

\* Tick cannot pass the deadline of an available message.
GapForced(p) == \E m \in Available(p) : now >= DeliveryDeadline(m)

MCNextGap ==
  /\ MCNextPS
  /\ \A m \in sent' \ sent : m.sender \in Correct         \* 1. No TFaultyStep
  /\ \A p \in Correct :                                   \* 2.
       Deliver(p) => GapDue(p) \/ GapForced(p)
  /\ Tick => \A p \in Correct : ~ GapDue(p)               \* 3.

\* A correct process in round 3 has decided. TLC must find a state that
\* breaks it.
MCNoRound3Undecided ==
  \A p \in Correct : round[p] >= 3 => decision[p] # nil

=============================================================================
