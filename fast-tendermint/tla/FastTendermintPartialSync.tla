------------------ MODULE FastTendermintPartialSync ------------------
(***************************************************************************)
(* The timed specification of Algorithm 1, under partial                   *)
(* synchrony.                                                              *)
(*                                                                         *)
(* This module extends FastTendermintAsync. It adds a clock, timers,       *)
(* received sets and delivery deadlines. The model of time and messages is *)
(* the model of ../../tendermint/tla/TendermintPartialSync.tla.            *)
(*                                                                         *)
(* THE T PREFIX. FastTendermintAsync already defines the names of the      *)
(* actions. So each timed action has the prefix T, for example TPropose    *)
(* and TQuorumAny.                                                         *)
(*                                                                         *)
(* RULES FOR THE ACTIONS                                                   *)
(*                                                                         *)
(* Every action matches Algorithm 1, one to one.                           *)
(* A correct action reads the messages in rcvd[p], and never `sent`. Each  *)
(* quorum counts distinct senders in rcvd[p]. No action adds a guard, an   *)
(* atomic step or a priority that the pseudo-code does not have.           *)
(*                                                                         *)
(* Each timed step is a FastTendermintAsync step or a stuttering step of   *)
(* asyncVars. The property RefinesAsync in                                 *)
(* FastTendermintPartialSyncMC checks it.                                  *)
(*                                                                         *)
(* NO OPERATOR HERE READS THE SHAPE OF A MESSAGE. An operator reads fields *)
(* only, as in FastTendermintInv.tla, because the proofs need this.        *)
(***************************************************************************)

EXTENDS FastTendermintAsync

(***************************************************************************)
(* Constants of time                                                       *)
(***************************************************************************)
CONSTANTS
  Delta,            \* The bound on message delay after GST, the Delta of the paper
  GST,              \* The global stabilization time
  T0Propose,        \* timeoutPropose(0)
  T0Precommit,      \* timeoutPrecommit(0)
  TDeltaPropose,    \* The increment of timeoutPropose for each round
  TDeltaPrecommit   \* The increment of timeoutPrecommit for each round

\* With Delta = 0, a faulty process can stop the clock. A message that it
\* sends at time now after GST then has its deadline at now.
ASSUME DeltaType           == Delta \in Nat /\ Delta > 0
ASSUME GSTType             == GST \in Nat
ASSUME T0ProposeType       == T0Propose \in Nat /\ T0Propose > 0
ASSUME T0PrecommitType     == T0Precommit \in Nat /\ T0Precommit > 0
ASSUME TDeltaProposeType   == TDeltaPropose \in Nat /\ TDeltaPropose > 0
ASSUME TDeltaPrecommitType == TDeltaPrecommit \in Nat /\ TDeltaPrecommit > 0

\* This assumption gives the types of the fields of each message. It is TRUE
\* by the definition of Messages, and TLC checks it at startup. It exists
\* only because tlapm fd3988f cannot unfold a set-builder with several bound
\* variables.
ASSUME MessageFields ==
  \A m \in Messages :
    /\ m.type   \in {"PROPOSAL", "PRECOMMIT"}
    /\ m.sender \in Processes
    /\ m.round  \in Rounds
    /\ m.type = "PROPOSAL"  => m.value \in Values /\ m.vr \in Rounds \cup {-1}
    /\ m.type = "PRECOMMIT" => m.value \in Values \cup {nil}

\* TDeltaPropose > TDeltaPrecommit is NOT an assumption. It is a conjunct of
\* TerminationConditions. The gap model has equal increments, and TLC stops
\* when an assumption is false.

\* This is timeoutPropose(r) of L17. It grows by TDeltaPropose each round.
TimeoutPropose(r)   == T0Propose   + r * TDeltaPropose

\* This is timeoutPrecommit(r) of L10 and L35. It grows by TDeltaPrecommit each round.
TimeoutPrecommit(r) == T0Precommit + r * TDeltaPrecommit

\* This is the value of a timer that is not scheduled, and of a round that
\* the process did not enter.
OFF == -1

(***************************************************************************)
(* State                                                                   *)
(*                                                                         *)
(* `sent` is the set of messages that are available to the correct         *)
(* processes. For a correct sender, a message is available when it is      *)
(* sent. For a faulty sender, it is available at its first correct         *)
(* receipt. sentTime is a function on `sent`, because the proofs cannot    *)
(* unfold the set of all messages.                                         *)
(*                                                                         *)
(* ONE PROPOSE TIMER. L43 ignores an expiry for a round that is not        *)
(* round_p. So TStartRound replaces the timer of the old round, and one    *)
(* timer for each process is sufficient.                                   *)
(*                                                                         *)
(* A PRECOMMIT TIMER FOR EACH ROUND. L34 can schedule the timer of each    *)
(* round r >= round_p. pc[p][r] of FastTendermintAsync gives the state of  *)
(* the timer of round r, and pcDeadline[p][r] gives its deadline when it   *)
(* is "on".                                                                *)
(***************************************************************************)
VARIABLES
  now,           \* The global clock. Only Tick changes it.
  sentTime,      \* [sent -> Nat]: the time when a message became available
  rcvd,          \* [Correct -> SUBSET sent]: the messages that p received
  proposeTimer,  \* The deadline of OnTimeoutPropose from L17, or OFF
  waitTimer,     \* The deadline of the timeout of WaitForValid from L10, or OFF
  pcDeadline,    \* [Correct -> [Rounds -> Nat]]: the deadline from L35
  enteredAt      \* A history variable: the time when p entered round r, or OFF

tvars == <<round, step, valid, decision, sent, pc,
           now, sentTime, rcvd, proposeTimer, waitTimer, pcDeadline, enteredAt>>

\* This is the type of the variables that this module adds.
TimedTypeOK ==
  /\ PcTypeOK
  /\ now          \in Nat
  /\ sentTime     \in [sent -> Nat]
  /\ rcvd         \in [Correct -> SUBSET sent]
  /\ proposeTimer \in [Correct -> Nat \cup {OFF}]
  /\ waitTimer    \in [Correct -> Nat \cup {OFF}]
  /\ pcDeadline   \in [Correct -> [Rounds -> Nat]]
  /\ enteredAt    \in [Correct -> [Rounds -> Nat \cup {OFF}]]

(***************************************************************************)
(* Messages that a process received                                        *)
(*                                                                         *)
(* The quorums use SendersAmong and the other operators of                 *)
(* FastTendermintAsync, with E = rcvd[p]. These operators read the         *)
(* messages in a set E.                                                    *)
(***************************************************************************)

\* This is the set of proposals in E from the proposer of round r. L18, L24
\* and L36 read it.
ProposalsFromProposerAmong(E, r) ==
  { m \in E : /\ m.type   = "PROPOSAL"
              /\ m.round  = r
              /\ m.sender = Proposer[r] }

\* This is TRUE when E holds a proposal of round r from p.
ProposedAmong(E, p, r) ==
  \E m \in E : /\ m.type   = "PROPOSAL"
               /\ m.sender = p
               /\ m.round  = r

\* This is the set of precommits of round r in E (L34). TQuorumAny reads it.
PrecommitsAmong(E, r) ==
  { m \in E : /\ m.type  = "PRECOMMIT"
              /\ m.round = r }

(***************************************************************************)
(* TBroadcast: the "broadcast" of L15, L20, L22, L28, L30 and L44.         *)
(*                                                                         *)
(* Sec 3: "a broadcast also delivers the message to the sender". So m      *)
(* goes into rcvd[p] in the same step. A message that is new gets the      *)
(* send time now.                                                          *)
(***************************************************************************)
TBroadcast(p, m) ==
  /\ sent'     = sent \cup {m}
  /\ sentTime' = [x \in sent \cup {m} |->
                    IF x \in sent THEN sentTime[x] ELSE now]
  /\ rcvd'     = [rcvd EXCEPT ![p] = @ \cup {m}]

(***************************************************************************)
(* TStartRound: L6 to L10, L16 and L17, which L50 calls.                   *)
(*                                                                         *)
(* L11 to L15 are in TPropose, and L39 to L41 are in TWaitForValidStep.    *)
(* The only caller is TOnTimeoutPrecommit, with r >= 1. So the test of L9  *)
(* is always TRUE here.                                                    *)
(*                                                                         *)
(* THE EVENT DRIVEN WAIT. L10 calls WaitForValid with the timeout          *)
(* timeoutPrecommit(r). This action only sets the deadline of the wait.    *)
(* While p waits, its other rules and timers run. TPropose ends the wait.  *)
(***************************************************************************)
TStartRound(p, r) ==
  /\ round'     = [round EXCEPT ![p] = r]                 \* L6
  /\ step'      = [step  EXCEPT ![p] = "propose"]         \* L7
  /\ enteredAt' = [enteredAt EXCEPT ![p][r] = now]        \* History only
  /\ IF Proposer[r] = p                                   \* L8
     THEN /\ waitTimer' = [waitTimer EXCEPT ![p] =        \* L9, L10
                             now + TimeoutPrecommit(r)]
          \* One propose timer: the timer of the old round stops here.
          /\ proposeTimer' = [proposeTimer EXCEPT ![p] = OFF]
     ELSE /\ proposeTimer' = [proposeTimer EXCEPT ![p] =  \* L16, L17
                                now + TimeoutPropose(r)]
          \* A round change stops the wait of the old round.
          /\ waitTimer' = [waitTimer EXCEPT ![p] = OFF]

(***************************************************************************)
(* TPropose: L8, L9 and L11 to L15. Its FastTendermintAsync image is       *)
(* ProposeAsync.                                                           *)
(*                                                                         *)
(* The loop of L39 must have stopped. It stops when its condition is       *)
(* FALSE or when the timeout of L10 has elapsed. Each step ends the wait,  *)
(* so it sets waitTimer[p] to OFF.                                         *)
(*                                                                         *)
(* The first guard reads rcvd[p], not `sent`. For a correct p, it is equal *)
(* to ~ Proposed(p, round[p]), because TBroadcast delivers each message to *)
(* its sender, and only p can send a proposal with the sender p.           *)
(***************************************************************************)
TPropose(p) ==
  /\ ~ ProposedAmong(rcvd[p], p, round[p])                \* L5 runs once
  /\ Proposer[round[p]] = p                               \* L8
  /\ \/ round[p] = 0                                      \* L9
     \/ valid[p].round >= round[p] - 1                    \* L39: the while test is FALSE
     \/ now >= waitTimer[p]                               \* L39: timeout.elapsed()
  /\ \E v \in IF valid[p].value = nil                     \* L11
              THEN getValue                               \* L12
              ELSE {valid[p].value} :                     \* L13, L14
       TBroadcast(p, Proposal(p, round[p], v, valid[p].round)) \* L15
  /\ waitTimer' = [waitTimer EXCEPT ![p] = OFF]           \* The wait has stopped
  /\ UNCHANGED <<round, step, valid, decision, pc,
                 now, proposeTimer, pcDeadline, enteredAt>>

(***************************************************************************)
(* TWaitForValidStep: L39 to L41. Its FastTendermintAsync image is         *)
(* WaitForValidStep.                                                       *)
(*                                                                         *)
(* One step is one iteration of the loop that changes valid_p. The step    *)
(* needs the timeout of L10 not to have elapsed.                           *)
(***************************************************************************)
TWaitForValidStep(p) ==
  /\ Proposer[round[p]] = p                               \* L8
  /\ round[p] > 0                                         \* L9
  /\ ~ ProposedAmong(rcvd[p], p, round[p])                \* L5 runs once
  /\ now < waitTimer[p]                                   \* L39: ! timeout.elapsed()
  /\ valid[p].round < round[p] - 1                        \* L39: while
  /\ \E r \in Rounds : \E v \in Values :
       /\ r < round[p]                                    \* L40: round_p > r
       /\ r > valid[p].round                              \* L40: r > valid_p.round
       /\ SmallAmong(rcvd[p], r, v)                       \* L40: 2f+1 <PRECOMMIT, r, id(v)>
       /\ valid' = [valid EXCEPT ![p] =                   \* L41
                     [round |-> r, value |-> v]]
  /\ UNCHANGED <<round, step, decision, sent, pc,
                 now, sentTime, rcvd, proposeTimer, waitTimer, pcDeadline, enteredAt>>

(***************************************************************************)
(* TFreshProposal: L18 to L23, over rcvd[p].                               *)
(*                                                                         *)
(* L23 does not stop the propose timer, and the pseudo-code does not stop  *)
(* it. Its expiry then fails the test of L43.                              *)
(***************************************************************************)
TFreshProposal(p) ==
  /\ step[p] = "propose"                                  \* L18: while
  /\ \E m \in ProposalsFromProposerAmong(rcvd[p], round[p]) : \* L18: upon
    /\ m.vr = -1                                          \* L18
    /\ IF /\ Validate(m.value)                            \* L19
          /\ \/ valid[p].round = -1                       \* L19
             \/ valid[p].value = m.value                  \* L19
       THEN TBroadcast(p, Precommit(p, round[p], m.value)) \* L20
       ELSE TBroadcast(p, Precommit(p, round[p], nil))    \* L22
  /\ step' = [step EXCEPT ![p] = "precommit"]             \* L23
  /\ UNCHANGED <<round, valid, decision, pc,
                 now, proposeTimer, waitTimer, pcDeadline, enteredAt>>

(***************************************************************************)
(* TReProposal: L24 to L31, over rcvd[p].                                  *)
(***************************************************************************)
TReProposal(p) ==
  /\ step[p] = "propose"                                  \* L24: while
  /\ \E m \in ProposalsFromProposerAmong(rcvd[p], round[p]) : \* L24: upon
    /\ 0 <= m.vr /\ m.vr < round[p]                       \* L24: with
    /\ SmallAmong(rcvd[p], m.vr, m.value)                 \* L24: 2f+1 <PRECOMMIT, vr, id(v)>
    /\ IF \/ valid[p].round <= m.vr                       \* L25
          \/ valid[p].value = m.value                     \* L25
       THEN /\ IF valid[p].round <= m.vr                  \* L26
               THEN valid' = [valid EXCEPT ![p] =         \* L27
                      [round |-> m.vr, value |-> m.value]]
               ELSE UNCHANGED valid
            /\ TBroadcast(p, Precommit(p, round[p], m.value)) \* L28
       ELSE /\ UNCHANGED valid
            /\ TBroadcast(p, Precommit(p, round[p], nil)) \* L30
  /\ step' = [step EXCEPT ![p] = "precommit"]             \* L31
  /\ UNCHANGED <<round, decision, pc,
                 now, proposeTimer, waitTimer, pcDeadline, enteredAt>>

(***************************************************************************)
(* TObservation: L32 and L33, over rcvd[p].                                *)
(***************************************************************************)
TObservation(p) ==
  /\ round[p] > valid[p].round                            \* L32: with
  /\ \E v \in Values :
    /\ SmallAmong(rcvd[p], round[p], v)                   \* L32: 2f+1 <PRECOMMIT, round_p, id(v)>
    /\ valid' = [valid EXCEPT ![p] =                      \* L33
                  [round |-> round[p], value |-> v]]
  /\ UNCHANGED <<round, step, decision, sent, pc,
                 now, sentTime, rcvd, proposeTimer, waitTimer, pcDeadline, enteredAt>>

(***************************************************************************)
(* TQuorumAny: L34 and L35. Its FastTendermintAsync image is               *)
(* QuorumAny(p, r) with E = PrecommitsAmong(rcvd[p], r).                   *)
(*                                                                         *)
(* pc[p][r] goes from "off" to "on" as in FastTendermintAsync, and L35     *)
(* sets the deadline of the timer of round r.                              *)
(***************************************************************************)
TQuorumAny(p, r) ==
  /\ pc[p][r] = "off"                                     \* L34: for the first time
  /\ r >= round[p]                                        \* L34: with
  /\ LargeAnyAmong(PrecommitsAmong(rcvd[p], r), r)        \* L34: n-f <PRECOMMIT, r, *>
  /\ pc' = [pc EXCEPT ![p][r] = "on"]                     \* L35: schedule
  /\ pcDeadline' = [pcDeadline EXCEPT ![p][r] =           \* L35: after timeoutPrecommit(r)
                      now + TimeoutPrecommit(r)]
  /\ UNCHANGED <<round, step, valid, decision, sent,
                 now, sentTime, rcvd, proposeTimer, waitTimer, enteredAt>>

(***************************************************************************)
(* TDecision: L36 and L37, over rcvd[p].                                   *)
(*                                                                         *)
(* L36 has no guard on decision_p, and none is added. A second decision    *)
(* for the same value is a stuttering step. CanCompute counts only steps   *)
(* that change the state, so that step does not stop the clock.            *)
(***************************************************************************)
TDecision(p, v) ==
  /\ \E r \in Rounds :
       \E m \in ProposalsFromProposerAmong(rcvd[p], r) :  \* L36: <PROPOSAL, r, v, -1> from proposer(r)
         m.value = v /\ m.vr = -1
  /\ \E rp \in Rounds :
       LargeAmong(rcvd[p], rp, v)                         \* L36: n-f <PRECOMMIT, r', id(v)>
  /\ decision' = [decision EXCEPT ![p] = v]               \* L37
  /\ UNCHANGED <<round, step, valid, sent, pc,
                 now, sentTime, rcvd, proposeTimer, waitTimer, pcDeadline, enteredAt>>

(***************************************************************************)
(* TOnTimeoutPropose: L42 to L45, at the deadline of the timer of L17.     *)
(*                                                                         *)
(* The expiry always happens, and it consumes the timer. The test of L43   *)
(* then decides whether L44 and L45 run. If the test is FALSE, the step    *)
(* changes nothing else.                                                   *)
(*                                                                         *)
(* L43 also tests round = round_p. With one propose timer, the timer is    *)
(* always the timer of round_p, so this test is always TRUE.               *)
(***************************************************************************)
TOnTimeoutPropose(p) ==
  /\ proposeTimer[p] # OFF                                \* L17: scheduled
  /\ now >= proposeTimer[p]                               \* L42: the timer expires
  /\ proposeTimer' = [proposeTimer EXCEPT ![p] = OFF]
  /\ IF step[p] = "propose"                               \* L43
     THEN /\ TBroadcast(p, Precommit(p, round[p], nil))   \* L44
          /\ step' = [step EXCEPT ![p] = "precommit"]     \* L45
     ELSE UNCHANGED <<step, sent, sentTime, rcvd>>
  /\ UNCHANGED <<round, valid, decision, pc,
                 now, waitTimer, pcDeadline, enteredAt>>

(***************************************************************************)
(* TOnTimeoutPrecommit: L46 to L50, at the deadline of the timer of round  *)
(* r. Its FastTendermintAsync image is OnTimeoutPrecommitAt(p, r), with    *)
(* E = PrecommitsAmong(rcvd[p], r).                                        *)
(*                                                                         *)
(* THE "done" STATE. The expiry always happens, and it sets pc[p][r] to    *)
(* "done". L34 fires "for the first time" only, so the timer of round r    *)
(* cannot be scheduled again. If the test of L47 is FALSE, the step        *)
(* changes nothing else.                                                   *)
(*                                                                         *)
(* L48 reads the precommits of round r that p has received when the timer  *)
(* expires. L49 and L50 run in the same step.                              *)
(***************************************************************************)
TOnTimeoutPrecommit(p, r) ==
  LET E == PrecommitsAmong(rcvd[p], r) IN
  /\ pc[p][r] = "on"                                      \* L35: scheduled
  /\ now >= pcDeadline[p][r]                              \* L46: the timer expires
  /\ pc' = [pc EXCEPT ![p][r] = "done"]
  /\ IF /\ r >= round[p]                                  \* L47: round >= round_p
        /\ decision[p] = nil                              \* L47: decision_p = nil
     THEN /\ IF /\ r > valid[p].round                     \* L48: with round > valid_p.round
                /\ \E v \in Values : SmallAmong(E, r, v)  \* L48: 2f+1 <PRECOMMIT, round, id(v)>
             THEN \E v \in Values :
                    /\ SmallAmong(E, r, v)                \* L48
                    /\ valid' = [valid EXCEPT ![p] =      \* L49
                                  [round |-> r, value |-> v]]
             ELSE UNCHANGED valid
          /\ TStartRound(p, r + 1)                        \* L50
     ELSE UNCHANGED <<round, step, valid, proposeTimer, waitTimer, enteredAt>>
  /\ UNCHANGED <<decision, sent,
                 now, sentTime, rcvd, pcDeadline>>

(***************************************************************************)
(* TFaultyStep: Sec 2, and no line of Algorithm 1.                         *)
(*                                                                         *)
(* This step is the first correct receipt of a message from a faulty       *)
(* sender. It makes the message available, and it starts its delivery      *)
(* deadline. A faulty message that no correct process receives has no      *)
(* effect, so the model has no step for it.                                *)
(***************************************************************************)
TFaultyStep(p) ==
  /\ \E m \in Messages, c \in Correct :
       /\ m.sender = p                                    \* Sec 2: PKI, no forgery
       /\ m \notin sent
       /\ sent'     = sent \cup {m}
       /\ sentTime' = [x \in sent \cup {m} |->
                         IF x \in sent THEN sentTime[x] ELSE now]
       /\ rcvd'     = [rcvd EXCEPT ![c] = @ \cup {m}]
  /\ UNCHANGED <<round, step, valid, decision, pc,
                 now, proposeTimer, waitTimer, pcDeadline, enteredAt>>

(***************************************************************************)
(* Delivery and time, as in TendermintPartialSync.tla                      *)
(*                                                                         *)
(* THE BATCHED Deliver. One step delivers all the messages that are        *)
(* available to p. The order of the steps still lets a message arrive      *)
(* late, until its deadline. Tick cannot pass the deadline.                *)
(***************************************************************************)

\* After GST, a message reaches each correct process by max(t, GST) + Delta.
\* This is the delivery deadline.
DeliveryDeadline(m) ==
  (IF sentTime[m] >= GST THEN sentTime[m] ELSE GST) + Delta

\* This is the set of available messages that p did not receive.
Available(p) == { m \in sent : m \notin rcvd[p] /\ now >= sentTime[m] }

Deliver(p) ==
  /\ Available(p) # {}
  /\ rcvd' = [rcvd EXCEPT ![p] = @ \cup Available(p)]
  /\ UNCHANGED <<round, step, valid, decision, sent, pc,
                 now, sentTime, proposeTimer, waitTimer, pcDeadline, enteredAt>>

\* This is the set of pairs of a correct process and a message that it did
\* not receive.
PendingDeliveries == { pm \in Correct \X sent : pm[2] \notin rcvd[pm[1]] }

(***************************************************************************)
(* CanCompute(p): TRUE when a correct action of p can change the state.    *)
(*                                                                         *)
(* There is one disjunct for each correct action. Each disjunct is the     *)
(* guard of the action, and the condition that the step changes tvars.     *)
(* Each action except TDecision always changes tvars when it is enabled.   *)
(* For TDecision(p, v), that condition is decision[p] # v.                 *)
(***************************************************************************)
CanCompute(p) ==
  \/ /\ ~ ProposedAmong(rcvd[p], p, round[p])             \* TPropose
     /\ Proposer[round[p]] = p
     /\ \/ round[p] = 0
        \/ valid[p].round >= round[p] - 1
        \/ now >= waitTimer[p]
  \/ /\ Proposer[round[p]] = p                            \* TWaitForValidStep
     /\ round[p] > 0
     /\ ~ ProposedAmong(rcvd[p], p, round[p])
     /\ now < waitTimer[p]
     /\ valid[p].round < round[p] - 1
     /\ \E r \in Rounds : \E v \in Values :
          r < round[p] /\ r > valid[p].round /\ SmallAmong(rcvd[p], r, v)
  \/ /\ step[p] = "propose"                               \* TFreshProposal
     /\ \E m \in ProposalsFromProposerAmong(rcvd[p], round[p]) : m.vr = -1
  \/ /\ step[p] = "propose"                               \* TReProposal
     /\ \E m \in ProposalsFromProposerAmong(rcvd[p], round[p]) :
          /\ 0 <= m.vr /\ m.vr < round[p]
          /\ SmallAmong(rcvd[p], m.vr, m.value)
  \/ /\ round[p] > valid[p].round                         \* TObservation
     /\ \E v \in Values : SmallAmong(rcvd[p], round[p], v)
  \/ \E r \in Rounds :                                    \* TQuorumAny
       /\ pc[p][r] = "off"
       /\ r >= round[p]
       /\ LargeAnyAmong(PrecommitsAmong(rcvd[p], r), r)
  \/ \E v \in Values :                                    \* TDecision
       /\ decision[p] # v
       /\ \E r \in Rounds :
            \E m \in ProposalsFromProposerAmong(rcvd[p], r) :
              m.value = v /\ m.vr = -1
       /\ \E rp \in Rounds : LargeAmong(rcvd[p], rp, v)
  \/ /\ proposeTimer[p] # OFF                             \* TOnTimeoutPropose
     /\ now >= proposeTimer[p]
  \/ \E r \in Rounds :                                    \* TOnTimeoutPrecommit
       /\ pc[p][r] = "on"
       /\ now >= pcDeadline[p][r]

(***************************************************************************)
(* Tick: the clock advances by one.                                        *)
(*                                                                         *)
(* TickUseful: an event depends on time. A message is not delivered, or a  *)
(* live timer has not expired. A live timer is a propose timer or a wait   *)
(* timer that is not OFF, or a precommit timer in the state "on".          *)
(*                                                                         *)
(* MAXIMAL PROGRESS: no correct process can do a step that changes the     *)
(* state. DEADLINES: the clock is before the deadline of each pending      *)
(* message.                                                                *)
(***************************************************************************)
TickUseful ==
  \/ PendingDeliveries # {}
  \/ \E p \in Correct :
       \/ proposeTimer[p] # OFF /\ now < proposeTimer[p]
       \/ waitTimer[p] # OFF /\ now < waitTimer[p]
       \/ \E r \in Rounds : pc[p][r] = "on" /\ now < pcDeadline[p][r]

Tick ==
  /\ TickUseful
  /\ ~ \E p \in Correct : CanCompute(p)                   \* Maximal progress
  /\ \A pm \in PendingDeliveries : now < DeliveryDeadline(pm[2])
  /\ now' = now + 1
  /\ UNCHANGED <<round, step, valid, decision, sent, pc,
                 sentTime, rcvd, proposeTimer, waitTimer, pcDeadline, enteredAt>>

(***************************************************************************)
(* Initial state, next-state relation, fairness and specification          *)
(*                                                                         *)
(* The initial state is the state after StartRound(0). The proposer of     *)
(* round 0 does not wait (L9). Each other process has the propose timer of *)
(* round 0 (L17).                                                          *)
(***************************************************************************)
TInit ==
  /\ InitAsync
  /\ now          = 0
  /\ sentTime     = [m \in {} |-> 0]
  /\ rcvd         = [p \in Correct |-> {}]
  /\ proposeTimer = [p \in Correct |->
                       IF Proposer[0] = p THEN OFF ELSE TimeoutPropose(0)]
  /\ waitTimer    = [p \in Correct |-> OFF]
  /\ pcDeadline   = [p \in Correct |-> [r \in Rounds |-> 0]]
  /\ enteredAt    = [p \in Correct |->
                       [r \in Rounds |-> IF r = 0 THEN 0 ELSE OFF]]

\* These are the correct actions of p. Deliver is not one of them.
TCorrectStep(p) ==
  \/ TPropose(p)
  \/ TWaitForValidStep(p)
  \/ TFreshProposal(p)
  \/ TReProposal(p)
  \/ TObservation(p)
  \/ \E r \in Rounds : TQuorumAny(p, r)
  \/ \E v \in Values : TDecision(p, v)
  \/ TOnTimeoutPropose(p)
  \/ \E r \in Rounds : TOnTimeoutPrecommit(p, r)

TNext ==
  \/ \E p \in Correct : TCorrectStep(p) \/ Deliver(p)
  \/ \E p \in Faulty : TFaultyStep(p)
  \/ Tick

\* The fairness condition. It has weak fairness on each correct
\* action of each correct process, for each round and each value. Faulty
\* processes have no fairness.
Fairness ==
  /\ \A p \in Correct :
       /\ WF_tvars(TPropose(p))
       /\ WF_tvars(TWaitForValidStep(p))
       /\ WF_tvars(TFreshProposal(p))
       /\ WF_tvars(TReProposal(p))
       /\ WF_tvars(TObservation(p))
       /\ \A r \in Rounds : WF_tvars(TQuorumAny(p, r))
       /\ \A v \in Values : WF_tvars(TDecision(p, v))
       /\ WF_tvars(TOnTimeoutPropose(p))
       /\ \A r \in Rounds : WF_tvars(TOnTimeoutPrecommit(p, r))
       /\ WF_tvars(Deliver(p))
  /\ WF_tvars(Tick)

TSpec == TInit /\ [][TNext]_tvars /\ Fairness

(***************************************************************************)
(* Properties                                                              *)
(***************************************************************************)

\* Each correct process is the proposer of a round after each bound. The
\* paper asks for rotation among all processes, and round-robin satisfies
\* this weaker condition.
EveryCorrectProposesAgain ==
  \A p \in Correct : \A rMin \in Rounds :
    \E r \in Rounds : r > rMin /\ Proposer[r] = p

\* The second conjunct makes condition (3) of Lemma 6 TRUE after some round.
TerminationConditions ==
  /\ EveryCorrectProposesAgain
  /\ TDeltaPropose > TDeltaPrecommit

Termination ==
  TerminationConditions => \A p \in Correct : <>(decision[p] # nil)

=============================================================================
