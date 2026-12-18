-------- MODULE FastTendermintPartialSyncTerminationRoundInv ---------
(***************************************************************************)
(* The invariants of the proof of round progress. The temporal proof is in *)
(* FastTendermintPartialSyncTerminationRoundProgress.                      *)
(*                                                                         *)
(* The main theorem is RoundInvThm, at the end of this module:             *)
(*   TSpec => [](TermInv /\ ClockInv /\ RoundInv)                          *)
(*                                                                         *)
(* RoundInv is CatchUpInv /\ StepBound. The definitions and the reasons    *)
(* are in FastTendermintPartialSyncInvRound.tla.                           *)
(*                                                                         *)
(* 1. The frame. A step that is not Tick does not change the clock, gives  *)
(*    a new message the send time now, and does not decrease a round. It   *)
(*    changes the entry time of a process only when the process enters a   *)
(*    new round. It changes a precommit timer that is not "off" only to    *)
(*    "done".                                                              *)
(* 2. A step that is not Tick does not change the set DueBefore(t) for a   *)
(*    time t at now or before. So the frame keeps both invariants.         *)
(* 3. Tick. The precommits that are due before now + 1 are in rcvd[q],     *)
(*    because Tick cannot pass a delivery deadline. If L34 can fire for q, *)
(*    Tick is not enabled. A process in the highest round can compute      *)
(*    when its timer expires, or when it has its own proposal. So Tick is  *)
(*    not enabled at the bound of StepBound.                               *)
(*                                                                         *)
(* NO PROOF HERE UNFOLDS Messages, Proposals OR Precommits.                *)
(***************************************************************************)
EXTENDS FastTendermintPartialSyncTerminationNonZenoStep, FastTendermintPartialSyncInvRound

(***************************************************************************)
(* The frame of a step that is not Tick                                    *)
(***************************************************************************)

RFrameQ(q) ==
  /\ round'[q] >= round[q]
  /\ round'[q] = round[q] =>
       /\ enteredAt'[q][round[q]] = enteredAt[q][round[q]]
       /\ (step'[q] = "propose" => step[q] = "propose")
  /\ round'[q] # round[q] => enteredAt'[q][round'[q]] = now
  /\ \A s \in Rounds :
       pc[q][s] # "off" =>
         \/ pc'[q][s] = "done"
         \/ pc'[q][s] = pc[q][s] /\ pcDeadline'[q][s] = pcDeadline[q][s]

RFrame ==
  /\ now' = now
  /\ MsgGrow
  /\ \A m \in sent' : m \notin sent => sentTime'[m] = now
  /\ \A q \in Correct : RFrameQ(q)

\* A step that changes no round, step, timer of L35, entry time or clock.
LEMMA UnchangedFrame ==
  ASSUME TermInv, UNCHANGED <<now, round, step, pc, pcDeadline, enteredAt>>, MsgGrow,
         \A m \in sent' : m \notin sent => sentTime'[m] = now
  PROVE  RFrame
<1>1. /\ now' = now /\ round' = round /\ step' = step /\ pc' = pc
      /\ pcDeadline' = pcDeadline /\ enteredAt' = enteredAt
  OBVIOUS
<1>2. \A q \in Correct : RFrameQ(q)
  BY <1>1, TypeFacts DEF RFrameQ, Rounds
<1>3. QED
  BY <1>1, <1>2 DEF RFrame

\* A step of p that sends a message of p.
LEMMA BroadcastFrame ==
  ASSUME TermInv, NEW p \in Correct, NEW m, m.sender = p, TBroadcast(p, m), now' = now
  PROVE  /\ MsgGrow
         /\ \A x \in sent' : x \notin sent => sentTime'[x] = now
<1>1. m.sender \in Processes
  BY CorrectFaulty
<1>2. /\ MsgGrow
      /\ sent' = sent \cup {m}
      /\ m \notin sent => sentTime'[m] = now
  BY <1>1, BroadcastFacts
<1>3. QED
  BY <1>2

\* L23, L31 and L45: p goes to the step "precommit".
LEMMA PrecommitFrame ==
  ASSUME TermInv, NEW p \in Correct, step' = [step EXCEPT ![p] = "precommit"],
         UNCHANGED <<now, round, pc, pcDeadline, enteredAt>>, MsgGrow,
         \A m \in sent' : m \notin sent => sentTime'[m] = now
  PROVE  RFrame
<1>1. \A q \in Correct : step'[q] = "propose" => step[q] = "propose"
  BY TypeFacts
<1>2. QED
  BY <1>1, TypeFacts DEF RFrame, RFrameQ, Rounds

LEMMA FrameTPropose ==
  ASSUME TermInv, NEW p \in Correct, TPropose(p) PROVE RFrame
<1>1. PICK v \in IF valid[p].value = nil THEN getValue ELSE {valid[p].value} :
        TBroadcast(p, Proposal(p, round[p], v, valid[p].round))
  BY DEF TPropose
<1>2. UNCHANGED <<now, round, step, pc, pcDeadline, enteredAt>>
  BY DEF TPropose
<1>3. Proposal(p, round[p], v, valid[p].round).sender = p
  BY MsgFields
<1>4. QED
  BY <1>1, <1>2, <1>3, BroadcastFrame, UnchangedFrame

LEMMA FrameTWaitForValidStep ==
  ASSUME TermInv, NEW p \in Correct, TWaitForValidStep(p) PROVE RFrame
<1>1. UNCHANGED <<now, round, step, pc, pcDeadline, enteredAt, sent, sentTime, rcvd>>
  BY DEF TWaitForValidStep
<1>2. QED
  BY <1>1, NoMsgGrow, UnchangedFrame

LEMMA FrameTObservation ==
  ASSUME TermInv, NEW p \in Correct, TObservation(p) PROVE RFrame
<1>1. UNCHANGED <<now, round, step, pc, pcDeadline, enteredAt, sent, sentTime, rcvd>>
  BY DEF TObservation
<1>2. QED
  BY <1>1, NoMsgGrow, UnchangedFrame

LEMMA FrameTDecision ==
  ASSUME TermInv, NEW p \in Correct, NEW v \in Values, TDecision(p, v) PROVE RFrame
<1>1. UNCHANGED <<now, round, step, pc, pcDeadline, enteredAt, sent, sentTime, rcvd>>
  BY DEF TDecision
<1>2. QED
  BY <1>1, NoMsgGrow, UnchangedFrame

LEMMA FrameTFreshProposal ==
  ASSUME TermInv, NEW p \in Correct, TFreshProposal(p) PROVE RFrame
<1>1. PICK m \in ProposalsFromProposerAmong(rcvd[p], round[p]) :
        \/ TBroadcast(p, Precommit(p, round[p], m.value))
        \/ TBroadcast(p, Precommit(p, round[p], nil))
  BY DEF TFreshProposal
<1>2. /\ step' = [step EXCEPT ![p] = "precommit"]
      /\ UNCHANGED <<now, round, pc, pcDeadline, enteredAt>>
  BY DEF TFreshProposal
<1>3. /\ Precommit(p, round[p], m.value).sender = p
      /\ Precommit(p, round[p], nil).sender = p
  BY MsgFields
<1>4. /\ MsgGrow
      /\ \A x \in sent' : x \notin sent => sentTime'[x] = now
  BY <1>1, <1>2, <1>3, BroadcastFrame
<1>5. QED
  BY <1>2, <1>4, PrecommitFrame

LEMMA FrameTReProposal ==
  ASSUME TermInv, NEW p \in Correct, TReProposal(p) PROVE RFrame
<1>1. PICK m \in ProposalsFromProposerAmong(rcvd[p], round[p]) :
        \/ TBroadcast(p, Precommit(p, round[p], m.value))
        \/ TBroadcast(p, Precommit(p, round[p], nil))
  BY DEF TReProposal
<1>2. /\ step' = [step EXCEPT ![p] = "precommit"]
      /\ UNCHANGED <<now, round, pc, pcDeadline, enteredAt>>
  BY DEF TReProposal
<1>3. /\ Precommit(p, round[p], m.value).sender = p
      /\ Precommit(p, round[p], nil).sender = p
  BY MsgFields
<1>4. /\ MsgGrow
      /\ \A x \in sent' : x \notin sent => sentTime'[x] = now
  BY <1>1, <1>2, <1>3, BroadcastFrame
<1>5. QED
  BY <1>2, <1>4, PrecommitFrame

LEMMA FrameTOnTimeoutPropose ==
  ASSUME TermInv, NEW p \in Correct, TOnTimeoutPropose(p) PROVE RFrame
<1>1. UNCHANGED <<now, round, pc, pcDeadline, enteredAt>>
  BY DEF TOnTimeoutPropose
<1>2. CASE step[p] = "propose"
  <2>1. /\ TBroadcast(p, Precommit(p, round[p], nil))
        /\ step' = [step EXCEPT ![p] = "precommit"]
    BY <1>2 DEF TOnTimeoutPropose
  <2>2. Precommit(p, round[p], nil).sender = p
    BY MsgFields
  <2>3. /\ MsgGrow
        /\ \A x \in sent' : x \notin sent => sentTime'[x] = now
    BY <1>1, <2>1, <2>2, BroadcastFrame
  <2>4. QED
    BY <1>1, <2>1, <2>3, PrecommitFrame
<1>3. CASE step[p] # "propose"
  <2>1. UNCHANGED <<step, sent, sentTime, rcvd>>
    BY <1>3 DEF TOnTimeoutPropose
  <2>2. QED
    BY <1>1, <2>1, NoMsgGrow, UnchangedFrame
<1>4. QED
  BY <1>2, <1>3

LEMMA FrameTQuorumAny ==
  ASSUME TermInv, NEW p \in Correct, NEW r \in Rounds, TQuorumAny(p, r) PROVE RFrame
<1>1. /\ pc[p][r] = "off"
      /\ pc' = [pc EXCEPT ![p][r] = "on"]
      /\ pcDeadline' = [pcDeadline EXCEPT ![p][r] = now + TimeoutPrecommit(r)]
      /\ UNCHANGED <<now, round, step, enteredAt, sent, sentTime, rcvd>>
  BY DEF TQuorumAny
<1>2. MsgGrow
  BY <1>1, NoMsgGrow
<1>3. ASSUME NEW q \in Correct, NEW s \in Rounds, pc[q][s] # "off"
      PROVE  pc'[q][s] = pc[q][s] /\ pcDeadline'[q][s] = pcDeadline[q][s]
  <2>1. q # p \/ s # r
    BY <1>1, <1>3
  <2>2. QED
    BY <1>1, <2>1, TypeFacts
<1>4. QED
  BY <1>1, <1>2, <1>3, TypeFacts DEF RFrame, RFrameQ, Rounds

LEMMA FrameTOnTimeoutPrecommit ==
  ASSUME TermInv, NEW p \in Correct, NEW r \in Rounds, TOnTimeoutPrecommit(p, r)
  PROVE  RFrame
<1>1. /\ pc' = [pc EXCEPT ![p][r] = "done"]
      /\ UNCHANGED <<now, pcDeadline, sent, sentTime, rcvd>>
  BY DEF TOnTimeoutPrecommit
<1>2. MsgGrow
  BY <1>1, NoMsgGrow
<1>3. \A q \in Correct : \A s \in Rounds :
        pc[q][s] # "off" =>
          \/ pc'[q][s] = "done"
          \/ pc'[q][s] = pc[q][s] /\ pcDeadline'[q][s] = pcDeadline[q][s]
  BY <1>1, TypeFacts
<1>4. CASE r >= round[p] /\ decision[p] = nil
  <2>1. TStartRound(p, r + 1)
    BY <1>4 DEF TOnTimeoutPrecommit
  <2>2. /\ round' = [round EXCEPT ![p] = r + 1]
        /\ step' = [step EXCEPT ![p] = "propose"]
        /\ enteredAt' = [enteredAt EXCEPT ![p][r + 1] = now]
    BY <2>1 DEF TStartRound
  <2>3. r + 1 \in Rounds /\ round[p] \in Nat /\ r + 1 > round[p]
    BY <1>4, TypeFacts DEF Rounds
  <2>4. /\ round'[p] = r + 1
        /\ enteredAt'[p][r + 1] = now
        /\ \A q \in Correct \ {p} : round'[q] = round[q] /\ step'[q] = step[q]
                                   /\ enteredAt'[q] = enteredAt[q]
    BY <2>2, <2>3, TypeFacts
  <2>5. \A q \in Correct : RFrameQ(q)
    <3>1. SUFFICES ASSUME NEW q \in Correct PROVE RFrameQ(q)
      OBVIOUS
    <3>2. CASE q = p
      BY <1>3, <2>3, <2>4, <3>2, TypeFacts DEF RFrameQ
    <3>3. CASE q # p
      BY <1>3, <2>4, <3>3, TypeFacts DEF RFrameQ, Rounds
    <3>4. QED
      BY <3>2, <3>3
  <2>6. QED
    BY <1>1, <1>2, <2>5 DEF RFrame
<1>5. CASE ~ (r >= round[p] /\ decision[p] = nil)
  <2>1. UNCHANGED <<round, step, enteredAt>>
    BY <1>5 DEF TOnTimeoutPrecommit
  <2>2. QED
    BY <1>1, <1>2, <1>3, <2>1, TypeFacts DEF RFrame, RFrameQ, Rounds
<1>6. QED
  BY <1>4, <1>5

LEMMA FrameDeliver ==
  ASSUME TermInv, NEW p \in Correct, Deliver(p) PROVE RFrame
<1>1. /\ UNCHANGED <<now, round, step, pc, pcDeadline, enteredAt, sent>>
      /\ MsgGrow
  BY NetFrame DEF NetStep, Deliver
<1>2. QED
  BY <1>1, UnchangedFrame

LEMMA FrameTFaultyStep ==
  ASSUME TermInv, NEW p \in Faulty, TFaultyStep(p) PROVE RFrame
<1>1. /\ UNCHANGED <<now, round, step, pc, pcDeadline, enteredAt>>
      /\ MsgGrow
  BY NetFrame DEF NetStep
<1>2. PICK m \in Messages :
        /\ sent' = sent \cup {m}
        /\ sentTime' = [x \in sent \cup {m} |-> IF x \in sent THEN sentTime[x] ELSE now]
  BY DEF TFaultyStep
<1>3. \A x \in sent' : x \notin sent => sentTime'[x] = now
  BY <1>2
<1>4. QED
  BY <1>1, <1>3, UnchangedFrame

LEMMA FrameStutter ==
  ASSUME TermInv, UNCHANGED tvars PROVE RFrame
<1>1. MsgGrow
  BY NoMsgGrow DEF tvars
<1>2. QED
  BY <1>1, UnchangedFrame DEF tvars

\* Each step of TNext is Tick, or it satisfies RFrame.
LEMMA FrameStep ==
  ASSUME TermInv, [TNext]_tvars, ~ Tick
  PROVE  RFrame
<1>1. CASE UNCHANGED tvars
  BY <1>1, FrameStutter
<1>2. ASSUME NEW p \in Correct, TCorrectStep(p) PROVE RFrame
  <2>1. CASE TPropose(p)
    BY <2>1, FrameTPropose
  <2>2. CASE TWaitForValidStep(p)
    BY <2>2, FrameTWaitForValidStep
  <2>3. CASE TFreshProposal(p)
    BY <2>3, FrameTFreshProposal
  <2>4. CASE TReProposal(p)
    BY <2>4, FrameTReProposal
  <2>5. CASE TObservation(p)
    BY <2>5, FrameTObservation
  <2>6. CASE \E r \in Rounds : TQuorumAny(p, r)
    BY <2>6, FrameTQuorumAny
  <2>7. CASE \E v \in Values : TDecision(p, v)
    BY <2>7, FrameTDecision
  <2>8. CASE TOnTimeoutPropose(p)
    BY <2>8, FrameTOnTimeoutPropose
  <2>9. CASE \E r \in Rounds : TOnTimeoutPrecommit(p, r)
    BY <2>9, FrameTOnTimeoutPrecommit
  <2>10. QED
    BY <1>2, <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9 DEF TCorrectStep
<1>3. ASSUME NEW p \in Correct, Deliver(p) PROVE RFrame
  BY <1>3, FrameDeliver
<1>4. ASSUME NEW p \in Faulty, TFaultyStep(p) PROVE RFrame
  BY <1>4, FrameTFaultyStep
<1>5. QED
  BY <1>1, <1>2, <1>3, <1>4 DEF TNext

(***************************************************************************)
(* The invariants in a step that is not Tick                               *)
(***************************************************************************)

LEMMA TypeFactsPrime ==
  ASSUME TermInv'
  PROVE  /\ round' \in [Correct -> Rounds]
         /\ pc' \in [Correct -> [Rounds -> PcStates]]
         /\ enteredAt' \in [Correct -> [Rounds -> Nat \cup {OFF}]]
BY DEF TermInv, TLocalTypeOK, LocalTypeOK, TimedTypeOK, PcTypeOK

\* A message that is new in the step has the send time now. So its delivery
\* deadline is above now, and it is not due before a time t <= now.
LEMMA DueSame ==
  ASSUME TermInv, RFrame, NEW t \in 0..now
  PROVE  DueBefore(sent', sentTime', t) = DueBefore(sent, sentTime, t)
<1>1. /\ sent \subseteq sent'
      /\ \A m \in sent : sentTime'[m] = sentTime[m]
      /\ \A m \in sent' : m \notin sent => sentTime'[m] = now
  BY DEF RFrame, MsgGrow
<1>2. \A m \in sent' \ sent :
        ~ ((IF sentTime'[m] >= GST THEN sentTime'[m] ELSE GST) + Delta < t)
  BY <1>1, TypeFacts, TimeFacts
<1>3. QED
  BY <1>1, <1>2 DEF DueBefore

LEMMA CatchUpFrame ==
  ASSUME TermInv, TermInv', CatchUpInv, RFrame
  PROVE  CatchUpInv'
<1>1. SUFFICES ASSUME NEW q \in Correct, NEW s \in Rounds, NEW t \in 0..now',
                      LargeAnyAmong(DueBefore(sent', sentTime', t), s)
               PROVE  \/ round'[q] > s
                      \/ pc'[q][s] = "done"
                      \/ pc'[q][s] = "on" /\ pcDeadline'[q][s] <= t + TimeoutPrecommit(s)
  BY DEF CatchUpInv
<1>2. t \in 0..now
  BY <1>1 DEF RFrame
<1>3. LargeAnyAmong(DueBefore(sent, sentTime, t), s)
  BY <1>1, <1>2, DueSame
<1>4. \/ round[q] > s
      \/ pc[q][s] = "done"
      \/ pc[q][s] = "on" /\ pcDeadline[q][s] <= t + TimeoutPrecommit(s)
  BY <1>2, <1>3 DEF CatchUpInv
<1>5. RFrameQ(q)
  BY DEF RFrame
<1>6. round'[q] \in Nat /\ round[q] \in Nat
  BY TypeFacts, TypeFactsPrime DEF Rounds
<1>7. QED
  BY <1>4, <1>5, <1>6, TypeFacts DEF RFrameQ, Rounds

LEMMA StepBoundFrame ==
  ASSUME TermInv, TermInv', StepBound, RFrame
  PROVE  StepBound'
<1>1. SUFFICES ASSUME NEW q \in Correct, step'[q] = "propose",
                      \A p \in Correct : round'[p] <= round'[q]
               PROVE  now' <= enteredAt'[q][round'[q]] + TimeoutPropose(round'[q])
                                                       + TimeoutPrecommit(round'[q])
  BY DEF StepBound
<1>2. /\ round \in [Correct -> Rounds] /\ round' \in [Correct -> Rounds]
      /\ now \in Nat /\ now' = now
      /\ enteredAt \in [Correct -> [Rounds -> Nat \cup {OFF}]]
  BY TypeFacts, TypeFactsPrime DEF RFrame
<1>3. CASE round'[q] = round[q]
  <2>1. step[q] = "propose"
    BY <1>1, <1>3 DEF RFrame, RFrameQ
  <2>2. \A p \in Correct : round[p] <= round[q]
    <3>1. \A p \in Correct : round'[p] >= round[p]
      BY DEF RFrame, RFrameQ
    <3>2. QED
      BY <1>1, <1>2, <1>3, <3>1 DEF Rounds
  <2>3. now <= enteredAt[q][round[q]] + TimeoutPropose(round[q])
                                      + TimeoutPrecommit(round[q])
    BY <2>1, <2>2 DEF StepBound
  <2>4. enteredAt'[q][round[q]] = enteredAt[q][round[q]]
    BY <1>3 DEF RFrame, RFrameQ
  <2>5. QED
    BY <1>2, <1>3, <2>3, <2>4
<1>4. CASE round'[q] # round[q]
  <2>1. enteredAt'[q][round'[q]] = now
    BY <1>4 DEF RFrame, RFrameQ
  <2>2. /\ TimeoutPropose(round'[q]) \in Nat /\ TimeoutPrecommit(round'[q]) \in Nat
    BY <1>2, TimeFacts
  <2>3. QED
    BY <1>2, <2>1, <2>2
<1>5. QED
  BY <1>3, <1>4

(***************************************************************************)
(* The invariants in a Tick                                                *)
(***************************************************************************)

LEMMA CatchUpTick ==
  ASSUME TermInv, CatchUpInv, Tick
  PROVE  CatchUpInv'
<1>0. /\ now' = now + 1
      /\ UNCHANGED <<round, step, valid, decision, sent, pc,
                     sentTime, rcvd, proposeTimer, waitTimer, pcDeadline, enteredAt>>
      /\ ~ \E p \in Correct : CanCompute(p)
      /\ \A pm \in PendingDeliveries : now < DeliveryDeadline(pm[2])
  BY DEF Tick
<1>1. SUFFICES ASSUME NEW q \in Correct, NEW s \in Rounds, NEW t \in 0..(now + 1),
                      LargeAnyAmong(DueBefore(sent, sentTime, t), s)
               PROVE  \/ round[q] > s
                      \/ pc[q][s] = "done"
                      \/ pc[q][s] = "on" /\ pcDeadline[q][s] <= t + TimeoutPrecommit(s)
  BY <1>0 DEF CatchUpInv
<1>2. now \in Nat
  BY TypeFacts
<1>3. CASE t \in 0..now
  BY <1>1, <1>3 DEF CatchUpInv
<1>4. CASE t = now + 1
  <2>1. DueBefore(sent, sentTime, t) \subseteq rcvd[q]
    <3>1. SUFFICES ASSUME NEW m \in DueBefore(sent, sentTime, t), m \notin rcvd[q]
                   PROVE  FALSE
      OBVIOUS
    <3>2. m \in sent /\ DeliveryDeadline(m) < now + 1
      BY <1>4, <3>1 DEF DueBefore, DeliveryDeadline
    <3>3. <<q, m>> \in PendingDeliveries
      BY <3>1, <3>2 DEF PendingDeliveries
    <3>4. now < DeliveryDeadline(m)
      BY <1>0, <3>3
    <3>5. DeliveryDeadline(m) \in Nat
      BY <3>2, TypeFacts, TimeFacts DEF DeliveryDeadline
    <3>6. QED
      BY <1>2, <3>2, <3>4, <3>5
  <2>2. LargeAnyAmong(rcvd[q], s)
    <3>1. \A m \in rcvd[q] : m.sender \in Processes
      BY DEF TermInv, RcvdInSent, SentSenders
    <3>2. QED
      BY <1>1, <2>1, <3>1, AmongMono
  <2>3. CASE round[q] > s
    BY <2>3
  <2>4. CASE ~ (round[q] > s)
    <3>1. s >= round[q]
      BY <2>4, TypeFacts DEF Rounds
    <3>2. pc[q][s] \in {"off", "on", "done"}
      BY TypeFacts DEF PcStates
    <3>3. CASE pc[q][s] = "off"
      <4>1. GQuorum(q, s)
        BY <2>2, <3>1, <3>3, PrecommitsAmongSenders DEF GQuorum
      <4>2. CanCompute(q)
        BY <4>1, CanComputeSplit
      <4>3. QED
        BY <1>0, <4>2
    <3>4. CASE pc[q][s] = "on"
      <4>1. pcDeadline[q][s] <= now + TimeoutPrecommit(s)
        BY <3>4 DEF TermInv, PcDeadlineBound
      <4>2. TimeoutPrecommit(s) \in Nat /\ pcDeadline[q][s] \in Nat
        BY TypeFacts, TimeFacts
      <4>3. QED
        BY <1>2, <1>4, <3>4, <4>1, <4>2
    <3>5. CASE pc[q][s] = "done"
      BY <3>5
    <3>6. QED
      BY <3>2, <3>3, <3>4, <3>5
  <2>5. QED
    BY <2>3, <2>4
<1>5. QED
  BY <1>1, <1>2, <1>3, <1>4

\* The argument of QuiescentUseful for one process in the highest round.
LEMMA StepBoundTick ==
  ASSUME TermInv, ClockInv, StepBound, Tick
  PROVE  StepBound'
<1>0. /\ now' = now + 1
      /\ UNCHANGED <<round, step, valid, decision, sent, pc,
                     sentTime, rcvd, proposeTimer, waitTimer, pcDeadline, enteredAt>>
      /\ ~ \E p \in Correct : CanCompute(p)
  BY DEF Tick
<1>1. SUFFICES ASSUME NEW q \in Correct, step[q] = "propose",
                      \A p \in Correct : round[p] <= round[q]
               PROVE  now + 1 <= enteredAt[q][round[q]] + TimeoutPropose(round[q])
                                                       + TimeoutPrecommit(round[q])
  BY <1>0 DEF StepBound
<1>2. /\ round[q] \in Rounds /\ now \in Nat
      /\ enteredAt[q][round[q]] # OFF
      /\ enteredAt[q][round[q]] \in Nat
      /\ TimeoutPropose(round[q]) \in Nat /\ TimeoutPropose(round[q]) >= 1
      /\ TimeoutPrecommit(round[q]) \in Nat /\ TimeoutPrecommit(round[q]) >= 1
  BY TypeFacts, TimeFacts DEF TermInv, EntryHistory
<1>3. ~ CanCompute(q)
  BY <1>0
<1>4. CASE Proposer[round[q]] # q
  <2>1. proposeTimer[q] # OFF
    BY <1>1, <1>4 DEF ClockInv, ProposeStepTimer
  <2>2. proposeTimer[q] = enteredAt[q][round[q]] + TimeoutPropose(round[q])
    BY <2>1 DEF TermInv, ProposeTimerExact
  <2>3. now < proposeTimer[q]
    BY <1>2, <1>3, <2>1, <2>2, CanComputeSplit DEF GTimeoutPropose
  <2>4. QED
    BY <1>2, <2>2, <2>3
<1>5. CASE Proposer[round[q]] = q /\ ~ ProposedAmong(rcvd[q], q, round[q])
  <2>0. ~ GPropose(q)
    BY <1>3, CanComputeSplit
  <2>1. now < waitTimer[q]
    BY <1>2, <1>5, <2>0, TypeFacts DEF GPropose
  <2>2. waitTimer[q] # OFF
    BY <1>2, <2>1, TypeFacts
  <2>3. waitTimer[q] = enteredAt[q][round[q]] + TimeoutPrecommit(round[q])
    BY <2>2 DEF TermInv, WaitTimerExact
  <2>4. QED
    BY <1>2, <2>1, <2>3
<1>6. CASE Proposer[round[q]] = q /\ ProposedAmong(rcvd[q], q, round[q])
  <2>1. PICK m \in rcvd[q] : m.type = "PROPOSAL" /\ m.sender = q /\ m.round = round[q]
    BY <1>6 DEF ProposedAmong
  <2>2. /\ m \in sent
        /\ m.vr \in Rounds \cup {-1}
        /\ m.value \in Values
    BY <2>1 DEF TermInv, RcvdInSent, SentFieldTypes
  <2>3. m \in ProposalsFromProposerAmong(rcvd[q], round[q])
    BY <1>6, <2>1 DEF ProposalsFromProposerAmong
  <2>4. CASE m.vr = -1
    <3>1. GFresh(q)
      BY <1>1, <2>3, <2>4 DEF GFresh
    <3>2. QED
      BY <1>3, <3>1, CanComputeSplit
  <2>5. CASE m.vr \in Rounds
    <3>1. SmallAmong(rcvd[q], m.vr, m.value)
      BY <2>1, <2>2, <2>5 DEF ClockInv, ProposalBacked, Rounds
    <3>2. CASE m.vr < round[q]
      <4>1. GRe(q)
        BY <1>1, <2>3, <2>5, <3>1, <3>2 DEF GRe, Rounds
      <4>2. QED
        BY <1>3, <4>1, CanComputeSplit
    <3>3. CASE m.vr >= round[q]
      <4>1. \A y \in rcvd[q] : y.sender \in Processes
        BY DEF TermInv, RcvdInSent, SentSenders
      <4>2. PICK mc \in rcvd[q] : /\ mc.type = "PRECOMMIT" /\ mc.round = m.vr
                                  /\ mc.value = m.value /\ mc.sender \in Correct
        BY <3>1, <4>1, SmallAmongCorrect
      <4>3. mc \in sent /\ mc.round <= round[mc.sender]
        BY <4>2 DEF TermInv, RcvdInSent, CorrectPrecommitRound
      <4>4. m.vr = round[q]
        <5>1. round[mc.sender] <= round[q]
          BY <1>1, <4>2
        <5>2. QED
          BY <2>5, <3>3, <4>2, <4>3, <5>1, TypeFacts DEF Rounds
      <4>5. mc.value # nil
        BY <2>2, <4>2, NilNotAValue
      <4>6. PICK mp \in ProposalsFromProposerAmong(sent, mc.round) :
              mp.value = mc.value /\ mp.vr < mc.round
        BY <4>2, <4>3, <4>5 DEF ClockInv, PrecommitHasProposal
      <4>7. /\ mp \in sent /\ mp.type = "PROPOSAL" /\ mp.round = round[q]
            /\ mp.sender = q
        BY <1>6, <4>2, <4>4, <4>6 DEF ProposalsFromProposerAmong
      <4>8. mp = m
        BY <2>1, <2>2, <4>7 DEF ClockInv, ProposalUnique
      <4>9. QED
        BY <4>2, <4>4, <4>6, <4>8, TypeFacts DEF Rounds
    <3>4. QED
      BY <2>5, <3>2, <3>3, TypeFacts DEF Rounds
  <2>6. QED
    BY <2>2, <2>4, <2>5
<1>7. QED
  BY <1>4, <1>5, <1>6

(***************************************************************************)
(* The induction                                                           *)
(***************************************************************************)

LEMMA InitRoundInv ==
  ASSUME TInit PROVE RoundInv
<1>1. TermInv
  BY InitTermInv
<1>2. /\ now = 0 /\ sent = {}
      /\ enteredAt = [q \in Correct |-> [r \in Rounds |-> IF r = 0 THEN 0 ELSE OFF]]
      /\ round = [q \in Correct |-> 0]
  BY DEF TInit, InitAsync, Init
<1>3. CatchUpInv
  <2>1. ASSUME NEW s, NEW t PROVE ~ LargeAnyAmong(DueBefore(sent, sentTime, t), s)
    <3>1. AnySendersAmong(DueBefore(sent, sentTime, t), s) = {}
      BY <1>2 DEF AnySendersAmong, DueBefore
    <3>2. n - f >= 1
      BY LargeIsSmall, ProcessesFacts
    <3>3. QED
      BY <3>1, <3>2, FS_EmptySet, ProcessesFacts DEF LargeAnyAmong
  <2>2. QED
    BY <2>1 DEF CatchUpInv
<1>4. StepBound
  <2>1. \A r \in Rounds : TimeoutPropose(r) \in Nat /\ TimeoutPrecommit(r) \in Nat
    BY TimeFacts
  <2>2. QED
    BY <1>2, <2>1 DEF StepBound, Rounds
<1>5. QED
  BY <1>3, <1>4 DEF RoundInv

LEMMA RoundInvStep ==
  ASSUME TermInv, ClockInv, RoundInv, [TNext]_tvars
  PROVE  RoundInv'
<1>1. TermInv'
  BY TermInvStep
<1>2. CASE Tick
  BY <1>2, CatchUpTick, StepBoundTick DEF RoundInv
<1>3. CASE ~ Tick
  <2>1. RFrame
    BY <1>3, FrameStep
  <2>2. QED
    BY <1>1, <2>1, CatchUpFrame, StepBoundFrame DEF RoundInv
<1>4. QED
  BY <1>2, <1>3

THEOREM RoundInvThm == TSpec => [](TermInv /\ ClockInv /\ RoundInv)
<1>1. TInit => TermInv /\ ClockInv /\ RoundInv
  BY InitTermInv, InitClockInv, InitRoundInv
<1>2. TermInv /\ ClockInv /\ RoundInv /\ [TNext]_tvars => (TermInv /\ ClockInv /\ RoundInv)'
  BY TermInvStep, ClockInvStep, RoundInvStep
<1>3. QED
  BY <1>1, <1>2, PTL DEF TSpec

=============================================================================
