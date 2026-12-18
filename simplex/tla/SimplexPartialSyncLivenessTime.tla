---------------------- MODULE SimplexPartialSyncLivenessTime ----------------------
(***************************************************************************)
(* The invariants of PartialSync about the clock, the send times, the      *)
(* timers and the entry times (design, Section 5.2; Lean file              *)
(* Liveness/TimeInv.lean). The invariants of Async hold on PartialSync by  *)
(* the refinement. This module also has the facts about one step that the  *)
(* proofs of the time bounds use, and a fact about the maximum of a finite *)
(* set.                                                                    *)
(***************************************************************************)
EXTENDS SimplexPartialSyncRefinement, SimplexAsyncLivenessProposals

(***************************************************************************)
(* The invariants of Async                                                 *)
(***************************************************************************)

\* All invariants of Async that the proofs of Section 5.2 use.
LiveAsyncInv ==
  /\ TypeOK
  /\ SentShape
  /\ PoolInv
  /\ SentHeights
  /\ VoteInv
  /\ PendingType
  /\ ViewClosed
  /\ NotarizedSent
  /\ IterChain
  /\ TimerVote
  /\ ProposalInv
  /\ ProposalUnique
  /\ CheckedInv
  /\ VoteSrc

THEOREM LiveAsyncInvariant == Spec => []LiveAsyncInv
BY TypeOKInv, SentShapeInv, PoolInvariant, SentHeightsInv, VoteInvariant, PendingTypeInv,
   ViewClosedInv, NotarizedSentInv, IterChainInv, TimerVoteInv, ProposalInvariant,
   ProposalUniqueInv, CheckedInvariant, VoteSrcInv, PTL DEF LiveAsyncInv

\* Each behavior of PSSpec is a behavior of Spec, so the invariants hold.
THEOREM PSLiveAsyncInvariant == PSSpec => []LiveAsyncInv
BY Refinement, LiveAsyncInvariant, PTL

(***************************************************************************)
(* The invariant about the time                                            *)
(***************************************************************************)

\* The types of the time variables, and the relations between them.
\* 1. The clock is a number, and each send time is a number that is at most
\*    the clock.
\* 2. The timer expiry of a process is a number. If its timer fired, the
\*    expiry is at most the clock.
\* 3. The process p entered each iteration h with 1 <= h <= iteration[p]. The
\*    entry time is at most the clock, and the entry times do not decrease.
\* 4. The expiry of the timer of p is the entry time of its iteration plus 3
\*    TimerDelta.
TimeInv ==
  /\ now \in Nat
  /\ sentTime \in [sent -> Nat]
  /\ \A m \in sent : sentTime[m] <= now
  /\ timerExpiry \in [Processes -> Nat]
  /\ \A p \in Processes : timerFired[p] => timerExpiry[p] <= now
  /\ DOMAIN enteredAt = Processes
  /\ \A p \in Processes : 1 <= iteration[p]
  /\ \A p \in Processes : enteredAt[p] \in [1..iteration[p] -> Nat]
  /\ \A p \in Processes : \A h \in 1..iteration[p] : enteredAt[p][h] <= now
  /\ \A p \in Processes : \A h, h2 \in 1..iteration[p] :
       h <= h2 => enteredAt[p][h] <= enteredAt[p][h2]
  /\ \A p \in Processes : timerExpiry[p] = enteredAt[p][iteration[p]] + 3 * TimerDelta

\* The types of the variables of Async hold in each state of PSSpec.
THEOREM PSTypeOK == PSSpec => []TypeOK
BY PSLiveAsyncInvariant, PTL DEF LiveAsyncInv

\* The numbers of the interval 1..(n + 1) are the numbers of 1..n and the
\* number n + 1.
LEMMA IntervalSucc ==
  ASSUME NEW n \in Nat
  PROVE  1..(n + 1) = (1..n) \cup {n + 1}
<1>1. ASSUME NEW h PROVE h \in 1..(n + 1) <=> (h \in 1..n \/ h = n + 1)
  BY SMT
<1>2. QED
  BY <1>1

\* A step of NextIteration of p gives the entry time now to the new iteration
\* iteration[p] + 1 of p. The other entry times do not change.
LEMMA EnteredAtNextIteration ==
  ASSUME TypeOK, TimeInv, NEW p \in Honest, NEW c, NEW c2, PSNextIteration(p, c, c2)
  PROVE  /\ DOMAIN enteredAt' = Processes
         /\ enteredAt'[p] \in [1..(iteration[p] + 1) -> Nat]
         /\ \A h \in 1..iteration[p] : enteredAt'[p][h] = enteredAt[p][h]
         /\ enteredAt'[p][iteration[p] + 1] = now
         /\ \A q \in Processes \ {p} : enteredAt'[q] = enteredAt[q]
<1>1. /\ p \in Processes
      /\ iteration[p] \in Nat
      /\ now \in Nat
      /\ DOMAIN enteredAt = Processes
      /\ DOMAIN enteredAt[p] = 1..iteration[p]
      /\ enteredAt[p] \in [1..iteration[p] -> Nat]
  BY DEF TypeOK, TimeInv, Honest
<1>2. enteredAt' =
        [enteredAt EXCEPT ![p] =
           [h \in DOMAIN enteredAt[p] \cup {iteration[p] + 1} |->
              IF h = iteration[p] + 1 THEN now ELSE enteredAt[p][h]]]
  BY DEF PSNextIteration
<1>3. enteredAt'[p] =
        [h \in 1..(iteration[p] + 1) |->
           IF h = iteration[p] + 1 THEN now ELSE enteredAt[p][h]]
  BY <1>1, <1>2, IntervalSucc
<1>4. ASSUME NEW h \in 1..iteration[p] PROVE h # iteration[p] + 1
  BY <1>1, SMT
<1>5. ASSUME NEW h \in 1..(iteration[p] + 1), h # iteration[p] + 1
      PROVE  h \in 1..iteration[p]
  BY <1>1, <1>5, IntervalSucc
<1>6. enteredAt'[p] \in [1..(iteration[p] + 1) -> Nat]
  BY <1>1, <1>3, <1>5
<1>7. iteration[p] + 1 \in 1..(iteration[p] + 1)
  BY <1>1, SMT
<1>8. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>6, <1>7

\* The initial state has the invariant.
LEMMA TimeInvInit == PSInit => TimeInv
<1> SUFFICES ASSUME PSInit PROVE TimeInv
  OBVIOUS
<1>1. /\ iteration = [p \in Processes |-> 1]
      /\ timerFired = [p \in Processes |-> FALSE]
  BY DEF PSInit, Init
<1>2. /\ now = 0
      /\ sentTime = [m \in sent |-> 0]
      /\ timerExpiry = [p \in Processes |-> 3 * TimerDelta]
      /\ enteredAt = [p \in Processes |-> [h \in {1} |-> 0]]
  BY DEF PSInit
<1>3. 3 * TimerDelta \in Nat
  BY TimingAssumption, SMT
<1>4. 1..1 = {1}
  <2>1. ASSUME NEW h PROVE h \in 1..1 <=> h = 1
    BY SMT
  <2>2. QED
    BY <2>1
<1>5. now \in Nat
  BY <1>2
<1>6. sentTime \in [sent -> Nat]
  BY <1>2
<1>7. \A m \in sent : sentTime[m] <= now
  BY <1>2
<1>8. timerExpiry \in [Processes -> Nat]
  BY <1>2, <1>3
<1>9. \A p \in Processes : timerFired[p] => timerExpiry[p] <= now
  BY <1>1
<1>10. DOMAIN enteredAt = Processes
  BY <1>2
<1>11. \A p \in Processes : 1 <= iteration[p]
  BY <1>1
<1>12. \A p \in Processes : enteredAt[p] \in [1..iteration[p] -> Nat]
  BY <1>1, <1>2, <1>4
<1>13. \A p \in Processes : \A h \in 1..iteration[p] : enteredAt[p][h] <= now
  BY <1>1, <1>2, <1>4
<1>14. \A p \in Processes : \A h, h2 \in 1..iteration[p] :
          h <= h2 => enteredAt[p][h] <= enteredAt[p][h2]
  BY <1>1, <1>2, <1>4
<1>15. \A p \in Processes : timerExpiry[p] = enteredAt[p][iteration[p]] + 3 * TimerDelta
  <2>1. ASSUME NEW p \in Processes PROVE timerExpiry[p] = enteredAt[p][iteration[p]] + 3 * TimerDelta
    <3>1. /\ timerExpiry[p] = 3 * TimerDelta
          /\ iteration[p] = 1
          /\ enteredAt[p][1] = 0
      BY <1>1, <1>2
    <3>2. QED
      BY <1>3, <3>1, SMT
  <2>2. QED
    BY <2>1
<1>16. QED
  BY <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15 DEF TimeInv

\* The step has the send times of Stamp. The step does not change the clock,
\* the timer expiry, the entry times and the iterations. Each timer flag that
\* is set after the step was set before the step, or its expiry is at most
\* the clock. In this case, the step keeps the invariant. The steps of Async
\* that PartialSync copies have this shape.
LEMMA TimeInvAsync ==
  ASSUME TypeOK, TimeInv, sentTime' = Stamp,
         now' = now, timerExpiry' = timerExpiry, enteredAt' = enteredAt,
         iteration' = iteration,
         \A q \in Processes : timerFired'[q] => timerFired[q] \/ timerExpiry[q] <= now
  PROVE  TimeInv'
<1>1. sentTime' \in [sent' -> Nat]
  BY DEF TimeInv, Stamp
<1>2. \A m \in sent' : sentTime'[m] <= now'
  BY DEF TimeInv, Stamp
<1>3. QED
  BY <1>1, <1>2 DEF TimeInv

\* A step of NextIteration of an honest process keeps the invariant.
LEMMA TimeInvNextIteration ==
  ASSUME TypeOK, TimeInv, NEW p \in Honest, NEW c, NEW c2, PSNextIteration(p, c, c2)
  PROVE  TimeInv'
<1>1. /\ sentTime' = Stamp
      /\ timerExpiry' = [timerExpiry EXCEPT ![p] = now + 3 * TimerDelta]
  BY DEF PSNextIteration
<1>1c. now' = now
  BY DEF PSNextIteration
<1>2. /\ iteration' = [iteration EXCEPT ![p] = iteration[p] + 1]
      /\ timerFired' = [timerFired EXCEPT ![p] = FALSE]
  BY NextIterationEffect DEF PSNextIteration
<1>3. p \in Processes
  BY DEF Honest
<1>4. iteration[p] \in Nat
  BY <1>3 DEF TypeOK
<1>5. now \in Nat
  BY DEF TimeInv
<1>6. 3 * TimerDelta \in Nat
  BY TimingAssumption, SMT
<1>7. now + 3 * TimerDelta \in Nat
  BY <1>5, <1>6, SMT
\* The steps below use these facts of the old state.
<1>oTimer. \A q \in Processes : timerFired[q] => timerExpiry[q] <= now
  BY DEF TimeInv
<1>oIter. \A q \in Processes : 1 <= iteration[q]
  BY DEF TimeInv
<1>oBound. \A q \in Processes : \A h \in 1..iteration[q] : enteredAt[q][h] <= now
  BY DEF TimeInv
<1>oMono. \A q \in Processes : \A h, h2 \in 1..iteration[q] :
            h <= h2 => enteredAt[q][h] <= enteredAt[q][h2]
  BY DEF TimeInv
\* The lemma EnteredAtNextIteration gives the new entry times.
<1>8a. DOMAIN enteredAt' = Processes
  BY EnteredAtNextIteration
<1>8b. enteredAt'[p] \in [1..(iteration[p] + 1) -> Nat]
  BY EnteredAtNextIteration
<1>8c. \A h \in 1..iteration[p] : enteredAt'[p][h] = enteredAt[p][h]
  BY EnteredAtNextIteration
<1>8d. enteredAt'[p][iteration[p] + 1] = now
  BY EnteredAtNextIteration
<1>8e. \A q \in Processes \ {p} : enteredAt'[q] = enteredAt[q]
  BY EnteredAtNextIteration
<1>9. /\ iteration'[p] = iteration[p] + 1
      /\ timerFired'[p] = FALSE
      /\ timerExpiry'[p] = now + 3 * TimerDelta
  BY <1>1, <1>2, <1>3, <1>7 DEF TypeOK, TimeInv
<1>10. ASSUME NEW q \in Processes \ {p}
       PROVE  /\ iteration'[q] = iteration[q]
              /\ timerFired'[q] = timerFired[q]
              /\ timerExpiry'[q] = timerExpiry[q]
  BY <1>1, <1>2, <1>7 DEF TypeOK, TimeInv
<1>11. sentTime' \in [sent' -> Nat]
  BY <1>1 DEF TimeInv, Stamp
<1>12. \A m \in sent' : sentTime'[m] <= now'
  BY <1>1, <1>1c DEF TimeInv, Stamp
<1>13. timerExpiry' \in [Processes -> Nat]
  BY <1>1, <1>3, <1>7 DEF TimeInv
<1>14. ASSUME NEW q \in Processes, timerFired'[q]
       PROVE  timerExpiry'[q] <= now'
  <2>1. CASE q = p
    BY <1>14, <2>1, <1>9
  <2>2. CASE q # p
    <3>1. q \in Processes \ {p}
      BY <2>2
    <3>2. /\ timerFired[q]
          /\ timerExpiry'[q] = timerExpiry[q]
      BY <1>14, <3>1, <1>10
    <3>3. QED
      BY <3>1, <3>2, <1>1c, <1>oTimer
  <2>3. QED
    BY <2>1, <2>2
<1>15. ASSUME NEW q \in Processes
       PROVE  1 <= iteration'[q]
  <2>1. CASE q = p
    BY <2>1, <1>4, <1>9, SMT
  <2>2. CASE q # p
    BY <2>2, <1>10, <1>oIter
  <2>3. QED
    BY <2>1, <2>2
<1>16. ASSUME NEW q \in Processes
       PROVE  enteredAt'[q] \in [1..iteration'[q] -> Nat]
  <2>1. CASE q = p
    BY <2>1, <1>8b, <1>9
  <2>2. CASE q # p
    <3>1. q \in Processes \ {p}
      BY <2>2
    <3>2. /\ enteredAt'[q] = enteredAt[q]
          /\ iteration'[q] = iteration[q]
      BY <3>1, <1>8e, <1>10
    <3>3. enteredAt[q] \in [1..iteration[q] -> Nat]
      BY <3>1 DEF TimeInv
    <3>4. QED
      BY <3>2, <3>3
  <2>3. QED
    BY <2>1, <2>2
<1>17a. ASSUME NEW h \in 1..iteration'[p]
        PROVE  enteredAt'[p][h] <= now'
  <2>1. h \in 1..(iteration[p] + 1)
    BY <1>9
  <2>2. CASE h = iteration[p] + 1
    <3>1. enteredAt'[p][h] = now
      BY <2>2, <1>8d
    <3>2. QED
      BY <3>1, <1>5, <1>1c, SMT
  <2>3. CASE h # iteration[p] + 1
    <3>1. h \in 1..iteration[p]
      BY <2>1, <2>3, <1>4, IntervalSucc
    <3>2. enteredAt'[p][h] = enteredAt[p][h]
      BY <3>1, <1>8c
    <3>3. QED
      BY <3>1, <3>2, <1>3, <1>1c, <1>oBound
  <2>4. QED
    BY <2>2, <2>3
<1>17b. ASSUME NEW q \in Processes \ {p}, NEW h \in 1..iteration'[q]
        PROVE  enteredAt'[q][h] <= now'
  <2>1. /\ enteredAt'[q] = enteredAt[q]
        /\ iteration'[q] = iteration[q]
    BY <1>8e, <1>10
  <2>2. h \in 1..iteration[q]
    BY <2>1
  <2>3. enteredAt[q][h] <= now
    BY <2>2, <1>oBound
  <2>4. QED
    BY <2>1, <2>3, <1>1c
<1>17. ASSUME NEW q \in Processes, NEW h \in 1..iteration'[q]
       PROVE  enteredAt'[q][h] <= now'
  <2>1. CASE q = p
    BY <2>1, <1>17a
  <2>2. CASE q # p
    BY <2>2, <1>17b
  <2>3. QED
    BY <2>1, <2>2
<1>18a. ASSUME NEW h \in 1..iteration'[p], NEW h2 \in 1..iteration'[p], h <= h2
        PROVE  enteredAt'[p][h] <= enteredAt'[p][h2]
  <2>1. /\ h \in 1..(iteration[p] + 1)
        /\ h2 \in 1..(iteration[p] + 1)
    BY <1>9
  <2>2. CASE h2 = iteration[p] + 1
    <3>1. enteredAt'[p][h2] = now
      BY <2>2, <1>8d
    <3>2. enteredAt'[p][h] <= now
      <4>1. CASE h = iteration[p] + 1
        <5>1. enteredAt'[p][h] = now
          BY <4>1, <1>8d
        <5>2. QED
          BY <5>1, <1>5, SMT
      <4>2. CASE h # iteration[p] + 1
        <5>1. h \in 1..iteration[p]
          BY <2>1, <4>2, <1>4, IntervalSucc
        <5>2. QED
          BY <5>1, <1>8c, <1>3, <1>oBound
      <4>3. QED
        BY <4>1, <4>2
    <3>3. QED
      BY <3>1, <3>2
  <2>3. CASE h2 # iteration[p] + 1
    <3>1. h2 \in 1..iteration[p]
      BY <2>1, <2>3, <1>4, IntervalSucc
    <3>2. h \in 1..iteration[p]
      BY <3>1, <2>1, <1>18a, <1>4, SMT
    <3>3. QED
      BY <3>1, <3>2, <1>18a, <1>8c, <1>3, <1>oMono
  <2>4. QED
    BY <2>2, <2>3
<1>18b. ASSUME NEW q \in Processes \ {p}, NEW h \in 1..iteration'[q], NEW h2 \in 1..iteration'[q],
               h <= h2
        PROVE  enteredAt'[q][h] <= enteredAt'[q][h2]
  <2>1. /\ enteredAt'[q] = enteredAt[q]
        /\ iteration'[q] = iteration[q]
    BY <1>8e, <1>10
  <2>2. /\ h \in 1..iteration[q]
        /\ h2 \in 1..iteration[q]
    BY <2>1
  <2>3. enteredAt[q][h] <= enteredAt[q][h2]
    BY <1>18b, <2>2, <1>oMono
  <2>4. QED
    BY <2>1, <2>3
<1>18. ASSUME NEW q \in Processes, NEW h \in 1..iteration'[q], NEW h2 \in 1..iteration'[q],
              h <= h2
       PROVE  enteredAt'[q][h] <= enteredAt'[q][h2]
  <2>1. CASE q = p
    BY <1>18, <2>1, <1>18a
  <2>2. CASE q # p
    BY <1>18, <2>2, <1>18b
  <2>3. QED
    BY <2>1, <2>2
<1>19. ASSUME NEW q \in Processes
       PROVE  timerExpiry'[q] = enteredAt'[q][iteration'[q]] + 3 * TimerDelta
  <2>1. CASE q = p
    <3>1. enteredAt'[p][iteration'[p]] = now
      BY <1>8d, <1>9
    <3>2. QED
      BY <2>1, <3>1, <1>9
  <2>2. CASE q # p
    <3>1. q \in Processes \ {p}
      BY <2>2
    <3>2. /\ enteredAt'[q] = enteredAt[q]
          /\ iteration'[q] = iteration[q]
          /\ timerExpiry'[q] = timerExpiry[q]
      BY <3>1, <1>8e, <1>10
    <3>3. timerExpiry[q] = enteredAt[q][iteration[q]] + 3 * TimerDelta
      BY <3>1 DEF TimeInv
    <3>4. QED
      BY <3>2, <3>3
  <2>3. QED
    BY <2>1, <2>2
<1>20. QED
  BY <1>1, <1>1c, <1>8a, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, <1>18, <1>19
  DEF TimeInv

\* Tick keeps the invariant.
LEMMA TimeInvTick ==
  ASSUME TypeOK, TimeInv, Tick
  PROVE  TimeInv'
<1>1. /\ now' = now + 1
      /\ sent' = sent
      /\ sentTime' = sentTime
      /\ timerExpiry' = timerExpiry
      /\ enteredAt' = enteredAt
      /\ iteration' = iteration
      /\ timerFired' = timerFired
  BY DEF Tick, asyncVars
<1>2. now' \in Nat
  BY <1>1 DEF TimeInv
<1>3. \A m \in sent' : sentTime'[m] <= now'
  BY <1>1 DEF TimeInv
<1>4. \A p \in Processes : timerFired'[p] => timerExpiry'[p] <= now'
  BY <1>1 DEF TimeInv
<1>5. \A p \in Processes : \A h \in 1..iteration'[p] : enteredAt'[p][h] <= now'
  BY <1>1 DEF TimeInv
<1>6. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF TimeInv

\* Each step of PartialSync keeps the invariant.
LEMMA TimeInvNext ==
  ASSUME TypeOK, TimeInv, PSNext
  PROVE  TimeInv'
<1>1. ASSUME NEW p \in Honest, NEW m \in view[p], PSCheckProposal(p, m)
      PROVE  TimeInv'
  <2>1. /\ CheckProposal(p, m)
        /\ sentTime' = Stamp
        /\ now' = now
        /\ timerExpiry' = timerExpiry
        /\ enteredAt' = enteredAt
    BY <1>1 DEF PSCheckProposal, AsyncStep
  <2>2. /\ iteration' = iteration
        /\ timerFired' = timerFired
    BY <2>1, CheckProposalEffect
  <2>3. QED
    BY <2>1, <2>2, TimeInvAsync
<1>2. ASSUME NEW p \in Honest, PSFireTimer(p)
      PROVE  TimeInv'
  <2>1. /\ timerExpiry[p] <= now
        /\ FireTimer(p)
        /\ sentTime' = Stamp
        /\ now' = now
        /\ timerExpiry' = timerExpiry
        /\ enteredAt' = enteredAt
    BY <1>2 DEF PSFireTimer, AsyncStep
  <2>2. /\ iteration' = iteration
        /\ timerFired' = [timerFired EXCEPT ![p] = TRUE]
    BY <2>1, FireTimerEffect
  <2>3. \A q \in Processes : timerFired'[q] => timerFired[q] \/ timerExpiry[q] <= now
    BY <2>1, <2>2 DEF TypeOK, Honest
  <2>4. QED
    BY <2>1, <2>2, <2>3, TimeInvAsync
<1>3. ASSUME NEW p \in Honest, NEW c, NEW c2, PSNextIteration(p, c, c2)
      PROVE  TimeInv'
  BY <1>3, TimeInvNextIteration
<1>4. ASSUME NEW p \in Honest, PSDeliver(p)
      PROVE  TimeInv'
  <2>1. /\ Deliver(p)
        /\ sentTime' = Stamp
        /\ now' = now
        /\ timerExpiry' = timerExpiry
        /\ enteredAt' = enteredAt
    BY <1>4 DEF PSDeliver, AsyncStep
  <2>2. /\ iteration' = iteration
        /\ timerFired' = timerFired
    BY <2>1, DeliverEffect
  <2>3. QED
    BY <2>1, <2>2, TimeInvAsync
<1>5. ASSUME NEW p \in Faulty, NEW c \in Honest, NEW m, PSFaultyStep(p, m, c)
      PROVE  TimeInv'
  <2>1. /\ FaultyStep(p, m, c)
        /\ sentTime' = Stamp
        /\ now' = now
        /\ timerExpiry' = timerExpiry
        /\ enteredAt' = enteredAt
    BY <1>5 DEF PSFaultyStep, AsyncStep
  <2>2. /\ iteration' = iteration
        /\ timerFired' = timerFired
    BY <2>1, FaultyStepEffect
  <2>3. QED
    BY <2>1, <2>2, TimeInvAsync
<1>6. ASSUME NEW p \in Honest, NEW tx \in Tx, PSInput(p, tx)
      PROVE  TimeInv'
  <2>1. /\ Input(p, tx)
        /\ sentTime' = Stamp
        /\ now' = now
        /\ timerExpiry' = timerExpiry
        /\ enteredAt' = enteredAt
    BY <1>6 DEF PSInput, AsyncStep
  <2>2. /\ iteration' = iteration
        /\ timerFired' = timerFired
    BY <2>1, InputEffect
  <2>3. QED
    BY <2>1, <2>2, TimeInvAsync
<1>7. CASE Tick
  BY <1>7, TimeInvTick
<1>8. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7 DEF PSNext

THEOREM TimeInvariant == PSSpec => []TimeInv
<1>1. PSInit => TimeInv
  BY TimeInvInit
<1>2. ASSUME TypeOK, TimeInv, [PSNext]_psVars PROVE TimeInv'
  <2> USE <1>2
  <2>1. CASE PSNext
    BY <2>1, TimeInvNext
  <2>2. CASE UNCHANGED psVars
    BY <2>2 DEF psVars, asyncVars, timeVars, TimeInv
  <2>3. QED
    BY <2>1, <2>2
<1>3. QED
  BY <1>1, <1>2, PSTypeOK, PTL DEF PSSpec

(***************************************************************************)
(* The facts about one step                                                *)
(***************************************************************************)

\* If a step adds a set of messages to the view of one process, no view loses
\* a message.
LEMMA ViewUpdateMono ==
  ASSUME TypeOK, NEW p \in Processes, NEW S, view' = [view EXCEPT ![p] = @ \cup S]
  PROVE  \A q \in Processes : view[q] \subseteq view'[q]
BY DEF TypeOK

\* Each step of Async keeps the messages of the pool and of the views.
LEMMA AsyncMonotone ==
  ASSUME TypeOK, [Next]_vars
  PROVE  /\ sent \subseteq sent'
         /\ \A q \in Processes : view[q] \subseteq view'[q]
<1>1. CASE UNCHANGED vars
  BY <1>1 DEF vars
<1>2. CASE Next
  <2>1. ASSUME NEW p \in Honest, NEW m \in view[p], CheckProposal(p, m)
        PROVE  /\ sent \subseteq sent'
               /\ \A q \in Processes : view[q] \subseteq view'[q]
    <3>1. CASE ProposalPasses(m.h, m.chain, m.votes)
      BY <2>1, <3>1, CheckProposalEffect, ViewUpdateMono DEF SentAfter, ViewAfter, Honest
    <3>2. CASE ~ProposalPasses(m.h, m.chain, m.votes)
      BY <2>1, <3>2, CheckProposalEffect
    <3>3. QED
      BY <3>1, <3>2
  <2>2. ASSUME NEW p \in Honest, FireTimer(p)
        PROVE  /\ sent \subseteq sent'
               /\ \A q \in Processes : view[q] \subseteq view'[q]
    BY <2>2, FireTimerEffect, ViewUpdateMono DEF SentAfter, ViewAfter, Honest
  <2>3. ASSUME NEW p \in Honest, NEW c, NEW c2, NextIteration(p, c, c2)
        PROVE  /\ sent \subseteq sent'
               /\ \A q \in Processes : view[q] \subseteq view'[q]
    BY <2>3, NextIterationEffect, ViewUpdateMono DEF SentAfter, ViewAfter, Honest
  <2>4. ASSUME NEW p \in Honest, Deliver(p)
        PROVE  /\ sent \subseteq sent'
               /\ \A q \in Processes : view[q] \subseteq view'[q]
    BY <2>4, DeliverEffect, ViewUpdateMono DEF Honest
  <2>5. ASSUME NEW p \in Faulty, NEW c \in Honest, NEW m, FaultyStep(p, m, c)
        PROVE  /\ sent \subseteq sent'
               /\ \A q \in Processes : view[q] \subseteq view'[q]
    BY <2>5, FaultyStepEffect, ViewUpdateMono DEF Honest
  <2>6. ASSUME NEW p \in Honest, NEW tx \in Tx, Input(p, tx)
        PROVE  /\ sent \subseteq sent'
               /\ \A q \in Processes : view[q] \subseteq view'[q]
    BY <2>6, InputEffect
  <2>7. QED
    BY <1>2, <2>1, <2>2, <2>3, <2>4, <2>5, <2>6 DEF Next
<1>3. QED
  BY <1>1, <1>2

\* A step with the send times of Stamp does not change the send time of a
\* message that was in the pool.
LEMMA StampKeeps ==
  ASSUME sentTime' = Stamp, sent \subseteq sent'
  PROVE  \A m \in sent : sentTime'[m] = sentTime[m]
BY DEF Stamp

\* A step with the send times of Stamp gives the send time now to a message
\* that is new in the pool.
LEMMA StampNew ==
  ASSUME sentTime' = Stamp
  PROVE  \A m \in sent' \ sent : sentTime'[m] = now
BY DEF Stamp

\* Each step of PartialSync is Tick, or a step that does not change the entry
\* times, or a step of NextIteration. In the last two cases, the send times
\* are those of Stamp. In these two cases, the clock does not change.
LEMMA PSNextShape ==
  ASSUME PSNext
  PROVE  \/ Tick
         \/ /\ sentTime' = Stamp
            /\ now' = now
            /\ enteredAt' = enteredAt
         \/ /\ sentTime' = Stamp
            /\ now' = now
            /\ \E p \in Honest : \E c, c2 \in NextIterationChains(p) : PSNextIteration(p, c, c2)
<1>1. CASE \E p \in Honest : \E m \in view[p] : PSCheckProposal(p, m)
  BY <1>1 DEF PSCheckProposal, AsyncStep
<1>2. CASE \E p \in Honest : PSFireTimer(p)
  BY <1>2 DEF PSFireTimer, AsyncStep
<1>3. CASE \E p \in Honest : \E c, c2 \in NextIterationChains(p) : PSNextIteration(p, c, c2)
  BY <1>3 DEF PSNextIteration
<1>4. CASE \E p \in Honest : PSDeliver(p)
  BY <1>4 DEF PSDeliver, AsyncStep
<1>5. CASE \E p \in Faulty, c \in Honest : \E m \in FaultyMessages(p) : PSFaultyStep(p, m, c)
  BY <1>5 DEF PSFaultyStep, AsyncStep
<1>6. CASE \E p \in Honest, tx \in Tx : PSInput(p, tx)
  BY <1>6 DEF PSInput, AsyncStep
<1>7. CASE Tick
  BY <1>7
<1>8. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7 DEF PSNext

\* A step of NextIteration of p adds the iteration iteration[p] + 1 to the
\* entry times of p. The new entry time is now.
LEMMA EntriesAfterNextIteration ==
  ASSUME TypeOK, TimeInv, NEW p \in Honest, NEW c, NEW c2, PSNextIteration(p, c, c2)
  PROVE  /\ \A q \in Processes : DOMAIN enteredAt[q] \subseteq DOMAIN enteredAt'[q]
         /\ \A q \in Processes : \A h \in DOMAIN enteredAt[q] :
              enteredAt'[q][h] = enteredAt[q][h]
         /\ \A q \in Processes : \A h \in DOMAIN enteredAt'[q] \ DOMAIN enteredAt[q] :
              enteredAt'[q][h] = now
<1>1. /\ p \in Processes
      /\ iteration[p] \in Nat
  BY DEF TypeOK, Honest
<1>2. \A q \in Processes : DOMAIN enteredAt[q] = 1..iteration[q]
  BY DEF TimeInv
<1>3. /\ DOMAIN enteredAt' = Processes
      /\ enteredAt'[p] \in [1..(iteration[p] + 1) -> Nat]
      /\ \A h \in 1..iteration[p] : enteredAt'[p][h] = enteredAt[p][h]
      /\ enteredAt'[p][iteration[p] + 1] = now
      /\ \A q \in Processes \ {p} : enteredAt'[q] = enteredAt[q]
  BY EnteredAtNextIteration
<1>4. DOMAIN enteredAt'[p] = 1..(iteration[p] + 1)
  BY <1>3
<1>5. 1..(iteration[p] + 1) = (1..iteration[p]) \cup {iteration[p] + 1}
  BY <1>1, IntervalSucc
<1>6. ASSUME NEW q \in Processes
      PROVE  /\ DOMAIN enteredAt[q] \subseteq DOMAIN enteredAt'[q]
             /\ \A h \in DOMAIN enteredAt[q] : enteredAt'[q][h] = enteredAt[q][h]
             /\ \A h \in DOMAIN enteredAt'[q] \ DOMAIN enteredAt[q] : enteredAt'[q][h] = now
  <2>1. CASE q = p
    <3>1. DOMAIN enteredAt[p] = 1..iteration[p]
      BY <1>2, <1>1
    <3>2. DOMAIN enteredAt[p] \subseteq DOMAIN enteredAt'[p]
      BY <3>1, <1>4, <1>5
    <3>3. \A h \in DOMAIN enteredAt[p] : enteredAt'[p][h] = enteredAt[p][h]
      BY <3>1, <1>3
    <3>4. \A h \in DOMAIN enteredAt'[p] \ DOMAIN enteredAt[p] : enteredAt'[p][h] = now
      BY <3>1, <1>3, <1>4, <1>5
    <3>5. QED
      BY <2>1, <3>2, <3>3, <3>4
  <2>2. CASE q # p
    <3>1. enteredAt'[q] = enteredAt[q]
      BY <2>2, <1>3
    <3>2. QED
      BY <3>1
  <2>3. QED
    BY <2>1, <2>2
<1>7. QED
  BY <1>6

\* Each step of PartialSync, or no step, changes the variables as follows.
\* The pool, the views, the send times of the pool and the entry times only
\* grow. A new entry has the time now. The step has one of two shapes. The
\* clock does not change, or the step is Tick, which changes only the clock.
LEMMA PSStepFacts ==
  ASSUME TypeOK, TimeInv, [PSNext]_psVars
  PROVE  /\ sent \subseteq sent'
         /\ \A m \in sent : sentTime'[m] = sentTime[m]
         /\ \A q \in Processes : view[q] \subseteq view'[q]
         /\ \A p \in Processes : DOMAIN enteredAt[p] \subseteq DOMAIN enteredAt'[p]
         /\ \A p \in Processes : \A h \in DOMAIN enteredAt[p] : enteredAt'[p][h] = enteredAt[p][h]
         /\ \A p \in Processes :
              \A h \in DOMAIN enteredAt'[p] \ DOMAIN enteredAt[p] : enteredAt'[p][h] = now
         /\ \/ now' = now
            \/ /\ now' = now + 1
               /\ TickGuard
               /\ UNCHANGED <<asyncVars, sentTime, timerExpiry, enteredAt>>
<1>1. /\ sent \subseteq sent'
      /\ \A q \in Processes : view[q] \subseteq view'[q]
  BY StepRefinement, AsyncMonotone
<1>2. \A m \in sent : sentTime'[m] = sentTime[m]
  <2>1. CASE UNCHANGED psVars
    BY <2>1 DEF psVars, timeVars
  <2>2. CASE PSNext
    <3>1. CASE Tick
      BY <3>1 DEF Tick
    <3>2. CASE sentTime' = Stamp
      BY <3>2, <1>1, StampKeeps
    <3>3. QED
      BY <2>2, <3>1, <3>2, PSNextShape
  <2>3. QED
    BY <2>1, <2>2
<1>3. /\ \A p \in Processes : DOMAIN enteredAt[p] \subseteq DOMAIN enteredAt'[p]
      /\ \A p \in Processes : \A h \in DOMAIN enteredAt[p] : enteredAt'[p][h] = enteredAt[p][h]
      /\ \A p \in Processes :
           \A h \in DOMAIN enteredAt'[p] \ DOMAIN enteredAt[p] : enteredAt'[p][h] = now
  <2>1. CASE enteredAt' = enteredAt
    BY <2>1
  <2>2. ASSUME NEW p \in Honest, NEW c, NEW c2, PSNextIteration(p, c, c2)
        PROVE  /\ \A q \in Processes : DOMAIN enteredAt[q] \subseteq DOMAIN enteredAt'[q]
               /\ \A q \in Processes : \A h \in DOMAIN enteredAt[q] :
                    enteredAt'[q][h] = enteredAt[q][h]
               /\ \A q \in Processes : \A h \in DOMAIN enteredAt'[q] \ DOMAIN enteredAt[q] :
                    enteredAt'[q][h] = now
    BY <2>2, EntriesAfterNextIteration
  <2>3. CASE UNCHANGED psVars
    BY <2>3 DEF psVars, timeVars
  <2>4. CASE PSNext
    <3>1. CASE Tick
      BY <3>1, <2>1 DEF Tick
    <3>2. QED
      BY <2>4, <3>1, <2>1, <2>2, PSNextShape
  <2>5. QED
    BY <2>3, <2>4
<1>4. \/ now' = now
      \/ /\ now' = now + 1
         /\ TickGuard
         /\ UNCHANGED <<asyncVars, sentTime, timerExpiry, enteredAt>>
  <2>1. CASE UNCHANGED psVars
    BY <2>1 DEF psVars, timeVars
  <2>2. CASE PSNext
    BY <2>2, PSNextShape DEF Tick
  <2>3. QED
    BY <2>1, <2>2
<1>5. QED
  BY <1>1, <1>2, <1>3, <1>4

(***************************************************************************)
(* The maximum of a finite set of numbers                                  *)
(***************************************************************************)

\* The operator SetMax of the statements chooses the maximum.
LEMMA SetMaxProps ==
  ASSUME NEW S \in SUBSET Nat, IsFiniteSet(S), S # {}
  PROVE  /\ SetMax(S) \in S
         /\ \A y \in S : y <= SetMax(S)
<1> DEFINE P(T) == T # {} => \E x \in T : \A y \in T : y <= x
<1>1. P({})
  OBVIOUS
<1>2. ASSUME NEW T \in SUBSET S, IsFiniteSet(T), P(T), NEW x \in S \ T
      PROVE  P(T \cup {x})
  <2>0. /\ x \in Nat
        /\ \A y \in T : y \in Nat
    BY <1>2
  <2>1. CASE T = {}
    <3>1. ASSUME NEW y \in T \cup {x} PROVE y <= x
      <4>1. y = x
        BY <2>1, <3>1
      <4>2. QED
        BY <4>1, <2>0, SMT
    <3>2. QED
      BY <3>1 DEF P
  <2>2. CASE T # {}
    <3>1. PICK m \in T : \A y \in T : y <= m
      BY <1>2, <2>2 DEF P
    <3>2. m \in Nat
      BY <3>1, <2>0
    <3>3. x <= m \/ m < x
      BY <3>2, <2>0, SMT
    <3>4. CASE x <= m
      <4>1. ASSUME NEW y \in T \cup {x} PROVE y <= m
        BY <4>1, <3>1, <3>4
      <4>2. QED
        BY <3>1, <4>1 DEF P
    <3>5. CASE m < x
      <4>1. ASSUME NEW y \in T \cup {x} PROVE y <= x
        <5>1. CASE y \in T
          <6>1. /\ y <= m
                /\ y \in Nat
            BY <5>1, <3>1, <2>0
          <6>2. QED
            BY <6>1, <3>2, <3>5, <2>0, SMT
        <5>2. CASE y = x
          BY <5>2, <2>0, SMT
        <5>3. QED
          BY <4>1, <5>1, <5>2
      <4>2. QED
        BY <4>1 DEF P
    <3>6. QED
      BY <3>3, <3>4, <3>5
  <2>3. QED
    BY <2>1, <2>2
<1>3. P(S)
  <2> HIDE DEF P
  <2> QED
    BY <1>1, <1>2, FS_Induction, IsaM("blast")
<1>4. \E x \in S : \A y \in S : y <= x
  BY <1>3 DEF P
<1>5. QED
  BY <1>4 DEF SetMax

=============================================================================
\* Modification History
\* Created Dec 18 2026 by hvanz (Hernán Vanzetto)
