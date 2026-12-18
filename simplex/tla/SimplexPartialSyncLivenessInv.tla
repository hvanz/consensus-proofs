----------------------- MODULE SimplexPartialSyncLivenessInv -----------------------
(***************************************************************************)
(* The invariant of PartialSync about the entry times (design, Section     *)
(* 5.2; Lean file Liveness/EntryInv.lean), and the bundle of the           *)
(* invariants that the proofs of the time bounds use.                      *)
(***************************************************************************)
EXTENDS SimplexPartialSyncLivenessTime

\* The invariants about the entry times.
\* 1. When p entered an iteration h >= 2, it multicast a forwarded chain of
\*    length h. The pool has this message, with a send time that is at most
\*    the entry time.
\* 2. When an honest leader p entered its iteration h, it multicast its
\*    proposal at the entry time.
\* 3. If p entered h + 1 before the timer of h fired, it sent the finalize
\*    message for h. The send time is at most the entry time of h + 1.
EntryInv ==
  /\ \A p \in Processes : \A h \in 2..iteration[p] :
       \E m \in sent :
         /\ m.type = "notarized"
         /\ m.sender = p
         /\ sentTime[m] <= enteredAt[p][h]
         /\ Len(m.chain) = h
  /\ \A p \in Honest : \A h \in 1..iteration[p] :
       p = Leader[h] =>
         \E m \in sent :
           /\ m.type = "propose"
           /\ m.sender = p
           /\ m.h = h
           /\ sentTime[m] = enteredAt[p][h]
  /\ \A p \in Processes : \A h \in 1..(iteration[p] - 1) :
       enteredAt[p][h + 1] < enteredAt[p][h] + 3 * TimerDelta =>
         /\ Finalize(p, h) \in sent
         /\ sentTime[Finalize(p, h)] <= enteredAt[p][h + 1]

(***************************************************************************)
(* The facts about one step that the proof of EntryInv uses                *)
(***************************************************************************)

\* After a stamping step, an old message keeps its send time. A new message
\* gets the time now. So the send time of each message is at most now.
LEMMA EntryStampFacts ==
  ASSUME TimeInv, sentTime' = Stamp, NEW m, m \in sent'
  PROVE  /\ m \in sent => sentTime'[m] = sentTime[m]
         /\ m \notin sent => sentTime'[m] = now
         /\ sentTime'[m] <= now
<1>1. sentTime'[m] = IF m \in sent THEN sentTime[m] ELSE now
  BY DEF Stamp
<1>2. m \in sent => sentTime[m] <= now
  BY DEF TimeInv
<1>3. now \in Nat
  BY DEF TimeInv
<1>4. QED
  BY <1>1, <1>2, <1>3

\* If the pool grows, a stamping step keeps the send time of each old message.
LEMMA EntryStampKeeps ==
  ASSUME sent \subseteq sent', sentTime' = Stamp
  PROVE  \A m \in sent : sentTime'[m] = sentTime[m]
BY DEF Stamp

\* A step keeps EntryInv if it keeps the iterations and the entry times. Each
\* message of the old pool must also keep its send time.
LEMMA EntryInvKeep ==
  ASSUME EntryInv,
         iteration' = iteration,
         enteredAt' = enteredAt,
         sent \subseteq sent',
         \A m \in sent : sentTime'[m] = sentTime[m]
  PROVE  EntryInv'
BY DEF EntryInv

\* After a step of NextIteration of p, the entry times of the other processes
\* do not change. The process p keeps its old entry times. The entry time of
\* its new iteration is now.
LEMMA EntryEnteredAtNext ==
  ASSUME TypeOK, TimeInv,
         NEW p \in Honest, NEW c, NEW c2, PSNextIteration(p, c, c2)
  PROVE  /\ \A q \in Processes \ {p} : enteredAt'[q] = enteredAt[q]
         /\ \A h \in 1..iteration[p] : enteredAt'[p][h] = enteredAt[p][h]
         /\ enteredAt'[p][iteration[p] + 1] = now
<1>1. enteredAt' =
        [enteredAt EXCEPT ![p] =
           [h \in DOMAIN enteredAt[p] \cup {iteration[p] + 1} |->
              IF h = iteration[p] + 1 THEN now ELSE enteredAt[p][h]]]
  BY DEF PSNextIteration
<1>2. DOMAIN enteredAt = Processes /\ p \in Processes
  BY DEF TimeInv, Honest
<1>3. iteration[p] \in Nat
  BY <1>2 DEF TypeOK
<1>4. DOMAIN enteredAt[p] = 1..iteration[p]
  BY <1>2 DEF TimeInv
<1>5. enteredAt'[p] =
        [h \in DOMAIN enteredAt[p] \cup {iteration[p] + 1} |->
           IF h = iteration[p] + 1 THEN now ELSE enteredAt[p][h]]
  BY <1>1, <1>2
<1>6. \A q \in Processes \ {p} : enteredAt'[q] = enteredAt[q]
  BY <1>1, <1>2
<1>7. \A h \in 1..iteration[p] : enteredAt'[p][h] = enteredAt[p][h]
  <2>1. SUFFICES ASSUME NEW h \in 1..iteration[p]
                 PROVE  enteredAt'[p][h] = enteredAt[p][h]
    OBVIOUS
  <2>2. h \in DOMAIN enteredAt[p] \cup {iteration[p] + 1}
    BY <1>4, <2>1
  <2>3. h # iteration[p] + 1
    BY <1>3, <2>1
  <2>4. QED
    BY <1>5, <2>2, <2>3
<1>8. enteredAt'[p][iteration[p] + 1] = now
  <2>1. iteration[p] + 1 \in DOMAIN enteredAt[p] \cup {iteration[p] + 1}
    OBVIOUS
  <2>2. QED
    BY <1>5, <2>1
<1>9. QED
  BY <1>6, <1>7, <1>8

\* A step of NextIteration of p keeps EntryInv. Each message of the step has
\* its old send time, or the send time now. This time is at most now, and now
\* is the entry time of the new iteration of p.
LEMMA EntryInvNextIteration ==
  ASSUME TypeOK, TimeInv, ProposalInv, EntryInv,
         NEW p \in Honest, NEW c, NEW c2, PSNextIteration(p, c, c2)
  PROVE  EntryInv'
<1>1. \A q \in Processes : iteration[q] \in Nat /\ 1 <= iteration[q]
  BY DEF TypeOK, TimeInv
<1>2. p \in Processes
  BY DEF Honest
<1>3. /\ NextIterationGuard(p, c, c2)
      /\ sent' = sent \cup NextMsgs(p, c, c2)
      /\ iteration' = [iteration EXCEPT ![p] = iteration[p] + 1]
  BY NextIterationEffect DEF PSNextIteration, SentAfter
<1>4. sentTime' = Stamp
  BY DEF PSNextIteration
<1>5. /\ \A q \in Processes \ {p} : enteredAt'[q] = enteredAt[q]
      /\ \A h \in 1..iteration[p] : enteredAt'[p][h] = enteredAt[p][h]
      /\ enteredAt'[p][iteration[p] + 1] = now
  BY EntryEnteredAtNext
<1>6. /\ iteration'[p] = iteration[p] + 1
      /\ \A q \in Processes \ {p} : iteration'[q] = iteration[q]
  BY <1>2, <1>3 DEF TypeOK
<1>7. sent \subseteq sent'
  BY <1>3
<1>8. \A m \in sent : sentTime'[m] = sentTime[m]
  BY <1>4, <1>7, EntryStampKeeps
<1>9. \A q \in Processes : \A h \in 1..iteration[q] : enteredAt'[q][h] = enteredAt[q][h]
  <2>1. SUFFICES ASSUME NEW q \in Processes, NEW h \in 1..iteration[q]
                 PROVE  enteredAt'[q][h] = enteredAt[q][h]
    OBVIOUS
  <2>2. CASE q = p
    BY <1>5, <2>1, <2>2
  <2>3. CASE q # p
    BY <1>5, <2>1, <2>3
  <2>4. QED
    BY <2>2, <2>3
\* Part 1 of EntryInv holds in the next state.
<1>10. \A q \in Processes : \A h \in 2..iteration'[q] :
         \E m \in sent' :
           /\ m.type = "notarized"
           /\ m.sender = q
           /\ sentTime'[m] <= enteredAt'[q][h]
           /\ Len(m.chain) = h
  <2>1. SUFFICES ASSUME NEW q \in Processes, NEW h, h \in 2..iteration'[q]
                 PROVE  \E m \in sent' :
                          /\ m.type = "notarized"
                          /\ m.sender = q
                          /\ sentTime'[m] <= enteredAt'[q][h]
                          /\ Len(m.chain) = h
    OBVIOUS
  <2>2. h <= iteration[q] \/ h > iteration[q]
    BY <1>1, <2>1
  <2>3. CASE h <= iteration[q]
    <3>1. h \in 2..iteration[q] /\ h \in 1..iteration[q]
      BY <1>1, <2>1, <2>3
    <3>2. PICK m \in sent :
            /\ m.type = "notarized"
            /\ m.sender = q
            /\ sentTime[m] <= enteredAt[q][h]
            /\ Len(m.chain) = h
      BY <3>1 DEF EntryInv
    <3>3. /\ m \in sent'
          /\ sentTime'[m] = sentTime[m]
          /\ enteredAt'[q][h] = enteredAt[q][h]
      BY <1>7, <1>8, <1>9, <3>1, <3>2
    <3>4. QED
      BY <3>2, <3>3
  <2>4. CASE h > iteration[q]
    <3>1. q = p
      <4>1. SUFFICES ASSUME q # p PROVE FALSE
        OBVIOUS
      <4>2. iteration'[q] = iteration[q]
        BY <1>6, <4>1
      <4>3. QED
        BY <1>1, <2>1, <2>4, <4>2
    <3>2. h = iteration[p] + 1
      BY <1>1, <1>2, <1>6, <2>1, <2>4, <3>1
    <3>3. Notarized(p, c, VotesFor(view[p], c)) \in sent'
      BY <1>3 DEF NextMsgs
    <3>4. sentTime'[Notarized(p, c, VotesFor(view[p], c))] <= now
      BY <1>4, <3>3, EntryStampFacts
    <3>5. Len(c) = h
      BY <1>3, <3>2 DEF NextIterationGuard
    <3>6. QED
      BY <1>5, <3>1, <3>2, <3>3, <3>4, <3>5 DEF Notarized
  <2>5. QED
    BY <2>2, <2>3, <2>4
\* Part 2 of EntryInv holds in the next state.
<1>11. \A q \in Honest : \A h \in 1..iteration'[q] :
         q = Leader[h] =>
           \E m \in sent' :
             /\ m.type = "propose"
             /\ m.sender = q
             /\ m.h = h
             /\ sentTime'[m] = enteredAt'[q][h]
  <2>1. SUFFICES ASSUME NEW q \in Honest, NEW h, h \in 1..iteration'[q], q = Leader[h]
                 PROVE  \E m \in sent' :
                          /\ m.type = "propose"
                          /\ m.sender = q
                          /\ m.h = h
                          /\ sentTime'[m] = enteredAt'[q][h]
    OBVIOUS
  <2>2. q \in Processes
    BY DEF Honest
  <2>3. h <= iteration[q] \/ h > iteration[q]
    BY <1>1, <2>1, <2>2
  <2>4. CASE h <= iteration[q]
    <3>1. h \in 1..iteration[q]
      BY <2>1, <2>4
    <3>2. PICK m \in sent :
            /\ m.type = "propose"
            /\ m.sender = q
            /\ m.h = h
            /\ sentTime[m] = enteredAt[q][h]
      BY <2>1, <3>1 DEF EntryInv
    <3>3. /\ m \in sent'
          /\ sentTime'[m] = sentTime[m]
          /\ enteredAt'[q][h] = enteredAt[q][h]
      BY <1>7, <1>8, <1>9, <2>2, <3>1, <3>2
    <3>4. QED
      BY <3>2, <3>3
  <2>5. CASE h > iteration[q]
    <3>1. q = p
      <4>1. SUFFICES ASSUME q # p PROVE FALSE
        OBVIOUS
      <4>2. iteration'[q] = iteration[q]
        BY <1>6, <2>2, <4>1
      <4>3. QED
        BY <1>1, <2>1, <2>2, <2>5, <4>2
    <3>2. h = iteration[p] + 1
      BY <1>1, <1>2, <1>6, <2>1, <2>5, <3>1
    <3>3. p = Leader[iteration[p] + 1]
      BY <2>1, <3>1, <3>2
    <3>4. NewProposal(p, c2) \in sent'
      BY <1>3, <3>3 DEF NextMsgs
    <3>5. /\ NewProposal(p, c2).type = "propose"
          /\ NewProposal(p, c2).sender = p
          /\ NewProposal(p, c2).h = iteration[p] + 1
      BY DEF NewProposal, Propose
    <3>6. NewProposal(p, c2) \notin sent
      <4>1. SUFFICES ASSUME NewProposal(p, c2) \in sent PROVE FALSE
        OBVIOUS
      <4>2. NewProposal(p, c2).h <= iteration[NewProposal(p, c2).sender]
        BY <3>5, <4>1 DEF ProposalInv
      <4>3. QED
        BY <1>1, <1>2, <3>5, <4>2
    <3>7. sentTime'[NewProposal(p, c2)] = now
      BY <1>4, <3>4, <3>6, EntryStampFacts
    <3>8. QED
      BY <1>5, <3>1, <3>2, <3>4, <3>5, <3>7
  <2>6. QED
    BY <2>3, <2>4, <2>5
\* Part 3 of EntryInv holds in the next state.
<1>12. \A q \in Processes : \A h \in 1..(iteration'[q] - 1) :
         enteredAt'[q][h + 1] < enteredAt'[q][h] + 3 * TimerDelta =>
           /\ Finalize(q, h) \in sent'
           /\ sentTime'[Finalize(q, h)] <= enteredAt'[q][h + 1]
  <2>1. SUFFICES ASSUME NEW q \in Processes, NEW h, h \in 1..(iteration'[q] - 1),
                        enteredAt'[q][h + 1] < enteredAt'[q][h] + 3 * TimerDelta
                 PROVE  /\ Finalize(q, h) \in sent'
                        /\ sentTime'[Finalize(q, h)] <= enteredAt'[q][h + 1]
    OBVIOUS
  <2>2. h + 1 <= iteration[q] \/ h + 1 > iteration[q]
    BY <1>1, <2>1
  <2>3. CASE h + 1 <= iteration[q]
    <3>1. /\ h \in 1..(iteration[q] - 1)
          /\ h \in 1..iteration[q]
          /\ h + 1 \in 1..iteration[q]
      BY <1>1, <2>1, <2>3
    <3>2. /\ enteredAt'[q][h] = enteredAt[q][h]
          /\ enteredAt'[q][h + 1] = enteredAt[q][h + 1]
      BY <1>9, <3>1
    <3>3. /\ Finalize(q, h) \in sent
          /\ sentTime[Finalize(q, h)] <= enteredAt[q][h + 1]
      BY <2>1, <3>1, <3>2 DEF EntryInv
    <3>4. /\ Finalize(q, h) \in sent'
          /\ sentTime'[Finalize(q, h)] = sentTime[Finalize(q, h)]
      BY <1>7, <1>8, <3>3
    <3>5. QED
      BY <3>2, <3>3, <3>4
  <2>4. CASE h + 1 > iteration[q]
    <3>1. q = p
      <4>1. SUFFICES ASSUME q # p PROVE FALSE
        OBVIOUS
      <4>2. iteration'[q] = iteration[q]
        BY <1>6, <4>1
      <4>3. QED
        BY <1>1, <2>1, <2>4, <4>2
    <3>2. h = iteration[p]
      BY <1>1, <1>2, <1>6, <2>1, <2>4, <3>1
    <3>3. h \in 1..iteration[p]
      BY <1>1, <1>2, <3>2
    <3>4. enteredAt'[p][h + 1] = now /\ enteredAt'[p][h] = enteredAt[p][h]
      BY <1>5, <3>2, <3>3
    <3>5. ~timerFired[p]
      <4>1. timerExpiry[p] = enteredAt[p][iteration[p]] + 3 * TimerDelta
        BY <1>2 DEF TimeInv
      <4>2. timerFired[p] => timerExpiry[p] <= now
        BY <1>2 DEF TimeInv
      <4>3. now < enteredAt[p][iteration[p]] + 3 * TimerDelta
        BY <2>1, <3>1, <3>2, <3>4
      <4>4. /\ now \in Nat
            /\ timerExpiry[p] \in Nat
        BY <1>2 DEF TimeInv
      <4>5. QED
        BY <4>1, <4>2, <4>3, <4>4
    <3>6. Finalize(p, h) \in NextMsgs(p, c, c2)
      BY <3>2, <3>5 DEF NextMsgs
    <3>7. Finalize(p, h) \in sent'
      BY <1>3, <3>6
    <3>8. sentTime'[Finalize(p, h)] <= now
      BY <1>4, <3>7, EntryStampFacts
    <3>9. QED
      BY <3>1, <3>4, <3>7, <3>8
  <2>5. QED
    BY <2>2, <2>3, <2>4
<1>13. QED
  BY <1>10, <1>11, <1>12 DEF EntryInv

THEOREM EntryInvariant == PSSpec => []EntryInv
\* In the initial state, each iteration is 1. Parts 1 and 3 have no case, and
\* part 2 has the proposal of L_1, which has the send time 0.
<1>1. PSInit => EntryInv
  <2>1. SUFFICES ASSUME PSInit PROVE EntryInv
    OBVIOUS
  <2>2. \A p \in Processes : iteration[p] = 1
    BY <2>1 DEF PSInit, Init
  <2>3. \A p \in Processes : \A h \in 2..iteration[p] :
          \E m \in sent :
            /\ m.type = "notarized"
            /\ m.sender = p
            /\ sentTime[m] <= enteredAt[p][h]
            /\ Len(m.chain) = h
    BY <2>2
  <2>4. \A p \in Honest : \A h \in 1..iteration[p] :
          p = Leader[h] =>
            \E m \in sent :
              /\ m.type = "propose"
              /\ m.sender = p
              /\ m.h = h
              /\ sentTime[m] = enteredAt[p][h]
    <3>1. SUFFICES ASSUME NEW p \in Honest, NEW h \in 1..iteration[p], p = Leader[h]
                   PROVE  \E m \in sent :
                            /\ m.type = "propose"
                            /\ m.sender = p
                            /\ m.h = h
                            /\ sentTime[m] = enteredAt[p][h]
      OBVIOUS
    <3>2. p \in Processes /\ iteration[p] = 1 /\ h = 1
      BY <2>2, <3>1 DEF Honest
    <3>3. Leader[1] \in Honest /\ sent = {InitProposal}
      BY <2>1, <3>1, <3>2 DEF PSInit, Init
    <3>4. sentTime[InitProposal] = 0
      BY <2>1, <3>3 DEF PSInit
    <3>5. enteredAt[p][1] = 0
      BY <2>1, <3>2 DEF PSInit
    <3>6. /\ InitProposal.type = "propose"
          /\ InitProposal.sender = Leader[1]
          /\ InitProposal.h = 1
      BY DEF InitProposal, Propose
    <3>7. QED
      BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6
  <2>5. \A p \in Processes : \A h \in 1..(iteration[p] - 1) :
          enteredAt[p][h + 1] < enteredAt[p][h] + 3 * TimerDelta =>
            /\ Finalize(p, h) \in sent
            /\ sentTime[Finalize(p, h)] <= enteredAt[p][h + 1]
    BY <2>2
  <2>6. QED
    BY <2>3, <2>4, <2>5 DEF EntryInv
\* Only a step of NextIteration changes an iteration or an entry time. Each
\* other step keeps them, and it keeps each message of the pool with its send
\* time.
<1>2. ASSUME TypeOK, ProposalInv, TimeInv, EntryInv, [PSNext]_psVars
      PROVE  EntryInv'
  <2>1. CASE UNCHANGED psVars
    <3>1. /\ iteration' = iteration
          /\ enteredAt' = enteredAt
          /\ sent' = sent
          /\ sentTime' = sentTime
      BY <2>1 DEF psVars, asyncVars, timeVars
    <3>2. QED
      BY <1>2, <3>1, EntryInvKeep
  <2>2. CASE PSNext
    <3>1. ASSUME NEW p \in Honest, NEW m \in view[p], PSCheckProposal(p, m)
          PROVE  EntryInv'
      <4>1. /\ CheckProposal(p, m)
            /\ sentTime' = Stamp
            /\ enteredAt' = enteredAt
        BY <3>1 DEF PSCheckProposal, AsyncStep
      <4>2. iteration' = iteration /\ sent \subseteq sent'
        BY <4>1, CheckProposalEffect DEF SentAfter
      <4>3. QED
        BY <1>2, <4>1, <4>2, EntryStampKeeps, EntryInvKeep
    <3>2. ASSUME NEW p \in Honest, PSFireTimer(p)
          PROVE  EntryInv'
      <4>1. /\ FireTimer(p)
            /\ sentTime' = Stamp
            /\ enteredAt' = enteredAt
        BY <3>2 DEF PSFireTimer, AsyncStep
      <4>2. iteration' = iteration /\ sent \subseteq sent'
        BY <4>1, FireTimerEffect DEF SentAfter
      <4>3. QED
        BY <1>2, <4>1, <4>2, EntryStampKeeps, EntryInvKeep
    <3>3. ASSUME NEW p \in Honest, NEW c, NEW c2, PSNextIteration(p, c, c2)
          PROVE  EntryInv'
      BY <1>2, <3>3, EntryInvNextIteration
    <3>4. ASSUME NEW p \in Honest, PSDeliver(p)
          PROVE  EntryInv'
      <4>1. /\ Deliver(p)
            /\ sentTime' = Stamp
            /\ enteredAt' = enteredAt
        BY <3>4 DEF PSDeliver, AsyncStep
      <4>2. iteration' = iteration /\ sent \subseteq sent'
        BY <4>1, DeliverEffect
      <4>3. QED
        BY <1>2, <4>1, <4>2, EntryStampKeeps, EntryInvKeep
    <3>5. ASSUME NEW p \in Faulty, NEW c \in Honest, NEW m, PSFaultyStep(p, m, c)
          PROVE  EntryInv'
      <4>1. /\ FaultyStep(p, m, c)
            /\ sentTime' = Stamp
            /\ enteredAt' = enteredAt
        BY <3>5 DEF PSFaultyStep, AsyncStep
      <4>2. iteration' = iteration /\ sent \subseteq sent'
        BY <4>1, FaultyStepEffect
      <4>3. QED
        BY <1>2, <4>1, <4>2, EntryStampKeeps, EntryInvKeep
    <3>6. ASSUME NEW p \in Honest, NEW tx \in Tx, PSInput(p, tx)
          PROVE  EntryInv'
      <4>1. /\ Input(p, tx)
            /\ sentTime' = Stamp
            /\ enteredAt' = enteredAt
        BY <3>6 DEF PSInput, AsyncStep
      <4>2. iteration' = iteration /\ sent \subseteq sent'
        BY <4>1, InputEffect
      <4>3. QED
        BY <1>2, <4>1, <4>2, EntryStampKeeps, EntryInvKeep
    <3>7. ASSUME Tick
          PROVE  EntryInv'
      <4>1. /\ iteration' = iteration
            /\ enteredAt' = enteredAt
            /\ sent' = sent
            /\ sentTime' = sentTime
        BY <3>7 DEF Tick, asyncVars
      <4>2. QED
        BY <1>2, <4>1, EntryInvKeep
    <3>8. QED
      BY <2>2, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, <3>7 DEF PSNext
  <2>3. QED
    BY <1>2, <2>1, <2>2
<1>3. QED
  BY <1>1, <1>2, PSLiveAsyncInvariant, TimeInvariant, PTL DEF PSSpec, LiveAsyncInv

\* All invariants of PartialSync that the proofs of Section 5.2 use.
LiveInv == LiveAsyncInv /\ TimeInv /\ EntryInv

THEOREM LiveInvariant == PSSpec => []LiveInv
BY PSLiveAsyncInvariant, TimeInvariant, EntryInvariant, PTL DEF LiveInv

=============================================================================
\* Modification History
\* Created Dec 18 2026 by hvanz (Hernán Vanzetto)
