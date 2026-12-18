---------------------- MODULE SimplexPartialSyncLivenessLemma5a ----------------------
(***************************************************************************)
(* Lemma 5a of the paper on PartialSync (design, Section 5.2; Lean file    *)
(* Liveness/Lemma5.lean).                                                  *)
(*                                                                         *)
(* Let the leader L_h be honest, and let it enter h by time t >= GST. Then *)
(* each honest process enters h + 1 by time t + 2 Delta. The proof has two *)
(* parts. By time t + Delta, each honest process has the proposal of L_h,  *)
(* and it voted for the proposal, or some honest process already entered   *)
(* h + 1 (Mid5a). By time t + 2 Delta, each honest process has the votes   *)
(* of all honest processes, and a notarized chain of length h + 1. In the  *)
(* second case, Lemma 4 gives the bound of the first part. L5aCore is the  *)
(* general form of the lemma, and the other proofs cite it.                *)
(***************************************************************************)
EXTENDS SimplexPartialSyncLivenessLemma4

\* Mid5a describes the state at the time t + Delta, when L_h entered h by
\* t >= GST. One of two cases holds. In the first case, some honest process
\* entered h + 1 by t + Delta. In the second case, the pool has a proposal of
\* L_h that was sent by t. The pool also has the vote of each honest process
\* for the last block of the proposal. Each vote was sent by t + Delta.
Mid5a ==
  \A h \in Nat : \A t \in Nat :
    (Leader[h] \in Honest /\ GST <= t /\ EnteredBy(Leader[h], h, t) /\ t + Delta < now) =>
      \/ \E q \in Honest : EnteredBy(q, h + 1, t + Delta)
      \/ \E m \in sent :
           /\ m.type = "propose"
           /\ m.sender = Leader[h]
           /\ m.h = h
           /\ sentTime[m] <= t
           /\ \A q \in Honest :
                /\ VoteMsg(MkVote(q, h, LastD(m.chain))) \in sent
                /\ sentTime[VoteMsg(MkVote(q, h, LastD(m.chain)))] <= t + Delta

\* The operator Mid5aSent(h, t, m) holds when m is a proposal of L_h that was
\* sent by t. Each honest process voted for the last block of m, and each
\* vote was sent by t + Delta. The operator Mid5aConc(h, t) is the conclusion
\* of Mid5a. The step lemmas use these operators.
Mid5aSent(h, t, m) ==
  /\ m.type = "propose"
  /\ m.sender = Leader[h]
  /\ m.h = h
  /\ sentTime[m] <= t
  /\ \A q \in Honest :
       /\ VoteMsg(MkVote(q, h, LastD(m.chain))) \in sent
       /\ sentTime[VoteMsg(MkVote(q, h, LastD(m.chain)))] <= t + Delta

Mid5aConc(h, t) ==
  \/ \E q \in Honest : EnteredBy(q, h + 1, t + Delta)
  \/ \E m \in sent : Mid5aSent(h, t, m)

\* The conclusion of Mid5a holds after a step if it holds before the step.
\* The pool and the entry times only grow, and the send times of the pool do
\* not change.
LEMMA Mid5aPersists ==
  ASSUME TypeOK, TimeInv, [PSNext]_psVars,
         NEW h \in Nat, NEW t \in Nat, Mid5aConc(h, t)
  PROVE  Mid5aConc(h, t)'
<1>1. /\ sent \subseteq sent'
      /\ \A x \in sent : sentTime'[x] = sentTime[x]
  BY PSStepFacts
<1>2. /\ Delta \in Nat
      /\ \A x \in sent : sentTime[x] \in Nat
  BY TimingAssumption DEF TimeInv
<1>3. CASE \E q \in Honest : EnteredBy(q, h + 1, t + Delta)
  <2>1. PICK q \in Honest : EnteredBy(q, h + 1, t + Delta)
    BY <1>3
  <2>2. q \in Processes
    BY DEF Honest
  <2>3. EnteredBy(q, h + 1, t + Delta)'
    BY <2>1, <2>2, EnteredPersists
  <2>4. (\E q2 \in Honest : EnteredBy(q2, h + 1, t + Delta))'
    BY <2>1, <2>3
  <2>5. QED
    BY <2>4 DEF Mid5aConc
<1>4. CASE \E m \in sent : Mid5aSent(h, t, m)
  <2>1. PICK m \in sent : Mid5aSent(h, t, m)
    BY <1>4
  <2>2. m \in sent'
    BY <1>1
  <2>3. sentTime'[m] <= t
    BY <1>1, <1>2, <2>1 DEF Mid5aSent
  <2>4. \A q \in Honest :
          /\ VoteMsg(MkVote(q, h, LastD(m.chain))) \in sent'
          /\ sentTime'[VoteMsg(MkVote(q, h, LastD(m.chain)))] <= t + Delta
    <3>1. SUFFICES ASSUME NEW q \in Honest
                   PROVE  /\ VoteMsg(MkVote(q, h, LastD(m.chain))) \in sent'
                          /\ sentTime'[VoteMsg(MkVote(q, h, LastD(m.chain)))] <= t + Delta
      OBVIOUS
    <3>2. /\ VoteMsg(MkVote(q, h, LastD(m.chain))) \in sent
          /\ sentTime[VoteMsg(MkVote(q, h, LastD(m.chain)))] <= t + Delta
      BY <2>1 DEF Mid5aSent
    <3>3. sentTime[VoteMsg(MkVote(q, h, LastD(m.chain)))] \in Nat
      BY <1>2, <3>2
    <3>4. QED
      BY <1>1, <1>2, <3>2, <3>3
  <2>5. Mid5aSent(h, t, m)'
    BY <2>1, <2>2, <2>3, <2>4 DEF Mid5aSent
  <2>6. (\E m2 \in sent : Mid5aSent(h, t, m2))'
    BY <2>2, <2>5
  <2>7. QED
    BY <2>6 DEF Mid5aConc
<1>5. QED
  BY <1>3, <1>4 DEF Mid5aConc

\* Assume that a step does not change the pool, the send times and the entry
\* times. Then the conclusion of Mid5a in the state after the step holds in
\* the state before the step.
LEMMA Mid5aUnprime ==
  ASSUME sent' = sent, sentTime' = sentTime, enteredAt' = enteredAt,
         NEW h, NEW t, Mid5aConc(h, t)'
  PROVE  Mid5aConc(h, t)
BY DEF Mid5aConc, Mid5aSent, EnteredBy

\* The state before a Tick step, when the clock is t + Delta. The leader L_h
\* is honest, and it entered h by t >= GST. The guard of Tick gives the
\* conclusion of Mid5a. By Lemma 4, each honest process is in the iteration h
\* or later. If one is in h + 1 or later, it entered h + 1 by now. If not,
\* each honest process has the proposal of L_h, because the guard of Tick
\* gives the delivery. It checked the proposal, because the guard of Tick
\* says that it cannot do this step. So its vote is in the pool.
LEMMA Mid5aAtTick ==
  ASSUME CoreInv, L4Core', now' = now + 1, enteredAt' = enteredAt, TickGuard,
         NEW h \in Nat, NEW t \in Nat,
         Leader[h] \in Honest, GST <= t, EnteredBy(Leader[h], h, t), t + Delta = now
  PROVE  Mid5aConc(h, t)
<1>1. /\ TypeOK
      /\ TimeInv
      /\ EntryInv
      /\ PoolInv
      /\ ProposalInv
      /\ ProposalUnique
      /\ CheckedInv
  BY DEF CoreInv, LiveInv, LiveAsyncInv
<1>2. /\ now \in Nat
      /\ Delta \in Nat
      /\ GST \in Nat
  BY <1>1, TimingAssumption DEF TimeInv
<1>3. Leader[h] \in Processes
  BY DEF Honest
<1>4. h \in DOMAIN enteredAt[Leader[h]]
  BY DEF EnteredBy
<1>5. /\ DOMAIN enteredAt[Leader[h]] = 1..iteration[Leader[h]]
      /\ enteredAt[Leader[h]][h] \in Nat
      /\ \A x \in sent : sentTime[x] \in Nat /\ sentTime[x] <= now
  BY <1>1, <1>3, <1>4, EntryFacts
<1>6. enteredAt[Leader[h]][h] <= t
  BY DEF EnteredBy
<1>7. h \in 1..iteration[Leader[h]]
  BY <1>4, <1>5
<1>8. PICK m \in sent :
        /\ m.type = "propose"
        /\ m.sender = Leader[h]
        /\ m.h = h
        /\ sentTime[m] = enteredAt[Leader[h]][h]
  BY <1>1, <1>7 DEF EntryInv
<1>9. sentTime[m] <= t
  BY <1>5, <1>6, <1>8
<1>10. Max(GST, t + Delta) = t + Delta
  BY <1>2 DEF Max
<1>11. \A q \in Honest : EnteredBy(q, h, t + Delta)
  <2>1. Max(GST, t + Delta) <= now
    BY <1>2, <1>10
  <2>2. \A q \in Honest : EnteredBy(q, h, Max(GST, t + Delta))
    BY <1>2, <1>3, <2>1, L4AtTick
  <2>3. QED
    BY <1>10, <2>2 DEF EnteredBy
<1>12. CASE \E q \in Honest : h + 1 <= iteration[q]
  <2>1. PICK q \in Honest : h + 1 <= iteration[q]
    BY <1>12
  <2>2. q \in Processes
    BY DEF Honest
  <2>3. /\ DOMAIN enteredAt[q] = 1..iteration[q]
        /\ \A g \in DOMAIN enteredAt[q] : enteredAt[q][g] \in Nat /\ enteredAt[q][g] <= now
        /\ iteration[q] \in Nat
    BY <1>1, <2>2, EntryFacts
  <2>4. h + 1 \in 1..iteration[q]
    BY <2>1, <2>3
  <2>5. h + 1 \in DOMAIN enteredAt[q]
    BY <2>3, <2>4
  <2>6. enteredAt[q][h + 1] \in Nat /\ enteredAt[q][h + 1] <= now
    BY <2>3, <2>5
  <2>7. EnteredBy(q, h + 1, t + Delta)
    BY <2>5, <2>6 DEF EnteredBy
  <2>8. QED
    BY <2>7 DEF Mid5aConc
<1>13. CASE \A q \in Honest : ~(h + 1 <= iteration[q])
  <2>1. \A q \in Honest : iteration[q] = h
    <3>1. SUFFICES ASSUME NEW q \in Honest PROVE iteration[q] = h
      OBVIOUS
    <3>2. q \in Processes
      BY DEF Honest
    <3>3. /\ DOMAIN enteredAt[q] = 1..iteration[q]
          /\ iteration[q] \in Nat
      BY <1>1, <3>2, EntryFacts
    <3>4. h \in DOMAIN enteredAt[q]
      BY <1>11 DEF EnteredBy
    <3>5. h \in 1..iteration[q]
      BY <3>3, <3>4
    <3>6. ~(h + 1 <= iteration[q])
      BY <1>13
    <3>7. QED
      BY <3>3, <3>5, <3>6
  <2>2. \A q \in Honest : m \in view[q]
    <3>1. SUFFICES ASSUME NEW q \in Honest PROVE m \in view[q]
      OBVIOUS
    <3>2. Max(GST, t + Delta) <= now
      BY <1>2, <1>10
    <3>3. QED
      BY <1>1, <1>9, <3>2, DeliveredBy
  <2>3. \A q \in Honest : checkedProposal[q]
    <3>1. SUFFICES ASSUME NEW q \in Honest PROVE checkedProposal[q]
      OBVIOUS
    <3>2. m \in view[q] /\ iteration[q] = h
      BY <2>1, <2>2
    <3>3. SUFFICES ASSUME ~checkedProposal[q] PROVE FALSE
      OBVIOUS
    <3>4. CheckProposalGuard(q, m)
      BY <1>8, <3>2, <3>3 DEF CheckProposalGuard
    <3>5. CanStep(q)
      BY <3>2, <3>4 DEF CanStep
    <3>6. QED
      BY <3>5 DEF TickGuard
  <2>4. \A q \in Honest : VoteMsg(MkVote(q, h, LastD(m.chain))) \in sent
    <3>1. SUFFICES ASSUME NEW q \in Honest
                   PROVE  VoteMsg(MkVote(q, h, LastD(m.chain))) \in sent
      OBVIOUS
    <3>2. q \in Processes
      BY DEF Honest
    <3>3. checkedProposal[q]
      BY <2>3
    <3>4. PICK m2 \in view[q] :
            /\ m2.type = "propose"
            /\ m2.sender = Leader[iteration[q]]
            /\ m2.h = iteration[q]
            /\ (ProposalPasses(m2.h, m2.chain, m2.votes) =>
                  VoteMsg(MkVote(q, iteration[q], LastD(m2.chain))) \in sent)
      BY <1>1, <3>2, <3>3 DEF CheckedInv
    <3>5. m2.sender = Leader[h] /\ m2.h = h
      BY <2>1, <3>4
    <3>6. m2 \in sent
      BY <1>1, <3>4, <3>5 DEF PoolInv, PoolInvAt
    <3>7. m2 = m
      BY <1>1, <1>8, <3>4, <3>5, <3>6 DEF ProposalUnique
    <3>8. ProposalPasses(m.h, m.chain, m.votes)
      BY <1>1, <1>8 DEF ProposalInv
    <3>9. QED
      BY <2>1, <3>4, <3>5, <3>7, <3>8
  <2>5. \A q \in Honest : sentTime[VoteMsg(MkVote(q, h, LastD(m.chain)))] <= t + Delta
    <3>1. SUFFICES ASSUME NEW q \in Honest
                   PROVE  sentTime[VoteMsg(MkVote(q, h, LastD(m.chain)))] <= t + Delta
      OBVIOUS
    <3>2. VoteMsg(MkVote(q, h, LastD(m.chain))) \in sent
      BY <2>4
    <3>3. /\ sentTime[VoteMsg(MkVote(q, h, LastD(m.chain)))] \in Nat
          /\ sentTime[VoteMsg(MkVote(q, h, LastD(m.chain)))] <= now
      BY <1>5, <3>2
    <3>4. QED
      BY <1>2, <3>3
  <2>6. Mid5aSent(h, t, m)
    BY <1>8, <1>9, <2>4, <2>5 DEF Mid5aSent
  <2>7. QED
    BY <1>8, <2>6 DEF Mid5aConc
<1>14. QED
  BY <1>12, <1>13

\* The step of the induction of Mid5a. In the first case, the bound t + Delta
\* is less than the clock before the step, and the conclusion persists. In the
\* second case, the step is Tick, and the clock is t + Delta.
LEMMA Mid5aStep ==
  ASSUME CoreInv, L4Core', Mid5a, [PSNext]_psVars,
         NEW h \in Nat, NEW t \in Nat,
         Leader[h] \in Honest, GST <= t, EnteredBy(Leader[h], h, t)', t + Delta < now'
  PROVE  Mid5aConc(h, t)'
<1>1. /\ TypeOK
      /\ TimeInv
  BY DEF CoreInv, LiveInv, LiveAsyncInv
<1>2. /\ now \in Nat
      /\ Delta \in Nat
  BY <1>1, TimingAssumption DEF TimeInv
<1>3. Leader[h] \in Processes
  BY DEF Honest
<1>4. CASE t + Delta < now
  <2>1. EnteredBy(Leader[h], h, t)
    <3>1. EnteredBy(Leader[h], h, t) \/ now <= t
      BY <1>1, <1>3, EnteredNew
    <3>2. QED
      BY <1>2, <1>4, <3>1
  <2>2. Mid5aConc(h, t)
    BY <1>4, <2>1 DEF Mid5a, Mid5aConc, Mid5aSent
  <2>3. QED
    BY <1>1, <2>2, Mid5aPersists
<1>5. CASE ~(t + Delta < now)
  <2>1. /\ now' = now + 1
        /\ TickGuard
        /\ enteredAt' = enteredAt
    BY <1>1, <1>2, <1>5, StepOrTick
  <2>2. t + Delta = now
    BY <1>2, <1>5, <2>1
  <2>3. EnteredBy(Leader[h], h, t)
    BY <2>1 DEF EnteredBy
  <2>4. Mid5aConc(h, t)
    BY <2>1, <2>2, <2>3, Mid5aAtTick
  <2>5. QED
    BY <1>1, <2>4, Mid5aPersists
<1>6. QED
  BY <1>4, <1>5

THEOREM Mid5aInv == PSSpec => []Mid5a
<1>1. PSInit => Mid5a
  <2>1. SUFFICES ASSUME PSInit, NEW h \in Nat, NEW t \in Nat,
                        Leader[h] \in Honest, GST <= t, EnteredBy(Leader[h], h, t),
                        t + Delta < now
                 PROVE  FALSE
    BY DEF Mid5a
  <2>2. now = 0
    BY <2>1 DEF PSInit
  <2>3. QED
    BY <2>1, <2>2, TimingAssumption
<1>2. ASSUME CoreInv, L4Core', Mid5a, [PSNext]_psVars
      PROVE  Mid5a'
  <2>1. SUFFICES ASSUME NEW h \in Nat, NEW t \in Nat,
                        Leader[h] \in Honest, GST <= t, EnteredBy(Leader[h], h, t)',
                        t + Delta < now'
                 PROVE  Mid5aConc(h, t)'
    BY DEF Mid5a, Mid5aConc, Mid5aSent
  <2>2. QED
    BY <1>2, <2>1, Mid5aStep
<1>3. QED
  BY <1>1, <1>2, CoreInvariant, L4CoreInv, PTL DEF PSSpec

L5aCore ==
  \A h \in Nat : \A t \in Nat :
    (Leader[h] \in Honest /\ GST <= t /\ EnteredBy(Leader[h], h, t) /\ t + 2 * Delta < now) =>
      \A q \in Honest : EnteredBy(q, h + 1, t + 2 * Delta)

\* The step of the induction of L5aCore. In the first case, the bound
\* t + 2 Delta is less than the clock before the step, and the conclusion
\* persists. In the second case, the step is Tick, and the clock is
\* t + 2 Delta. Then Mid5a holds in the state after the step, and it holds in
\* the state before the step too. In its first case, Lemma 4 gives the
\* bound. In its second case, each honest process has the proposal of L_h and
\* the votes of all honest processes by now. So it has a notarized chain of
\* length h + 1. The guard of Tick says that it is in the iteration h + 1
\* or later.
LEMMA L5aStep ==
  ASSUME CoreInv, L4Core', Mid5a', L5aCore, [PSNext]_psVars,
         NEW h \in Nat, NEW t \in Nat,
         Leader[h] \in Honest, GST <= t, EnteredBy(Leader[h], h, t)', t + 2 * Delta < now',
         NEW q \in Honest
  PROVE  EnteredBy(q, h + 1, t + 2 * Delta)'
<1>1. /\ TypeOK
      /\ TimeInv
      /\ ProposalInv
      /\ ViewClosed
  BY DEF CoreInv, LiveInv, LiveAsyncInv
<1>2. /\ now \in Nat
      /\ Delta \in Nat
      /\ GST \in Nat
  BY <1>1, TimingAssumption DEF TimeInv
<1>3. /\ Leader[h] \in Processes
      /\ q \in Processes
  BY DEF Honest
<1>4. CASE t + 2 * Delta < now
  <2>1. EnteredBy(Leader[h], h, t)
    <3>1. EnteredBy(Leader[h], h, t) \/ now <= t
      BY <1>1, <1>3, EnteredNew
    <3>2. QED
      BY <1>2, <1>4, <3>1
  <2>2. EnteredBy(q, h + 1, t + 2 * Delta)
    BY <1>4, <2>1 DEF L5aCore
  <2>3. QED
    BY <1>1, <1>3, <2>2, EnteredPersists
<1>5. CASE ~(t + 2 * Delta < now)
  <2>1. /\ now' = now + 1
        /\ TickGuard
        /\ sent' = sent
        /\ sentTime' = sentTime
        /\ enteredAt' = enteredAt
    BY <1>1, <1>2, <1>5, StepOrTick
  <2>2. t + 2 * Delta = now
    BY <1>2, <1>5, <2>1
  <2>3. SUFFICES EnteredBy(q, h + 1, t + 2 * Delta)
    BY <2>1 DEF EnteredBy
  <2>4. t + Delta < now'
    BY <1>2, <2>1, <2>2
  <2>5. Mid5aConc(h, t)'
    BY <2>4 DEF Mid5a, Mid5aConc, Mid5aSent
  <2>6. Mid5aConc(h, t)
    BY <2>1, <2>5, Mid5aUnprime
  <2>7. CASE \E q0 \in Honest : EnteredBy(q0, h + 1, t + Delta)
    <3>1. PICK q0 \in Honest : EnteredBy(q0, h + 1, t + Delta)
      BY <2>7
    <3>2. q0 \in Processes
      BY DEF Honest
    <3>3. /\ h + 1 \in Nat
          /\ t + Delta \in Nat
      BY <1>2
    <3>4. Max(GST, t + Delta + Delta) = t + 2 * Delta
      BY <1>2 DEF Max
    <3>5. Max(GST, t + Delta + Delta) <= now
      BY <1>2, <2>2, <3>4
    <3>6. \A r \in Honest : EnteredBy(r, h + 1, Max(GST, t + Delta + Delta))
      BY <1>2, <2>1, <3>1, <3>2, <3>3, <3>5, L4AtTick
    <3>7. QED
      BY <3>4, <3>6 DEF EnteredBy
  <2>8. CASE \E m \in sent : Mid5aSent(h, t, m)
    <3>1. PICK m \in sent : Mid5aSent(h, t, m)
      BY <2>8
    <3>2. /\ m.type = "propose"
          /\ m.sender = Leader[h]
          /\ m.h = h
          /\ sentTime[m] <= t
          /\ \A r \in Honest :
               /\ VoteMsg(MkVote(r, h, LastD(m.chain))) \in sent
               /\ sentTime[VoteMsg(MkVote(r, h, LastD(m.chain)))] <= t + Delta
      BY <3>1 DEF Mid5aSent
    <3>3. Max(GST, t + Delta) <= now
      BY <1>2, <2>2 DEF Max
    <3>4. Max(GST, t + Delta + Delta) <= now
      BY <1>2, <2>2 DEF Max
    <3>5. m \in view[q]
      BY <1>1, <2>1, <3>2, <3>3, DeliveredBy
    <3>6. \A r \in Honest : VoteMsg(MkVote(r, h, LastD(m.chain))) \in view[q]
      <4>1. SUFFICES ASSUME NEW r \in Honest
                     PROVE  VoteMsg(MkVote(r, h, LastD(m.chain))) \in view[q]
        OBVIOUS
      <4>2. /\ VoteMsg(MkVote(r, h, LastD(m.chain))) \in sent
            /\ sentTime[VoteMsg(MkVote(r, h, LastD(m.chain)))] <= t + Delta
        BY <3>2
      <4>3. t + Delta \in Nat
        BY <1>2
      <4>4. QED
        BY <1>1, <2>1, <3>4, <4>2, <4>3, DeliveredBy
    <3>7. HasNotarization(view[q], h, LastD(m.chain))
      BY <3>6, HonestVotesNotarize
    <3>8. /\ m.chain \in Seq(Block)
          /\ NotarizedChain(view[q], m.chain)
      BY <1>1, <1>3, <3>1, <3>2, <3>5, <3>7, ProposalChain
    <3>9. ProposalPasses(m.h, m.chain, m.votes)
      BY <1>1, <3>1, <3>2 DEF ProposalInv
    <3>10. Len(m.chain) = h + 1
      BY <3>2, <3>9 DEF ProposalPasses
    <3>11. Len(m.chain) <= iteration[q]
      BY <1>1, <2>1, <3>8, NoStepIteration DEF TickGuard
    <3>12. /\ DOMAIN enteredAt[q] = 1..iteration[q]
           /\ \A g \in DOMAIN enteredAt[q] : enteredAt[q][g] \in Nat /\ enteredAt[q][g] <= now
           /\ iteration[q] \in Nat
      BY <1>1, <1>3, EntryFacts
    <3>13. h + 1 \in 1..iteration[q]
      BY <3>10, <3>11, <3>12
    <3>14. h + 1 \in DOMAIN enteredAt[q]
      BY <3>12, <3>13
    <3>15. enteredAt[q][h + 1] \in Nat /\ enteredAt[q][h + 1] <= now
      BY <3>12, <3>14
    <3>16. QED
      BY <2>2, <3>14, <3>15 DEF EnteredBy
  <2>9. QED
    BY <2>6, <2>7, <2>8 DEF Mid5aConc
<1>6. QED
  BY <1>4, <1>5

THEOREM L5aCoreInv == PSSpec => []L5aCore
<1>1. PSInit => L5aCore
  <2>1. SUFFICES ASSUME PSInit, NEW h \in Nat, NEW t \in Nat,
                        Leader[h] \in Honest, GST <= t, EnteredBy(Leader[h], h, t),
                        t + 2 * Delta < now
                 PROVE  FALSE
    BY DEF L5aCore
  <2>2. now = 0
    BY <2>1 DEF PSInit
  <2>3. QED
    BY <2>1, <2>2, TimingAssumption
<1>2. ASSUME CoreInv, L4Core', Mid5a', L5aCore, [PSNext]_psVars
      PROVE  L5aCore'
  <2>1. SUFFICES ASSUME NEW h \in Nat, NEW t \in Nat,
                        Leader[h] \in Honest, GST <= t, EnteredBy(Leader[h], h, t)',
                        t + 2 * Delta < now',
                        NEW q \in Honest
                 PROVE  EnteredBy(q, h + 1, t + 2 * Delta)'
    BY DEF L5aCore
  <2>2. QED
    BY <1>2, <2>1, L5aStep
<1>3. QED
  BY <1>1, <1>2, CoreInvariant, L4CoreInv, Mid5aInv, PTL DEF PSSpec

\* Lemma 5a as a statement of the specification. The strongest instance has
\* t = max(enteredAt[L_h][h], GST + 1).
THEOREM Lemma5aInv == PSSpec => []Lemma5aNextIteration
<1>1. ASSUME CoreInv, L5aCore PROVE Lemma5aNextIteration
  <2>1. /\ TypeOK
        /\ TimeInv
    BY <1>1 DEF CoreInv, LiveInv, LiveAsyncInv
  <2>2. SUFFICES ASSUME NEW h \in Nat \ {0},
                        Leader[h] \in Honest,
                        h \in DOMAIN enteredAt[Leader[h]]
                 PROVE  LET t == Max(enteredAt[Leader[h]][h], GST + 1)
                            T == t + 2 * Delta
                        IN T < now => \A q \in Honest : EnteredBy(q, h + 1, T)
    BY DEF Lemma5aNextIteration
  <2>3. Leader[h] \in Processes
    BY <2>2 DEF Honest
  <2>4. /\ enteredAt[Leader[h]][h] \in Nat
        /\ GST + 1 \in Nat
    BY <2>1, <2>2, <2>3, EntryFacts, TimingAssumption
  <2>5. /\ Max(enteredAt[Leader[h]][h], GST + 1) \in Nat
        /\ enteredAt[Leader[h]][h] <= Max(enteredAt[Leader[h]][h], GST + 1)
        /\ GST + 1 <= Max(enteredAt[Leader[h]][h], GST + 1)
    BY <2>4, MaxFacts
  <2>6. PICK t \in Nat : t = Max(enteredAt[Leader[h]][h], GST + 1)
    BY <2>5
  <2>7. /\ GST <= t
        /\ EnteredBy(Leader[h], h, t)
    BY <2>2, <2>4, <2>5, <2>6, TimingAssumption DEF EnteredBy
  <2>8. QED
    BY <1>1, <2>2, <2>6, <2>7 DEF L5aCore
<1>2. QED
  BY <1>1, L5aCoreInv, CoreInvariant, PTL

=============================================================================
\* Modification History
\* Created Dec 18 2026 by hvanz (Hernán Vanzetto)
