---------------------- MODULE SimplexPartialSyncLivenessLemma6 ----------------------
(***************************************************************************)
(* Lemma 6 of the paper on PartialSync (design, Section 5.2; Lean file     *)
(* Liveness/Lemma6.lean).                                                  *)
(*                                                                         *)
(* If each honest process entered h by time t >= GST, then each honest     *)
(* process enters h + 1 by time t + 3 TimerDelta + Delta. The proof has    *)
(* two parts. At the time t + 3 TimerDelta, the timer of each honest       *)
(* process in iteration h fired, so the pool has its vote for bot_h, or    *)
(* some honest process already entered h + 1 (Mid6). By time               *)
(* t + 3 TimerDelta + Delta, each honest process has these votes, so it    *)
(* has a notarized chain of length h + 1. In the second case, Lemma 4      *)
(* gives the bound of the first part. L6Core is the general form of the    *)
(* lemma, and the other proofs cite it.                                    *)
(***************************************************************************)
EXTENDS SimplexPartialSyncLivenessLemma4

\* The state at the time t + 3 TimerDelta, when each honest process entered h
\* by t. Some honest process entered h + 1 by t + 3 TimerDelta, or the pool
\* has the vote of each honest process for bot_h, sent by t + 3 TimerDelta.
Mid6 ==
  \A h \in Nat : \A t \in Nat :
    ((\A p \in Honest : EnteredBy(p, h, t)) /\ t + 3 * TimerDelta < now) =>
      \/ \E q \in Honest : EnteredBy(q, h + 1, t + 3 * TimerDelta)
      \/ \A q \in Honest :
           /\ VoteMsg(MkVote(q, h, Dummy(h))) \in sent
           /\ sentTime[VoteMsg(MkVote(q, h, Dummy(h)))] <= t + 3 * TimerDelta

\* The step of the induction of Mid6. If the bound t + 3 TimerDelta is less
\* than the clock before the step, the old state has the premise, and its
\* facts persist. If not, the step is Tick, and the clock before the step is
\* the bound. Then the guard of Tick gives the result.
LEMMA Mid6Step ==
  ASSUME CoreInv, Mid6, [PSNext]_psVars,
         NEW h \in Nat, NEW t \in Nat,
         (\A p \in Honest : EnteredBy(p, h, t))', t + 3 * TimerDelta < now'
  PROVE  (\/ \E q \in Honest : EnteredBy(q, h + 1, t + 3 * TimerDelta)
          \/ \A q \in Honest :
               /\ VoteMsg(MkVote(q, h, Dummy(h))) \in sent
               /\ sentTime[VoteMsg(MkVote(q, h, Dummy(h)))] <= t + 3 * TimerDelta)'
<1>1. /\ TypeOK
      /\ TimeInv
      /\ TimerVote
  BY DEF CoreInv, LiveInv, LiveAsyncInv
<1>2. /\ now \in Nat
      /\ t \in Nat
      /\ t + 3 * TimerDelta \in Nat
  BY <1>1, TimingAssumption DEF TimeInv
<1>3. CASE t + 3 * TimerDelta < now
  <2>1. \A p \in Honest : EnteredBy(p, h, t)
    <3>1. SUFFICES ASSUME NEW p \in Honest
                   PROVE  EnteredBy(p, h, t)
      OBVIOUS
    <3>2. p \in Processes
      BY DEF Honest
    <3>3. EnteredBy(p, h, t)'
      BY <3>1
    <3>4. EnteredBy(p, h, t) \/ now <= t
      BY <1>1, <3>2, <3>3, EnteredNew
    <3>5. t < now
      BY ONLY <1>2, <1>3, TimingAssumption
    <3>6. QED
      BY <1>2, <3>4, <3>5
  <2>2. \/ \E q \in Honest : EnteredBy(q, h + 1, t + 3 * TimerDelta)
        \/ \A q \in Honest :
             /\ VoteMsg(MkVote(q, h, Dummy(h))) \in sent
             /\ sentTime[VoteMsg(MkVote(q, h, Dummy(h)))] <= t + 3 * TimerDelta
    BY <1>3, <2>1 DEF Mid6
  <2>3. CASE \E q \in Honest : EnteredBy(q, h + 1, t + 3 * TimerDelta)
    <3>1. PICK q \in Honest : EnteredBy(q, h + 1, t + 3 * TimerDelta)
      BY <2>3
    <3>2. q \in Processes
      BY <3>1 DEF Honest
    <3>3. EnteredBy(q, h + 1, t + 3 * TimerDelta)'
      BY <1>1, <3>1, <3>2, EnteredPersists
    <3>4. QED
      BY <3>1, <3>3
  <2>4. CASE \A q \in Honest :
               /\ VoteMsg(MkVote(q, h, Dummy(h))) \in sent
               /\ sentTime[VoteMsg(MkVote(q, h, Dummy(h)))] <= t + 3 * TimerDelta
    <3>1. SUFFICES ASSUME NEW q \in Honest
                   PROVE  /\ (VoteMsg(MkVote(q, h, Dummy(h))) \in sent)'
                          /\ (sentTime[VoteMsg(MkVote(q, h, Dummy(h)))] <= t + 3 * TimerDelta)'
      OBVIOUS
    <3>2. /\ VoteMsg(MkVote(q, h, Dummy(h))) \in sent
          /\ sentTime[VoteMsg(MkVote(q, h, Dummy(h)))] <= t + 3 * TimerDelta
      BY <2>4
    <3>3. /\ sent \subseteq sent'
          /\ \A m \in sent : sentTime'[m] = sentTime[m]
      BY <1>1, PSStepFacts
    <3>4. QED
      BY <3>2, <3>3
  <2>5. QED
    BY <2>2, <2>3, <2>4
<1>4. CASE ~(t + 3 * TimerDelta < now)
  <2>1. /\ now' = now + 1
        /\ TickGuard
        /\ sent' = sent
        /\ sentTime' = sentTime
        /\ enteredAt' = enteredAt
    BY <1>1, <1>2, <1>4, StepOrTick
  <2>2. t + 3 * TimerDelta = now
    BY <1>2, <1>4, <2>1
  <2>3. \A p \in Honest : EnteredBy(p, h, t)
    BY <2>1 DEF EnteredBy
  <2>4. SUFFICES \/ \E q \in Honest : EnteredBy(q, h + 1, t + 3 * TimerDelta)
                 \/ \A q \in Honest :
                      /\ VoteMsg(MkVote(q, h, Dummy(h))) \in sent
                      /\ sentTime[VoteMsg(MkVote(q, h, Dummy(h)))] <= t + 3 * TimerDelta
    BY <2>1 DEF EnteredBy
  <2>5. CASE \E q \in Honest : h + 1 \in DOMAIN enteredAt[q]
    <3>1. PICK q \in Honest : h + 1 \in DOMAIN enteredAt[q]
      BY <2>5
    <3>2. q \in Processes
      BY <3>1 DEF Honest
    <3>3. \A g \in DOMAIN enteredAt[q] : enteredAt[q][g] \in Nat /\ enteredAt[q][g] <= now
      BY <1>1, <3>2, EntryFacts
    <3>4. enteredAt[q][h + 1] \in Nat /\ enteredAt[q][h + 1] <= now
      BY <3>1, <3>3
    <3>5. enteredAt[q][h + 1] <= t + 3 * TimerDelta
      BY ONLY <1>2, <2>2, <3>4
    <3>6. EnteredBy(q, h + 1, t + 3 * TimerDelta)
      BY <3>1, <3>5 DEF EnteredBy
    <3>7. QED
      BY <3>1, <3>6
  <2>6. CASE \A q \in Honest : h + 1 \notin DOMAIN enteredAt[q]
    <3>1. SUFFICES ASSUME NEW q \in Honest
                   PROVE  /\ VoteMsg(MkVote(q, h, Dummy(h))) \in sent
                          /\ sentTime[VoteMsg(MkVote(q, h, Dummy(h)))] <= t + 3 * TimerDelta
      OBVIOUS
    <3>2. q \in Processes
      BY DEF Honest
    <3>3. EnteredBy(q, h, t)
      BY <2>3
    <3>4. /\ iteration[q] \in Nat
          /\ DOMAIN enteredAt[q] = 1..iteration[q]
          /\ \A g \in DOMAIN enteredAt[q] : enteredAt[q][g] \in Nat
          /\ timerExpiry[q] \in Nat
          /\ timerExpiry[q] = enteredAt[q][iteration[q]] + 3 * TimerDelta
          /\ \A m \in sent : sentTime[m] \in Nat /\ sentTime[m] <= now
      BY <1>1, <3>2, EntryFacts
    <3>5. /\ h \in 1..iteration[q]
          /\ h + 1 \notin 1..iteration[q]
      BY <2>6, <3>1, <3>3, <3>4 DEF EnteredBy
    <3>6. iteration[q] = h
      BY <3>4, <3>5
    <3>7. timerExpiry[q] <= now
      <4>1. enteredAt[q][iteration[q]] = enteredAt[q][h]
        BY <3>6
      <4>2. enteredAt[q][h] \in Nat /\ enteredAt[q][h] <= t
        BY <3>3, <3>4 DEF EnteredBy
      <4>3. timerExpiry[q] \in Nat
            /\ timerExpiry[q] = enteredAt[q][iteration[q]] + 3 * TimerDelta
        BY <3>4
      <4>4. QED
        BY ONLY <1>2, <2>2, <4>1, <4>2, <4>3, TimingAssumption
    <3>8. timerFired[q]
      <4>1. ~CanStep(q)
        BY <2>1, <3>1 DEF TickGuard
      <4>2. QED
        BY <3>7, <4>1 DEF CanStep, FireTimerGuard
    <3>9. VoteMsg(MkVote(q, h, Dummy(h))) \in sent
      BY <1>1, <3>2, <3>6, <3>8 DEF TimerVote
    <3>10. sentTime[VoteMsg(MkVote(q, h, Dummy(h)))] \in Nat
           /\ sentTime[VoteMsg(MkVote(q, h, Dummy(h)))] <= now
      BY <3>4, <3>9
    <3>11. QED
      BY <1>2, <2>2, <3>9, <3>10
  <2>7. QED
    BY <2>5, <2>6
<1>5. QED
  BY <1>3, <1>4

THEOREM Mid6Inv == PSSpec => []Mid6
<1>1. PSInit => Mid6
  <2>1. SUFFICES ASSUME PSInit, NEW h \in Nat, NEW t \in Nat,
                        \A p \in Honest : EnteredBy(p, h, t),
                        t + 3 * TimerDelta < now
                 PROVE  FALSE
    BY DEF Mid6
  <2>2. now = 0
    BY <2>1 DEF PSInit
  <2>3. QED
    BY <2>1, <2>2, TimingAssumption
<1>2. ASSUME CoreInv, Mid6, [PSNext]_psVars
      PROVE  Mid6'
  <2>1. SUFFICES ASSUME NEW h \in Nat, NEW t \in Nat,
                        (\A p \in Honest : EnteredBy(p, h, t))', t + 3 * TimerDelta < now'
                 PROVE  (\/ \E q \in Honest : EnteredBy(q, h + 1, t + 3 * TimerDelta)
                         \/ \A q \in Honest :
                              /\ VoteMsg(MkVote(q, h, Dummy(h))) \in sent
                              /\ sentTime[VoteMsg(MkVote(q, h, Dummy(h)))] <= t + 3 * TimerDelta)'
    BY DEF Mid6
  <2>2. QED
    BY <1>2, <2>1, Mid6Step
<1>3. QED
  BY <1>1, <1>2, CoreInvariant, PTL DEF PSSpec

L6Core ==
  \A h \in Nat : \A t \in Nat :
    ((\A p \in Honest : EnteredBy(p, h, t)) /\ GST <= t /\ t + 3 * TimerDelta + Delta < now) =>
      \A q \in Honest : EnteredBy(q, h + 1, t + 3 * TimerDelta + Delta)

\* The step of the induction of L6Core, with the same two cases as the step of
\* Mid6. In the second case, the step is Tick and the clock before the step is
\* the bound. Mid6 and Lemma 4 hold in the state after the step.
LEMMA L6Step ==
  ASSUME CoreInv, L4Core', Mid6', L6Core, [PSNext]_psVars,
         NEW h \in Nat, NEW t \in Nat,
         (\A p \in Honest : EnteredBy(p, h, t))', GST <= t,
         t + 3 * TimerDelta + Delta < now'
  PROVE  (\A q \in Honest : EnteredBy(q, h + 1, t + 3 * TimerDelta + Delta))'
<1>1. /\ TypeOK
      /\ TimeInv
      /\ IterChain
  BY DEF CoreInv, LiveInv, LiveAsyncInv
<1>2. /\ now \in Nat
      /\ t \in Nat
  BY <1>1 DEF TimeInv
<1>3. /\ h + 1 \in Nat
      /\ t + 3 * TimerDelta \in Nat
      /\ t + 3 * TimerDelta + Delta \in Nat
      /\ GST <= t + 3 * TimerDelta + Delta
  BY TimingAssumption
<1>4. CASE t + 3 * TimerDelta + Delta < now
  <2>1. \A p \in Honest : EnteredBy(p, h, t)
    <3>1. SUFFICES ASSUME NEW p \in Honest
                   PROVE  EnteredBy(p, h, t)
      OBVIOUS
    <3>2. p \in Processes
      BY DEF Honest
    <3>3. EnteredBy(p, h, t)'
      BY <3>1
    <3>4. EnteredBy(p, h, t) \/ now <= t
      BY <1>1, <3>2, <3>3, EnteredNew
    <3>5. t < now
      BY ONLY <1>2, <1>4, TimingAssumption
    <3>6. QED
      BY <1>2, <3>4, <3>5
  <2>2. \A q \in Honest : EnteredBy(q, h + 1, t + 3 * TimerDelta + Delta)
    BY <1>4, <2>1 DEF L6Core
  <2>3. SUFFICES ASSUME NEW q \in Honest
                 PROVE  EnteredBy(q, h + 1, t + 3 * TimerDelta + Delta)'
    OBVIOUS
  <2>4. q \in Processes
    BY DEF Honest
  <2>5. QED
    BY <1>1, <2>2, <2>4, EnteredPersists
<1>5. CASE ~(t + 3 * TimerDelta + Delta < now)
  <2>1. /\ now' = now + 1
        /\ TickGuard
        /\ sent' = sent
        /\ sentTime' = sentTime
        /\ enteredAt' = enteredAt
    BY <1>1, <1>2, <1>3, <1>5, StepOrTick
  <2>2. t + 3 * TimerDelta + Delta = now
    BY <1>2, <1>3, <1>5, <2>1
  <2>3. /\ Max(GST, t + 3 * TimerDelta + Delta) = now
        /\ Max(GST, t + 3 * TimerDelta + Delta) <= now
    <3>1. Max(GST, t + 3 * TimerDelta + Delta) = t + 3 * TimerDelta + Delta
      BY ONLY <1>3, TimingAssumption DEF Max
    <3>2. QED
      BY ONLY <1>2, <2>2, <3>1
  <2>4. \A p \in Honest : EnteredBy(p, h, t)
    BY <2>1 DEF EnteredBy
  <2>5. \A p \in Honest : ~CanStep(p)
    BY <2>1 DEF TickGuard
  <2>6. t + 3 * TimerDelta < now'
    BY ONLY <1>2, <1>3, <2>1, <2>2, TimingAssumption
  <2>7. (\/ \E q \in Honest : EnteredBy(q, h + 1, t + 3 * TimerDelta)
         \/ \A q \in Honest :
              /\ VoteMsg(MkVote(q, h, Dummy(h))) \in sent
              /\ sentTime[VoteMsg(MkVote(q, h, Dummy(h)))] <= t + 3 * TimerDelta)'
    BY <2>6 DEF Mid6
  <2>8. \/ \E q \in Honest : EnteredBy(q, h + 1, t + 3 * TimerDelta)
        \/ \A q \in Honest :
             /\ VoteMsg(MkVote(q, h, Dummy(h))) \in sent
             /\ sentTime[VoteMsg(MkVote(q, h, Dummy(h)))] <= t + 3 * TimerDelta
    BY <2>1, <2>7 DEF EnteredBy
  <2>9. SUFFICES \A q \in Honest : EnteredBy(q, h + 1, t + 3 * TimerDelta + Delta)
    BY <2>1 DEF EnteredBy
  <2>10. CASE \E q0 \in Honest : EnteredBy(q0, h + 1, t + 3 * TimerDelta)
    <3>1. PICK q0 \in Honest : EnteredBy(q0, h + 1, t + 3 * TimerDelta)
      BY <2>10
    <3>2. q0 \in Processes
      BY <3>1 DEF Honest
    <3>3. \A q \in Honest : EnteredBy(q, h + 1, Max(GST, t + 3 * TimerDelta + Delta))
      BY <1>2, <1>3, <2>1, <2>3, <3>1, <3>2, L4AtTick
    <3>4. QED
      BY <2>2, <2>3, <3>3
  <2>11. CASE \A r \in Honest :
                /\ VoteMsg(MkVote(r, h, Dummy(h))) \in sent
                /\ sentTime[VoteMsg(MkVote(r, h, Dummy(h)))] <= t + 3 * TimerDelta
    <3>1. SUFFICES ASSUME NEW q \in Honest
                   PROVE  EnteredBy(q, h + 1, t + 3 * TimerDelta + Delta)
      OBVIOUS
    <3>2. q \in Processes
      BY DEF Honest
    <3>3. \A r \in Honest : VoteMsg(MkVote(r, h, Dummy(h))) \in view[q]
      <4>1. SUFFICES ASSUME NEW r \in Honest
                     PROVE  VoteMsg(MkVote(r, h, Dummy(h))) \in view[q]
        OBVIOUS
      <4>2. /\ VoteMsg(MkVote(r, h, Dummy(h))) \in sent
            /\ sentTime[VoteMsg(MkVote(r, h, Dummy(h)))] <= t + 3 * TimerDelta
        BY <2>11
      <4>3. QED
        BY <1>1, <1>3, <2>1, <2>3, <4>2, DeliveredBy
    <3>4. HasNotarization(view[q], h, Dummy(h))
      BY <3>3, HonestVotesNotarize
    <3>5. h \in DOMAIN enteredAt[q]
      BY <2>4, <3>1 DEF EnteredBy
    <3>6. /\ iteration[q] \in Nat
          /\ DOMAIN enteredAt[q] = 1..iteration[q]
          /\ \A g \in DOMAIN enteredAt[q] : enteredAt[q][g] \in Nat /\ enteredAt[q][g] <= now
      BY <1>1, <3>2, EntryFacts
    <3>7. CASE h + 1 \in DOMAIN enteredAt[q]
      <4>1. enteredAt[q][h + 1] \in Nat /\ enteredAt[q][h + 1] <= now
        BY <3>6, <3>7
      <4>2. enteredAt[q][h + 1] <= t + 3 * TimerDelta + Delta
        BY ONLY <1>2, <2>2, <4>1
      <4>3. QED
        BY <3>7, <4>2 DEF EnteredBy
    <3>8. CASE h + 1 \notin DOMAIN enteredAt[q]
      <4>1. /\ h \in 1..iteration[q]
            /\ h + 1 \notin 1..iteration[q]
        BY <3>5, <3>6, <3>8
      <4>2. iteration[q] = h
        BY <3>6, <4>1
      <4>3. PICK c \in Seq(Block) : NotarizedChain(view[q], c) /\ Len(c) = iteration[q]
        BY <1>1, <3>2 DEF IterChain
      <4>4. /\ 1 <= h
            /\ Len(c) = h
        BY <3>6, <4>1, <4>2, <4>3
      <4>5. /\ Append(c, Dummy(h)) \in Seq(Block)
            /\ Len(Append(c, Dummy(h))) = h + 1
            /\ NotarizedChain(view[q], Append(c, Dummy(h)))
        BY <3>4, <4>3, <4>4, NotarizedChainAppendDummy
      <4>6. Len(Append(c, Dummy(h))) <= iteration[q]
        BY <1>1, <2>5, <4>5, NoStepIteration
      <4>7. h + 1 <= iteration[q]
        BY <4>5, <4>6
      <4>8. QED
        BY <3>6, <4>2, <4>7
    <3>9. QED
      BY <3>7, <3>8
  <2>12. QED
    BY <2>8, <2>10, <2>11
<1>6. QED
  BY <1>4, <1>5

THEOREM L6CoreInv == PSSpec => []L6Core
<1>1. PSInit => L6Core
  <2>1. SUFFICES ASSUME PSInit, NEW h \in Nat, NEW t \in Nat,
                        \A p \in Honest : EnteredBy(p, h, t), GST <= t,
                        t + 3 * TimerDelta + Delta < now
                 PROVE  FALSE
    BY DEF L6Core
  <2>2. now = 0
    BY <2>1 DEF PSInit
  <2>3. QED
    BY <2>1, <2>2, TimingAssumption
<1>2. ASSUME CoreInv, L4Core', Mid6', L6Core, [PSNext]_psVars
      PROVE  L6Core'
  <2>1. SUFFICES ASSUME NEW h \in Nat, NEW t \in Nat,
                        (\A p \in Honest : EnteredBy(p, h, t))', GST <= t,
                        t + 3 * TimerDelta + Delta < now'
                 PROVE  (\A q \in Honest : EnteredBy(q, h + 1, t + 3 * TimerDelta + Delta))'
    BY DEF L6Core
  <2>2. QED
    BY <1>2, <2>1, L6Step
<1>3. QED
  BY <1>1, <1>2, CoreInvariant, L4CoreInv, Mid6Inv, PTL DEF PSSpec

\* The entry times of an iteration that each honest process entered have a
\* maximum, and each of them is at most this maximum. The entry times are at
\* most the clock, so the set is finite.
LEMMA EntryMax ==
  ASSUME TypeOK, TimeInv, NEW h \in Nat, \A p \in Honest : h \in DOMAIN enteredAt[p]
  PROVE  /\ SetMax({enteredAt[p][h] : p \in Honest}) \in Nat
         /\ \A p \in Honest :
              /\ enteredAt[p][h] \in Nat
              /\ enteredAt[p][h] <= SetMax({enteredAt[r][h] : r \in Honest})
<1>1. \A p \in Honest : enteredAt[p][h] \in Nat /\ enteredAt[p][h] <= now
  <2>1. SUFFICES ASSUME NEW p \in Honest
                 PROVE  enteredAt[p][h] \in Nat /\ enteredAt[p][h] <= now
    OBVIOUS
  <2>2. p \in Processes
    BY DEF Honest
  <2>3. h \in DOMAIN enteredAt[p]
    BY <2>1
  <2>4. QED
    BY <2>2, <2>3, EntryFacts
<1>2. {enteredAt[p][h] : p \in Honest} \in SUBSET Nat
  BY <1>1
<1>3. now \in Nat
  BY DEF TimeInv
<1>4. \A s \in {enteredAt[p][h] : p \in Honest} : s <= now
  BY <1>1
<1>5. IsFiniteSet({enteredAt[p][h] : p \in Honest})
  BY <1>2, <1>3, <1>4, FS_BoundedSetOfNaturals
<1>6. {enteredAt[p][h] : p \in Honest} # {}
  <2>1. PICK p0 \in Honest : TRUE
    BY HonestNonempty
  <2>2. enteredAt[p0][h] \in {enteredAt[p][h] : p \in Honest}
    BY <2>1
  <2>3. QED
    BY <2>2
<1>7. /\ SetMax({enteredAt[p][h] : p \in Honest}) \in {enteredAt[p][h] : p \in Honest}
      /\ \A y \in {enteredAt[p][h] : p \in Honest} :
           y <= SetMax({enteredAt[p][h] : p \in Honest})
  BY <1>2, <1>5, <1>6, SetMaxProps
<1>8. QED
  BY <1>1, <1>2, <1>7

\* Lemma 6 as a statement of the specification. The strongest instance has
\* t = max(the largest entry time of h, GST + 1).
THEOREM Lemma6Inv == PSSpec => []Lemma6FaultyLeader
<1>1. ASSUME CoreInv, L6Core PROVE Lemma6FaultyLeader
  <2>1. TypeOK /\ TimeInv
    BY <1>1 DEF CoreInv, LiveInv, LiveAsyncInv
  <2>2. SUFFICES ASSUME NEW h \in Nat \ {0},
                        \A p \in Honest : h \in DOMAIN enteredAt[p]
                 PROVE  LET t == Max(SetMax({enteredAt[p][h] : p \in Honest}), GST + 1)
                            T == t + 3 * TimerDelta + Delta
                        IN T < now => \A q \in Honest : EnteredBy(q, h + 1, T)
    BY DEF Lemma6FaultyLeader
  <2>3. h \in Nat
    BY <2>2
  <2>4. /\ SetMax({enteredAt[p][h] : p \in Honest}) \in Nat
        /\ \A p \in Honest :
             /\ enteredAt[p][h] \in Nat
             /\ enteredAt[p][h] <= SetMax({enteredAt[r][h] : r \in Honest})
    BY <2>1, <2>2, <2>3, EntryMax
  <2>5. GST + 1 \in Nat
    BY TimingAssumption
  <2>6. /\ Max(SetMax({enteredAt[p][h] : p \in Honest}), GST + 1) \in Nat
        /\ SetMax({enteredAt[p][h] : p \in Honest})
             <= Max(SetMax({enteredAt[p][h] : p \in Honest}), GST + 1)
        /\ GST + 1 <= Max(SetMax({enteredAt[p][h] : p \in Honest}), GST + 1)
    BY <2>4, <2>5, MaxFacts
  <2>7. PICK t \in Nat : t = Max(SetMax({enteredAt[p][h] : p \in Honest}), GST + 1)
    BY <2>6
  <2>8. GST <= t
    BY <2>5, <2>6, <2>7, TimingAssumption
  <2>9. \A p \in Honest : EnteredBy(p, h, t)
    <3>1. SUFFICES ASSUME NEW p \in Honest
                   PROVE  EnteredBy(p, h, t)
      OBVIOUS
    <3>2. enteredAt[p][h] <= t
      BY <2>4, <2>6, <2>7, <3>1
    <3>3. QED
      BY <2>2, <3>2 DEF EnteredBy
  <2>10. t + 3 * TimerDelta + Delta < now
          => \A q \in Honest : EnteredBy(q, h + 1, t + 3 * TimerDelta + Delta)
    BY <1>1, <2>3, <2>7, <2>8, <2>9 DEF L6Core
  <2>11. QED
    BY <2>7, <2>10
<1>2. QED
  BY <1>1, L6CoreInv, CoreInvariant, PTL

=============================================================================
\* Modification History
\* Created Dec 18 2026 by hvanz (Hernán Vanzetto)
