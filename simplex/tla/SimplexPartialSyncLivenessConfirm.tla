--------------------- MODULE SimplexPartialSyncLivenessConfirm ----------------------
(***************************************************************************)
(* The facts that the proofs of Theorems 3, 4a and 5 share (design,        *)
(* Section 5.2; Lean file Liveness/Theorems.lean). Each proof ends with a  *)
(* leader L of an iteration h, and with a time B. All honest processes     *)
(* entered h by B, and L entered h at a time that is not before GST. If    *)
(* B + 3 Delta < now, and the proposal of L has tx, then each honest       *)
(* process has an output that contains tx (ConfirmBy). This module also    *)
(* has the facts about the highest iteration that an honest process        *)
(* entered by a time (HighestFacts), and Lemma 6 applied j times           *)
(* (L6Chain).                                                              *)
(***************************************************************************)
EXTENDS SimplexPartialSyncLivenessLemma5b, SimplexPartialSyncLivenessLemma6

\* The last step of Theorems 3, 4a and 5, in one state. The leader of h is
\* honest. Each honest process entered h by the time B. Either the leader
\* entered h after GST, or no honest process entered h before GST. The time
\* B + 3 Delta is before now. Assume that each proposal of the leader for h
\* that was sent at its entry time has tx in its chain. Then each honest
\* process has an output that contains tx. Lemma 5b gives such a proposal.
LEMMA ConfirmBy ==
  ASSUME CoreInv, L4Core, L5bCore,
         NEW h \in Nat, NEW B \in Nat, NEW tx,
         Leader[h] \in Honest,
         \A q \in Honest : EnteredBy(q, h, B),
         \/ GST < enteredAt[Leader[h]][h]
         \/ \A q \in Honest : GST <= enteredAt[q][h],
         B + 3 * Delta < now,
         \A m \in sent :
           (/\ m.type = "propose"
            /\ m.sender = Leader[h]
            /\ m.h = h
            /\ sentTime[m] = enteredAt[Leader[h]][h]) =>
             tx \in Range(Linearize(m.chain))
  PROVE  AllOutput(tx)
<1>1. TypeOK /\ TimeInv /\ ProposalInv
  BY DEF CoreInv, LiveInv, LiveAsyncInv
<1>2. Leader[h] \in Processes
  BY DEF Honest
<1>3. EnteredBy(Leader[h], h, B)
  OBVIOUS
<1>4. /\ now \in Nat
      /\ h \in DOMAIN enteredAt[Leader[h]]
      /\ enteredAt[Leader[h]][h] \in Nat
      /\ enteredAt[Leader[h]][h] <= B
  BY <1>1, <1>2, <1>3, EntryFacts DEF EnteredBy
<1>5. GST <= enteredAt[Leader[h]][h]
  BY <1>4, TimingAssumption
<1>6. enteredAt[Leader[h]][h] + 3 * Delta < now
  BY <1>4, TimingAssumption
\* The leader entered h at most Delta after each honest process (EarlyEntry).
<1>7. \A q \in Honest :
        h \in DOMAIN enteredAt[q] => enteredAt[Leader[h]][h] <= enteredAt[q][h] + Delta
  <2> SUFFICES ASSUME NEW q \in Honest, h \in DOMAIN enteredAt[q]
               PROVE  enteredAt[Leader[h]][h] <= enteredAt[q][h] + Delta
    OBVIOUS
  <2>1. q \in Processes
    BY DEF Honest
  <2>2. /\ enteredAt[q][h] \in Nat
        /\ enteredAt[q][h] <= B
    BY <1>1, <2>1, EntryFacts DEF EnteredBy
  <2>3. GST < enteredAt[Leader[h]][h] \/ GST <= enteredAt[q][h]
    BY <1>4
  <2>4. GST < now /\ enteredAt[q][h] + Delta < now
    BY <1>4, <1>5, <2>2, TimingAssumption
  <2>5. Max(GST, enteredAt[q][h] + Delta) < now
    BY <1>4, <2>2, <2>4, TimingAssumption DEF Max
  <2>6. QED
    BY <1>4, <2>1, <2>2, <2>3, <2>5, EarlyEntry
\* The hypotheses of L5bCore hold. So L5bCore gives the proposal m of the
\* leader. Each honest process has the chain of m as a finalized chain.
<1>8. \E m \in sent :
        /\ m.type = "propose"
        /\ m.sender = Leader[h]
        /\ m.h = h
        /\ sentTime[m] = enteredAt[Leader[h]][h]
        /\ \A q \in Honest : FinalizedChain(view[q], m.chain) /\ Len(m.chain) = h + 1
  BY <1>4, <1>5, <1>6, <1>7 DEF L5bCore
<1>9. PICK m \in sent :
        /\ m.type = "propose"
        /\ m.sender = Leader[h]
        /\ m.h = h
        /\ sentTime[m] = enteredAt[Leader[h]][h]
        /\ \A q \in Honest : FinalizedChain(view[q], m.chain) /\ Len(m.chain) = h + 1
  BY <1>8
<1>10. tx \in Range(Linearize(m.chain))
  BY <1>9
<1>11. m.chain \in Seq(Block)
  BY <1>1, <1>9 DEF ProposalInv
<1>12. \A q \in Honest : Linearize(m.chain) \in Outputs(view[q])
  BY <1>9, <1>11, OutputOfFinalized
<1>13. QED
  BY <1>10, <1>12 DEF AllOutput

\* The highest iteration that an honest process entered by the time t. This
\* is the iteration h of Theorem 4a, and of the proof of Theorem 3.
HighestBy(t) ==
  SetMax({i \in UNION {DOMAIN enteredAt[p] : p \in Honest} :
            \E p \in Honest : EnteredBy(p, i, t)})

\* The iteration HighestBy(t) is a number. An honest process entered it by
\* time t, and no honest process entered a higher iteration by time t.
LEMMA HighestFacts ==
  ASSUME CoreInv, NEW t \in Nat
  PROVE  /\ HighestBy(t) \in Nat
         /\ \E p \in Honest : EnteredBy(p, HighestBy(t), t)
         /\ \A p \in Honest : \A i : EnteredBy(p, i, t) => i <= HighestBy(t)
\* S is the set in the definition of HighestBy. It is finite, because it is a
\* subset of a finite union of finite sets. It is not empty, because each
\* process entered iteration 1 at time 0.
<1> DEFINE S == {i \in UNION {DOMAIN enteredAt[p] : p \in Honest} :
                   \E p \in Honest : EnteredBy(p, i, t)}
<1>1. TypeOK /\ TimeInv /\ EntryOne
  BY DEF CoreInv, LiveInv, LiveAsyncInv
<1>2. \A p \in Honest :
        /\ p \in Processes
        /\ iteration[p] \in Nat
        /\ DOMAIN enteredAt[p] = 1..iteration[p]
  BY <1>1, EntryFacts DEF Honest
<1>3. IsFiniteSet(Honest)
  BY ConfigAssumption, FS_Subset DEF Honest
<1>4. \A p \in Honest : IsFiniteSet(DOMAIN enteredAt[p])
  BY <1>2, FS_Interval
<1>5. IsFiniteSet({DOMAIN enteredAt[p] : p \in Honest})
  BY <1>3, FS_Image, Isa
<1>6. IsFiniteSet(UNION {DOMAIN enteredAt[p] : p \in Honest})
  BY <1>4, <1>5, FS_UNION
<1>7. \A i : i \in S <=>
        /\ \E p \in Honest : i \in DOMAIN enteredAt[p]
        /\ \E p \in Honest : EnteredBy(p, i, t)
  BY DEF S
<1>8. S \subseteq Nat
  <2> SUFFICES ASSUME NEW i \in S PROVE i \in Nat
    OBVIOUS
  <2>1. PICK p \in Honest : i \in DOMAIN enteredAt[p]
    BY <1>7
  <2>2. i \in 1..iteration[p]
    BY <1>2, <2>1
  <2>3. QED
    BY <1>2, <2>2
<1>9. IsFiniteSet(S)
  <2>1. S \subseteq UNION {DOMAIN enteredAt[p] : p \in Honest}
    BY DEF S
  <2>2. QED
    BY <1>6, <2>1, FS_Subset
<1>10. 1 \in S
  <2>1. PICK p \in Honest : TRUE
    BY HonestNonempty
  <2>2. p \in Processes
    BY DEF Honest
  <2>3. 1 \in DOMAIN enteredAt[p] /\ enteredAt[p][1] = 0
    BY <1>1, <2>2 DEF EntryOne
  <2>4. EnteredBy(p, 1, t)
    BY <2>3 DEF EnteredBy
  <2>5. QED
    BY <1>7, <2>1, <2>3, <2>4
<1>11. SetMax(S) \in S /\ \A y \in S : y <= SetMax(S)
  BY <1>8, <1>9, <1>10, SetMaxProps, Zenon
<1>12. HighestBy(t) = SetMax(S)
  BY Zenon DEF HighestBy, S
<1>13. HighestBy(t) \in Nat
  BY <1>8, <1>11, <1>12, Zenon
<1>14. \E p \in Honest : EnteredBy(p, HighestBy(t), t)
  BY <1>7, <1>11, <1>12, Zenon
<1>15. \A p \in Honest : \A i : EnteredBy(p, i, t) => i <= HighestBy(t)
  <2> SUFFICES ASSUME NEW p \in Honest, NEW i, EnteredBy(p, i, t)
               PROVE  i <= HighestBy(t)
    OBVIOUS
  <2>1. i \in DOMAIN enteredAt[p]
    BY DEF EnteredBy
  <2>2. i \in S
    BY <1>7, <2>1
  <2>3. QED
    BY <1>11, <1>12, <2>2, Zenon
<1>16. QED
  BY <1>13, <1>14, <1>15

\* Lemma 6 applied j times, in one state. If each honest process entered h
\* by time t0, and t0 >= GST, then each honest process entered h + j by time
\* t0 + j (3 TimerDelta + Delta), when this time is less than now. The clock
\* is a number, because the proof compares the times with the clock.
LEMMA L6Chain ==
  ASSUME L6Core, now \in Nat, NEW h \in Nat, NEW t0 \in Nat, GST <= t0,
         \A p \in Honest : EnteredBy(p, h, t0),
         NEW j \in Nat, t0 + j * (3 * TimerDelta + Delta) < now
  PROVE  \A q \in Honest : EnteredBy(q, h + j, t0 + j * (3 * TimerDelta + Delta))
\* The proof is an induction on j. The predicate P(k) is the claim for k.
\* The step applies L6Core at the time t0 + k (3 TimerDelta + Delta).
<1> DEFINE P(k) ==
      t0 + k * (3 * TimerDelta + Delta) < now =>
        \A q \in Honest : EnteredBy(q, h + k, t0 + k * (3 * TimerDelta + Delta))
<1>1. 3 * TimerDelta + Delta \in Nat
  BY TimingAssumption
<1>2. P(0)
  <2> SUFFICES ASSUME t0 + 0 * (3 * TimerDelta + Delta) < now
               PROVE  \A q \in Honest :
                        EnteredBy(q, h + 0, t0 + 0 * (3 * TimerDelta + Delta))
    BY DEF P
  <2>1. h + 0 = h /\ t0 + 0 * (3 * TimerDelta + Delta) = t0
    BY <1>1
  <2>2. QED
    BY <2>1
<1>3. ASSUME NEW k \in Nat, P(k) PROVE P(k + 1)
  <2> SUFFICES ASSUME t0 + (k + 1) * (3 * TimerDelta + Delta) < now
               PROVE  \A q \in Honest :
                        EnteredBy(q, h + (k + 1), t0 + (k + 1) * (3 * TimerDelta + Delta))
    BY DEF P
  <2>1. k * (3 * TimerDelta + Delta) \in Nat
    BY <1>1, TimingAssumption
  <2>2. (k + 1) * (3 * TimerDelta + Delta)
          = k * (3 * TimerDelta + Delta) + (3 * TimerDelta + Delta)
    BY <1>1
  <2>3. t0 + k * (3 * TimerDelta + Delta) < now
    BY <1>1, <2>1, <2>2
  <2>4. \A p \in Honest : EnteredBy(p, h + k, t0 + k * (3 * TimerDelta + Delta))
    BY <1>3, <2>3 DEF P
  <2>5. GST <= t0 + k * (3 * TimerDelta + Delta)
    BY <2>1, TimingAssumption
  <2>6. t0 + k * (3 * TimerDelta + Delta) + 3 * TimerDelta + Delta < now
    BY <1>1, <2>1, <2>2, TimingAssumption
  <2>7. \A q \in Honest :
          EnteredBy(q, h + k + 1, t0 + k * (3 * TimerDelta + Delta) + 3 * TimerDelta + Delta)
    BY <1>1, <2>1, <2>4, <2>5, <2>6 DEF L6Core
  <2>8. h + (k + 1) = h + k + 1
    OBVIOUS
  <2>9. t0 + (k + 1) * (3 * TimerDelta + Delta)
          = t0 + k * (3 * TimerDelta + Delta) + 3 * TimerDelta + Delta
    BY <1>1, <2>1, <2>2, TimingAssumption
  <2>10. QED
    BY <2>7, <2>8, <2>9
<1>4. \A k \in Nat : P(k)
  BY <1>2, <1>3, NatInduction, Isa DEF P
<1>5. QED
  BY <1>4 DEF P

=============================================================================
\* Modification History
\* Created Dec 18 2026 by hvanz (Hernán Vanzetto)
