--------------------- MODULE SimplexPartialSyncLivenessTheorem3 ---------------------
(***************************************************************************)
(* Theorem 3 of the paper on PartialSync (design, Section 5.2; Lean file   *)
(* Liveness/Theorems.lean). Let Faulty = {} and GST < t. Let tx be pending *)
(* at each process by time t. Then, by time t + 5 Delta, each process has  *)
(* an output that contains tx.                                             *)
(*                                                                         *)
(* The proof reads a state with t + 5 Delta < now. Let h be the highest    *)
(* iteration that a process entered by t. There are two cases. In the      *)
(* first case, the leader of h entered h by t. Then Lemma 5a gives the     *)
(* entry of the leader of h + 1 into h + 1 after t and by t + 2 Delta. In  *)
(* the second case, Lemma 4 gives the entry of the leader of h into h      *)
(* after t and by t + Delta. In both cases, a leader entered an iteration  *)
(* after t, so its proposal has tx (PropTx3). Then ConfirmBy gives the     *)
(* output.                                                                 *)
(***************************************************************************)
EXTENDS SimplexPartialSyncLivenessConfirm, SimplexPartialSyncLivenessPropTx

\* Theorem 3 in one state, where the invariants and the time bounds of the
\* lemmas hold.
LEMMA Theorem3State ==
  ASSUME CoreInv, L4Core, L5aCore, L5bCore,
         NEW t \in Nat, NEW tx,
         Faulty = {}, GST < t, PropTx3(t, tx)
  PROVE  Theorem3Conclusion(t, tx)
<1>1. SUFFICES ASSUME t + 5 * Delta < now
               PROVE  AllOutput(tx)
  BY DEF Theorem3Conclusion
<1>2. /\ TypeOK
      /\ TimeInv
  BY DEF CoreInv, LiveInv, LiveAsyncInv
<1>3. /\ Delta \in Nat
      /\ GST \in Nat
  BY TimingAssumption
<1>4. now \in Nat
  BY <1>2 DEF TimeInv
\* Each leader is honest, because there are no faulty processes.
<1>5. \A i \in Nat : Leader[i] \in Honest
  BY ConfigAssumption DEF Honest
\* The entry times of a process are numbers.
<1>6. ASSUME NEW p \in Processes
      PROVE  \A g \in DOMAIN enteredAt[p] : enteredAt[p][g] \in Nat
  BY <1>2, EntryFacts
\* Let h be the highest iteration that an honest process entered by t.
<1>7. SUFFICES ASSUME NEW h \in Nat,
                      \E p \in Honest : EnteredBy(p, h, t),
                      \A p \in Honest : \A i : EnteredBy(p, i, t) => i <= h
               PROVE  AllOutput(tx)
  BY HighestFacts
<1>8. PICK p0 \in Honest : EnteredBy(p0, h, t)
  BY <1>7
<1>9. p0 \in Processes
  BY DEF Honest
<1>10. Leader[h] \in Honest
  BY <1>5, <1>7
<1>11. h + 1 \in Nat
  BY <1>7
<1>12. Leader[h + 1] \in Honest
  BY <1>5, <1>11
<1>13. /\ t + Delta \in Nat
       /\ t + 2 * Delta \in Nat
  BY <1>3
<1>14. /\ t + Delta < now
       /\ t + Delta + 3 * Delta < now
       /\ t + 2 * Delta < now
       /\ t + 2 * Delta + 3 * Delta < now
  BY <1>1, <1>3, <1>4
<1>15. GST <= t
  BY <1>3
<1>16. CASE EnteredBy(Leader[h], h, t)
  \* Lemma 5a shows that each honest process entered h + 1 by t + 2 Delta.
  <2>1. \A q \in Honest : EnteredBy(q, h + 1, t + 2 * Delta)
    BY <1>7, <1>10, <1>14, <1>15, <1>16, L5aCore DEF L5aCore
  <2>2. /\ h + 1 \in DOMAIN enteredAt[Leader[h + 1]]
        /\ enteredAt[Leader[h + 1]][h + 1] <= t + 2 * Delta
    BY <1>12, <2>1 DEF EnteredBy
  <2>3. enteredAt[Leader[h + 1]][h + 1] \in Nat
    <3>1. Leader[h + 1] \in Processes
      BY <1>12 DEF Honest
    <3>2. QED
      BY <1>6, <2>2, <3>1
  \* The leader of h + 1 entered h + 1 after t, because h is the highest
  \* iteration.
  <2>4. t < enteredAt[Leader[h + 1]][h + 1]
    <3>1. ~(enteredAt[Leader[h + 1]][h + 1] <= t)
      <4>1. SUFFICES ASSUME enteredAt[Leader[h + 1]][h + 1] <= t
                     PROVE  FALSE
        OBVIOUS
      <4>2. EnteredBy(Leader[h + 1], h + 1, t)
        BY <2>2, <4>1 DEF EnteredBy
      <4>3. h + 1 <= h
        BY <1>7, <1>12, <4>2
      <4>4. QED
        BY <1>7, <4>3
    <3>2. QED
      BY <2>3, <3>1
  <2>5. GST < enteredAt[Leader[h + 1]][h + 1]
    BY <1>3, <1>15, <2>3, <2>4
  <2>6. \A m \in sent :
          (/\ m.type = "propose"
           /\ m.sender = Leader[h + 1]
           /\ m.h = h + 1
           /\ sentTime[m] = enteredAt[Leader[h + 1]][h + 1]) =>
            tx \in Range(Linearize(m.chain))
    BY <2>4 DEF PropTx3
  <2>7. QED
    BY ConfirmBy, <1>11, <1>12, <1>13, <1>14, <2>1, <2>5, <2>6
<1>17. CASE ~EnteredBy(Leader[h], h, t)
  \* Lemma 4 shows that each honest process entered h by t + Delta.
  <2>1. Max(GST, t + Delta) = t + Delta
    BY <1>3, <1>13 DEF Max
  <2>2. Max(GST, t + Delta) < now
    BY <2>1, <1>14
  <2>3. \A q \in Honest : EnteredBy(q, h, Max(GST, t + Delta))
    BY <1>7, <1>8, <1>9, <2>2, L4Core DEF L4Core
  <2>4. \A q \in Honest : EnteredBy(q, h, t + Delta)
    BY <2>1, <2>3
  <2>5. /\ h \in DOMAIN enteredAt[Leader[h]]
        /\ enteredAt[Leader[h]][h] <= t + Delta
    BY <1>10, <2>4 DEF EnteredBy
  <2>6. enteredAt[Leader[h]][h] \in Nat
    <3>1. Leader[h] \in Processes
      BY <1>10 DEF Honest
    <3>2. QED
      BY <1>6, <2>5, <3>1
  \* The leader of h entered h after t, because it did not enter h by t.
  <2>7. t < enteredAt[Leader[h]][h]
    <3>1. ~(enteredAt[Leader[h]][h] <= t)
      <4>1. SUFFICES ASSUME enteredAt[Leader[h]][h] <= t
                     PROVE  FALSE
        OBVIOUS
      <4>2. EnteredBy(Leader[h], h, t)
        BY <2>5, <4>1 DEF EnteredBy
      <4>3. QED
        BY <1>17, <4>2
    <3>2. QED
      BY <2>6, <3>1
  <2>8. GST < enteredAt[Leader[h]][h]
    BY <1>3, <1>15, <2>6, <2>7
  <2>9. \A m \in sent :
          (/\ m.type = "propose"
           /\ m.sender = Leader[h]
           /\ m.h = h
           /\ sentTime[m] = enteredAt[Leader[h]][h]) =>
            tx \in Range(Linearize(m.chain))
    BY <2>7 DEF PropTx3
  <2>10. QED
    BY ConfirmBy, <1>7, <1>10, <1>13, <1>14, <2>4, <2>8, <2>9
<1>18. QED
  BY <1>16, <1>17

THEOREM Theorem3Holds ==
  ASSUME NEW t \in Nat, NEW tx \in Tx
  PROVE  PSSpec => Theorem3Optimistic(t, tx)
<1>1. SUFFICES ASSUME Faulty = {}, GST < t
               PROVE  PSSpec /\ [](PendingBy(t, tx)) => [](Theorem3Conclusion(t, tx))
  BY DEF Theorem3Optimistic
<1>2. PSSpec /\ [](PendingBy(t, tx)) => []PropTx3(t, tx)
  BY PropTx3Inv
<1>3. ASSUME CoreInv, L4Core, L5aCore, L5bCore, PropTx3(t, tx)
      PROVE  Theorem3Conclusion(t, tx)
  BY <1>1, <1>3, Theorem3State
<1>4. QED
  BY <1>2, <1>3, CoreInvariant, L4CoreInv, L5aCoreInv, L5bCoreInv, PTL

=============================================================================
\* Modification History
\* Created Dec 18 2026 by hvanz (Hernán Vanzetto)
