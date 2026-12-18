--------------------- MODULE SimplexPartialSyncLivenessTheorem5 ---------------------
(***************************************************************************)
(* Theorem 5 of the paper for one schedule, on PartialSync (design,        *)
(* Section 5.2; Lean file Liveness/Theorems.lean). Fix an iteration v.     *)
(* Let tx be pending at each honest process that is in iteration v or      *)
(* later. Let no honest process enter v before GST. Let each honest        *)
(* process enter v by time tv. Let the leader of v + X be honest. Then by  *)
(* time tv + 3 Delta + X (3 TimerDelta + Delta) each honest process has an *)
(* output that contains tx.                                                *)
(*                                                                         *)
(* The proof reads a state with the time bound before now. By the second   *)
(* and third hypotheses, GST <= tv. By Lemma 6 applied X times, each       *)
(* honest process entered v + X by tv + X (3 TimerDelta + Delta). The      *)
(* entry times do not decrease, so no honest process entered v + X before  *)
(* GST. The proposal of the leader of v + X is for an iteration v or       *)
(* later, so it has tx (PropTx5). Then ConfirmBy gives the output. The     *)
(* proof does not use that the X leaders before the leader of v + X are    *)
(* faulty.                                                                 *)
(***************************************************************************)
EXTENDS SimplexPartialSyncLivenessConfirm, SimplexPartialSyncLivenessPropTx

\* This lemma has the arithmetic of Theorem5State. The number c stands for the
\* product X * (3 * TimerDelta + Delta).
LEMMA T5Arith ==
  ASSUME NEW a \in Nat, NEW b \in Nat, NEW c \in Nat, NEW n \in Nat,
         a + 3 * b + c < n
  PROVE  /\ a < n
         /\ a + c < n
         /\ a + c \in Nat
         /\ a + c + 3 * b < n
OBVIOUS

\* Theorem 5 for one schedule in one state, where the invariants and the time
\* bounds of the lemmas hold.
LEMMA Theorem5State ==
  ASSUME CoreInv, L4Core, L5bCore, L6Core,
         NEW v \in Nat, NEW X \in Nat, NEW tv \in Nat, NEW tx,
         Leader[v + X] \in Honest,
         Theorem5AfterGST(v), Theorem5Entered(v, tv), PropTx5(v, tx)
  PROVE  Theorem5Conclusion(v, X, tv, tx)
<1>1. SUFFICES ASSUME tv + 3 * Delta + X * (3 * TimerDelta + Delta) < now
               PROVE  AllOutput(tx)
  BY DEF Theorem5Conclusion
<1>2. /\ TypeOK
      /\ TimeInv
  BY DEF CoreInv, LiveInv, LiveAsyncInv
<1>3. now \in Nat
  BY <1>2 DEF TimeInv
<1>4. X * (3 * TimerDelta + Delta) \in Nat
  BY TimingAssumption
<1>5. v + X \in Nat
  OBVIOUS
\* The time bound gives tv < now. It also gives the bounds that Lemma 6 and
\* ConfirmBy need. Z3 times out on these facts because of the product. So
\* Zenon instantiates T5Arith.
<1>6. /\ tv < now
      /\ tv + X * (3 * TimerDelta + Delta) < now
      /\ tv + X * (3 * TimerDelta + Delta) \in Nat
      /\ tv + X * (3 * TimerDelta + Delta) + 3 * Delta < now
  BY Zenon, <1>1, <1>3, <1>4, T5Arith, TimingAssumption
\* Each honest process entered v by tv.
<1>7. \A p \in Honest : EnteredBy(p, v, tv)
  BY <1>6 DEF Theorem5Entered
\* An honest process p0 entered v by tv, and not before GST. Then GST <= tv.
<1>8. PICK p0 \in Honest : TRUE
  BY HonestNonempty
<1>9. GST <= tv
  <2>1. v \in DOMAIN enteredAt[p0] /\ enteredAt[p0][v] <= tv
    BY <1>7, <1>8 DEF EnteredBy
  <2>2. GST <= enteredAt[p0][v]
    BY <1>8, <2>1 DEF Theorem5AfterGST
  <2>3. p0 \in Processes
    BY <1>8 DEF Honest
  <2>4. enteredAt[p0][v] \in Nat
    BY <1>2, <2>1, <2>3, EntryFacts
  <2>5. QED
    BY <2>1, <2>2, <2>4, TimingAssumption
\* Lemma 6 applied X times shows that each honest process entered v + X by
\* this time.
<1>10. \A q \in Honest : EnteredBy(q, v + X, tv + X * (3 * TimerDelta + Delta))
  BY Zenon, <1>3, <1>6, <1>7, <1>9, L6Chain
\* The entry times do not decrease. Then no honest process entered v + X
\* before GST.
<1>11. \A q \in Honest : GST <= enteredAt[q][v + X]
  <2>1. SUFFICES ASSUME NEW q \in Honest
                 PROVE  GST <= enteredAt[q][v + X]
    OBVIOUS
  <2>2. q \in Processes
    BY <2>1 DEF Honest
  <2>3. v \in DOMAIN enteredAt[q] /\ v + X \in DOMAIN enteredAt[q]
    BY <1>7, <1>10, <2>1 DEF EnteredBy
  <2>4. /\ \A h \in DOMAIN enteredAt[q] : enteredAt[q][h] \in Nat
        /\ \A h, h2 \in DOMAIN enteredAt[q] :
             h <= h2 => enteredAt[q][h] <= enteredAt[q][h2]
    BY <1>2, <2>2, EntryFacts
  <2>5. /\ enteredAt[q][v] \in Nat
        /\ enteredAt[q][v + X] \in Nat
    BY <2>3, <2>4
  <2>6. GST <= enteredAt[q][v]
    BY <2>1, <2>3 DEF Theorem5AfterGST
  <2>7. v <= v + X
    OBVIOUS
  <2>8. enteredAt[q][v] <= enteredAt[q][v + X]
    BY <2>3, <2>4, <2>7
  <2>9. QED
    BY <2>5, <2>6, <2>8, TimingAssumption
<1>12. \/ GST < enteredAt[Leader[v + X]][v + X]
       \/ \A q \in Honest : GST <= enteredAt[q][v + X]
  BY <1>11
\* The proposal of the leader of v + X is for an iteration v or later.
<1>13. \A m \in sent :
         (/\ m.type = "propose"
          /\ m.sender = Leader[v + X]
          /\ m.h = v + X
          /\ sentTime[m] = enteredAt[Leader[v + X]][v + X]) =>
           tx \in Range(Linearize(m.chain))
  <2>1. SUFFICES ASSUME NEW m \in sent,
                        /\ m.type = "propose"
                        /\ m.sender = Leader[v + X]
                        /\ m.h = v + X
                        /\ sentTime[m] = enteredAt[Leader[v + X]][v + X]
                 PROVE  tx \in Range(Linearize(m.chain))
    OBVIOUS
  <2>2. v <= m.h
    BY <1>5, <2>1
  <2>3. QED
    BY <2>1, <2>2 DEF PropTx5
\* The lemma ConfirmBy gives the output.
<1>14. QED
  BY Zenon, <1>5, <1>6, <1>10, <1>12, <1>13, ConfirmBy

THEOREM Theorem5Holds ==
  ASSUME NEW v \in Nat, NEW X \in Nat, NEW tv \in Nat, NEW tx \in Tx
  PROVE  PSSpec => Theorem5OneSchedule(v, X, tv, tx)
<1>1. SUFFICES ASSUME Theorem5Schedule(v, X)
               PROVE  PSSpec /\ [](Theorem5Pending(v, tx) /\ Theorem5AfterGST(v) /\ Theorem5Entered(v, tv))
                        => [](Theorem5Conclusion(v, X, tv, tx))
  BY DEF Theorem5OneSchedule
<1>2. Leader[v + X] \in Honest
  BY <1>1 DEF Theorem5Schedule
<1>3. PSSpec /\ [](Theorem5Pending(v, tx)) => []PropTx5(v, tx)
  BY PropTx5Inv
<1>4. ASSUME CoreInv, L4Core, L5bCore, L6Core,
             Theorem5AfterGST(v), Theorem5Entered(v, tv), PropTx5(v, tx)
      PROVE  Theorem5Conclusion(v, X, tv, tx)
  BY <1>2, <1>4, Theorem5State
<1>5. QED
  BY <1>3, <1>4, CoreInvariant, L4CoreInv, L5bCoreInv, L6CoreInv, PTL

=============================================================================
\* Modification History
\* Created Dec 18 2026 by hvanz (Hernán Vanzetto)
