-------------------- MODULE SimplexPartialSyncLivenessTheorem4a ---------------------
(***************************************************************************)
(* Theorem 4a of the paper on PartialSync (design, Section 5.2; Lean file  *)
(* Liveness/Theorems.lean). Let GST < t. Let tx be pending at each honest  *)
(* process by time t. Let h be the highest iteration that an honest        *)
(* process entered by t. If one of the leaders of h + 1, ..., h + k is     *)
(* honest, then by time t + 4 Delta + k (3 TimerDelta + Delta) each honest *)
(* process has an output that contains tx.                                 *)
(*                                                                         *)
(* The proof reads a state with the time bound before now. By Lemma 4,     *)
(* each honest process entered h by t + Delta. By Lemma 6 applied j times, *)
(* each honest process entered h + j by t + Delta + j (3 TimerDelta +      *)
(* Delta). Let the leader of h + j be honest. It entered h + j after t,    *)
(* because h is the highest iteration entered by t. So its proposal has tx *)
(* (PropTx3). Then ConfirmBy gives the output.                             *)
(* As in the paper, the statement has no hypothesis 1 <= k. The            *)
(* hypothesis that a leader of h + 1, ..., h + k is honest implies it.     *)
(***************************************************************************)
EXTENDS SimplexPartialSyncLivenessConfirm, SimplexPartialSyncLivenessPropTx

\* The product of two numbers is a number.
LEMMA MulNat ==
  ASSUME NEW j \in Nat, NEW W \in Nat
  PROVE  j * W \in Nat
BY SMT

\* A product with a number is monotone in the other factor.
LEMMA MulMono ==
  ASSUME NEW j \in Nat, NEW k \in Nat, NEW W \in Nat, j <= k
  PROVE  j * W <= k * W
BY SMT

\* Theorem 4a in one state, where the invariants and the time bounds of the
\* lemmas hold.
LEMMA Theorem4aState ==
  ASSUME CoreInv, L4Core, L5bCore, L6Core,
         NEW t \in Nat, NEW tx, NEW k \in Nat,
         GST < t, PropTx3(t, tx)
  PROVE  Theorem4aConclusion(t, tx, k)
<1>1. /\ TypeOK
      /\ TimeInv
  BY DEF CoreInv, LiveInv, LiveAsyncInv
<1>2. /\ now \in Nat
      /\ Delta \in Nat
      /\ GST \in Nat
      /\ TimerDelta \in Nat
  BY <1>1, TimingAssumption DEF TimeInv
<1>3. 3 * TimerDelta + Delta \in Nat
  BY <1>2
<1>4. k * (3 * TimerDelta + Delta) \in Nat
  BY <1>3, MulNat
\* Let h be the highest iteration that an honest process entered by t.
<1>5. SUFFICES ASSUME NEW h \in Nat, h = HighestBy(t),
                      \E i \in (h + 1)..(h + k) : Leader[i] \in Honest,
                      t + 4 * Delta + k * (3 * TimerDelta + Delta) < now
               PROVE  AllOutput(tx)
  <2>1. HighestBy(t) \in Nat
    BY HighestFacts
  <2>2. QED
    BY <2>1 DEF Theorem4aConclusion, HighestBy
<1>6. /\ \E p \in Honest : EnteredBy(p, h, t)
      /\ \A p \in Honest : \A g : EnteredBy(p, g, t) => g <= h
  BY <1>5, HighestFacts
<1>7. PICK p0 \in Honest : EnteredBy(p0, h, t)
  BY <1>6
\* By Lemma 4, each honest process entered h by t + Delta.
<1>8. /\ t + Delta \in Nat
      /\ GST <= t + Delta
      /\ Max(GST, t + Delta) = t + Delta
  BY <1>2, TimingAssumption DEF Max
<1>9. t + Delta < now
  BY <1>2, <1>4, <1>5
<1>10. \A q \in Honest : EnteredBy(q, h, t + Delta)
  <2>1. p0 \in Processes
    BY <1>7 DEF Honest
  <2>2. Max(GST, t + Delta) < now
    BY <1>8, <1>9
  <2>3. \A q \in Honest : EnteredBy(q, h, Max(GST, t + Delta))
    BY <1>5, <1>7, <2>1, <2>2 DEF L4Core
  <2>4. QED
    BY <1>8, <2>3
\* Let i = h + j be the iteration of the honest leader.
<1>11. PICK i \in (h + 1)..(h + k) : Leader[i] \in Honest
  BY <1>5
<1>12. /\ i \in Nat
       /\ h + 1 <= i
       /\ i <= h + k
  BY <1>5, <1>11
<1>13. PICK j \in Nat : i = h + j
  <2>1. i - h \in Nat /\ i = h + (i - h)
    BY <1>5, <1>12
  <2>2. QED
    BY <2>1
<1>14. /\ 1 <= j
       /\ j <= k
  BY <1>5, <1>12, <1>13
<1>15. /\ j * (3 * TimerDelta + Delta) \in Nat
       /\ j * (3 * TimerDelta + Delta) <= k * (3 * TimerDelta + Delta)
  BY <1>3, <1>14, MulNat, MulMono
\* By Lemma 6 applied j times, each honest process entered i by B.
<1>16. PICK B \in Nat : B = t + Delta + j * (3 * TimerDelta + Delta)
  <2>1. t + Delta + j * (3 * TimerDelta + Delta) \in Nat
    BY <1>2, <1>15
  <2>2. QED
    BY <2>1
<1>17. B + 3 * Delta < now
  BY <1>2, <1>5, <1>15, <1>16
<1>18. \A q \in Honest : EnteredBy(q, i, B)
  <2>1. t + Delta + j * (3 * TimerDelta + Delta) < now
    BY <1>2, <1>16, <1>17
  <2>2. \A q \in Honest :
          EnteredBy(q, h + j, t + Delta + j * (3 * TimerDelta + Delta))
    BY <1>2, <1>5, <1>8, <1>10, <2>1, L6Chain
  <2>3. QED
    BY <1>13, <1>16, <2>2
\* The leader L of i entered i after t, because h is the highest iteration
\* that an honest process entered by t.
<1>19. PICK L \in Honest : L = Leader[i]
  BY <1>11
<1>20. L \in Processes
  BY <1>19 DEF Honest
<1>21. /\ i \in DOMAIN enteredAt[L]
       /\ enteredAt[L][i] \in Nat
       /\ enteredAt[L][i] <= B
  <2>1. EnteredBy(L, i, B)
    BY <1>18, <1>19
  <2>2. QED
    BY <1>1, <1>20, <2>1, EntryFacts DEF EnteredBy
<1>22. t < enteredAt[L][i]
  <2>1. SUFFICES ASSUME enteredAt[L][i] <= t
                 PROVE  FALSE
    BY <1>21
  <2>2. EnteredBy(L, i, t)
    BY <1>21, <2>1 DEF EnteredBy
  <2>3. i <= h
    BY <1>6, <1>19, <2>2
  <2>4. QED
    BY <1>5, <1>12, <2>3
<1>23. GST < enteredAt[Leader[i]][i]
  <2>1. GST < enteredAt[L][i]
    BY <1>2, <1>21, <1>22
  <2>2. QED
    BY <1>19, <2>1
\* Each proposal that the leader sent at its entry time was sent after t.
<1>24. \A m \in sent :
         (/\ m.type = "propose"
          /\ m.sender = Leader[i]
          /\ m.h = i
          /\ sentTime[m] = enteredAt[Leader[i]][i]) =>
           tx \in Range(Linearize(m.chain))
  <2>1. SUFFICES ASSUME NEW m \in sent,
                        m.type = "propose",
                        m.sender = Leader[i],
                        m.h = i,
                        sentTime[m] = enteredAt[Leader[i]][i]
                 PROVE  tx \in Range(Linearize(m.chain))
    OBVIOUS
  <2>2. t < sentTime[m]
    BY <1>19, <1>22, <2>1
  <2>3. QED
    BY <2>1, <2>2 DEF PropTx3
<1>25. QED
  BY <1>11, <1>12, <1>16, <1>17, <1>18, <1>23, <1>24, ConfirmBy

THEOREM Theorem4aHolds ==
  ASSUME NEW t \in Nat, NEW tx \in Tx, NEW k \in Nat
  PROVE  PSSpec => Theorem4aWorstCase(t, tx, k)
<1>1. SUFFICES ASSUME GST < t
               PROVE  PSSpec /\ [](PendingBy(t, tx)) => [](Theorem4aConclusion(t, tx, k))
  BY DEF Theorem4aWorstCase
<1>2. PSSpec /\ [](PendingBy(t, tx)) => []PropTx3(t, tx)
  BY PropTx3Inv
<1>3. ASSUME CoreInv, L4Core, L5bCore, L6Core, PropTx3(t, tx)
      PROVE  Theorem4aConclusion(t, tx, k)
  BY <1>1, <1>3, Theorem4aState
<1>4. QED
  BY <1>2, <1>3, CoreInvariant, L4CoreInv, L5bCoreInv, L6CoreInv, PTL

=============================================================================
\* Modification History
\* Created Dec 18 2026 by hvanz (Hernán Vanzetto)
