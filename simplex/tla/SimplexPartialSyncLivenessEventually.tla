-------------------- MODULE SimplexPartialSyncLivenessEventually --------------------
(***************************************************************************)
(* The forms of Theorems 3, 4a and 5 with the operator <> (design,         *)
(* Section 4.3; Lean file Liveness/Theorems.lean). Each form has a         *)
(* hypothesis that the clock goes past each time. Then a run that has the  *)
(* hypotheses of the time bound has a state where each honest process has  *)
(* an output that contains tx. The proofs need no fairness hypothesis. The *)
(* clock goes past the time bound, so the state with the bound before now  *)
(* exists, and there the conclusion of the theorem holds.                  *)
(***************************************************************************)
EXTENDS SimplexPartialSyncLivenessTheorem3, SimplexPartialSyncLivenessTheorem4a,
        SimplexPartialSyncLivenessTheorem5

\* The run is non-Zeno: the clock goes past each time. The clock does not
\* decrease, so this tells that it is not bounded.
NonZeno == \A s \in Nat : <>(s < now)

\* The clock goes past the time s. The proof of each theorem cites this fact
\* for the time bound of the theorem.
LEMMA NonZenoAt ==
  ASSUME NEW s \in Nat, NonZeno
  PROVE  <>(s < now)
BY DEF NonZeno

LEMMA NonZenoAtImplied ==
  ASSUME NEW s \in Nat
  PROVE  NonZeno => <>(s < now)
BY NonZenoAt

\* One of the leaders of h + 1, ..., h + k is honest, where h is the highest
\* iteration that an honest process entered by the time t.
HonestAmong(t, k) ==
  \E i \in (HighestBy(t) + 1)..(HighestBy(t) + k) : Leader[i] \in Honest

\* Theorem 3, with the operator <>.
Theorem3Eventually(t, tx) ==
  (Faulty = {} /\ GST < t /\ [](PendingBy(t, tx)) /\ NonZeno) => <>AllOutput(tx)

\* Theorem 4a, with the operator <>. The hypothesis HonestAmong is in each
\* state where t < now, and it has the same value in each such state.
Theorem4aEventually(t, tx, k) ==
  (/\ GST < t
   /\ [](PendingBy(t, tx))
   /\ [](t < now => HonestAmong(t, k))
   /\ NonZeno) => <>AllOutput(tx)

\* Theorem 5 for one schedule, with the operator <>.
Theorem5Eventually(v, X, tv, tx) ==
  (/\ Theorem5Schedule(v, X)
   /\ [](Theorem5Pending(v, tx) /\ Theorem5AfterGST(v) /\ Theorem5Entered(v, tv))
   /\ NonZeno) => <>AllOutput(tx)

\* Each proof below names the time bound s, because the proof assistant
\* instantiates NonZeno only at a constant that has the name s.

THEOREM Theorem3EventuallyHolds ==
  ASSUME NEW t \in Nat, NEW tx \in Tx
  PROVE  PSSpec => Theorem3Eventually(t, tx)
<1>1. SUFFICES ASSUME NEW s \in Nat, s = t + 5 * Delta
               PROVE  PSSpec => Theorem3Eventually(t, tx)
  BY TimingAssumption
<1>2. NonZeno => <>(s < now)
  BY NonZenoAtImplied
<1>3. Theorem3Conclusion(t, tx) <=> (s < now => AllOutput(tx))
  BY <1>1 DEF Theorem3Conclusion
<1>4. [](Theorem3Conclusion(t, tx) <=> (s < now => AllOutput(tx)))
  BY <1>3, PTL
<1>5. PSSpec => Theorem3Optimistic(t, tx)
  BY Theorem3Holds
<1>6. QED
  BY <1>2, <1>4, <1>5, PTL DEF Theorem3Eventually, Theorem3Optimistic

THEOREM Theorem4aEventuallyHolds ==
  ASSUME NEW t \in Nat, NEW tx \in Tx, NEW k \in Nat
  PROVE  PSSpec => Theorem4aEventually(t, tx, k)
<1>1. SUFFICES ASSUME NEW s \in Nat, s = t + 4 * Delta + k * (3 * TimerDelta + Delta)
               PROVE  PSSpec => Theorem4aEventually(t, tx, k)
  <2>1. k * (3 * TimerDelta + Delta) \in Nat
    BY TimingAssumption
  <2>2. QED
    BY <2>1, TimingAssumption
<1>2. NonZeno => <>(s < now)
  BY NonZenoAtImplied
<1>3. t <= s
  <2>1. k * (3 * TimerDelta + Delta) \in Nat
    BY TimingAssumption
  <2>2. QED
    BY <1>1, <2>1, TimingAssumption
<1>4. Theorem4aConclusion(t, tx, k) <=> ((HonestAmong(t, k) /\ s < now) => AllOutput(tx))
  BY <1>1 DEF Theorem4aConclusion, HonestAmong, HighestBy
<1>5. [](Theorem4aConclusion(t, tx, k) <=> ((HonestAmong(t, k) /\ s < now) => AllOutput(tx)))
  BY <1>4, PTL
<1>6. TimeInv => (s < now => t < now)
  BY <1>3 DEF TimeInv
<1>7. [](TimeInv => (s < now => t < now))
  BY <1>6, PTL
<1>8. PSSpec => Theorem4aWorstCase(t, tx, k)
  BY Theorem4aHolds
<1>9. QED
  BY <1>2, <1>5, <1>7, <1>8, TimeInvariant, PTL DEF Theorem4aEventually, Theorem4aWorstCase

THEOREM Theorem5EventuallyHolds ==
  ASSUME NEW v \in Nat, NEW X \in Nat, NEW tv \in Nat, NEW tx \in Tx
  PROVE  PSSpec => Theorem5Eventually(v, X, tv, tx)
<1>1. SUFFICES ASSUME NEW s \in Nat, s = tv + 3 * Delta + X * (3 * TimerDelta + Delta)
               PROVE  PSSpec => Theorem5Eventually(v, X, tv, tx)
  <2>1. X * (3 * TimerDelta + Delta) \in Nat
    BY TimingAssumption
  <2>2. QED
    BY <2>1, TimingAssumption
<1>2. NonZeno => <>(s < now)
  BY NonZenoAtImplied
<1>3. Theorem5Conclusion(v, X, tv, tx) <=> (s < now => AllOutput(tx))
  BY <1>1 DEF Theorem5Conclusion
<1>4. [](Theorem5Conclusion(v, X, tv, tx) <=> (s < now => AllOutput(tx)))
  BY <1>3, PTL
<1>5. PSSpec => Theorem5OneSchedule(v, X, tv, tx)
  BY Theorem5Holds
<1>6. QED
  BY <1>2, <1>4, <1>5, PTL DEF Theorem5Eventually, Theorem5OneSchedule

=============================================================================
\* Modification History
\* Created Dec 18 2026 by hvanz (Hernán Vanzetto)
