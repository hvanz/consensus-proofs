-------------------------- MODULE SimplexAsyncQuorum --------------------------
(***************************************************************************)
(* Two quorums have an honest process in common (design, Section 5.1;      *)
(* Lean file Safety/Quorum.lean). The proof counts the processes. A        *)
(* quorum Q has 3|Q| >= 2n, and the faulty processes are fewer than n/3.   *)
(* So the honest part of Q has more than the half of the honest processes. *)
(***************************************************************************)
EXTENDS SimplexAsync, FiniteSetTheorems, TLAPS

\* This lemma holds the arithmetic of the proof below, with no subtraction.
\* The names n and f are the number of processes and the number of faulty
\* processes. The names q1 and q2 are the sizes of the quorums. The names c1
\* and c2 are the numbers of faulty processes in the quorums. The names a1
\* and a2 are the sizes of the honest parts of the quorums, and h is the
\* number of honest processes.
LEMMA QuorumCounting ==
  ASSUME NEW n \in Nat, NEW f \in Nat, NEW q1 \in Nat, NEW q2 \in Nat,
         NEW c1 \in Nat, NEW c2 \in Nat, NEW a1 \in Nat, NEW a2 \in Nat, NEW h \in Nat,
         a1 + c1 = q1, a2 + c2 = q2, h + f = n,
         3 * f < n, 2 * n <= 3 * q1, 2 * n <= 3 * q2, c1 <= f, c2 <= f
  PROVE  a1 + a2 > h
BY SMT

\* The size of the part of Q outside Faulty, plus the size of the part of Q
\* in Faulty, is the size of Q.
LEMMA QuorumHonestPart ==
  ASSUME NEW Q, Q \subseteq Processes
  PROVE  /\ IsFiniteSet(Q \ Faulty)
         /\ Cardinality(Q \ Faulty) \in Nat
         /\ Cardinality(Q \cap Faulty) \in Nat
         /\ Cardinality(Q \ Faulty) + Cardinality(Q \cap Faulty) = Cardinality(Q)
         /\ Cardinality(Q \cap Faulty) <= Cardinality(Faulty)
<1>1. IsFiniteSet(Processes) /\ Faulty \subseteq Processes
  BY ConfigAssumption
<1>2. IsFiniteSet(Q) /\ IsFiniteSet(Faulty)
  BY <1>1, FS_Subset
<1>3. IsFiniteSet(Q \cap Faulty) /\ Cardinality(Q \cap Faulty) <= Cardinality(Faulty)
  BY <1>2, FS_Intersection
<1>4. IsFiniteSet(Q \ Faulty) /\ Cardinality(Q \ Faulty) = Cardinality(Q) - Cardinality(Q \cap Faulty)
  BY <1>2, FS_Difference
<1>5. /\ Cardinality(Q) \in Nat
      /\ Cardinality(Q \ Faulty) \in Nat
      /\ Cardinality(Q \cap Faulty) \in Nat
  BY <1>2, <1>3, <1>4, FS_CardinalityType
<1>6. Cardinality(Q \ Faulty) + Cardinality(Q \cap Faulty) = Cardinality(Q)
  BY <1>4, <1>5, SMT
<1>7. QED
  BY <1>3, <1>4, <1>5, <1>6

\* Two quorums have an honest process in common.
LEMMA QuorumIntersection ==
  ASSUME NEW Q1, NEW Q2, IsQuorum(Q1), IsQuorum(Q2)
  PROVE  \E r \in Honest : r \in Q1 /\ r \in Q2
<1>1. /\ IsFiniteSet(Processes)
      /\ Faulty \subseteq Processes
      /\ 3 * Cardinality(Faulty) < Cardinality(Processes)
  BY ConfigAssumption
<1>2. Q1 \subseteq Processes /\ Q2 \subseteq Processes
  BY DEF IsQuorum
<1>3. /\ IsFiniteSet(Honest)
      /\ Cardinality(Honest) \in Nat
      /\ Cardinality(Honest) + Cardinality(Faulty) = Cardinality(Processes)
  BY <1>1, QuorumHonestPart DEF Honest
<1>4. Cardinality(Processes) \in Nat /\ Cardinality(Faulty) \in Nat
  BY <1>1, FS_Subset, FS_CardinalityType
<1>5. Cardinality(Q1) \in Nat /\ Cardinality(Q2) \in Nat
  BY <1>1, <1>2, FS_Subset, FS_CardinalityType
<1>6. Cardinality(Q1 \ Faulty) + Cardinality(Q2 \ Faulty) > Cardinality(Honest)
  BY <1>1, <1>2, <1>3, <1>4, <1>5, QuorumHonestPart, QuorumCounting DEF IsQuorum
<1>7. (Q1 \ Faulty) \cap (Q2 \ Faulty) # {}
  BY <1>2, <1>3, <1>6, FS_MajoritiesIntersect DEF Honest
<1>8. QED
  BY <1>2, <1>7 DEF Honest

=============================================================================
\* Modification History
\* Created Dec 18 2026 by hvanz (Hernán Vanzetto)
