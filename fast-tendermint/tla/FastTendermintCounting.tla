-------------------- MODULE FastTendermintCounting --------------------
(***************************************************************************)
(* Counting facts about sets of processes. No lemma here reads a state     *)
(* variable. The only hypotheses are the ASSUMEs of                        *)
(* FastTendermint.                                                         *)
(***************************************************************************)
EXTENDS FastTendermint, FiniteSetTheorems, TLAPS

LEMMA ProcessesFacts ==
  /\ IsFiniteSet(Processes)
  /\ IsFiniteSet(Faulty)
  /\ IsFiniteSet(Correct)
  /\ n \in Nat
  /\ f \in Nat
  /\ Cardinality(Faulty) \in Nat
  /\ Cardinality(Faulty) <= f
  /\ Cardinality(Correct) \in Nat
  /\ Cardinality(Correct) = n - Cardinality(Faulty)
  /\ n >= 5 * f + 1
<1>1. IsFiniteSet(Processes) /\ IsFiniteSet(Faulty)
  BY ProcessesFinite, FaultyType, FS_Subset
<1>2. IsFiniteSet(Correct)
  BY <1>1, FS_Difference DEF Correct
<1>3. n \in Nat /\ Cardinality(Faulty) \in Nat /\ Cardinality(Correct) \in Nat
  BY <1>1, <1>2, FS_CardinalityType DEF n
<1>4. Cardinality(Correct) = n - Cardinality(Faulty)
  <2>1. Processes \cap Faulty = Faulty
    BY FaultyType
  <2>2. QED
    BY <1>1, <2>1, FS_Difference DEF Correct, n
<1>5. f \in Nat /\ Cardinality(Faulty) <= f
  BY FaultBound
<1>6. n >= 5 * f + 1
  BY <1>3, <1>5, Resilience
<1>7. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6

LEMMA SubsetOfProcesses ==
  ASSUME NEW S \in SUBSET Processes
  PROVE  /\ IsFiniteSet(S)
         /\ Cardinality(S) \in Nat
         /\ Cardinality(S) <= n
  BY ProcessesFacts, FS_Subset, FS_CardinalityType DEF n

\* A set of processes has at most Cardinality(Faulty) members outside Correct.
LEMMA CorrectShare ==
  ASSUME NEW S \in SUBSET Processes
  PROVE  Cardinality(S \cap Correct) >= Cardinality(S) - Cardinality(Faulty)
<1>1. S = (S \cap Correct) \cup (S \cap Faulty)
  BY FaultyType DEF Correct
<1>2. /\ IsFiniteSet(S \cap Correct) /\ IsFiniteSet(S \cap Faulty)
      /\ Cardinality(S \cap Correct) \in Nat /\ Cardinality(S \cap Faulty) \in Nat
      /\ Cardinality((S \cap Correct) \cap (S \cap Faulty)) \in Nat
  BY SubsetOfProcesses, FaultyType DEF Correct
<1>3. Cardinality(S) <= Cardinality(S \cap Correct) + Cardinality(S \cap Faulty)
  BY <1>1, <1>2, FS_Union
<1>4. Cardinality(S \cap Faulty) <= Cardinality(Faulty)
  BY ProcessesFacts, FS_Subset
<1>5. QED
  BY <1>2, <1>3, <1>4, ProcessesFacts, SubsetOfProcesses

\* Two disjoint sets of correct processes, one of them of size n - f - phi.
LEMMA FewLeft ==
  ASSUME NEW A \in SUBSET Correct, NEW B \in SUBSET Correct, A \cap B = {},
         Cardinality(B) >= n - f - Cardinality(Faulty)
  PROVE  Cardinality(A) <= f
<1>1. /\ IsFiniteSet(A) /\ IsFiniteSet(B)
      /\ Cardinality(A) \in Nat /\ Cardinality(B) \in Nat
  BY ProcessesFacts, FS_Subset, FS_CardinalityType
<1>2. Cardinality(A \cup B) = Cardinality(A) + Cardinality(B)
  BY <1>1, FS_Union, FS_EmptySet
<1>3. Cardinality(A \cup B) <= Cardinality(Correct)
  BY ProcessesFacts, FS_Subset
<1>4. QED
  BY <1>1, <1>2, <1>3, ProcessesFacts

LEMMA SmallHasCorrect ==
  ASSUME NEW S \in SUBSET Processes, Cardinality(S) >= 2 * f + 1
  PROVE  Cardinality(S \cap Correct) >= f + 1
  BY CorrectShare, ProcessesFacts, SubsetOfProcesses

LEMMA LargeHasCorrect ==
  ASSUME NEW S \in SUBSET Processes, Cardinality(S) >= n - f
  PROVE  Cardinality(S \cap Correct) >= n - f - Cardinality(Faulty)
  BY CorrectShare, ProcessesFacts, SubsetOfProcesses

\* Lemma 1 of the paper: any two sets of n - f and 2f + 1 processes share at
\* least one correct process. It follows from ASSUME Resilience, and it is
\* not an assumption of its own.
LEMMA Lemma1 ==
  ASSUME NEW A \in SUBSET Processes, NEW B \in SUBSET Processes,
         Cardinality(A) >= n - f, Cardinality(B) >= 2 * f + 1
  PROVE  A \cap B \cap Correct # {}
<1>1. /\ IsFiniteSet(A) /\ IsFiniteSet(B)
      /\ Cardinality(A) \in Nat /\ Cardinality(B) \in Nat
      /\ Cardinality(A \cap B) \in Nat /\ Cardinality(A \cup B) \in Nat
      /\ Cardinality(A \cup B) <= n
  BY SubsetOfProcesses
<1>2. Cardinality(A \cup B) = Cardinality(A) + Cardinality(B) - Cardinality(A \cap B)
  BY <1>1, FS_Union
<1>3. Cardinality(A \cap B) >= f + 1
  BY <1>1, <1>2, ProcessesFacts
<1>4. Cardinality((A \cap B) \cap Correct) >= 1
  <2>1. Cardinality((A \cap B) \cap Correct) >= Cardinality(A \cap B) - Cardinality(Faulty)
    BY CorrectShare
  <2>2. Cardinality((A \cap B) \cap Correct) \in Nat
    <3>1. (A \cap B) \cap Correct \in SUBSET Processes
      OBVIOUS
    <3>2. QED
      BY <3>1, SubsetOfProcesses
  <2>3. QED
    BY <1>1, <1>3, <2>1, <2>2, ProcessesFacts
<1>5. QED
  <2>1. IsFiniteSet((A \cap B) \cap Correct)
    BY SubsetOfProcesses
  <2>2. QED
    BY <1>4, <2>1, FS_EmptySet

LEMMA LargeIsSmall == n - f >= 2 * f + 1
  BY ProcessesFacts

\* n - f senders split into senders of v and the others. At most f of the
\* others are correct, so at least 2f + 1 are senders of v.
LEMMA SplitCount ==
  ASSUME NEW All \in SUBSET Processes, NEW Yes \in SUBSET Processes,
         NEW No \in SUBSET Processes,
         All \subseteq Yes \cup No,
         Cardinality(All) >= n - f,
         Cardinality(No \cap Correct) <= f
  PROVE  Cardinality(Yes) >= 2 * f + 1
<1>1. Cardinality(No) <= 2 * f
  <2>1. Cardinality(No \cap Correct) >= Cardinality(No) - Cardinality(Faulty)
    BY CorrectShare
  <2>2. QED
    BY <2>1, ProcessesFacts, SubsetOfProcesses, FS_Subset
<1>2. Cardinality(All) <= Cardinality(Yes) + Cardinality(No)
  <2>1. /\ IsFiniteSet(Yes) /\ IsFiniteSet(No)
        /\ Cardinality(Yes \cap No) \in Nat
    BY SubsetOfProcesses
  <2>2. Cardinality(Yes \cup No) <= Cardinality(Yes) + Cardinality(No)
    BY <2>1, FS_Union, SubsetOfProcesses
  <2>3. Cardinality(All) <= Cardinality(Yes \cup No)
    BY <2>1, FS_Union, FS_Subset
  <2>4. QED
    BY <2>2, <2>3, SubsetOfProcesses, <2>1, FS_Union
<1>3. QED
  BY <1>1, <1>2, ProcessesFacts, SubsetOfProcesses

\* The two frame cases of the inductive step of EscapeInv.
LEMMA FrameMono ==
  ASSUME NEW T \in SUBSET Correct, NEW B \in SUBSET Correct,
         NEW T2 \in SUBSET Correct, NEW B2 \in SUBSET Correct,
         T = {} \/ Cardinality(T \cup B) <= f,
         T2 \subseteq T, B2 \subseteq B
  PROVE  T2 = {} \/ Cardinality(T2 \cup B2) <= f
<1>1. CASE T = {}
  BY <1>1
<1>2. CASE T # {}
  <2>1. Cardinality(T \cup B) <= f
    BY <1>2
  <2>2. Cardinality(T2 \cup B2) <= Cardinality(T \cup B)
    BY ProcessesFacts, FS_Subset
  <2>3. QED
    BY <2>1, <2>2, ProcessesFacts, FS_Subset, FS_CardinalityType
<1>3. QED
  BY <1>1, <1>2

LEMMA FrameSkip ==
  ASSUME NEW T \in SUBSET Correct, NEW B \in SUBSET Correct,
         NEW T2 \in SUBSET Correct, NEW B2 \in SUBSET Correct, NEW p,
         T = {} \/ Cardinality(T \cup B) <= f,
         T2 \subseteq T \cup {p}, B2 \subseteq B, p \in B, Cardinality(B) <= f
  PROVE  T2 = {} \/ Cardinality(T2 \cup B2) <= f
<1>1. CASE T = {}
  <2>1. T2 \cup B2 \subseteq B
    BY <1>1
  <2>2. Cardinality(T2 \cup B2) <= Cardinality(B)
    BY <2>1, ProcessesFacts, FS_Subset
  <2>3. QED
    BY <2>2, ProcessesFacts, FS_Subset, FS_CardinalityType
<1>2. CASE T # {}
  <2>1. T2 \cup B2 \subseteq T \cup B
    OBVIOUS
  <2>2. Cardinality(T2 \cup B2) <= Cardinality(T \cup B)
    BY <2>1, ProcessesFacts, FS_Subset
  <2>3. QED
    BY <1>2, <2>2, ProcessesFacts, FS_Subset, FS_CardinalityType
<1>3. QED
  BY <1>1, <1>2
=============================================================================
