---------------------- MODULE SimplexPartialSyncLivenessLemma4 ----------------------
(***************************************************************************)
(* Lemma 4 of the paper on PartialSync (design, Section 5.2; Lean file     *)
(* Liveness/Lemma4.lean).                                                  *)
(*                                                                         *)
(* If p entered h by time t, then each honest process entered h by time    *)
(* max(GST, t + Delta). The proof follows the paper. When p entered h, it  *)
(* multicast a forwarded chain of length h. The deadline of this message   *)
(* is at most max(GST, t + Delta). By then, each honest process has the    *)
(* message and a notarized chain of length h. The guard of Tick says that  *)
(* no honest process can do a step, so each honest process is in           *)
(* iteration h or later.                                                   *)
(*                                                                         *)
(* L4Core is the general form of the lemma. It holds for each h and each   *)
(* t, and it is the form that the other proofs cite.                       *)
(***************************************************************************)
EXTENDS SimplexPartialSyncLivenessBase

L4Core ==
  \A h \in Nat : \A t \in Nat : \A p \in Processes :
    (EnteredBy(p, h, t) /\ Max(GST, t + Delta) < now) =>
      \A q \in Honest : EnteredBy(q, h, Max(GST, t + Delta))

\* The step of the induction. T is the bound max(GST, t + Delta).
LEMMA L4Step ==
  ASSUME CoreInv, L4Core, [PSNext]_psVars,
         NEW h \in Nat, NEW t \in Nat, NEW p \in Processes,
         NEW T \in Nat, T = Max(GST, t + Delta),
         EnteredBy(p, h, t)', T < now',
         NEW q \in Honest
  PROVE  EnteredBy(q, h, T)'
<1>1. /\ TypeOK
      /\ TimeInv
      /\ EntryInv
      /\ NotarizedSent
      /\ ViewClosed
      /\ EntryOne
  BY DEF CoreInv, LiveInv, LiveAsyncInv
<1>2. now \in Nat
  BY <1>1 DEF TimeInv
<1>3. t <= T
  BY TimingAssumption DEF Max
<1>4. q \in Processes
  BY DEF Honest
<1>5. CASE T < now
  <2>1. EnteredBy(p, h, t)
    <3>1. EnteredBy(p, h, t) \/ now <= t
      BY <1>1, EnteredNew
    <3>2. QED
      BY <1>2, <1>3, <1>5, <3>1
  <2>2. EnteredBy(q, h, T)
    BY <2>1, <1>5 DEF L4Core
  <2>3. QED
    BY <1>1, <1>4, <2>2, EnteredPersists
<1>6. CASE ~(T < now)
  <2>1. /\ now' = now + 1
        /\ TickGuard
        /\ enteredAt' = enteredAt
    BY <1>1, <1>2, <1>6, StepOrTick
  <2>2. T = now
    BY <1>2, <2>1, <1>6
  <2>3. SUFFICES EnteredBy(q, h, T)
    BY <2>1 DEF EnteredBy
  <2>4. EnteredBy(p, h, t)
    BY <2>1 DEF EnteredBy
  <2>5. CASE h = 1
    BY <1>1, <1>4, <2>5, <1>2, <2>2 DEF EntryOne, EnteredBy, TimeInv
  <2>6. CASE h # 1
    <3>1. h \in DOMAIN enteredAt[p]
      BY <2>4 DEF EnteredBy
    <3>2. /\ DOMAIN enteredAt[p] = 1..iteration[p]
          /\ enteredAt[p][h] \in Nat
          /\ iteration[p] \in Nat
      BY <1>1, <3>1, EntryFacts
    <3>3. h \in 2..iteration[p]
      BY <2>6, <3>1, <3>2
    <3>4. PICK m \in sent :
            /\ m.type = "notarized"
            /\ m.sender = p
            /\ sentTime[m] <= enteredAt[p][h]
            /\ Len(m.chain) = h
      BY <1>1, <3>3 DEF EntryInv
    <3>5. sentTime[m] <= t
      <4>1. sentTime[m] \in Nat /\ t \in Nat
        BY <1>1, <3>4, EntryFacts
      <4>2. QED
        BY <2>4, <3>2, <3>4, <4>1 DEF EnteredBy
    <3>6. m \in view[q]
      BY <1>1, <2>1, <2>2, <3>5, DeliveredBy
    <3>7. /\ m.chain \in Seq(Block)
          /\ NotarizedChain(view[q], m.chain)
      BY <1>1, <1>4, <3>4, <3>6, ForwardedChain
    <3>8. Len(m.chain) <= iteration[q]
      BY <1>1, <2>1, <3>7, NoStepIteration DEF TickGuard
    <3>9. /\ DOMAIN enteredAt[q] = 1..iteration[q]
          /\ \A g \in DOMAIN enteredAt[q] : enteredAt[q][g] \in Nat /\ enteredAt[q][g] <= now
          /\ iteration[q] \in Nat
      BY <1>1, <1>4, EntryFacts
    <3>10. h \in 1..iteration[q]
      BY <3>3, <3>4, <3>8, <3>9
    <3>11. h \in DOMAIN enteredAt[q]
      BY <3>9, <3>10
    <3>12. QED
      BY <2>2, <3>9, <3>11 DEF EnteredBy
  <2>7. QED
    BY <2>5, <2>6
<1>7. QED
  BY <1>5, <1>6

THEOREM L4CoreInv == PSSpec => []L4Core
<1>1. PSInit => L4Core
  <2>1. SUFFICES ASSUME PSInit, NEW h \in Nat, NEW t \in Nat, NEW p \in Processes,
                        EnteredBy(p, h, t), Max(GST, t + Delta) < now
                 PROVE  FALSE
    BY DEF L4Core
  <2>2. now = 0
    BY <2>1 DEF PSInit
  <2>3. QED
    BY <2>1, <2>2, TimingAssumption DEF Max
<1>2. ASSUME CoreInv, L4Core, [PSNext]_psVars
      PROVE  L4Core'
  <2>1. SUFFICES ASSUME NEW h \in Nat, NEW t \in Nat, NEW p \in Processes,
                        EnteredBy(p, h, t)', Max(GST, t + Delta)' < now',
                        NEW q \in Honest
                 PROVE  EnteredBy(q, h, Max(GST, t + Delta))'
    BY DEF L4Core
  <2>2. Max(GST, t + Delta) \in Nat
    BY MaxFacts, TimingAssumption
  <2>3. QED
    BY <1>2, <2>1, <2>2, L4Step
<1>3. QED
  BY <1>1, <1>2, CoreInvariant, PTL DEF PSSpec

\* Lemma 4 in the state after a Tick step. Tick changes only the clock, so
\* the entry times are those of the state before the step, and the bound T
\* holds when T <= now.
LEMMA L4AtTick ==
  ASSUME L4Core', now' = now + 1, enteredAt' = enteredAt, now \in Nat,
         NEW h \in Nat, NEW t \in Nat, NEW p \in Processes, EnteredBy(p, h, t),
         Max(GST, t + Delta) <= now
  PROVE  \A q \in Honest : EnteredBy(q, h, Max(GST, t + Delta))
<1>1. Max(GST, t + Delta) \in Nat
  BY MaxFacts, TimingAssumption
<1>2. Max(GST, t + Delta) < now'
  BY <1>1
<1>3. EnteredBy(p, h, t)'
  BY DEF EnteredBy
<1>4. \A q \in Honest : EnteredBy(q, h, Max(GST, t + Delta))'
  BY <1>2, <1>3 DEF L4Core
<1>5. QED
  BY <1>4 DEF EnteredBy

\* The entry times of two honest processes into the same iteration are close,
\* if the entry of L is after GST, or the entry of q is not before GST. The
\* proofs of Lemma 5b and of the theorems use this fact.
LEMMA EarlyEntry ==
  ASSUME L4Core,
         NEW h \in Nat, NEW L \in Honest, NEW q \in Processes,
         NEW e \in Nat, NEW eq \in Nat,
         h \in DOMAIN enteredAt[L], enteredAt[L][h] = e,
         h \in DOMAIN enteredAt[q], enteredAt[q][h] = eq,
         GST < e \/ GST <= eq,
         Max(GST, eq + Delta) < now
  PROVE  e <= eq + Delta
<1>1. EnteredBy(q, h, eq)
  BY DEF EnteredBy
<1>2. EnteredBy(L, h, Max(GST, eq + Delta))
  BY <1>1 DEF L4Core
<1>3. e <= Max(GST, eq + Delta)
  BY <1>2 DEF EnteredBy
<1>4. QED
  BY <1>3, TimingAssumption DEF Max

\* Lemma 4 as a statement of the specification: the strongest instance has
\* t = enteredAt[p][h].
THEOREM Lemma4Inv == PSSpec => []Lemma4SyncIterations
<1>1. ASSUME CoreInv, L4Core PROVE Lemma4SyncIterations
  <2>1. TimeInv
    BY <1>1 DEF CoreInv, LiveInv
  <2>2. SUFFICES ASSUME NEW p \in Honest, NEW h \in DOMAIN enteredAt[p]
                 PROVE  LET T == Max(GST, enteredAt[p][h] + Delta) IN
                        T < now => \A q \in Honest : EnteredBy(q, h, T)
    BY DEF Lemma4SyncIterations
  <2>3. p \in Processes /\ h \in Nat /\ enteredAt[p][h] \in Nat
    BY <2>1 DEF TimeInv, Honest
  <2>4. EnteredBy(p, h, enteredAt[p][h])
    BY <2>3 DEF EnteredBy
  <2>5. QED
    BY <1>1, <2>3, <2>4 DEF L4Core
<1>2. QED
  BY <1>1, L4CoreInv, CoreInvariant, PTL

=============================================================================
\* Modification History
\* Created Dec 18 2026 by hvanz (Hernán Vanzetto)
