---------------------- MODULE SimplexPartialSyncLivenessPropTx ----------------------
(***************************************************************************)
(* The proposals that carry a pending transaction (design, Section 5.2;    *)
(* Lean file Liveness/Theorems.lean). A new proposal of an honest leader   *)
(* has each transaction that is pending at the leader when it sends the    *)
(* proposal. The proofs of Theorems 3, 4a and 5 use this fact in two       *)
(* forms. The form of Theorems 3 and 4a reads the send time of the         *)
(* proposal. The form of Theorem 5 reads the iteration of the proposal.    *)
(* Each form is an invariant under a hypothesis about the whole run.       *)
(***************************************************************************)
EXTENDS SimplexPartialSyncLivenessBase

(***************************************************************************)
(* A proposal that a step adds to the pool                                 *)
(***************************************************************************)

\* A step of PartialSync adds the proposal m to the pool. Then the sender p
\* of m is an honest process. The proposal m is for the iteration h + 1,
\* where h is the iteration of p before the step. In the step, p enters the
\* iteration h + 1. The pending list of p does not change. The send time of
\* m is now. Each pending transaction of p is in the linearization of the
\* chain of m.
LEMMA PSNewProposal ==
  ASSUME TypeOK, PendingType, TimeInv, [PSNext]_psVars,
         NEW m, m \in sent', m \notin sent, m.type = "propose"
  PROVE  /\ m.sender \in Honest
         /\ m.h = iteration[m.sender] + 1
         /\ iteration'[m.sender] = iteration[m.sender] + 1
         /\ pending' = pending
         /\ sentTime'[m] = now
         /\ \A tx \in Range(pending[m.sender]) : tx \in Range(Linearize(m.chain))
\* A step of CheckProposal or FireTimer adds only votes to the pool.
<1>1. ASSUME NEW p \in Honest, NEW m2 \in view[p], PSCheckProposal(p, m2)
      PROVE  FALSE
  <2>1. CheckProposal(p, m2)
    BY <1>1 DEF PSCheckProposal, AsyncStep
  <2>2. /\ ProposalPasses(m2.h, m2.chain, m2.votes) => sent' = SentAfter(CheckMsgs(p, m2))
        /\ ~ProposalPasses(m2.h, m2.chain, m2.votes) => sent' = sent
    BY <2>1, CheckProposalEffect
  <2>3. \A x \in CheckMsgs(p, m2) : x.type = "vote"
    BY CheckTimerMsgsAreVotes
  <2>4. QED
    BY <2>2, <2>3 DEF SentAfter
<1>2. ASSUME NEW p \in Honest, PSFireTimer(p)
      PROVE  FALSE
  <2>1. FireTimer(p)
    BY <1>2 DEF PSFireTimer, AsyncStep
  <2>2. sent' = SentAfter(TimerMsgs(p))
    BY <2>1, FireTimerEffect
  <2>3. \A x \in TimerMsgs(p) : x.type = "vote"
    BY CheckTimerMsgsAreVotes
  <2>4. QED
    BY <2>2, <2>3 DEF SentAfter
\* A step of Deliver, FaultyStep, Input or Tick keeps the pool. A step that
\* changes no variable also keeps the pool.
<1>3. ASSUME NEW p \in Honest, PSDeliver(p)
      PROVE  FALSE
  <2>1. Deliver(p)
    BY <1>3 DEF PSDeliver, AsyncStep
  <2>2. QED
    BY <2>1, DeliverEffect
<1>4. ASSUME NEW p \in Faulty, NEW c \in Honest, NEW m2, PSFaultyStep(p, m2, c)
      PROVE  FALSE
  <2>1. FaultyStep(p, m2, c)
    BY <1>4 DEF PSFaultyStep, AsyncStep
  <2>2. QED
    BY <2>1, FaultyStepEffect
<1>5. ASSUME NEW p \in Honest, NEW tx \in Tx, PSInput(p, tx)
      PROVE  FALSE
  <2>1. Input(p, tx)
    BY <1>5 DEF PSInput, AsyncStep
  <2>2. QED
    BY <2>1, InputEffect
<1>6. ASSUME Tick
      PROVE  FALSE
  BY <1>6 DEF Tick, asyncVars
<1>7. ASSUME UNCHANGED psVars
      PROVE  FALSE
  BY <1>7 DEF psVars, asyncVars, timeVars
\* The step is a step of NextIteration of an honest process p.
<1>8. PICK p \in Honest, c \in Seq(Block), c2 \in Seq(Block) : PSNextIteration(p, c, c2)
  BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7 DEF PSNext, NextIterationChains, Chain
<1>9. /\ NextIterationGuard(p, c, c2)
      /\ sent' = sent \cup NextMsgs(p, c, c2)
      /\ iteration' = [iteration EXCEPT ![p] = iteration[p] + 1]
      /\ pending' = pending
  BY <1>8, NextIterationEffect DEF PSNextIteration, SentAfter
<1>10. sentTime' = Stamp
  BY <1>8 DEF PSNextIteration
<1>11. p \in Processes /\ iteration[p] \in Nat
  BY DEF TypeOK, Honest
<1>12. pending \in [Processes -> Seq(Tx)]
  BY DEF PendingType
\* The proposal m is a message of the step, so it is the new proposal of p.
<1>13. m \in NextMsgs(p, c, c2)
  BY <1>9
<1>14. /\ m = NewProposal(p, c2)
       /\ p = Leader[iteration[p] + 1]
  BY <1>8, <1>9, <1>13, NextMsgsProposals
<1>15. NotarizedChain(view[p], c2) /\ Len(c2) = iteration[p] + 1
  BY <1>9, <1>14 DEF NextIterationGuard
<1>16. /\ NewProposal(p, c2).sender = p
       /\ NewProposal(p, c2).h = iteration[p] + 1
       /\ \A tx \in Range(pending[p]) : tx \in Range(Linearize(NewProposal(p, c2).chain))
  BY <1>8, <1>11, <1>12, <1>15, NewProposalFacts
<1>17. m.sender = p /\ m.h = iteration[p] + 1 /\ m.chain = NewProposal(p, c2).chain
  BY <1>14, <1>16
<1>18. sentTime'[m] = now
  BY <1>10, EntryStampFacts
<1>19. iteration'[p] = iteration[p] + 1
  BY <1>9, <1>11 DEF TypeOK
<1>20. QED
  BY <1>8, <1>9, <1>16, <1>17, <1>18, <1>19

\* The pool has no proposal that was sent after time t, and that has no tx in
\* the linearization of its chain.
PropTx3(t, tx) ==
  \A m \in sent :
    (m.type = "propose" /\ t < sentTime[m]) => tx \in Range(Linearize(m.chain))

\* The hypothesis is the hypothesis of Theorems 3 and 4a: tx is pending at
\* each honest process by time t.
THEOREM PropTx3Inv ==
  ASSUME NEW t \in Nat, NEW tx
  PROVE  PSSpec /\ [](PendingBy(t, tx)) => []PropTx3(t, tx)
\* In the initial state, each send time is 0, and t is a number.
<1>1. PSInit => PropTx3(t, tx)
  <2>1. SUFFICES ASSUME PSInit, NEW m \in sent, m.type = "propose", t < sentTime[m]
                 PROVE  tx \in Range(Linearize(m.chain))
    BY DEF PropTx3
  <2>2. sentTime[m] = 0
    BY <2>1 DEF PSInit
  <2>3. FALSE
    BY <2>1, <2>2
  <2>4. QED
    BY <2>3
\* A new proposal has the send time now. If t < now, tx is pending at its
\* sender. An old proposal keeps its send time.
<1>2. ASSUME LiveInv, PropTx3(t, tx), PendingBy(t, tx), [PSNext]_psVars
      PROVE  PropTx3(t, tx)'
  <2>1. TypeOK /\ PendingType /\ TimeInv
    BY <1>2 DEF LiveInv, LiveAsyncInv
  <2>2. SUFFICES ASSUME NEW m \in sent', m.type = "propose", t < sentTime'[m]
                 PROVE  tx \in Range(Linearize(m.chain))
    BY DEF PropTx3
  <2>3. CASE m \in sent
    <3>1. sentTime'[m] = sentTime[m]
      BY <1>2, <2>1, <2>3, PSStepFacts
    <3>2. QED
      BY <1>2, <2>2, <2>3, <3>1 DEF PropTx3
  <2>4. CASE m \notin sent
    <3>1. /\ m.sender \in Honest
          /\ sentTime'[m] = now
          /\ \A y \in Range(pending[m.sender]) : y \in Range(Linearize(m.chain))
      BY <1>2, <2>1, <2>2, <2>4, PSNewProposal
    <3>2. t < now
      BY <2>2, <3>1
    <3>3. tx \in Range(pending[m.sender])
      BY <1>2, <3>1, <3>2 DEF PendingBy
    <3>4. QED
      BY <3>1, <3>3
  <2>5. QED
    BY <2>3, <2>4
<1>3. QED
  BY <1>1, <1>2, LiveInvariant, PTL DEF PSSpec

\* The pool has no proposal for an iteration v or later that has no tx in the
\* linearization of its chain.
PropTx5(v, tx) ==
  \A m \in sent :
    (m.type = "propose" /\ v <= m.h) => tx \in Range(Linearize(m.chain))

\* The hypothesis is the first hypothesis of Theorem 5: in each state, tx is
\* pending at each honest process that is in iteration v or later.
THEOREM PropTx5Inv ==
  ASSUME NEW v \in Nat, NEW tx
  PROVE  PSSpec /\ [](Theorem5Pending(v, tx)) => []PropTx5(v, tx)
\* In the initial state, each honest process is in iteration 1 and has no
\* pending transaction. So the hypothesis gives 2 <= v. The proposal of the
\* initial state is for the iteration 1.
<1>1. PSInit /\ Theorem5Pending(v, tx) => PropTx5(v, tx)
  <2>1. SUFFICES ASSUME PSInit, Theorem5Pending(v, tx),
                        NEW m \in sent, m.type = "propose", v <= m.h
                 PROVE  tx \in Range(Linearize(m.chain))
    BY DEF PropTx5
  <2>2. PICK q \in Honest : TRUE
    BY HonestNonempty
  <2>3. iteration[q] = 1 /\ pending[q] = << >>
    BY <2>1, <2>2 DEF PSInit, Init, Honest
  <2>4. Range(pending[q]) = {}
    <3>1. Len(<< >>) = 0 /\ << >> \in Seq(Tx)
      BY EmptySeq
    <3>2. QED
      BY <2>3, <3>1, RangeEquality
  <2>5. 2 <= v
    <3>1. SUFFICES ASSUME v <= 1 PROVE FALSE
      OBVIOUS
    <3>2. iteration[q] >= v
      BY <2>3, <3>1
    <3>3. tx \in Range(pending[q])
      BY <2>1, <2>2, <3>2 DEF Theorem5Pending
    <3>4. QED
      BY <2>4, <3>3
  <2>6. m = InitProposal
    BY <2>1 DEF PSInit, Init
  <2>7. InitProposal.h = 1
    BY InitProposalFacts
  <2>8. m.h = 1
    BY <2>6, <2>7
  <2>9. FALSE
    BY <2>1, <2>5, <2>8
  <2>10. QED
    BY <2>9
\* A new proposal is for the iteration h + 1. Its sender p is in the
\* iteration h + 1 after the step. So tx is pending at p after the step. The
\* pending list of p does not change, so tx is pending at p before the step.
\* An old proposal keeps its iteration and its chain.
<1>2. ASSUME LiveInv, PropTx5(v, tx), Theorem5Pending(v, tx)', [PSNext]_psVars
      PROVE  PropTx5(v, tx)'
  <2>1. TypeOK /\ PendingType /\ TimeInv
    BY <1>2 DEF LiveInv, LiveAsyncInv
  <2>2. SUFFICES ASSUME NEW m \in sent', m.type = "propose", v <= m.h
                 PROVE  tx \in Range(Linearize(m.chain))
    BY DEF PropTx5
  <2>3. CASE m \in sent
    BY <1>2, <2>2, <2>3 DEF PropTx5
  <2>4. CASE m \notin sent
    <3>1. /\ m.sender \in Honest
          /\ m.h = iteration[m.sender] + 1
          /\ iteration'[m.sender] = iteration[m.sender] + 1
          /\ pending' = pending
          /\ \A y \in Range(pending[m.sender]) : y \in Range(Linearize(m.chain))
      BY <1>2, <2>1, <2>2, <2>4, PSNewProposal
    <3>2. iteration[m.sender] \in Nat
      BY <2>1, <3>1 DEF TypeOK, Honest
    <3>3. v <= iteration'[m.sender]
      BY <2>2, <3>1, <3>2
    <3>4. tx \in Range(pending'[m.sender])
      BY <1>2, <3>1, <3>3 DEF Theorem5Pending
    <3>5. tx \in Range(pending[m.sender])
      BY <3>1, <3>4
    <3>6. QED
      BY <3>1, <3>5
  <2>5. QED
    BY <2>3, <2>4
<1>3. QED
  BY <1>1, <1>2, LiveInvariant, PTL DEF PSSpec

=============================================================================
\* Modification History
\* Created Dec 18 2026 by hvanz (Hernán Vanzetto)
