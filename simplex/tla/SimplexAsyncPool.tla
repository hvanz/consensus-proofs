-------------------------- MODULE SimplexAsyncPool --------------------------
(***************************************************************************)
(* The pool invariant PoolInv and Lemma 1 (no forgery) of the Async level  *)
(* (design, Section 5.1; Lean file Safety/Pool.lean).                      *)
(*                                                                         *)
(* PoolInv has four parts. 1. Each message of the pool has an honest       *)
(* sender. 2. Each message of the pool is in the view of its sender.       *)
(* 3. Each vote inside a message of the pool, with an honest sender, is    *)
(* in the pool. 4. Each message with an honest sender in the view of an    *)
(* honest process is in the pool. Lemma 1 is part 4.                       *)
(*                                                                         *)
(* The proof of PoolInv also needs two small invariants: the types of the  *)
(* variables, and the shape of the vote messages of the pool.              *)
(***************************************************************************)
EXTENDS SimplexAsyncEffects

(***************************************************************************)
(* The types of the variables that the proofs need                         *)
(***************************************************************************)

TypeOK ==
  /\ iteration \in [Processes -> Nat]
  /\ timerFired \in [Processes -> BOOLEAN]
  /\ checkedProposal \in [Processes -> BOOLEAN]
  /\ DOMAIN view = Processes

THEOREM TypeOKInv == Spec => []TypeOK
<1>1. Init => TypeOK
  BY DEF Init, TypeOK
<1>2. ASSUME TypeOK, [Next]_vars PROVE TypeOK'
  <2> USE <1>2 DEF TypeOK
  <2>1. CASE Next
    <3>1. ASSUME NEW p \in Honest, NEW m \in view[p], CheckProposal(p, m)
          PROVE  TypeOK'
      BY <3>1, CheckProposalEffect DEF ViewAfter
    <3>2. ASSUME NEW p \in Honest, FireTimer(p)
          PROVE  TypeOK'
      BY <3>2, FireTimerEffect DEF ViewAfter
    <3>3. ASSUME NEW p \in Honest, NEW c, NEW c2, NextIteration(p, c, c2)
          PROVE  TypeOK'
      BY <3>3, NextIterationEffect DEF ViewAfter
    <3>4. ASSUME NEW p \in Honest, Deliver(p)
          PROVE  TypeOK'
      BY <3>4, DeliverEffect
    <3>5. ASSUME NEW p \in Faulty, NEW c \in Honest, NEW m, FaultyStep(p, m, c)
          PROVE  TypeOK'
      BY <3>5, FaultyStepEffect DEF Honest
    <3>6. ASSUME NEW p \in Honest, NEW tx \in Tx, Input(p, tx)
          PROVE  TypeOK'
      BY <3>6, InputEffect
    <3>7. QED
      BY <2>1, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6 DEF Next
  <2>2. CASE UNCHANGED vars
    BY <2>2 DEF vars
  <2>3. QED
    BY <2>1, <2>2
<1>3. QED
  BY <1>1, <1>2, PTL DEF Spec

(***************************************************************************)
(* The shape of the vote messages of the pool                              *)
(***************************************************************************)

\* A vote message of the pool is the message of its vote. So a vote of
\* VotesFor, with an honest sender, has its message in the pool.
SentShape ==
  \A m \in sent : m.type = "vote" => m = VoteMsg(MkVote(m.sender, m.h, m.block))

\* The messages that a step multicasts have the shape.
LEMMA ShapeOfMsgs ==
  ASSUME NEW p, NEW m, NEW c, NEW c2
  PROVE  /\ \A x \in CheckMsgs(p, m) :
              x.type = "vote" => x = VoteMsg(MkVote(x.sender, x.h, x.block))
         /\ \A x \in TimerMsgs(p) :
              x.type = "vote" => x = VoteMsg(MkVote(x.sender, x.h, x.block))
         /\ \A x \in NextMsgs(p, c, c2) : x.type # "vote"
BY DEF CheckMsgs, TimerMsgs, NextMsgs, VoteMsg, MkVote, Notarized, Finalize, NewProposal, Propose

THEOREM SentShapeInv == Spec => []SentShape
<1>1. Init => SentShape
  BY DEF Init, SentShape, InitProposal, Propose
<1>2. ASSUME SentShape, [Next]_vars PROVE SentShape'
  <2> USE <1>2 DEF SentShape
  <2>1. CASE Next
    <3>1. ASSUME NEW p \in Honest, NEW m \in view[p], CheckProposal(p, m)
          PROVE  SentShape'
      BY <3>1, CheckProposalEffect, ShapeOfMsgs DEF SentAfter
    <3>2. ASSUME NEW p \in Honest, FireTimer(p)
          PROVE  SentShape'
      BY <3>2, FireTimerEffect, ShapeOfMsgs DEF SentAfter
    <3>3. ASSUME NEW p \in Honest, NEW c, NEW c2, NextIteration(p, c, c2)
          PROVE  SentShape'
      BY <3>3, NextIterationEffect, ShapeOfMsgs DEF SentAfter
    <3>4. ASSUME NEW p \in Honest, Deliver(p)
          PROVE  SentShape'
      BY <3>4, DeliverEffect
    <3>5. ASSUME NEW p \in Faulty, NEW c \in Honest, NEW m, FaultyStep(p, m, c)
          PROVE  SentShape'
      BY <3>5, FaultyStepEffect
    <3>6. ASSUME NEW p \in Honest, NEW tx \in Tx, Input(p, tx)
          PROVE  SentShape'
      BY <3>6, InputEffect
    <3>7. QED
      BY <2>1, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6 DEF Next
  <2>2. CASE UNCHANGED vars
    BY <2>2 DEF vars
  <2>3. QED
    BY <2>1, <2>2
<1>3. QED
  BY <1>1, <1>2, PTL DEF Spec

(***************************************************************************)
(* The pool invariant                                                      *)
(***************************************************************************)

\* PoolInvAt(S, V) is PoolInv for the pool S and the views V.
PoolInvAt(S, V) ==
  /\ \A m \in S : m.sender \in Honest
  /\ \A m \in S : m \in V[m.sender]
  /\ \A m \in S : \A v \in Inner(m) : v.sender \in Honest => VoteMsg(v) \in S
  /\ \A q \in Honest : \A m \in V[q] : m.sender \in Honest => m \in S

PoolInv == PoolInvAt(sent, view)

\* The messages of Expand(A) are the messages of A and the messages of the
\* votes inside them.
LEMMA ExpandDef ==
  ASSUME NEW A, NEW m
  PROVE  m \in Expand(A) <=> m \in A \/ \E m2 \in A : \E v \in Inner(m2) : m = VoteMsg(v)
BY DEF Expand

\* The multicast lemma: the honest process q adds the set of messages ms to
\* the pool, and the messages of A and the votes inside them to its view. All
\* messages of ms have the sender q, and ms is a part of A. Each message of A
\* with an honest sender, and each vote inside it with an honest sender, is
\* in the new pool. This holds for a multicast (A = ms), for Deliver (ms = {},
\* A = sent), and for a faulty step (ms = {}, A = {m}).
LEMMA PoolInvStep ==
  ASSUME NEW S, NEW V, NEW ms, NEW A, NEW q \in Honest,
         DOMAIN V = Processes,
         PoolInvAt(S, V),
         \A m \in ms : m.sender = q,
         ms \subseteq A,
         \A m \in A : m.sender \in Honest => m \in S \cup ms,
         \A m \in A : \A v \in Inner(m) : v.sender \in Honest => VoteMsg(v) \in S \cup ms
  PROVE  PoolInvAt(S \cup ms, [V EXCEPT ![q] = @ \cup Expand(A)])
<1> DEFINE V2 == [V EXCEPT ![q] = @ \cup Expand(A)]
<1>1. q \in Processes
  BY DEF Honest
<1>2. \A r \in Processes : V2[r] = IF r = q THEN V[q] \cup Expand(A) ELSE V[r]
  BY <1>1
<1>3. \A m \in S \cup ms : m.sender \in Honest
  BY DEF PoolInvAt
<1>4. \A m \in S \cup ms : m \in V2[m.sender]
  <2> SUFFICES ASSUME NEW m \in S \cup ms PROVE m \in V2[m.sender]
    OBVIOUS
  <2>1. m.sender \in Processes
    BY <1>3 DEF Honest
  <2>2. CASE m \in S
    BY <2>1, <2>2, <1>2 DEF PoolInvAt
  <2>3. CASE m \in ms
    BY <2>3, <1>2, <1>1 DEF Expand
  <2>4. QED
    BY <2>2, <2>3
<1>5. \A m \in S \cup ms : \A v \in Inner(m) : v.sender \in Honest => VoteMsg(v) \in S \cup ms
  BY DEF PoolInvAt
<1>6. \A r \in Honest : \A m \in V2[r] : m.sender \in Honest => m \in S \cup ms
  <2> SUFFICES ASSUME NEW r \in Honest, NEW m \in V2[r], m.sender \in Honest PROVE m \in S \cup ms
    OBVIOUS
  <2>1. r \in Processes
    BY DEF Honest
  <2>2. CASE r # q
    BY <2>1, <2>2, <1>2 DEF PoolInvAt
  <2>3. CASE r = q
    <3>1. m \in V[q] \cup Expand(A)
      BY <2>1, <2>3, <1>2
    <3>2. CASE m \in V[q]
      BY <3>2, <2>3 DEF PoolInvAt
    <3>3. CASE m \in Expand(A)
      <4>1. m \in A \/ \E m2 \in A : \E v \in Inner(m2) : m = VoteMsg(v)
        BY <3>3, ExpandDef
      <4>2. m \in A => m \in S \cup ms
        OBVIOUS
      <4>3. (\E m2 \in A : \E v \in Inner(m2) : m = VoteMsg(v)) => m \in S \cup ms
        BY DEF VoteMsg
      <4>4. QED
        BY <4>1, <4>2, <4>3
    <3>4. QED
      BY <3>1, <3>2, <3>3
  <2>4. QED
    BY <2>2, <2>3
<1>7. QED
  BY <1>3, <1>4, <1>5, <1>6 DEF PoolInvAt

\* A vote of VotesFor, with an honest sender, has its message in the pool, if
\* each message of M with an honest sender is in the pool.
LEMMA VotesForInPool ==
  ASSUME NEW M, NEW c, SentShape,
         \A m \in M : m.sender \in Honest => m \in sent
  PROVE  \A v \in VotesFor(M, c) : v.sender \in Honest => VoteMsg(v) \in sent
<1> SUFFICES ASSUME NEW v \in VotesFor(M, c), v.sender \in Honest
             PROVE  VoteMsg(v) \in sent
  OBVIOUS
<1>1. PICK m \in M : m.type = "vote" /\ v = MkVote(m.sender, m.h, m.block)
  BY DEF VotesFor
<1>2. m.sender \in Honest
  BY <1>1 DEF MkVote
<1>3. m \in sent
  BY <1>2
<1>4. m = VoteMsg(MkVote(m.sender, m.h, m.block))
  BY <1>1, <1>3 DEF SentShape
<1>5. QED
  BY <1>1, <1>3, <1>4

LEMMA PoolInvInit == ASSUME Init PROVE PoolInv
<1>1. Leader[1] \in Processes
  BY ConfigAssumption
<1>2. QED
  BY <1>1 DEF Init, PoolInv, PoolInvAt, InitProposal, Propose, Inner, Honest

LEMMA PoolInvNext ==
  ASSUME TypeOK, SentShape, PoolInv, Next
  PROVE  PoolInv'
<1>1. DOMAIN view = Processes
  BY DEF TypeOK
<1>2. PoolInvAt(sent, view)
  BY DEF PoolInv
<1>3. ASSUME NEW p \in Honest, NEW m \in view[p], CheckProposal(p, m)
      PROVE  PoolInv'
  <2>1. CASE ProposalPasses(m.h, m.chain, m.votes)
    <3>1. PoolInvAt(sent \cup CheckMsgs(p, m), [view EXCEPT ![p] = @ \cup Expand(CheckMsgs(p, m))])
      BY <1>1, <1>2, PoolInvStep
         DEF CheckMsgs, VoteMsg, MkVote, Inner
    <3>2. QED
      BY <1>3, <2>1, <3>1, CheckProposalEffect DEF PoolInv, SentAfter, ViewAfter
  <2>2. CASE ~ProposalPasses(m.h, m.chain, m.votes)
    BY <1>3, <2>2, CheckProposalEffect DEF PoolInv
  <2>3. QED
    BY <2>1, <2>2
<1>4. ASSUME NEW p \in Honest, FireTimer(p)
      PROVE  PoolInv'
  <2>1. PoolInvAt(sent \cup TimerMsgs(p), [view EXCEPT ![p] = @ \cup Expand(TimerMsgs(p))])
    BY <1>1, <1>2, PoolInvStep
       DEF TimerMsgs, VoteMsg, MkVote, Inner
  <2>2. QED
    BY <1>4, <2>1, FireTimerEffect DEF PoolInv, SentAfter, ViewAfter
<1>5. ASSUME NEW p \in Honest, NEW c, NEW c2, NextIteration(p, c, c2)
      PROVE  PoolInv'
  <2>1. \A x \in NextMsgs(p, c, c2) : x.sender = p
    BY DEF NextMsgs, Notarized, Finalize, NewProposal, Propose
  <2>2. \A v \in VotesFor(view[p], c) : v.sender \in Honest => VoteMsg(v) \in sent
    BY <1>2, VotesForInPool DEF PoolInvAt
  <2>3. \A v \in VotesFor(view[p], c2) : v.sender \in Honest => VoteMsg(v) \in sent
    BY <1>2, VotesForInPool DEF PoolInvAt
  <2>4. \A x \in NextMsgs(p, c, c2) :
          \A v \in Inner(x) : v.sender \in Honest => VoteMsg(v) \in sent \cup NextMsgs(p, c, c2)
    BY <2>2, <2>3 DEF NextMsgs, Notarized, Finalize, NewProposal, Propose, Inner
  <2>5. PoolInvAt(sent \cup NextMsgs(p, c, c2), [view EXCEPT ![p] = @ \cup Expand(NextMsgs(p, c, c2))])
    BY <1>1, <1>2, <2>1, <2>4, PoolInvStep
  <2>6. QED
    BY <1>5, <2>5, NextIterationEffect DEF PoolInv, SentAfter, ViewAfter
<1>6. ASSUME NEW p \in Honest, Deliver(p)
      PROVE  PoolInv'
  <2>1. sent \cup {} = sent
    OBVIOUS
  <2>2. \A m \in sent : m.sender \in Honest => m \in sent \cup {}
    BY <2>1
  <2>3. \A m \in sent : \A v \in Inner(m) : v.sender \in Honest => VoteMsg(v) \in sent \cup {}
    BY <1>2, <2>1 DEF PoolInvAt
  <2>4. PoolInvAt(sent \cup {}, [view EXCEPT ![p] = @ \cup Expand(sent)])
    BY <1>1, <1>2, <2>2, <2>3, PoolInvStep
  <2>5. QED
    BY <1>6, <2>4, DeliverEffect DEF PoolInv
<1>7. ASSUME NEW p \in Faulty, NEW c \in Honest, NEW m, FaultyStep(p, m, c)
      PROVE  PoolInv'
  <2>1. PoolInvAt(sent \cup {}, [view EXCEPT ![c] = @ \cup Expand({m})])
    BY <1>1, <1>2, <1>7, PoolInvStep, FaultyStepEffect DEF Honest, NoForgery
  <2>2. QED
    BY <1>7, <2>1, FaultyStepEffect DEF PoolInv
<1>8. ASSUME NEW p \in Honest, NEW tx \in Tx, Input(p, tx)
      PROVE  PoolInv'
  BY <1>8, InputEffect DEF PoolInv
<1>9. QED
  BY <1>3, <1>4, <1>5, <1>6, <1>7, <1>8 DEF Next

THEOREM PoolInvariant == Spec => []PoolInv
<1>1. Init => PoolInv
  BY PoolInvInit
<1>2. ASSUME TypeOK, SentShape, PoolInv, [Next]_vars PROVE PoolInv'
  <2> USE <1>2
  <2>1. CASE Next
    BY <2>1, PoolInvNext
  <2>2. CASE UNCHANGED vars
    BY <2>2 DEF PoolInv, PoolInvAt, vars
  <2>3. QED
    BY <2>1, <2>2
<1>3. QED
  BY <1>1, <1>2, TypeOKInv, SentShapeInv, PTL DEF Spec

(***************************************************************************)
(* Lemma 1: a message with an honest sender in the honest view is in the   *)
(* pool.                                                                   *)
(***************************************************************************)

THEOREM Lemma1Inv == Spec => []Lemma1NoForgery
<1>1. PoolInv => Lemma1NoForgery
  BY DEF PoolInv, PoolInvAt, Lemma1NoForgery, HonestView
<1>2. QED
  BY <1>1, PoolInvariant, PTL

=============================================================================
\* Modification History
\* Created Dec 18 2026 by hvanz (Hernán Vanzetto)
