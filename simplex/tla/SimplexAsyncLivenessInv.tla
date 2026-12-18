------------------------- MODULE SimplexAsyncLivenessInv -------------------------
(***************************************************************************)
(* Invariants of the Async level that the liveness proofs need (design,    *)
(* Section 5.2; Lean files Liveness/AsyncInv.lean and Safety/Inv.lean).    *)
(* This module has the invariants about the views, the notarized chains    *)
(* and the timers. The module SimplexAsyncLivenessProposals has the        *)
(* invariants about the proposals and the votes.                           *)
(***************************************************************************)
EXTENDS SimplexAsyncLivenessChains

\* The pending transactions of each process are a sequence of transactions.
PendingType == pending \in [Processes -> Seq(Tx)]

THEOREM PendingTypeInv == Spec => []PendingType
<1>1. Init => PendingType
  <2> SUFFICES ASSUME Init PROVE PendingType
    OBVIOUS
  <2>1. << >> \in Seq(Tx)
    BY EmptySeq
  <2>2. QED
    BY <2>1 DEF Init, PendingType
<1>2. ASSUME PendingType, [Next]_vars PROVE PendingType'
  <2> USE <1>2 DEF PendingType
  <2>1. CASE Next
    <3>1. ASSUME NEW p \in Honest, NEW m \in view[p], CheckProposal(p, m)
          PROVE  PendingType'
      BY <3>1, CheckProposalEffect
    <3>2. ASSUME NEW p \in Honest, FireTimer(p)
          PROVE  PendingType'
      BY <3>2, FireTimerEffect
    <3>3. ASSUME NEW p \in Honest, NEW c, NEW c2, NextIteration(p, c, c2)
          PROVE  PendingType'
      BY <3>3, NextIterationEffect
    <3>4. ASSUME NEW p \in Honest, Deliver(p)
          PROVE  PendingType'
      BY <3>4, DeliverEffect
    <3>5. ASSUME NEW p \in Faulty, NEW c \in Honest, NEW m, FaultyStep(p, m, c)
          PROVE  PendingType'
      BY <3>5, FaultyStepEffect
    <3>6. ASSUME NEW p \in Honest, NEW tx \in Tx, Input(p, tx)
          PROVE  PendingType'
      <4>1. p \in Processes
        BY DEF Honest
      <4>2. pending' = [pending EXCEPT ![p] =
                          IF tx \in Range(pending[p]) THEN pending[p] ELSE Append(pending[p], tx)]
        BY <3>6 DEF Input
      <4>3. pending[p] \in Seq(Tx)
        BY <4>1
      <4>4. Append(pending[p], tx) \in Seq(Tx)
        BY <4>3, AppendProperties
      <4>5. (IF tx \in Range(pending[p]) THEN pending[p] ELSE Append(pending[p], tx)) \in Seq(Tx)
        BY <4>3, <4>4
      <4>6. QED
        BY <4>1, <4>2, <4>5
    <3>7. QED
      BY <2>1, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6 DEF Next
  <2>2. CASE UNCHANGED vars
    BY <2>2 DEF vars
  <2>3. QED
    BY <2>1, <2>2
<1>3. QED
  BY <1>1, <1>2, PTL DEF Spec

(***************************************************************************)
(* The views                                                               *)
(***************************************************************************)

\* If a step adds the set A to the view of the process q, the view of each
\* process only grows.
LEMMA ViewGrows ==
  ASSUME NEW V, NEW V2, NEW q \in Processes, NEW A,
         DOMAIN V = Processes,
         V2 = [V EXCEPT ![q] = @ \cup A]
  PROVE  \A r \in Processes : V[r] \subseteq V2[r]
<1> SUFFICES ASSUME NEW r \in Processes
             PROVE  V[r] \subseteq V2[r]
  OBVIOUS
<1>1. CASE r = q
  BY <1>1
<1>2. CASE r # q
  BY <1>2
<1>3. QED
  BY <1>1, <1>2

\* The view of a process holds the votes inside each message that it holds.
ViewClosed ==
  \A q \in Processes : \A m \in view[q] : \A v \in Inner(m) : VoteMsg(v) \in view[q]

\* A step adds Expand(A) to the view of the process q. The votes inside a
\* message of A are in Expand(A), and a vote message has no votes inside. So
\* the views stay closed. This holds for a multicast, for Deliver and for a
\* faulty step.
LEMMA ViewClosedStep ==
  ASSUME NEW V, NEW V2, NEW q \in Processes, NEW A,
         DOMAIN V = Processes,
         V2 = [V EXCEPT ![q] = @ \cup Expand(A)],
         \A r \in Processes : \A m \in V[r] : \A v \in Inner(m) : VoteMsg(v) \in V[r]
  PROVE  \A r \in Processes : \A m \in V2[r] : \A v \in Inner(m) : VoteMsg(v) \in V2[r]
<1> SUFFICES ASSUME NEW r \in Processes, NEW m \in V2[r], NEW v \in Inner(m)
             PROVE  VoteMsg(v) \in V2[r]
  OBVIOUS
<1>1. CASE r # q
  BY <1>1
<1>2. CASE r = q
  <2>1. V2[q] = V[q] \cup Expand(A)
    OBVIOUS
  <2>2. CASE m \in V[q]
    BY <1>2, <2>1, <2>2
  <2>3. CASE m \in Expand(A)
    <3>1. m \in A \/ \E m2 \in A : \E v2 \in Inner(m2) : m = VoteMsg(v2)
      BY <2>3, ExpandDef
    <3>2. CASE m \in A
      <4>1. \E m2 \in A : \E v2 \in Inner(m2) : VoteMsg(v) = VoteMsg(v2)
        <5>1. v \in Inner(m) /\ VoteMsg(v) = VoteMsg(v)
          OBVIOUS
        <5>2. QED
          BY <3>2, <5>1
      <4>2. VoteMsg(v) \in Expand(A)
        BY <4>1, ExpandDef
      <4>3. QED
        BY <1>2, <2>1, <4>2
    <3>3. CASE \E m2 \in A : \E v2 \in Inner(m2) : m = VoteMsg(v2)
      <4>1. PICK m2 \in A : \E v2 \in Inner(m2) : m = VoteMsg(v2)
        BY <3>3
      <4>2. PICK v2 \in Inner(m2) : m = VoteMsg(v2)
        BY <4>1
      <4>3. Inner(m) = {}
        BY <4>2 DEF Inner, VoteMsg
      <4>4. QED
        BY <4>3
    <3>4. QED
      BY <3>1, <3>2, <3>3
  <2>4. QED
    BY <1>2, <2>1, <2>2, <2>3
<1>3. QED
  BY <1>1, <1>2

THEOREM ViewClosedInv == Spec => []ViewClosed
<1>1. Init => ViewClosed
  BY DEF Init, ViewClosed, InitProposal, Propose, Inner
<1>2. ASSUME TypeOK, ViewClosed, [Next]_vars PROVE ViewClosed'
  <2> USE <1>2
  <2>1. CASE Next
    <3>1. ASSUME NEW p \in Honest, NEW m \in view[p], CheckProposal(p, m)
          PROVE  ViewClosed'
      <4>1. CASE ProposalPasses(m.h, m.chain, m.votes)
        <5>1. view' = [view EXCEPT ![p] = @ \cup Expand(CheckMsgs(p, m))]
          BY <3>1, <4>1, CheckProposalEffect DEF ViewAfter
        <5>2. QED
          BY <5>1, ViewClosedStep DEF TypeOK, ViewClosed, Honest
      <4>2. CASE ~ProposalPasses(m.h, m.chain, m.votes)
        BY <3>1, <4>2, CheckProposalEffect DEF ViewClosed
      <4>3. QED
        BY <4>1, <4>2
    <3>2. ASSUME NEW p \in Honest, FireTimer(p)
          PROVE  ViewClosed'
      <4>1. view' = [view EXCEPT ![p] = @ \cup Expand(TimerMsgs(p))]
        BY <3>2, FireTimerEffect DEF ViewAfter
      <4>2. QED
        BY <4>1, ViewClosedStep DEF TypeOK, ViewClosed, Honest
    <3>3. ASSUME NEW p \in Honest, NEW c, NEW c2, NextIteration(p, c, c2)
          PROVE  ViewClosed'
      <4>1. view' = [view EXCEPT ![p] = @ \cup Expand(NextMsgs(p, c, c2))]
        BY <3>3, NextIterationEffect DEF ViewAfter
      <4>2. QED
        BY <4>1, ViewClosedStep DEF TypeOK, ViewClosed, Honest
    <3>4. ASSUME NEW p \in Honest, Deliver(p)
          PROVE  ViewClosed'
      <4>1. view' = [view EXCEPT ![p] = @ \cup Expand(sent)]
        BY <3>4, DeliverEffect
      <4>2. QED
        BY <4>1, ViewClosedStep DEF TypeOK, ViewClosed, Honest
    <3>5. ASSUME NEW p \in Faulty, NEW c \in Honest, NEW m, FaultyStep(p, m, c)
          PROVE  ViewClosed'
      <4>1. view' = [view EXCEPT ![c] = @ \cup Expand({m})]
        BY <3>5, FaultyStepEffect
      <4>2. QED
        BY <4>1, ViewClosedStep DEF TypeOK, ViewClosed, Honest
    <3>6. ASSUME NEW p \in Honest, NEW tx \in Tx, Input(p, tx)
          PROVE  ViewClosed'
      BY <3>6, InputEffect DEF ViewClosed
    <3>7. QED
      BY <2>1, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6 DEF Next
  <2>2. CASE UNCHANGED vars
    BY <2>2 DEF vars, ViewClosed
  <2>3. QED
    BY <2>1, <2>2
<1>3. QED
  BY <1>1, <1>2, TypeOKInv, PTL DEF Spec

(***************************************************************************)
(* The forwarded chains of the pool                                        *)
(***************************************************************************)

\* A forwarded chain of the pool is a blockchain, and its set of votes has a
\* notarization for each of its blocks b_1, ..., b_h.
NotarizedSent ==
  \A m \in sent : m.type = "notarized" =>
    /\ m.chain \in Seq(Block)
    /\ IsBlockchain(m.chain)
    /\ \A i \in 1..(Len(m.chain) - 1) : HasNotarizationIn(m.votes, i, At(m.chain, i))

THEOREM NotarizedSentInv == Spec => []NotarizedSent
<1>1. Init => NotarizedSent
  BY DEF Init, NotarizedSent, InitProposal, Propose
<1>2. ASSUME NotarizedSent, [Next]_vars PROVE NotarizedSent'
  <2> USE <1>2
  <2>1. CASE Next
    <3>1. ASSUME NEW p \in Honest, NEW m \in view[p], CheckProposal(p, m)
          PROVE  NotarizedSent'
      <4>1. \A x \in CheckMsgs(p, m) : x.type # "notarized"
        BY DEF CheckMsgs, VoteMsg
      <4>2. QED
        BY <3>1, <4>1, CheckProposalEffect DEF NotarizedSent, SentAfter
    <3>2. ASSUME NEW p \in Honest, FireTimer(p)
          PROVE  NotarizedSent'
      <4>1. \A x \in TimerMsgs(p) : x.type # "notarized"
        BY DEF TimerMsgs, VoteMsg
      <4>2. QED
        BY <3>2, <4>1, FireTimerEffect DEF NotarizedSent, SentAfter
    <3>3. ASSUME NEW p \in Honest, NEW c \in NextIterationChains(p), NEW c2 \in NextIterationChains(p),
                 NextIteration(p, c, c2)
          PROVE  NotarizedSent'
      <4>1. /\ NextIterationGuard(p, c, c2)
            /\ sent' = sent \cup NextMsgs(p, c, c2)
        BY <3>3, NextIterationEffect DEF SentAfter
      <4>2. c \in Seq(Block)
        BY DEF NextIterationChains, Chain
      <4>3. /\ NotarizedChain(view[p], c)
            /\ Len(c) = iteration[p] + 1
        BY <4>1 DEF NextIterationGuard
      <4>4. /\ IsBlockchain(c)
            /\ \A i \in 1..(Len(c) - 1) : HasNotarizationIn(VotesFor(view[p], c), i, At(c, i))
        <5>1. IsBlockchain(c)
          BY <4>3 DEF NotarizedChain
        <5>2. \A i \in 1..(Len(c) - 1) : HasNotarizationIn(VotesFor(view[p], c), i, At(c, i))
          <6> SUFFICES ASSUME NEW i \in 1..(Len(c) - 1)
                       PROVE  HasNotarizationIn(VotesFor(view[p], c), i, At(c, i))
            OBVIOUS
          <6>1. Len(c) \in Nat
            BY <4>2, LenProperties
          <6>2. i \in Nat /\ 1 <= i /\ i < Len(c)
            BY <6>1, SMT
          <6>3. HasNotarization(view[p], i, At(c, i))
            BY <4>3 DEF NotarizedChain
          <6>4. QED
            BY <4>2, <6>2, <6>3, NotarizationInVotesFor
        <5>3. QED
          BY <5>1, <5>2
      <4>5. ASSUME NEW x \in NextMsgs(p, c, c2), x.type = "notarized"
            PROVE  x = Notarized(p, c, VotesFor(view[p], c))
        BY <4>5 DEF NextMsgs, Finalize, NewProposal, Propose
      <4>6. ASSUME NEW x \in sent', x.type = "notarized"
            PROVE  /\ x.chain \in Seq(Block)
                   /\ IsBlockchain(x.chain)
                   /\ \A i \in 1..(Len(x.chain) - 1) : HasNotarizationIn(x.votes, i, At(x.chain, i))
        <5>1. CASE x \in sent
          BY <5>1, <4>6 DEF NotarizedSent
        <5>2. CASE x \in NextMsgs(p, c, c2)
          <6>1. x = Notarized(p, c, VotesFor(view[p], c))
            BY <5>2, <4>6, <4>5
          <6>2. x.chain = c /\ x.votes = VotesFor(view[p], c)
            BY <6>1 DEF Notarized
          <6>3. QED
            BY <4>2, <4>4, <6>2
        <5>3. QED
          BY <4>1, <5>1, <5>2
      <4>7. QED
        BY <4>6 DEF NotarizedSent
    <3>4. ASSUME NEW p \in Honest, Deliver(p)
          PROVE  NotarizedSent'
      BY <3>4, DeliverEffect DEF NotarizedSent
    <3>5. ASSUME NEW p \in Faulty, NEW c \in Honest, NEW m, FaultyStep(p, m, c)
          PROVE  NotarizedSent'
      BY <3>5, FaultyStepEffect DEF NotarizedSent
    <3>6. ASSUME NEW p \in Honest, NEW tx \in Tx, Input(p, tx)
          PROVE  NotarizedSent'
      BY <3>6, InputEffect DEF NotarizedSent
    <3>7. QED
      BY <2>1, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6 DEF Next
  <2>2. CASE UNCHANGED vars
    BY <2>2 DEF vars, NotarizedSent
  <2>3. QED
    BY <2>1, <2>2
<1>3. QED
  BY <1>1, <1>2, PTL DEF Spec

(***************************************************************************)
(* The notarized chain of the iteration                                    *)
(***************************************************************************)

\* The view of a process in iteration h has a notarized blockchain of height
\* h - 1, because the process entered h with it, or h = 1.
IterChain ==
  \A q \in Processes :
    \E c \in Seq(Block) : NotarizedChain(view[q], c) /\ Len(c) = iteration[q]

\* If the views grow and the iterations do not change, each view still has a
\* notarized blockchain of the right length.
LEMMA IterChainGrow ==
  ASSUME IterChain,
         \A q \in Processes : view[q] \subseteq view'[q],
         iteration' = iteration
  PROVE  IterChain'
<1> SUFFICES ASSUME NEW q \in Processes
             PROVE  \E c \in Seq(Block) : NotarizedChain(view'[q], c) /\ Len(c) = iteration'[q]
  BY DEF IterChain
<1>1. PICK c \in Seq(Block) : NotarizedChain(view[q], c) /\ Len(c) = iteration[q]
  BY DEF IterChain
<1>2. NotarizedChain(view'[q], c)
  BY <1>1, NotarizedChainMono
<1>3. QED
  BY <1>1, <1>2

THEOREM IterChainInv == Spec => []IterChain
<1>1. Init => IterChain
  <2> SUFFICES ASSUME Init, NEW q \in Processes
               PROVE  \E c \in Seq(Block) : NotarizedChain(view[q], c) /\ Len(c) = iteration[q]
    BY DEF IterChain
  <2>1. iteration[q] = 1
    BY DEF Init
  <2>2. /\ << Genesis >> \in Seq(Block)
        /\ Len(<< Genesis >>) = 1
        /\ NotarizedChain(view[q], << Genesis >>)
    BY GenesisChainNotarized
  <2>3. QED
    BY <2>1, <2>2
<1>2. ASSUME TypeOK, IterChain, [Next]_vars PROVE IterChain'
  <2> USE <1>2
  <2>1. CASE Next
    <3>1. ASSUME NEW p \in Honest, NEW m \in view[p], CheckProposal(p, m)
          PROVE  IterChain'
      <4>1. \A q \in Processes : view[q] \subseteq view'[q]
        <5>1. CASE ProposalPasses(m.h, m.chain, m.votes)
          <6>1. view' = [view EXCEPT ![p] = @ \cup Expand(CheckMsgs(p, m))]
            BY <3>1, <5>1, CheckProposalEffect DEF ViewAfter
          <6>2. QED
            BY <6>1, ViewGrows DEF TypeOK, Honest
        <5>2. CASE ~ProposalPasses(m.h, m.chain, m.votes)
          BY <3>1, <5>2, CheckProposalEffect
        <5>3. QED
          BY <5>1, <5>2
      <4>2. QED
        BY <3>1, <4>1, CheckProposalEffect, IterChainGrow
    <3>2. ASSUME NEW p \in Honest, FireTimer(p)
          PROVE  IterChain'
      <4>1. view' = [view EXCEPT ![p] = @ \cup Expand(TimerMsgs(p))]
        BY <3>2, FireTimerEffect DEF ViewAfter
      <4>2. \A q \in Processes : view[q] \subseteq view'[q]
        BY <4>1, ViewGrows DEF TypeOK, Honest
      <4>3. QED
        BY <3>2, <4>2, FireTimerEffect, IterChainGrow
    <3>3. ASSUME NEW p \in Honest, NEW c \in NextIterationChains(p), NEW c2 \in NextIterationChains(p),
                 NextIteration(p, c, c2)
          PROVE  IterChain'
      <4>1. /\ NextIterationGuard(p, c, c2)
            /\ view' = [view EXCEPT ![p] = @ \cup Expand(NextMsgs(p, c, c2))]
            /\ iteration' = [iteration EXCEPT ![p] = iteration[p] + 1]
        BY <3>3, NextIterationEffect DEF ViewAfter
      <4>2. p \in Processes
        BY DEF Honest
      <4>3. \A q \in Processes : view[q] \subseteq view'[q]
        BY <4>1, <4>2, ViewGrows DEF TypeOK
      <4>4. /\ c \in Seq(Block)
            /\ NotarizedChain(view[p], c)
            /\ Len(c) = iteration[p] + 1
        BY <4>1 DEF NextIterationChains, Chain, NextIterationGuard
      <4>5. NotarizedChain(view'[p], c)
        BY <4>2, <4>3, <4>4, NotarizedChainMono
      <4>6. iteration'[p] = iteration[p] + 1
        BY <4>1, <4>2 DEF TypeOK
      <4>7. \A q \in Processes \ {p} : iteration'[q] = iteration[q]
        BY <4>1, <4>2 DEF TypeOK
      <4>8. ASSUME NEW q \in Processes
            PROVE  \E c3 \in Seq(Block) : NotarizedChain(view'[q], c3) /\ Len(c3) = iteration'[q]
        <5>1. CASE q = p
          BY <5>1, <4>4, <4>5, <4>6
        <5>2. CASE q # p
          <6>1. PICK c3 \in Seq(Block) : NotarizedChain(view[q], c3) /\ Len(c3) = iteration[q]
            BY DEF IterChain
          <6>2. NotarizedChain(view'[q], c3)
            BY <6>1, <4>3, NotarizedChainMono
          <6>3. QED
            BY <5>2, <6>1, <6>2, <4>7
        <5>3. QED
          BY <5>1, <5>2
      <4>9. QED
        BY <4>8 DEF IterChain
    <3>4. ASSUME NEW p \in Honest, Deliver(p)
          PROVE  IterChain'
      <4>1. view' = [view EXCEPT ![p] = @ \cup Expand(sent)]
        BY <3>4, DeliverEffect
      <4>2. \A q \in Processes : view[q] \subseteq view'[q]
        BY <4>1, ViewGrows DEF TypeOK, Honest
      <4>3. QED
        BY <3>4, <4>2, DeliverEffect, IterChainGrow
    <3>5. ASSUME NEW p \in Faulty, NEW c \in Honest, NEW m, FaultyStep(p, m, c)
          PROVE  IterChain'
      <4>1. view' = [view EXCEPT ![c] = @ \cup Expand({m})]
        BY <3>5, FaultyStepEffect
      <4>2. \A q \in Processes : view[q] \subseteq view'[q]
        BY <4>1, ViewGrows DEF TypeOK, Honest
      <4>3. QED
        BY <3>5, <4>2, FaultyStepEffect, IterChainGrow
    <3>6. ASSUME NEW p \in Honest, NEW tx \in Tx, Input(p, tx)
          PROVE  IterChain'
      <4>1. \A q \in Processes : view[q] \subseteq view'[q]
        BY <3>6, InputEffect
      <4>2. QED
        BY <3>6, <4>1, InputEffect, IterChainGrow
    <3>7. QED
      BY <2>1, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6 DEF Next
  <2>2. CASE UNCHANGED vars
    <3>1. \A q \in Processes : view[q] \subseteq view'[q]
      BY <2>2 DEF vars
    <3>2. QED
      BY <2>2, <3>1, IterChainGrow DEF vars
  <2>3. QED
    BY <2>1, <2>2
<1>3. QED
  BY <1>1, <1>2, TypeOKInv, PTL DEF Spec

(***************************************************************************)
(* The votes of the timers                                                 *)
(***************************************************************************)

\* If the timer of a process fired in its iteration, the pool has its vote
\* for bot_h in this iteration.
TimerVote ==
  \A q \in Processes :
    timerFired[q] => VoteMsg(MkVote(q, iteration[q], Dummy(iteration[q]))) \in sent

THEOREM TimerVoteInv == Spec => []TimerVote
<1>1. Init => TimerVote
  BY DEF Init, TimerVote
<1>2. ASSUME TypeOK, TimerVote, [Next]_vars PROVE TimerVote'
  <2> USE <1>2
  <2>1. CASE Next
    <3>1. ASSUME NEW p \in Honest, NEW m \in view[p], CheckProposal(p, m)
          PROVE  TimerVote'
      <4>1. /\ iteration' = iteration
            /\ timerFired' = timerFired
            /\ sent \subseteq sent'
        <5>1. CASE ProposalPasses(m.h, m.chain, m.votes)
          BY <3>1, <5>1, CheckProposalEffect DEF SentAfter
        <5>2. CASE ~ProposalPasses(m.h, m.chain, m.votes)
          BY <3>1, <5>2, CheckProposalEffect
        <5>3. QED
          BY <5>1, <5>2
      <4>2. QED
        BY <4>1 DEF TimerVote
    <3>2. ASSUME NEW p \in Honest, FireTimer(p)
          PROVE  TimerVote'
      <4>1. /\ timerFired' = [timerFired EXCEPT ![p] = TRUE]
            /\ sent' = sent \cup TimerMsgs(p)
            /\ iteration' = iteration
        BY <3>2, FireTimerEffect DEF SentAfter
      <4>2. p \in Processes
        BY DEF Honest
      <4>3. VoteMsg(MkVote(p, iteration[p], Dummy(iteration[p]))) \in sent'
        BY <4>1 DEF TimerMsgs
      <4>4. QED
        BY <4>1, <4>2, <4>3 DEF TypeOK, TimerVote
    <3>3. ASSUME NEW p \in Honest, NEW c, NEW c2, NextIteration(p, c, c2)
          PROVE  TimerVote'
      <4>1. /\ timerFired' = [timerFired EXCEPT ![p] = FALSE]
            /\ iteration' = [iteration EXCEPT ![p] = iteration[p] + 1]
            /\ sent' = sent \cup NextMsgs(p, c, c2)
        BY <3>3, NextIterationEffect DEF SentAfter
      <4>2. p \in Processes
        BY DEF Honest
      <4>3. QED
        BY <4>1, <4>2 DEF TypeOK, TimerVote
    <3>4. ASSUME NEW p \in Honest, Deliver(p)
          PROVE  TimerVote'
      BY <3>4, DeliverEffect DEF TimerVote
    <3>5. ASSUME NEW p \in Faulty, NEW c \in Honest, NEW m, FaultyStep(p, m, c)
          PROVE  TimerVote'
      BY <3>5, FaultyStepEffect DEF TimerVote
    <3>6. ASSUME NEW p \in Honest, NEW tx \in Tx, Input(p, tx)
          PROVE  TimerVote'
      BY <3>6, InputEffect DEF TimerVote
    <3>7. QED
      BY <2>1, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6 DEF Next
  <2>2. CASE UNCHANGED vars
    BY <2>2 DEF vars, TimerVote
  <2>3. QED
    BY <2>1, <2>2
<1>3. QED
  BY <1>1, <1>2, TypeOKInv, PTL DEF Spec

=============================================================================
\* Modification History
\* Created Dec 18 2026 by hvanz (Hernán Vanzetto)
