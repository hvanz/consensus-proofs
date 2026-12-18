----------------------- MODULE SimplexAsyncLivenessProposals -----------------------
(***************************************************************************)
(* Invariants of the Async level about the proposals and the votes that    *)
(* the liveness proofs need (design, Section 5.2; Lean files               *)
(* Liveness/AsyncInv.lean and Liveness/EntryInv.lean).                     *)
(***************************************************************************)
EXTENDS SimplexAsyncLivenessInv

(***************************************************************************)
(* Facts about the steps                                                   *)
(***************************************************************************)

\* The messages that p multicasts in step 3 and in step 2 are votes.
LEMMA CheckTimerMsgsAreVotes ==
  ASSUME NEW p, NEW m
  PROVE  /\ \A x \in CheckMsgs(p, m) : x.type = "vote"
         /\ \A x \in TimerMsgs(p) : x.type = "vote"
BY DEF CheckMsgs, TimerMsgs, VoteMsg

\* Let h be the iteration of p. A proposal among the messages of
\* NextIteration is the new proposal of p. Then p is the leader of h + 1, and
\* the proposal is for h + 1. It passes the checks of step 3.
LEMMA NextMsgsProposals ==
  ASSUME TypeOK, PendingType, NEW p \in Honest, NEW c, NEW c2 \in Seq(Block),
         NextIterationGuard(p, c, c2)
  PROVE  \A x \in NextMsgs(p, c, c2) :
           x.type = "propose" =>
             /\ x = NewProposal(p, c2)
             /\ p = Leader[iteration[p] + 1]
             /\ x.sender = p
             /\ x.h = iteration[p] + 1
             /\ x.chain \in Seq(Block)
             /\ ProposalPasses(x.h, x.chain, x.votes)
<1> SUFFICES ASSUME NEW x \in NextMsgs(p, c, c2), x.type = "propose"
             PROVE  /\ x = NewProposal(p, c2)
                    /\ p = Leader[iteration[p] + 1]
                    /\ x.sender = p
                    /\ x.h = iteration[p] + 1
                    /\ x.chain \in Seq(Block)
                    /\ ProposalPasses(x.h, x.chain, x.votes)
  OBVIOUS
<1>1. x = NewProposal(p, c2) /\ p = Leader[iteration[p] + 1]
  BY DEF NextMsgs, Notarized, Finalize
<1>2. p \in Processes /\ iteration[p] \in Nat
  BY DEF TypeOK, Honest
<1>3. NotarizedChain(view[p], c2) /\ Len(c2) = iteration[p] + 1
  BY <1>1 DEF NextIterationGuard
<1>4. QED
  BY <1>1, <1>2, <1>3, NewProposalFacts DEF PendingType

\* A step adds messages to the pool and to the views. It removes no message.
LEMMA StepMono ==
  ASSUME TypeOK, [Next]_vars
  PROVE  /\ sent \subseteq sent'
         /\ \A q \in Processes : view[q] \subseteq view'[q]
<1>1. CASE Next
  <2>1. ASSUME NEW p \in Honest, NEW m \in view[p], CheckProposal(p, m)
        PROVE  /\ sent \subseteq sent'
               /\ \A q \in Processes : view[q] \subseteq view'[q]
    BY <2>1, CheckProposalEffect DEF TypeOK, SentAfter, ViewAfter
  <2>2. ASSUME NEW p \in Honest, FireTimer(p)
        PROVE  /\ sent \subseteq sent'
               /\ \A q \in Processes : view[q] \subseteq view'[q]
    BY <2>2, FireTimerEffect DEF TypeOK, SentAfter, ViewAfter
  <2>3. ASSUME NEW p \in Honest, NEW c, NEW c2, NextIteration(p, c, c2)
        PROVE  /\ sent \subseteq sent'
               /\ \A q \in Processes : view[q] \subseteq view'[q]
    BY <2>3, NextIterationEffect DEF TypeOK, SentAfter, ViewAfter
  <2>4. ASSUME NEW p \in Honest, Deliver(p)
        PROVE  /\ sent \subseteq sent'
               /\ \A q \in Processes : view[q] \subseteq view'[q]
    BY <2>4, DeliverEffect DEF TypeOK
  <2>5. ASSUME NEW p \in Faulty, NEW c \in Honest, NEW m, FaultyStep(p, m, c)
        PROVE  /\ sent \subseteq sent'
               /\ \A q \in Processes : view[q] \subseteq view'[q]
    BY <2>5, FaultyStepEffect DEF TypeOK, Honest
  <2>6. ASSUME NEW p \in Honest, NEW tx \in Tx, Input(p, tx)
        PROVE  /\ sent \subseteq sent'
               /\ \A q \in Processes : view[q] \subseteq view'[q]
    BY <2>6, InputEffect
  <2>7. QED
    BY <1>1, <2>1, <2>2, <2>3, <2>4, <2>5, <2>6 DEF Next
<1>2. CASE UNCHANGED vars
  BY <1>2 DEF vars
<1>3. QED
  BY <1>1, <1>2

(***************************************************************************)
(* The proposals of the pool                                               *)
(***************************************************************************)

\* Each proposal of the pool is from the leader of its iteration h, with
\* 1 <= h <= the iteration of the leader. Its chain is a chain, and the
\* proposal passes the checks of step 3.
ProposalInv ==
  \A m \in sent : m.type = "propose" =>
    /\ m.sender = Leader[m.h]
    /\ m.h \in Nat
    /\ 1 <= m.h
    /\ m.h <= iteration[m.sender]
    /\ m.chain \in Seq(Block)
    /\ ProposalPasses(m.h, m.chain, m.votes)

THEOREM ProposalInvariant == Spec => []ProposalInv
<1>1. Init => ProposalInv
  <2> SUFFICES ASSUME Init PROVE ProposalInv
    OBVIOUS
  <2>1. Leader[1] \in Processes
    BY ConfigAssumption
  <2>2. iteration[Leader[1]] = 1
    BY <2>1 DEF Init
  <2>3. QED
    BY <2>2, InitProposalFacts DEF Init, ProposalInv
<1>2. ASSUME TypeOK, PendingType, ProposalInv, [Next]_vars PROVE ProposalInv'
  <2> USE <1>2
  <2>1. CASE Next
    <3>1. ASSUME NEW p \in Honest, NEW m \in view[p], CheckProposal(p, m)
          PROVE  ProposalInv'
      <4>1. /\ iteration' = iteration
            /\ ProposalPasses(m.h, m.chain, m.votes) => sent' = SentAfter(CheckMsgs(p, m))
            /\ ~ProposalPasses(m.h, m.chain, m.votes) => sent' = sent
        BY <3>1, CheckProposalEffect
      <4>2. \A x \in sent' : x.type = "propose" => x \in sent
        BY <4>1, CheckTimerMsgsAreVotes DEF SentAfter
      <4>3. QED
        BY <4>1, <4>2 DEF ProposalInv
    <3>2. ASSUME NEW p \in Honest, FireTimer(p)
          PROVE  ProposalInv'
      <4>1. iteration' = iteration /\ sent' = SentAfter(TimerMsgs(p))
        BY <3>2, FireTimerEffect
      <4>2. \A x \in sent' : x.type = "propose" => x \in sent
        BY <4>1, CheckTimerMsgsAreVotes DEF SentAfter
      <4>3. QED
        BY <4>1, <4>2 DEF ProposalInv
    <3>3. ASSUME NEW p \in Honest, NEW c, NEW c2 \in Seq(Block), NextIteration(p, c, c2)
          PROVE  ProposalInv'
      <4>1. /\ NextIterationGuard(p, c, c2)
            /\ sent' = SentAfter(NextMsgs(p, c, c2))
            /\ iteration' = [iteration EXCEPT ![p] = iteration[p] + 1]
        BY <3>3, NextIterationEffect
      <4>2. p \in Processes /\ iteration[p] \in Nat
        BY DEF TypeOK, Honest
      <4>3. \A q \in Processes : iteration'[q] \in Nat /\ iteration[q] <= iteration'[q]
        BY <4>1, <4>2 DEF TypeOK
      <4>4. iteration'[p] = iteration[p] + 1
        BY <4>1, <4>2 DEF TypeOK
      <4>5. \A x \in sent : x.type = "propose" => x.sender \in Processes
        BY ConfigAssumption DEF ProposalInv
      <4>6. \A x \in NextMsgs(p, c, c2) :
              x.type = "propose" =>
                /\ x.sender = Leader[x.h]
                /\ x.h \in Nat
                /\ 1 <= x.h
                /\ x.h <= iteration'[x.sender]
                /\ x.chain \in Seq(Block)
                /\ ProposalPasses(x.h, x.chain, x.votes)
        BY <3>3, <4>1, <4>2, <4>4, NextMsgsProposals
      <4>7. \A x \in sent :
              x.type = "propose" =>
                /\ x.sender = Leader[x.h]
                /\ x.h \in Nat
                /\ 1 <= x.h
                /\ x.h <= iteration'[x.sender]
                /\ x.chain \in Seq(Block)
                /\ ProposalPasses(x.h, x.chain, x.votes)
        BY <4>3, <4>5 DEF ProposalInv, TypeOK
      <4>8. QED
        BY <4>1, <4>6, <4>7 DEF ProposalInv, SentAfter
    <3>4. ASSUME NEW p \in Honest, Deliver(p)
          PROVE  ProposalInv'
      BY <3>4, DeliverEffect DEF ProposalInv
    <3>5. ASSUME NEW p \in Faulty, NEW c \in Honest, NEW m, FaultyStep(p, m, c)
          PROVE  ProposalInv'
      BY <3>5, FaultyStepEffect DEF ProposalInv
    <3>6. ASSUME NEW p \in Honest, NEW tx \in Tx, Input(p, tx)
          PROVE  ProposalInv'
      BY <3>6, InputEffect DEF ProposalInv
    <3>7. QED
      BY <2>1, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6 DEF Next, NextIterationChains, Chain
  <2>2. CASE UNCHANGED vars
    BY <2>2 DEF vars, ProposalInv
  <2>3. QED
    BY <2>1, <2>2
<1>3. QED
  BY <1>1, <1>2, TypeOKInv, PendingTypeInv, PTL DEF Spec

\* A leader sends at most one proposal for each iteration.
ProposalUnique ==
  \A m1, m2 \in sent :
    (m1.type = "propose" /\ m2.type = "propose" /\ m1.sender = m2.sender /\ m1.h = m2.h)
      => m1 = m2

THEOREM ProposalUniqueInv == Spec => []ProposalUnique
<1>1. Init => ProposalUnique
  BY DEF Init, ProposalUnique
<1>2. ASSUME TypeOK, PendingType, ProposalInv, ProposalUnique, [Next]_vars
      PROVE  ProposalUnique'
  <2> USE <1>2
  <2>1. CASE Next
    <3>1. ASSUME NEW p \in Honest, NEW m \in view[p], CheckProposal(p, m)
          PROVE  ProposalUnique'
      <4>1. /\ ProposalPasses(m.h, m.chain, m.votes) => sent' = SentAfter(CheckMsgs(p, m))
            /\ ~ProposalPasses(m.h, m.chain, m.votes) => sent' = sent
        BY <3>1, CheckProposalEffect
      <4>2. \A x \in sent' : x.type = "propose" => x \in sent
        BY <4>1, CheckTimerMsgsAreVotes DEF SentAfter
      <4>3. QED
        BY <4>2 DEF ProposalUnique
    <3>2. ASSUME NEW p \in Honest, FireTimer(p)
          PROVE  ProposalUnique'
      <4>1. sent' = SentAfter(TimerMsgs(p))
        BY <3>2, FireTimerEffect
      <4>2. \A x \in sent' : x.type = "propose" => x \in sent
        BY <4>1, CheckTimerMsgsAreVotes DEF SentAfter
      <4>3. QED
        BY <4>2 DEF ProposalUnique
    <3>3. ASSUME NEW p \in Honest, NEW c, NEW c2 \in Seq(Block), NextIteration(p, c, c2)
          PROVE  ProposalUnique'
      <4>1. NextIterationGuard(p, c, c2) /\ sent' = SentAfter(NextMsgs(p, c, c2))
        BY <3>3, NextIterationEffect
      <4>2. p \in Processes /\ iteration[p] \in Nat
        BY DEF TypeOK, Honest
      <4>3. \A x \in NextMsgs(p, c, c2) :
              x.type = "propose" =>
                /\ x = NewProposal(p, c2)
                /\ x.sender = p
                /\ x.h = iteration[p] + 1
        BY <3>3, <4>1, NextMsgsProposals
      <4>4. \A x \in sent : (x.type = "propose" /\ x.sender = p) => x.h <= iteration[p]
        BY DEF ProposalInv
      <4>5. SUFFICES ASSUME NEW m1 \in sent', NEW m2 \in sent',
                            m1.type = "propose", m2.type = "propose",
                            m1.sender = m2.sender, m1.h = m2.h
                     PROVE  m1 = m2
        BY DEF ProposalUnique
      <4>6. CASE m1 \in sent /\ m2 \in sent
        BY <4>5, <4>6 DEF ProposalUnique
      <4>7. CASE m1 \in NextMsgs(p, c, c2) /\ m2 \in NextMsgs(p, c, c2)
        BY <4>3, <4>5, <4>7
      <4>8. CASE m1 \in sent /\ m2 \in NextMsgs(p, c, c2)
        BY <4>2, <4>3, <4>4, <4>5, <4>8
      <4>9. CASE m1 \in NextMsgs(p, c, c2) /\ m2 \in sent
        BY <4>2, <4>3, <4>4, <4>5, <4>9
      <4>10. QED
        BY <4>1, <4>6, <4>7, <4>8, <4>9 DEF SentAfter
    <3>4. ASSUME NEW p \in Honest, Deliver(p)
          PROVE  ProposalUnique'
      BY <3>4, DeliverEffect DEF ProposalUnique
    <3>5. ASSUME NEW p \in Faulty, NEW c \in Honest, NEW m, FaultyStep(p, m, c)
          PROVE  ProposalUnique'
      BY <3>5, FaultyStepEffect DEF ProposalUnique
    <3>6. ASSUME NEW p \in Honest, NEW tx \in Tx, Input(p, tx)
          PROVE  ProposalUnique'
      BY <3>6, InputEffect DEF ProposalUnique
    <3>7. QED
      BY <2>1, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6 DEF Next, NextIterationChains, Chain
  <2>2. CASE UNCHANGED vars
    BY <2>2 DEF vars, ProposalUnique
  <2>3. QED
    BY <2>1, <2>2
<1>3. QED
  BY <1>1, <1>2, TypeOKInv, PendingTypeInv, ProposalInvariant, PTL DEF Spec

(***************************************************************************)
(* The checked proposals and the source of the votes                       *)
(***************************************************************************)

\* If a process checked a proposal in its iteration, its view has a proposal
\* of the leader for this iteration. If the proposal passes the checks, the
\* pool has the vote of the process for its last block.
CheckedInv ==
  \A q \in Processes : checkedProposal[q] =>
    \E m \in view[q] :
      /\ m.type = "propose"
      /\ m.sender = Leader[iteration[q]]
      /\ m.h = iteration[q]
      /\ (ProposalPasses(m.h, m.chain, m.votes) =>
            VoteMsg(MkVote(q, iteration[q], LastD(m.chain))) \in sent)

THEOREM CheckedInvariant == Spec => []CheckedInv
<1>1. Init => CheckedInv
  BY DEF Init, CheckedInv
<1>2. ASSUME TypeOK, CheckedInv, [Next]_vars PROVE CheckedInv'
  <2> USE <1>2
  <2>1. sent \subseteq sent' /\ \A q \in Processes : view[q] \subseteq view'[q]
    BY StepMono
  <2> SUFFICES ASSUME NEW q \in Processes, checkedProposal'[q]
               PROVE  \E m \in view'[q] :
                        /\ m.type = "propose"
                        /\ m.sender = Leader[iteration'[q]]
                        /\ m.h = iteration'[q]
                        /\ (ProposalPasses(m.h, m.chain, m.votes) =>
                              VoteMsg(MkVote(q, iteration'[q], LastD(m.chain))) \in sent')
    BY DEF CheckedInv
  <2>2. CASE checkedProposal[q] /\ iteration'[q] = iteration[q]
    <3>1. PICK m \in view[q] :
            /\ m.type = "propose"
            /\ m.sender = Leader[iteration[q]]
            /\ m.h = iteration[q]
            /\ (ProposalPasses(m.h, m.chain, m.votes) =>
                  VoteMsg(MkVote(q, iteration[q], LastD(m.chain))) \in sent)
      BY <2>2 DEF CheckedInv
    <3>2. QED
      BY <2>1, <2>2, <3>1
  <2>3. CASE ~(checkedProposal[q] /\ iteration'[q] = iteration[q])
    <3>1. CASE Next
      <4>1. ASSUME NEW p \in Honest, NEW m \in view[p], CheckProposal(p, m)
            PROVE  \E m2 \in view'[q] :
                     /\ m2.type = "propose"
                     /\ m2.sender = Leader[iteration'[q]]
                     /\ m2.h = iteration'[q]
                     /\ (ProposalPasses(m2.h, m2.chain, m2.votes) =>
                           VoteMsg(MkVote(q, iteration'[q], LastD(m2.chain))) \in sent')
        <5>1. /\ CheckProposalGuard(p, m)
              /\ checkedProposal' = [checkedProposal EXCEPT ![p] = TRUE]
              /\ iteration' = iteration
              /\ ProposalPasses(m.h, m.chain, m.votes) => sent' = SentAfter(CheckMsgs(p, m))
          BY <4>1, CheckProposalEffect
        <5>2. p \in Processes /\ m.type = "propose"
              /\ m.sender = Leader[iteration[p]] /\ m.h = iteration[p]
          BY <5>1 DEF Honest, CheckProposalGuard
        <5>3. q = p
          BY <2>3, <5>1 DEF TypeOK
        <5>4. m \in view'[q]
          BY <2>1, <5>2, <5>3
        <5>5. ProposalPasses(m.h, m.chain, m.votes) =>
                VoteMsg(MkVote(q, iteration'[q], LastD(m.chain))) \in sent'
          BY <5>1, <5>2, <5>3 DEF SentAfter, CheckMsgs
        <5>6. QED
          BY <5>1, <5>2, <5>3, <5>4, <5>5
      <4>2. ASSUME NEW p \in Honest, FireTimer(p)
            PROVE  FALSE
        BY <2>3, <4>2, FireTimerEffect
      <4>3. ASSUME NEW p \in Honest, NEW c, NEW c2, NextIteration(p, c, c2)
            PROVE  FALSE
        BY <2>3, <4>3, NextIterationEffect DEF TypeOK
      <4>4. ASSUME NEW p \in Honest, Deliver(p)
            PROVE  FALSE
        BY <2>3, <4>4, DeliverEffect
      <4>5. ASSUME NEW p \in Faulty, NEW c \in Honest, NEW m, FaultyStep(p, m, c)
            PROVE  FALSE
        BY <2>3, <4>5, FaultyStepEffect
      <4>6. ASSUME NEW p \in Honest, NEW tx \in Tx, Input(p, tx)
            PROVE  FALSE
        BY <2>3, <4>6, InputEffect
      <4>7. QED
        BY <3>1, <4>1, <4>2, <4>3, <4>4, <4>5, <4>6 DEF Next
    <3>2. CASE UNCHANGED vars
      BY <2>3, <3>2 DEF vars
    <3>3. QED
      BY <3>1, <3>2
  <2>4. QED
    BY <2>2, <2>3
<1>3. QED
  BY <1>1, <1>2, TypeOKInv, PTL DEF Spec

\* A vote of a process r for a block b # bot_h comes from a proposal of the
\* leader that r holds, and b is the last block of its chain.
VoteSrc ==
  \A r \in Processes : \A h, b :
    (VoteMsg(MkVote(r, h, b)) \in sent /\ b # Dummy(h)) =>
      \E m \in view[r] :
        /\ m.type = "propose"
        /\ m.sender = Leader[h]
        /\ m.h = h
        /\ ProposalPasses(h, m.chain, m.votes)
        /\ b = LastD(m.chain)

THEOREM VoteSrcInv == Spec => []VoteSrc
<1>1. Init => VoteSrc
  <2> SUFFICES ASSUME Init PROVE VoteSrc
    OBVIOUS
  <2>1. \A x \in sent : x.type = "propose"
    BY InitProposalFacts DEF Init
  <2>2. \A r, h, b : VoteMsg(MkVote(r, h, b)).type = "vote"
    BY DEF VoteMsg, MkVote
  <2>3. QED
    BY <2>1, <2>2 DEF VoteSrc
<1>2. ASSUME TypeOK, VoteSrc, [Next]_vars PROVE VoteSrc'
  <2> USE <1>2
  <2>1. sent \subseteq sent' /\ \A q \in Processes : view[q] \subseteq view'[q]
    BY StepMono
  <2> SUFFICES ASSUME NEW r \in Processes, NEW h, NEW b,
                      VoteMsg(MkVote(r, h, b)) \in sent', b # Dummy(h)
               PROVE  \E m \in view'[r] :
                        /\ m.type = "propose"
                        /\ m.sender = Leader[h]
                        /\ m.h = h
                        /\ ProposalPasses(h, m.chain, m.votes)
                        /\ b = LastD(m.chain)
    BY DEF VoteSrc
  <2>2. CASE VoteMsg(MkVote(r, h, b)) \in sent
    BY <2>1, <2>2 DEF VoteSrc
  <2>3. CASE VoteMsg(MkVote(r, h, b)) \notin sent
    <3>1. CASE Next
      <4>1. ASSUME NEW p \in Honest, NEW m \in view[p], CheckProposal(p, m)
            PROVE  \E m2 \in view'[r] :
                     /\ m2.type = "propose"
                     /\ m2.sender = Leader[h]
                     /\ m2.h = h
                     /\ ProposalPasses(h, m2.chain, m2.votes)
                     /\ b = LastD(m2.chain)
        <5>1. /\ CheckProposalGuard(p, m)
              /\ ProposalPasses(m.h, m.chain, m.votes) => sent' = SentAfter(CheckMsgs(p, m))
              /\ ~ProposalPasses(m.h, m.chain, m.votes) => sent' = sent
          BY <4>1, CheckProposalEffect
        <5>2. ProposalPasses(m.h, m.chain, m.votes)
          BY <2>3, <5>1
        <5>3. VoteMsg(MkVote(r, h, b)) \in CheckMsgs(p, m)
          BY <2>3, <5>1, <5>2 DEF SentAfter
        <5>4. r = p /\ h = m.h /\ b = LastD(m.chain)
          BY <5>3, VoteMsgFacts DEF CheckMsgs
        <5>5. m.type = "propose" /\ m.sender = Leader[iteration[p]] /\ m.h = iteration[p]
          BY <5>1 DEF CheckProposalGuard
        <5>6. m \in view'[r]
          BY <2>1, <5>4 DEF Honest
        <5>7. QED
          BY <5>2, <5>4, <5>5, <5>6
      <4>2. ASSUME NEW p \in Honest, FireTimer(p)
            PROVE  FALSE
        <5>1. sent' = SentAfter(TimerMsgs(p))
          BY <4>2, FireTimerEffect
        <5>2. VoteMsg(MkVote(r, h, b)) \in TimerMsgs(p)
          BY <2>3, <5>1 DEF SentAfter
        <5>3. QED
          BY <5>2, VoteMsgFacts DEF TimerMsgs
      <4>3. ASSUME NEW p \in Honest, NEW c, NEW c2, NextIteration(p, c, c2)
            PROVE  FALSE
        <5>1. sent' = SentAfter(NextMsgs(p, c, c2))
          BY <4>3, NextIterationEffect
        <5>2. VoteMsg(MkVote(r, h, b)) \in NextMsgs(p, c, c2)
          BY <2>3, <5>1 DEF SentAfter
        <5>3. VoteMsg(MkVote(r, h, b)).type = "vote"
          BY DEF VoteMsg, MkVote
        <5>4. QED
          BY <5>2, <5>3, ShapeOfMsgs
      <4>4. ASSUME NEW p \in Honest, Deliver(p)
            PROVE  FALSE
        BY <2>3, <4>4, DeliverEffect
      <4>5. ASSUME NEW p \in Faulty, NEW c \in Honest, NEW m, FaultyStep(p, m, c)
            PROVE  FALSE
        BY <2>3, <4>5, FaultyStepEffect
      <4>6. ASSUME NEW p \in Honest, NEW tx \in Tx, Input(p, tx)
            PROVE  FALSE
        BY <2>3, <4>6, InputEffect
      <4>7. QED
        BY <3>1, <4>1, <4>2, <4>3, <4>4, <4>5, <4>6 DEF Next
    <3>2. CASE UNCHANGED vars
      BY <2>3, <3>2 DEF vars
    <3>3. QED
      BY <3>1, <3>2
  <2>4. QED
    BY <2>2, <2>3
<1>3. QED
  BY <1>1, <1>2, TypeOKInv, PTL DEF Spec

=============================================================================
\* Modification History
\* Created Dec 18 2026 by hvanz (Hernán Vanzetto)
