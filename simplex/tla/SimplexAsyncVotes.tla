-------------------------- MODULE SimplexAsyncVotes --------------------------
(***************************************************************************)
(* The invariant VoteInv of the votes of a process (design, Section 5.1;   *)
(* Lean file Safety/Votes.lean). For each honest process p and height h:   *)
(* 1. A vote of p for a block other than bot_h is from an iteration before *)
(*    the current one, or from the current one with checkedProposal[p].    *)
(* 2. A vote of p for bot_h is from an iteration before the current one,   *)
(*    or from the current one with timerFired[p].                          *)
(* 3. A finalize message of p is from an iteration before the current one. *)
(* 4. The votes of p for blocks other than bot_h are equal.                *)
(* 5. p did not send both <finalize, h> and <vote, h, bot_h>.              *)
(*                                                                         *)
(* The proof also needs the heights of the messages of the pool to be      *)
(* natural numbers. This is the invariant SentHeights.                     *)
(***************************************************************************)
EXTENDS SimplexAsyncPool

(***************************************************************************)
(* Facts about the messages                                                *)
(***************************************************************************)

\* The messages of two votes are equal only for equal votes. A finalize
\* message is not a vote message, and it holds its sender and its height.
LEMMA VoteMsgFacts ==
  /\ \A p, h, b, q, h2, b2 :
       VoteMsg(MkVote(p, h, b)) = VoteMsg(MkVote(q, h2, b2)) => p = q /\ h = h2 /\ b = b2
  /\ \A p, h, q, h2, b : Finalize(p, h) # VoteMsg(MkVote(q, h2, b))
  /\ \A p, h, q, h2 : Finalize(p, h) = Finalize(q, h2) => p = q /\ h = h2
BY DEF VoteMsg, MkVote, Finalize

\* A finalize message of the messages of a step of NextIteration is the
\* message of p for its iteration, and the timer of p did not fire.
LEMMA FinalizeInNextMsgs ==
  ASSUME NEW p, NEW c, NEW c2, NEW q, NEW h, Finalize(q, h) \in NextMsgs(p, c, c2)
  PROVE  ~timerFired[p] /\ q = p /\ h = iteration[p]
<1>1. Finalize(q, h) # Notarized(p, c, VotesFor(view[p], c))
  BY DEF Notarized, Finalize
<1>2. Finalize(q, h) # NewProposal(p, c2)
  BY DEF NewProposal, Propose, Finalize
<1>3. Finalize(q, h) \in IF timerFired[p] THEN {} ELSE {Finalize(p, iteration[p])}
  BY <1>1, <1>2 DEF NextMsgs
<1>4. ~timerFired[p] /\ Finalize(q, h) = Finalize(p, iteration[p])
  BY <1>3
<1>5. QED
  BY <1>4 DEF Finalize

(***************************************************************************)
(* The heights of the messages of the pool                                 *)
(***************************************************************************)

SentHeights == \A m \in sent : m.h \in Nat

THEOREM SentHeightsInv == Spec => []SentHeights
<1>1. Init => SentHeights
  BY DEF Init, SentHeights, InitProposal, Propose
<1>2. ASSUME TypeOK, SentHeights, [Next]_vars PROVE SentHeights'
  <2> USE <1>2
  <2>1. CASE Next
    <3>1. ASSUME NEW p \in Honest, NEW m \in view[p], CheckProposal(p, m)
          PROVE  SentHeights'
      <4>1. p \in Processes /\ m.h = iteration[p] /\ iteration[p] \in Nat
        BY <3>1, CheckProposalEffect DEF TypeOK, Honest, CheckProposalGuard
      <4>2. \A x \in CheckMsgs(p, m) : x.h \in Nat
        BY <4>1 DEF CheckMsgs, VoteMsg, MkVote
      <4>3. QED
        BY <3>1, <4>2, CheckProposalEffect DEF SentHeights, SentAfter
    <3>2. ASSUME NEW p \in Honest, FireTimer(p)
          PROVE  SentHeights'
      <4>1. iteration[p] \in Nat
        BY DEF TypeOK, Honest
      <4>2. \A x \in TimerMsgs(p) : x.h \in Nat
        BY <4>1 DEF TimerMsgs, VoteMsg, MkVote
      <4>3. QED
        BY <3>2, <4>2, FireTimerEffect DEF SentHeights, SentAfter
    <3>3. ASSUME NEW p \in Honest, NEW c, NEW c2, NextIteration(p, c, c2)
          PROVE  SentHeights'
      <4>1. iteration[p] \in Nat
        BY DEF TypeOK, Honest
      <4>2. \A x \in NextMsgs(p, c, c2) : x.h \in Nat
        BY <4>1 DEF NextMsgs, Notarized, Finalize, NewProposal, Propose
      <4>3. QED
        BY <3>3, <4>2, NextIterationEffect DEF SentHeights, SentAfter
    <3>4. ASSUME NEW p \in Honest, Deliver(p)
          PROVE  SentHeights'
      BY <3>4, DeliverEffect DEF SentHeights
    <3>5. ASSUME NEW p \in Faulty, NEW c \in Honest, NEW m, FaultyStep(p, m, c)
          PROVE  SentHeights'
      BY <3>5, FaultyStepEffect DEF SentHeights
    <3>6. ASSUME NEW p \in Honest, NEW tx \in Tx, Input(p, tx)
          PROVE  SentHeights'
      BY <3>6, InputEffect DEF SentHeights
    <3>7. QED
      BY <2>1, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6 DEF Next
  <2>2. CASE UNCHANGED vars
    BY <2>2 DEF vars, SentHeights
  <2>3. QED
    BY <2>1, <2>2
<1>3. QED
  BY <1>1, <1>2, TypeOKInv, PTL DEF Spec

(***************************************************************************)
(* The invariant of the votes                                              *)
(***************************************************************************)

VoteInv1 ==
  \A p \in Processes : \A h, b :
    VoteMsg(MkVote(p, h, b)) \in sent /\ b # Dummy(h) =>
      h < iteration[p] \/ (h = iteration[p] /\ checkedProposal[p])

VoteInv2 ==
  \A p \in Processes : \A h :
    VoteMsg(MkVote(p, h, Dummy(h))) \in sent =>
      h < iteration[p] \/ (h = iteration[p] /\ timerFired[p])

VoteInv3 ==
  \A p \in Processes : \A h : Finalize(p, h) \in sent => h < iteration[p]

VoteInv4 ==
  \A p \in Processes : \A h, b, b2 :
    /\ VoteMsg(MkVote(p, h, b)) \in sent
    /\ VoteMsg(MkVote(p, h, b2)) \in sent
    /\ b # Dummy(h)
    /\ b2 # Dummy(h)
    => b = b2

VoteInv5 ==
  \A p \in Processes : \A h :
    ~(Finalize(p, h) \in sent /\ VoteMsg(MkVote(p, h, Dummy(h))) \in sent)

VoteInv == VoteInv1 /\ VoteInv2 /\ VoteInv3 /\ VoteInv4 /\ VoteInv5

LEMMA VoteInvInit == Init => VoteInv
BY DEF Init, VoteInv, VoteInv1, VoteInv2, VoteInv3, VoteInv4, VoteInv5, InitProposal, Propose,
       VoteMsg, MkVote, Finalize

\* Step 3 keeps the invariant.
LEMMA VoteInvCheckProposal ==
  ASSUME TypeOK, SentHeights, VoteInv,
         NEW p \in Honest, NEW m \in view[p], CheckProposal(p, m)
  PROVE  VoteInv'
<1>1. /\ CheckProposalGuard(p, m)
      /\ iteration' = iteration
      /\ timerFired' = timerFired
      /\ checkedProposal' = [checkedProposal EXCEPT ![p] = TRUE]
  BY CheckProposalEffect
<1>2. p \in Processes
  BY DEF Honest
<1>3. \A q \in Processes :
        /\ iteration'[q] = iteration[q]
        /\ timerFired'[q] = timerFired[q]
        /\ checkedProposal'[q] = IF q = p THEN TRUE ELSE checkedProposal[q]
  BY <1>1, <1>2 DEF TypeOK
<1>4. ~checkedProposal[p] /\ m.h = iteration[p]
  BY <1>1 DEF CheckProposalGuard
<1>5. iteration[p] \in Nat
  BY <1>2 DEF TypeOK
<1>6. CASE ~ProposalPasses(m.h, m.chain, m.votes)
  <2>1. sent' = sent
    BY <1>6, CheckProposalEffect
  <2>2. VoteInv1'
    BY <1>3, <2>1 DEF VoteInv, VoteInv1
  <2>3. VoteInv2'
    BY <1>3, <2>1 DEF VoteInv, VoteInv2
  <2>4. VoteInv3'
    BY <1>3, <2>1 DEF VoteInv, VoteInv3
  <2>5. VoteInv4'
    BY <2>1 DEF VoteInv, VoteInv4
  <2>6. VoteInv5'
    BY <2>1 DEF VoteInv, VoteInv5
  <2>7. QED
    BY <2>2, <2>3, <2>4, <2>5, <2>6 DEF VoteInv
<1>7. CASE ProposalPasses(m.h, m.chain, m.votes)
  <2>1. sent' = sent \cup {VoteMsg(MkVote(p, m.h, LastD(m.chain)))}
    BY <1>7, CheckProposalEffect DEF SentAfter, CheckMsgs
  <2>2. LastD(m.chain) # Dummy(m.h)
    BY <1>7 DEF ProposalPasses
  <2>3. VoteInv1'
    <3> SUFFICES ASSUME NEW q \in Processes, NEW h, NEW b,
                        VoteMsg(MkVote(q, h, b)) \in sent', b # Dummy(h)
                 PROVE  h < iteration'[q] \/ (h = iteration'[q] /\ checkedProposal'[q])
      BY DEF VoteInv1
    <3>1. CASE VoteMsg(MkVote(q, h, b)) \in sent
      BY <3>1, <1>3 DEF VoteInv, VoteInv1
    <3>2. CASE VoteMsg(MkVote(q, h, b)) = VoteMsg(MkVote(p, m.h, LastD(m.chain)))
      BY <3>2, <1>3, <1>4, VoteMsgFacts
    <3>3. QED
      BY <2>1, <3>1, <3>2
  <2>4. VoteInv2'
    <3> SUFFICES ASSUME NEW q \in Processes, NEW h,
                        VoteMsg(MkVote(q, h, Dummy(h))) \in sent'
                 PROVE  h < iteration'[q] \/ (h = iteration'[q] /\ timerFired'[q])
      BY DEF VoteInv2
    <3>1. CASE VoteMsg(MkVote(q, h, Dummy(h))) \in sent
      BY <3>1, <1>3 DEF VoteInv, VoteInv2
    <3>2. CASE VoteMsg(MkVote(q, h, Dummy(h))) = VoteMsg(MkVote(p, m.h, LastD(m.chain)))
      BY <3>2, <2>2, VoteMsgFacts
    <3>3. QED
      BY <2>1, <3>1, <3>2
  <2>5. VoteInv3'
    <3> SUFFICES ASSUME NEW q \in Processes, NEW h, Finalize(q, h) \in sent'
                 PROVE  h < iteration'[q]
      BY DEF VoteInv3
    <3>1. Finalize(q, h) \in sent
      BY <2>1, VoteMsgFacts
    <3>2. QED
      BY <3>1, <1>3 DEF VoteInv, VoteInv3
  <2>6. VoteInv4'
    <3> SUFFICES ASSUME NEW q \in Processes, NEW h, NEW b, NEW b2,
                        VoteMsg(MkVote(q, h, b)) \in sent',
                        VoteMsg(MkVote(q, h, b2)) \in sent',
                        b # Dummy(h), b2 # Dummy(h)
                 PROVE  b = b2
      BY DEF VoteInv4
    <3>1. CASE VoteMsg(MkVote(q, h, b)) \in sent /\ VoteMsg(MkVote(q, h, b2)) \in sent
      BY <3>1 DEF VoteInv, VoteInv4
    <3>2. CASE VoteMsg(MkVote(q, h, b)) = VoteMsg(MkVote(p, m.h, LastD(m.chain)))
                /\ VoteMsg(MkVote(q, h, b2)) \in sent
      <4>1. q = p /\ h = m.h
        BY <3>2, VoteMsgFacts
      <4>2. h < iteration[q] \/ (h = iteration[q] /\ checkedProposal[q])
        BY <3>2 DEF VoteInv, VoteInv1
      <4>3. QED
        BY <1>4, <1>5, <4>1, <4>2
    <3>3. CASE VoteMsg(MkVote(q, h, b)) \in sent
                /\ VoteMsg(MkVote(q, h, b2)) = VoteMsg(MkVote(p, m.h, LastD(m.chain)))
      <4>1. q = p /\ h = m.h
        BY <3>3, VoteMsgFacts
      <4>2. h < iteration[q] \/ (h = iteration[q] /\ checkedProposal[q])
        BY <3>3 DEF VoteInv, VoteInv1
      <4>3. QED
        BY <1>4, <1>5, <4>1, <4>2
    <3>4. CASE VoteMsg(MkVote(q, h, b)) = VoteMsg(MkVote(p, m.h, LastD(m.chain)))
                /\ VoteMsg(MkVote(q, h, b2)) = VoteMsg(MkVote(p, m.h, LastD(m.chain)))
      BY <3>4, VoteMsgFacts
    <3>5. QED
      BY <2>1, <3>1, <3>2, <3>3, <3>4
  <2>7. VoteInv5'
    <3> SUFFICES ASSUME NEW q \in Processes, NEW h,
                        Finalize(q, h) \in sent',
                        VoteMsg(MkVote(q, h, Dummy(h))) \in sent'
                 PROVE  FALSE
      BY DEF VoteInv5
    <3>1. Finalize(q, h) \in sent
      BY <2>1, VoteMsgFacts
    <3>2. CASE VoteMsg(MkVote(q, h, Dummy(h))) \in sent
      BY <3>1, <3>2 DEF VoteInv, VoteInv5
    <3>3. CASE VoteMsg(MkVote(q, h, Dummy(h))) = VoteMsg(MkVote(p, m.h, LastD(m.chain)))
      BY <2>2, <3>3, VoteMsgFacts
    <3>4. QED
      BY <2>1, <3>2, <3>3
  <2>8. QED
    BY <2>3, <2>4, <2>5, <2>6, <2>7 DEF VoteInv
<1>8. QED
  BY <1>6, <1>7

\* Step 2, when the timer fires, keeps the invariant.
LEMMA VoteInvFireTimer ==
  ASSUME TypeOK, SentHeights, VoteInv,
         NEW p \in Honest, FireTimer(p)
  PROVE  VoteInv'
<1>1. /\ FireTimerGuard(p)
      /\ timerFired' = [timerFired EXCEPT ![p] = TRUE]
      /\ sent' = sent \cup TimerMsgs(p)
      /\ iteration' = iteration
      /\ checkedProposal' = checkedProposal
  BY FireTimerEffect DEF SentAfter
<1>2. p \in Processes
  BY DEF Honest
<1>3. \A q \in Processes :
        /\ iteration'[q] = iteration[q]
        /\ checkedProposal'[q] = checkedProposal[q]
        /\ timerFired'[q] = IF q = p THEN TRUE ELSE timerFired[q]
  BY <1>1, <1>2 DEF TypeOK
<1>4. ~timerFired[p]
  BY <1>1 DEF FireTimerGuard
<1>5. iteration[p] \in Nat
  BY <1>2 DEF TypeOK
<1>6. \A x \in sent' : x \in sent \/ x = VoteMsg(MkVote(p, iteration[p], Dummy(iteration[p])))
  BY <1>1 DEF TimerMsgs
<1>7. VoteInv1'
  <2> SUFFICES ASSUME NEW q \in Processes, NEW h, NEW b,
                      VoteMsg(MkVote(q, h, b)) \in sent', b # Dummy(h)
               PROVE  h < iteration'[q] \/ (h = iteration'[q] /\ checkedProposal'[q])
    BY DEF VoteInv1
  <2>1. CASE VoteMsg(MkVote(q, h, b)) \in sent
    BY <2>1, <1>3 DEF VoteInv, VoteInv1
  <2>2. CASE VoteMsg(MkVote(q, h, b)) = VoteMsg(MkVote(p, iteration[p], Dummy(iteration[p])))
    BY <2>2, VoteMsgFacts
  <2>3. QED
    BY <1>6, <2>1, <2>2
<1>8. VoteInv2'
  <2> SUFFICES ASSUME NEW q \in Processes, NEW h,
                      VoteMsg(MkVote(q, h, Dummy(h))) \in sent'
               PROVE  h < iteration'[q] \/ (h = iteration'[q] /\ timerFired'[q])
    BY DEF VoteInv2
  <2>1. CASE VoteMsg(MkVote(q, h, Dummy(h))) \in sent
    BY <2>1, <1>3 DEF VoteInv, VoteInv2
  <2>2. CASE VoteMsg(MkVote(q, h, Dummy(h))) = VoteMsg(MkVote(p, iteration[p], Dummy(iteration[p])))
    BY <2>2, <1>3, VoteMsgFacts DEF Dummy
  <2>3. QED
    BY <1>6, <2>1, <2>2
<1>9. VoteInv3'
  <2> SUFFICES ASSUME NEW q \in Processes, NEW h, Finalize(q, h) \in sent'
               PROVE  h < iteration'[q]
    BY DEF VoteInv3
  <2>1. Finalize(q, h) \in sent
    BY <1>6, VoteMsgFacts
  <2>2. QED
    BY <2>1, <1>3 DEF VoteInv, VoteInv3
<1>10. VoteInv4'
  <2> SUFFICES ASSUME NEW q \in Processes, NEW h, NEW b, NEW b2,
                      VoteMsg(MkVote(q, h, b)) \in sent',
                      VoteMsg(MkVote(q, h, b2)) \in sent',
                      b # Dummy(h), b2 # Dummy(h)
               PROVE  b = b2
    BY DEF VoteInv4
  <2>1. VoteMsg(MkVote(q, h, b)) \in sent
    BY <1>6, VoteMsgFacts
  <2>2. VoteMsg(MkVote(q, h, b2)) \in sent
    BY <1>6, VoteMsgFacts
  <2>3. QED
    BY <2>1, <2>2 DEF VoteInv, VoteInv4
<1>11. VoteInv5'
  <2> SUFFICES ASSUME NEW q \in Processes, NEW h,
                      Finalize(q, h) \in sent',
                      VoteMsg(MkVote(q, h, Dummy(h))) \in sent'
               PROVE  FALSE
    BY DEF VoteInv5
  <2>1. Finalize(q, h) \in sent
    BY <1>6, VoteMsgFacts
  <2>2. CASE VoteMsg(MkVote(q, h, Dummy(h))) \in sent
    BY <2>1, <2>2 DEF VoteInv, VoteInv5
  <2>3. CASE VoteMsg(MkVote(q, h, Dummy(h))) = VoteMsg(MkVote(p, iteration[p], Dummy(iteration[p])))
    <3>1. q = p /\ h = iteration[p]
      BY <2>3, VoteMsgFacts DEF Dummy
    <3>2. h < iteration[q]
      BY <2>1, <3>1 DEF VoteInv, VoteInv3
    <3>3. QED
      BY <1>5, <3>1, <3>2
  <2>4. QED
    BY <1>6, <2>2, <2>3
<1>12. QED
  BY <1>7, <1>8, <1>9, <1>10, <1>11 DEF VoteInv

\* Step 4 keeps the invariant.
LEMMA VoteInvNextIteration ==
  ASSUME TypeOK, SentHeights, VoteInv,
         NEW p \in Honest, NEW c, NEW c2, NextIteration(p, c, c2)
  PROVE  VoteInv'
<1>1. /\ sent' = sent \cup NextMsgs(p, c, c2)
      /\ iteration' = [iteration EXCEPT ![p] = iteration[p] + 1]
      /\ timerFired' = [timerFired EXCEPT ![p] = FALSE]
      /\ checkedProposal' = [checkedProposal EXCEPT ![p] = FALSE]
  BY NextIterationEffect DEF SentAfter
<1>2. p \in Processes
  BY DEF Honest
<1>3. iteration[p] \in Nat
  BY <1>2 DEF TypeOK
<1>4. \A q \in Processes :
        /\ iteration'[q] = IF q = p THEN iteration[p] + 1 ELSE iteration[q]
        /\ timerFired'[q] = IF q = p THEN FALSE ELSE timerFired[q]
        /\ checkedProposal'[q] = IF q = p THEN FALSE ELSE checkedProposal[q]
  BY <1>1, <1>2 DEF TypeOK
<1>5. \A x \in NextMsgs(p, c, c2) : x.type # "vote"
  BY ShapeOfMsgs
<1>6. \A q, h, b : VoteMsg(MkVote(q, h, b)) \in sent' => VoteMsg(MkVote(q, h, b)) \in sent
  BY <1>1, <1>5 DEF VoteMsg, MkVote
<1>7. \A q \in Processes : iteration[q] \in Nat
  BY DEF TypeOK
<1>8. VoteInv1'
  <2> SUFFICES ASSUME NEW q \in Processes, NEW h, NEW b,
                      VoteMsg(MkVote(q, h, b)) \in sent', b # Dummy(h)
               PROVE  h < iteration'[q] \/ (h = iteration'[q] /\ checkedProposal'[q])
    BY DEF VoteInv1
  <2>1. VoteMsg(MkVote(q, h, b)) \in sent
    BY <1>6
  <2>2. h \in Nat
    BY <2>1 DEF SentHeights, VoteMsg, MkVote
  <2>3. h < iteration[q] \/ (h = iteration[q] /\ checkedProposal[q])
    BY <2>1 DEF VoteInv, VoteInv1
  <2>4. CASE q = p
    BY <1>4, <1>7, <2>2, <2>3, <2>4
  <2>5. CASE q # p
    BY <1>4, <2>3, <2>5
  <2>6. QED
    BY <2>4, <2>5
<1>9. VoteInv2'
  <2> SUFFICES ASSUME NEW q \in Processes, NEW h,
                      VoteMsg(MkVote(q, h, Dummy(h))) \in sent'
               PROVE  h < iteration'[q] \/ (h = iteration'[q] /\ timerFired'[q])
    BY DEF VoteInv2
  <2>1. VoteMsg(MkVote(q, h, Dummy(h))) \in sent
    BY <1>6
  <2>2. h \in Nat
    BY <2>1 DEF SentHeights, VoteMsg, MkVote
  <2>3. h < iteration[q] \/ (h = iteration[q] /\ timerFired[q])
    BY <2>1 DEF VoteInv, VoteInv2
  <2>4. CASE q = p
    BY <1>4, <1>7, <2>2, <2>3, <2>4
  <2>5. CASE q # p
    BY <1>4, <2>3, <2>5
  <2>6. QED
    BY <2>4, <2>5
<1>10. VoteInv3'
  <2> SUFFICES ASSUME NEW q \in Processes, NEW h, Finalize(q, h) \in sent'
               PROVE  h < iteration'[q]
    BY DEF VoteInv3
  <2>1. CASE Finalize(q, h) \in sent
    <3>1. h \in Nat
      BY <2>1 DEF SentHeights, Finalize
    <3>2. h < iteration[q]
      BY <2>1 DEF VoteInv, VoteInv3
    <3>3. QED
      BY <1>4, <1>7, <3>1, <3>2
  <2>2. CASE Finalize(q, h) \in NextMsgs(p, c, c2)
    <3>1. q = p /\ h = iteration[p]
      BY <2>2, FinalizeInNextMsgs
    <3>2. QED
      BY <1>3, <1>4, <3>1
  <2>3. QED
    BY <1>1, <2>1, <2>2
<1>11. VoteInv4'
  <2> SUFFICES ASSUME NEW q \in Processes, NEW h, NEW b, NEW b2,
                      VoteMsg(MkVote(q, h, b)) \in sent',
                      VoteMsg(MkVote(q, h, b2)) \in sent',
                      b # Dummy(h), b2 # Dummy(h)
               PROVE  b = b2
    BY DEF VoteInv4
  <2>1. VoteMsg(MkVote(q, h, b)) \in sent
    BY <1>6
  <2>2. VoteMsg(MkVote(q, h, b2)) \in sent
    BY <1>6
  <2>3. QED
    BY <2>1, <2>2 DEF VoteInv, VoteInv4
<1>12. VoteInv5'
  <2> SUFFICES ASSUME NEW q \in Processes, NEW h,
                      Finalize(q, h) \in sent',
                      VoteMsg(MkVote(q, h, Dummy(h))) \in sent'
               PROVE  FALSE
    BY DEF VoteInv5
  <2>1. VoteMsg(MkVote(q, h, Dummy(h))) \in sent
    BY <1>6
  <2>2. CASE Finalize(q, h) \in sent
    BY <2>1, <2>2 DEF VoteInv, VoteInv5
  <2>3. CASE Finalize(q, h) \in NextMsgs(p, c, c2)
    <3>1. ~timerFired[p] /\ q = p /\ h = iteration[p]
      BY <2>3, FinalizeInNextMsgs
    <3>2. h < iteration[q] \/ (h = iteration[q] /\ timerFired[q])
      BY <2>1 DEF VoteInv, VoteInv2
    <3>3. QED
      BY <1>3, <3>1, <3>2
  <2>4. QED
    BY <1>1, <2>2, <2>3
<1>13. QED
  BY <1>8, <1>9, <1>10, <1>11, <1>12 DEF VoteInv

LEMMA VoteInvNext ==
  ASSUME TypeOK, SentHeights, VoteInv, Next
  PROVE  VoteInv'
<1>1. ASSUME NEW p \in Honest, NEW m \in view[p], CheckProposal(p, m)
      PROVE  VoteInv'
  BY <1>1, VoteInvCheckProposal
<1>2. ASSUME NEW p \in Honest, FireTimer(p)
      PROVE  VoteInv'
  BY <1>2, VoteInvFireTimer
<1>3. ASSUME NEW p \in Honest, NEW c, NEW c2, NextIteration(p, c, c2)
      PROVE  VoteInv'
  BY <1>3, VoteInvNextIteration
<1>4. ASSUME NEW p \in Honest, Deliver(p)
      PROVE  VoteInv'
  BY <1>4, DeliverEffect DEF VoteInv, VoteInv1, VoteInv2, VoteInv3, VoteInv4, VoteInv5
<1>5. ASSUME NEW p \in Faulty, NEW c \in Honest, NEW m, FaultyStep(p, m, c)
      PROVE  VoteInv'
  BY <1>5, FaultyStepEffect DEF VoteInv, VoteInv1, VoteInv2, VoteInv3, VoteInv4, VoteInv5
<1>6. ASSUME NEW p \in Honest, NEW tx \in Tx, Input(p, tx)
      PROVE  VoteInv'
  BY <1>6, InputEffect DEF VoteInv, VoteInv1, VoteInv2, VoteInv3, VoteInv4, VoteInv5
<1>7. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6 DEF Next

THEOREM VoteInvariant == Spec => []VoteInv
<1>1. Init => VoteInv
  BY VoteInvInit
<1>2. ASSUME TypeOK, SentHeights, VoteInv, [Next]_vars PROVE VoteInv'
  <2> USE <1>2
  <2>1. CASE Next
    BY <2>1, VoteInvNext
  <2>2. CASE UNCHANGED vars
    BY <2>2 DEF VoteInv, VoteInv1, VoteInv2, VoteInv3, VoteInv4, VoteInv5, vars
  <2>3. QED
    BY <2>1, <2>2
<1>3. QED
  BY <1>1, <1>2, TypeOKInv, SentHeightsInv, PTL DEF Spec

=============================================================================
\* Modification History
\* Created Dec 18 2026 by hvanz (Hernán Vanzetto)
