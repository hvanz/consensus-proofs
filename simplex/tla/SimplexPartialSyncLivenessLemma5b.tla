---------------------- MODULE SimplexPartialSyncLivenessLemma5b ----------------------
(***************************************************************************)
(* Lemma 5b of the paper on PartialSync (design, Section 5.2; Lean file    *)
(* Liveness/Lemma5.lean).                                                  *)
(*                                                                         *)
(* Let the leader L_h be honest, and let it enter h at time e >= GST. Let  *)
(* each honest process enter h not more than Delta before e. Then, by      *)
(* time e + 3 Delta, the view of each honest process has the chain of the  *)
(* proposal of L_h as a finalized chain of height h. The proof reads the   *)
(* state at the time e + 3 Delta. By Lemma 5a, each honest process entered *)
(* h + 1 by e + 2 Delta. It entered h + 1 before its timer of h fired, so  *)
(* it sent the message finalize for h. The deadline of this message is at  *)
(* most e + 3 Delta. A forwarded chain that an honest process sent when it *)
(* entered h + 1 is the chain of the proposal, because no honest process   *)
(* voted for bot_h (Lemma 3), and the proposal of L_h is unique.           *)
(* L5bCore is the general form of the lemma, and the other proofs cite it. *)
(***************************************************************************)
EXTENDS SimplexPartialSyncLivenessLemma5a

L5bCore ==
  \A h \in Nat : \A e \in Nat :
    (/\ Leader[h] \in Honest
     /\ GST <= e
     /\ h \in DOMAIN enteredAt[Leader[h]]
     /\ enteredAt[Leader[h]][h] = e
     /\ \A q \in Honest : h \in DOMAIN enteredAt[q] => e <= enteredAt[q][h] + Delta
     /\ e + 3 * Delta < now) =>
      \E m \in sent :
        /\ m.type = "propose"
        /\ m.sender = Leader[h]
        /\ m.h = h
        /\ sentTime[m] = e
        /\ \A q \in Honest : FinalizedChain(view[q], m.chain) /\ Len(m.chain) = h + 1

(***************************************************************************)
(* The chain of the proposal                                               *)
(***************************************************************************)

\* If a set of messages has the finalize message for h of each honest
\* process, it has a finalization for h.
LEMMA L5bHonestFinalize ==
  ASSUME NEW M, NEW h, \A r \in Honest : Finalize(r, h) \in M
  PROVE  HasFinalization(M, h)
<1>1. Honest \in SUBSET Processes
  BY DEF Honest
<1>2. QED
  BY <1>1, HonestIsQuorum DEF HasFinalization

\* Let L_h be honest, and let m be its proposal for h. Let c be a notarized
\* chain of length h + 1 in the view of an honest process. Let this view have
\* a finalization for h. Then c is the chain of m. By Lemma 3, the block of c
\* at height h is not bot_h. So it is the last block of a proposal of L_h.
\* This proposal is m, because a leader sends one proposal for each
\* iteration.
LEMMA L5bChainOfProposal ==
  ASSUME PoolInv, VoteInv5, VoteSrc, ProposalUnique,
         NEW h \in Nat, 1 <= h, Leader[h] \in Honest,
         NEW m \in sent, m.type = "propose", m.sender = Leader[h], m.h = h,
         m.chain \in Seq(Block), ProposalPasses(h, m.chain, m.votes),
         NEW q \in Honest, NEW c \in Seq(Block),
         NotarizedChain(view[q], c), Len(c) = h + 1, HasFinalization(view[q], h)
  PROVE  c = m.chain
<1>1. Lemma1NoForgery
  BY PoolInvImpliesLemma1
<1>2. Len(c) \in Nat
  BY LenProperties
<1>3. h \in 1..(Len(c) - 1)
  BY <1>2
<1>4. HasNotarization(view[q], h, At(c, h))
  BY <1>3 DEF NotarizedChain
<1>5. view[q] \subseteq HonestView
  BY ViewSubsetHonestView
<1>6. HasNotarization(HonestView, h, At(c, h))
  BY <1>4, <1>5, HasNotarizationMono
<1>7. HasFinalization(HonestView, h)
  BY <1>5, HasFinalizationMono
<1>8. ~HasNotarization(HonestView, h, Dummy(h))
  BY <1>1, <1>7, Lemma3General
<1>9. At(c, h) # Dummy(h)
  BY <1>6, <1>8
<1>10. PICK Q \in SUBSET Processes :
         /\ IsQuorum(Q)
         /\ \A r \in Q : VoteMsg(MkVote(r, h, At(c, h))) \in HonestView
  BY <1>6 DEF HasNotarization
<1>11. PICK r \in Honest : r \in Q
  BY <1>10, QuorumHasHonest
<1>12. VoteMsg(MkVote(r, h, At(c, h))) \in sent
  BY <1>1, <1>10, <1>11, HonestVoteInPool
<1>13. r \in Processes
  BY DEF Honest
<1>14. PICK m3 \in view[r] :
         /\ m3.type = "propose"
         /\ m3.sender = Leader[h]
         /\ m3.h = h
         /\ ProposalPasses(h, m3.chain, m3.votes)
         /\ At(c, h) = LastD(m3.chain)
  BY <1>9, <1>12, <1>13 DEF VoteSrc
<1>15. m3 \in sent
  BY <1>14 DEF PoolInv, PoolInvAt
<1>16. m3 = m
  BY <1>14, <1>15 DEF ProposalUnique
<1>17. m.chain # << >> /\ Len(m.chain) = h + 1
  BY DEF ProposalPasses, IsBlockchain
<1>18. At(c, h) = At(m.chain, h)
  <2>1. LastD(m.chain) = m.chain[Len(m.chain)]
    BY <1>17 DEF LastD
  <2>2. QED
    BY <1>14, <1>16, <1>17, <2>1 DEF At
<1>19. IsBlockchain(c) /\ IsBlockchain(m.chain)
  BY DEF NotarizedChain, ProposalPasses
<1>20. QED
  BY <1>9, <1>17, <1>18, <1>19, ChainEqOfLast

(***************************************************************************)
(* The state at the time e + 3 Delta                                       *)
(***************************************************************************)

\* Lemma 5b in a state where the clock is e + 3 Delta, for a Tick step. The
\* step changes only the clock. So L5aCore in the state after the step gives
\* the entry times of the state before the step. The guard of Tick gives the
\* deadlines of the messages.
LEMMA L5bAtTick ==
  ASSUME CoreInv, L5aCore', TickGuard, now' = now + 1, enteredAt' = enteredAt,
         NEW h \in Nat, NEW e \in Nat,
         Leader[h] \in Honest, GST <= e,
         h \in DOMAIN enteredAt[Leader[h]], enteredAt[Leader[h]][h] = e,
         \A q \in Honest : h \in DOMAIN enteredAt[q] => e <= enteredAt[q][h] + Delta,
         now = e + 3 * Delta
  PROVE  \E m \in sent :
           /\ m.type = "propose"
           /\ m.sender = Leader[h]
           /\ m.h = h
           /\ sentTime[m] = e
           /\ \A q \in Honest : FinalizedChain(view[q], m.chain) /\ Len(m.chain) = h + 1
<1>1. /\ TypeOK
      /\ TimeInv
      /\ EntryInv
      /\ NotarizedSent
      /\ ViewClosed
      /\ ProposalInv
      /\ ProposalUnique
      /\ PoolInv
      /\ VoteInv5
      /\ VoteSrc
  BY DEF CoreInv, LiveInv, LiveAsyncInv, VoteInv
<1>2. /\ Delta \in Nat
      /\ GST \in Nat
      /\ TimerDelta \in Nat
      /\ Delta < TimerDelta
  BY TimingAssumption
<1>3. Leader[h] \in Processes
  BY DEF Honest
<1>4. /\ now \in Nat
      /\ iteration[Leader[h]] \in Nat
      /\ DOMAIN enteredAt[Leader[h]] = 1..iteration[Leader[h]]
  BY <1>1, <1>3, EntryFacts
<1>5. h \in 1..iteration[Leader[h]]
  BY <1>4
\* L_h multicast its proposal when it entered h.
<1>6. PICK m \in sent :
        /\ m.type = "propose"
        /\ m.sender = Leader[h]
        /\ m.h = h
        /\ sentTime[m] = enteredAt[Leader[h]][h]
  BY <1>1, <1>5 DEF EntryInv
<1>7. /\ m.chain \in Seq(Block)
      /\ ProposalPasses(h, m.chain, m.votes)
  BY <1>1, <1>6 DEF ProposalInv
<1>8. 1 <= h
  BY <1>5
\* By Lemma 5a, each honest process entered h + 1 by e + 2 Delta.
<1>9. \A q \in Honest : EnteredBy(q, h + 1, e + 2 * Delta)
  <2>1. EnteredBy(Leader[h], h, e)'
    BY DEF EnteredBy
  <2>2. e + 2 * Delta < now'
    BY <1>2, <1>4
  <2>3. \A q \in Honest : EnteredBy(q, h + 1, e + 2 * Delta)'
    BY <2>1, <2>2 DEF L5aCore
  <2>4. QED
    BY <2>3 DEF EnteredBy
\* Each honest process sent the finalize message for h by e + 2 Delta.
<1>10. \A q \in Honest :
         /\ Finalize(q, h) \in sent
         /\ sentTime[Finalize(q, h)] <= e + 2 * Delta
  <2>1. SUFFICES ASSUME NEW q \in Honest
                 PROVE  /\ Finalize(q, h) \in sent
                        /\ sentTime[Finalize(q, h)] <= e + 2 * Delta
    OBVIOUS
  <2>2. q \in Processes
    BY DEF Honest
  <2>3. /\ now \in Nat
        /\ iteration[q] \in Nat
        /\ DOMAIN enteredAt[q] = 1..iteration[q]
        /\ \A g \in DOMAIN enteredAt[q] : enteredAt[q][g] \in Nat /\ enteredAt[q][g] <= now
        /\ \A m2 \in sent : sentTime[m2] \in Nat /\ sentTime[m2] <= now
    BY <1>1, <2>2, EntryFacts
  <2>4. /\ h + 1 \in DOMAIN enteredAt[q]
        /\ enteredAt[q][h + 1] <= e + 2 * Delta
    BY <1>9, <2>1 DEF EnteredBy
  <2>5. h \in DOMAIN enteredAt[q]
    BY <1>8, <2>3, <2>4
  <2>6. e <= enteredAt[q][h] + Delta
    BY <2>1, <2>5
  <2>7. /\ enteredAt[q][h] \in Nat
        /\ enteredAt[q][h + 1] \in Nat
    BY <2>3, <2>4, <2>5
  <2>8. enteredAt[q][h + 1] < enteredAt[q][h] + 3 * TimerDelta
    BY <1>2, <2>4, <2>6, <2>7
  <2>9. h \in 1..(iteration[q] - 1)
    BY <1>8, <2>3, <2>4
  <2>10. /\ Finalize(q, h) \in sent
         /\ sentTime[Finalize(q, h)] <= enteredAt[q][h + 1]
    BY <1>1, <2>2, <2>8, <2>9 DEF EntryInv
  <2>11. sentTime[Finalize(q, h)] \in Nat
    BY <2>3, <2>10
  <2>12. QED
    BY <1>2, <2>4, <2>7, <2>10, <2>11
\* The deadline of a message that was sent by e + 2 Delta is at most the
\* clock.
<1>11. Max(GST, e + 2 * Delta + Delta) <= now
  BY <1>2, <1>4 DEF Max
<1>12. \A q \in Honest : \A r \in Honest : Finalize(r, h) \in view[q]
  <2>1. SUFFICES ASSUME NEW q \in Honest, NEW r \in Honest
                 PROVE  Finalize(r, h) \in view[q]
    OBVIOUS
  <2>2. e + 2 * Delta \in Nat
    BY <1>2
  <2>3. /\ Finalize(r, h) \in sent
        /\ sentTime[Finalize(r, h)] <= e + 2 * Delta
    BY <1>10
  <2>4. QED
    BY <1>1, <1>11, <2>2, <2>3, DeliveredBy
<1>13. \A q \in Honest : HasFinalization(view[q], h)
  BY <1>12, L5bHonestFinalize
\* L_h multicast a forwarded chain when it entered h + 1.
<1>14. PICK mL \in sent :
         /\ mL.type = "notarized"
         /\ mL.sender = Leader[h]
         /\ sentTime[mL] <= enteredAt[Leader[h]][h + 1]
         /\ Len(mL.chain) = h + 1
  <2>1. /\ h + 1 \in DOMAIN enteredAt[Leader[h]]
        /\ enteredAt[Leader[h]][h + 1] <= e + 2 * Delta
    BY <1>9 DEF EnteredBy
  <2>2. h + 1 \in 2..iteration[Leader[h]]
    BY <1>4, <1>8, <2>1
  <2>3. QED
    BY <1>1, <1>3, <2>2 DEF EntryInv
<1>15. \A q \in Honest : mL \in view[q]
  <2>1. /\ h + 1 \in DOMAIN enteredAt[Leader[h]]
        /\ enteredAt[Leader[h]][h + 1] <= e + 2 * Delta
    BY <1>9 DEF EnteredBy
  <2>2. /\ now \in Nat
        /\ \A g \in DOMAIN enteredAt[Leader[h]] : enteredAt[Leader[h]][g] \in Nat
        /\ \A m2 \in sent : sentTime[m2] \in Nat
    BY <1>1, <1>3, EntryFacts
  <2>3. /\ enteredAt[Leader[h]][h + 1] \in Nat
        /\ sentTime[mL] \in Nat
        /\ e + 2 * Delta \in Nat
    BY <1>2, <1>14, <2>1, <2>2
  <2>4. sentTime[mL] <= e + 2 * Delta
    BY <1>14, <2>1, <2>3
  <2>5. QED
    BY <1>1, <1>11, <1>14, <2>3, <2>4, DeliveredBy
<1>16. \A q \in Honest :
         /\ mL.chain \in Seq(Block)
         /\ NotarizedChain(view[q], mL.chain)
  <2>1. SUFFICES ASSUME NEW q \in Honest
                 PROVE  /\ mL.chain \in Seq(Block)
                        /\ NotarizedChain(view[q], mL.chain)
    OBVIOUS
  <2>2. q \in Processes
    BY DEF Honest
  <2>3. QED
    BY <1>1, <1>14, <1>15, <2>1, <2>2, ForwardedChain
\* The forwarded chain is the chain of the proposal.
<1>17. mL.chain = m.chain
  BY <1>1, <1>6, <1>7, <1>8, <1>13, <1>14, <1>16, L5bChainOfProposal
<1>18. \A q \in Honest : FinalizedChain(view[q], m.chain) /\ Len(m.chain) = h + 1
  <2>1. SUFFICES ASSUME NEW q \in Honest
                 PROVE  FinalizedChain(view[q], m.chain) /\ Len(m.chain) = h + 1
    OBVIOUS
  <2>2. NotarizedChain(view[q], m.chain)
    BY <1>16, <1>17
  <2>3. /\ Len(m.chain) = h + 1
        /\ 2 <= Len(m.chain)
        /\ Len(m.chain) - 1 = h
    BY <1>7, <1>8 DEF ProposalPasses
  <2>4. HasFinalization(view[q], Len(m.chain) - 1)
    BY <1>13, <2>1, <2>3
  <2>5. QED
    BY <2>2, <2>3, <2>4 DEF FinalizedChain
<1>19. QED
  BY <1>6, <1>18

(***************************************************************************)
(* The proof of L5bCore                                                    *)
(***************************************************************************)

\* The step of the induction has two cases. In the first case, the clock
\* is larger than e + 3 Delta before the step. Then the premise of L5bCore
\* holds before the step, because a new entry time is the clock, and the
\* other entry times do not change. The conclusion that holds before the
\* step also holds after the step. In the second case, the step is Tick,
\* and the clock before the step is e + 3 Delta. Then L5bAtTick applies.
LEMMA L5bStep ==
  ASSUME CoreInv, L5aCore', L5bCore, [PSNext]_psVars,
         NEW h \in Nat, NEW e \in Nat,
         Leader[h] \in Honest, GST <= e,
         h \in DOMAIN enteredAt'[Leader[h]], enteredAt'[Leader[h]][h] = e,
         \A q \in Honest : h \in DOMAIN enteredAt'[q] => e <= enteredAt'[q][h] + Delta,
         e + 3 * Delta < now'
  PROVE  \E m \in sent' :
           /\ m.type = "propose"
           /\ m.sender = Leader[h]
           /\ m.h = h
           /\ sentTime'[m] = e
           /\ \A q \in Honest : FinalizedChain(view'[q], m.chain) /\ Len(m.chain) = h + 1
<1>1. /\ TypeOK
      /\ TimeInv
  BY DEF CoreInv, LiveInv, LiveAsyncInv
<1>2. /\ now \in Nat
      /\ Delta \in Nat
  BY <1>1, TimingAssumption DEF TimeInv
<1>3. Leader[h] \in Processes
  BY DEF Honest
<1>4. CASE e + 3 * Delta < now
  <2>1. /\ sent \subseteq sent'
        /\ \A m \in sent : sentTime'[m] = sentTime[m]
        /\ \A q \in Processes : view[q] \subseteq view'[q]
        /\ \A p \in Processes : DOMAIN enteredAt[p] \subseteq DOMAIN enteredAt'[p]
        /\ \A p \in Processes : \A g \in DOMAIN enteredAt[p] : enteredAt'[p][g] = enteredAt[p][g]
        /\ \A p \in Processes :
             \A g \in DOMAIN enteredAt'[p] \ DOMAIN enteredAt[p] : enteredAt'[p][g] = now
    BY <1>1, PSStepFacts
  <2>2. h \in DOMAIN enteredAt[Leader[h]]
    <3>1. SUFFICES ASSUME h \notin DOMAIN enteredAt[Leader[h]]
                   PROVE  FALSE
      OBVIOUS
    <3>2. enteredAt'[Leader[h]][h] = now
      BY <1>3, <2>1, <3>1
    <3>3. QED
      BY <1>2, <1>4, <3>2, TimingAssumption
  <2>3. enteredAt[Leader[h]][h] = e
    BY <1>3, <2>1, <2>2
  <2>4. \A q \in Honest : h \in DOMAIN enteredAt[q] => e <= enteredAt[q][h] + Delta
    <3>1. SUFFICES ASSUME NEW q \in Honest, h \in DOMAIN enteredAt[q]
                   PROVE  e <= enteredAt[q][h] + Delta
      OBVIOUS
    <3>2. q \in Processes
      BY DEF Honest
    <3>3. /\ h \in DOMAIN enteredAt'[q]
          /\ enteredAt'[q][h] = enteredAt[q][h]
      BY <2>1, <3>1, <3>2
    <3>4. QED
      BY <3>3
  <2>5. PICK m \in sent :
          /\ m.type = "propose"
          /\ m.sender = Leader[h]
          /\ m.h = h
          /\ sentTime[m] = e
          /\ \A q \in Honest : FinalizedChain(view[q], m.chain) /\ Len(m.chain) = h + 1
    BY <1>4, <2>2, <2>3, <2>4 DEF L5bCore
  <2>6. m \in sent'
    BY <2>1, <2>5
  <2>7. sentTime'[m] = e
    BY <2>1, <2>5
  <2>8. \A q \in Honest : FinalizedChain(view'[q], m.chain) /\ Len(m.chain) = h + 1
    <3>1. SUFFICES ASSUME NEW q \in Honest
                   PROVE  FinalizedChain(view'[q], m.chain) /\ Len(m.chain) = h + 1
      OBVIOUS
    <3>2. q \in Processes
      BY DEF Honest
    <3>3. view[q] \subseteq view'[q]
      BY <2>1, <3>2
    <3>4. FinalizedChain(view[q], m.chain)
      BY <2>5, <3>1
    <3>5. QED
      BY <2>5, <3>1, <3>3, <3>4, FinalizedChainMono
  <2>9. QED
    BY <2>5, <2>6, <2>7, <2>8
<1>5. CASE ~(e + 3 * Delta < now)
  <2>1. /\ now' = now + 1
        /\ TickGuard
        /\ enteredAt' = enteredAt
        /\ sent' = sent
        /\ sentTime' = sentTime
        /\ view' = view
    <3>1. \/ now' = now
          \/ /\ now' = now + 1
             /\ TickGuard
             /\ enteredAt' = enteredAt
             /\ sent' = sent
             /\ sentTime' = sentTime
             /\ view' = view
      BY <1>1, StepOrTick
    <3>2. now' # now
      BY <1>2, <1>5
    <3>3. QED
      BY <3>1, <3>2
  <2>2. now = e + 3 * Delta
    BY <1>2, <1>5, <2>1
  <2>3. /\ h \in DOMAIN enteredAt[Leader[h]]
        /\ enteredAt[Leader[h]][h] = e
        /\ \A q \in Honest : h \in DOMAIN enteredAt[q] => e <= enteredAt[q][h] + Delta
    BY <2>1
  <2>4. PICK m \in sent :
          /\ m.type = "propose"
          /\ m.sender = Leader[h]
          /\ m.h = h
          /\ sentTime[m] = e
          /\ \A q \in Honest : FinalizedChain(view[q], m.chain) /\ Len(m.chain) = h + 1
    BY <2>1, <2>2, <2>3, L5bAtTick
  <2>5. QED
    BY <2>1, <2>4
<1>6. QED
  BY <1>4, <1>5

THEOREM L5bCoreInv == PSSpec => []L5bCore
<1>1. PSInit => L5bCore
  <2>1. SUFFICES ASSUME PSInit, NEW h \in Nat, NEW e \in Nat, e + 3 * Delta < now
                 PROVE  FALSE
    BY DEF L5bCore
  <2>2. now = 0
    BY <2>1 DEF PSInit
  <2>3. QED
    BY <2>1, <2>2, TimingAssumption
<1>2. ASSUME CoreInv, L5aCore', L5bCore, [PSNext]_psVars
      PROVE  L5bCore'
  <2>1. SUFFICES ASSUME NEW h \in Nat, NEW e \in Nat,
                        Leader[h] \in Honest, GST <= e,
                        h \in DOMAIN enteredAt'[Leader[h]], enteredAt'[Leader[h]][h] = e,
                        \A q \in Honest : h \in DOMAIN enteredAt'[q] => e <= enteredAt'[q][h] + Delta,
                        e + 3 * Delta < now'
                 PROVE  \E m \in sent' :
                          /\ m.type = "propose"
                          /\ m.sender = Leader[h]
                          /\ m.h = h
                          /\ sentTime'[m] = e
                          /\ \A q \in Honest :
                               FinalizedChain(view'[q], m.chain) /\ Len(m.chain) = h + 1
    BY DEF L5bCore
  <2>2. QED
    BY <1>2, <2>1, L5bStep
<1>3. QED
  BY <1>1, <1>2, CoreInvariant, L5aCoreInv, PTL DEF PSSpec

(***************************************************************************)
(* Lemma 5b as a statement of the specification                            *)
(***************************************************************************)

\* Lemma 5b as a statement of the specification. The hypothesis of L5bCore
\* about the entry times of the honest processes follows from Lemma 4.
THEOREM Lemma5bInv == PSSpec => []Lemma5bFinalized
<1>1. ASSUME CoreInv, L4Core, L5bCore PROVE Lemma5bFinalized
  <2>1. /\ TypeOK
        /\ TimeInv
    BY <1>1 DEF CoreInv, LiveInv, LiveAsyncInv
  <2>2. /\ Delta \in Nat
        /\ GST \in Nat
    BY TimingAssumption
  <2>3. SUFFICES ASSUME NEW h \in Nat \ {0},
                        Leader[h] \in Honest, h \in DOMAIN enteredAt[Leader[h]]
                 PROVE  LET t == enteredAt[Leader[h]][h] IN
                        (GST < t /\ t + 3 * Delta < now) =>
                          \A q \in Honest :
                            \E m \in sent :
                              /\ m.type = "propose"
                              /\ m.sender = Leader[h]
                              /\ m.h = h
                              /\ FinalizedChain(view[q], m.chain)
    BY DEF Lemma5bFinalized
  <2>4. Leader[h] \in Processes /\ h \in Nat
    BY <2>3 DEF Honest
  <2>5. /\ enteredAt[Leader[h]][h] \in Nat
        /\ now \in Nat
    BY <2>1, <2>3, <2>4, EntryFacts
  <2>6. PICK e \in Nat : e = enteredAt[Leader[h]][h]
    BY <2>5
  <2>7. SUFFICES ASSUME GST < e, e + 3 * Delta < now
                 PROVE  \A q \in Honest :
                          \E m \in sent :
                            /\ m.type = "propose"
                            /\ m.sender = Leader[h]
                            /\ m.h = h
                            /\ FinalizedChain(view[q], m.chain)
    BY <2>6
  <2>8. EnteredBy(Leader[h], h, e)
    BY <2>3, <2>5, <2>6 DEF EnteredBy
  <2>9. Max(GST, e + Delta) < now
    BY <2>2, <2>5, <2>7 DEF Max
  <2>10. \A q \in Honest : EnteredBy(q, h, Max(GST, e + Delta))
    BY <1>1, <2>4, <2>8, <2>9 DEF L4Core
  <2>11. \A q \in Honest : h \in DOMAIN enteredAt[q] => e <= enteredAt[q][h] + Delta
    <3>1. SUFFICES ASSUME NEW q \in Honest, h \in DOMAIN enteredAt[q]
                   PROVE  e <= enteredAt[q][h] + Delta
      OBVIOUS
    <3>2. q \in Processes
      BY DEF Honest
    <3>3. enteredAt[q][h] \in Nat
      BY <2>1, <3>1, <3>2, EntryFacts
    <3>4. enteredAt[q][h] <= Max(GST, e + Delta)
      BY <2>10, <3>1 DEF EnteredBy
    <3>5. Max(GST, e + Delta) = e + Delta
      BY <2>2, <2>7, MaxRight
    <3>6. Max(GST, enteredAt[q][h] + Delta) < now
      BY <2>2, <2>5, <2>7, <3>3, <3>4, <3>5 DEF Max
    <3>7. QED
      BY <1>1, <2>3, <2>4, <2>6, <2>7, <3>1, <3>2, <3>3, <3>6, EarlyEntry
  <2>12. PICK m \in sent :
           /\ m.type = "propose"
           /\ m.sender = Leader[h]
           /\ m.h = h
           /\ sentTime[m] = e
           /\ \A q \in Honest : FinalizedChain(view[q], m.chain) /\ Len(m.chain) = h + 1
    BY <1>1, <2>3, <2>4, <2>6, <2>7, <2>11 DEF L5bCore
  <2>13. QED
    BY <2>12
<1>2. QED
  BY <1>1, L4CoreInv, L5bCoreInv, CoreInvariant, PTL

=============================================================================
\* Modification History
\* Created Dec 18 2026 by hvanz (Hernán Vanzetto)
