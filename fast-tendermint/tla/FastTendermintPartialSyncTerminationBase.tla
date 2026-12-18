---------- MODULE FastTendermintPartialSyncTerminationBase -----------
(***************************************************************************)
(* This module proves TSpec => []TermInv. It also proves the facts that    *)
(* the later termination proofs use: the first entry time of a round, and  *)
(* the counting over a set of messages.                                    *)
(*                                                                         *)
(* TermInv is in FastTendermintPartialSyncInv. The proof is an             *)
(* induction. Each action of TNext has a step lemma, and TFaultyStep has   *)
(* its own lemma.                                                          *)
(*                                                                         *)
(* NO PROOF HERE UNFOLDS Messages, Proposals OR Precommits. The proofs use *)
(* ASSUME MessageFields for the fields of a message in Messages.           *)
(***************************************************************************)
EXTENDS FastTendermintPartialSyncInv, FastTendermintCounting,
        FiniteSetTheorems, NaturalsInduction, TLAPS

(***************************************************************************)
(* Facts about constants and messages                                      *)
(***************************************************************************)

LEMMA TimeFacts ==
  /\ Delta \in Nat /\ Delta > 0 /\ GST \in Nat
  /\ OFF = -1
  /\ \A r \in Rounds :
       /\ TimeoutPropose(r) \in Nat /\ TimeoutPropose(r) >= 1
       /\ TimeoutPrecommit(r) \in Nat /\ TimeoutPrecommit(r) >= 1
<1>1. \A r \in Rounds : r * TDeltaPropose \in Nat /\ r * TDeltaPrecommit \in Nat
  BY TDeltaProposeType, TDeltaPrecommitType DEF Rounds
<1>2. QED
  BY <1>1, DeltaType, GSTType, T0ProposeType, T0PrecommitType
  DEF TimeoutPropose, TimeoutPrecommit, OFF

LEMMA MsgFields ==
  ASSUME NEW s, NEW r, NEW x, NEW vr
  PROVE  /\ Precommit(s, r, x).type = "PRECOMMIT" /\ Precommit(s, r, x).sender = s
         /\ Precommit(s, r, x).round = r /\ Precommit(s, r, x).value = x
         /\ Proposal(s, r, x, vr).type = "PROPOSAL" /\ Proposal(s, r, x, vr).sender = s
         /\ Proposal(s, r, x, vr).round = r /\ Proposal(s, r, x, vr).value = x
         /\ Proposal(s, r, x, vr).vr = vr
  BY DEF Precommit, Proposal

\* Each process is either correct or faulty, and not both.
LEMMA CorrectFaulty ==
  /\ Correct \subseteq Processes
  /\ Correct \cap Faulty = {}
  /\ Faulty \subseteq Processes
  BY FaultyType DEF Correct

LEMMA ValueUniverseMono ==
  ASSUME NEW S, NEW T, S \subseteq T
  PROVE  /\ ValueUniverse(S) \subseteq ValueUniverse(T)
         /\ Values \cup {nil} \subseteq ValueUniverse(S)
         /\ \A m \in S : m.value \in ValueUniverse(T)
  BY DEF ValueUniverse, PValues

(***************************************************************************)
(* Counting over a set of messages                                         *)
(***************************************************************************)

LEMMA AmongProcesses ==
  ASSUME NEW E, \A m \in E : m.sender \in Processes, NEW r, NEW v
  PROVE  /\ SendersAmong(E, r, v) \in SUBSET Processes
         /\ AnySendersAmong(E, r) \in SUBSET Processes
  BY DEF SendersAmong, AnySendersAmong

LEMMA AmongMono ==
  ASSUME NEW E, NEW F, E \subseteq F, \A m \in F : m.sender \in Processes, NEW r, NEW v
  PROVE  /\ SmallAmong(E, r, v) => SmallAmong(F, r, v)
         /\ LargeAmong(E, r, v) => LargeAmong(F, r, v)
         /\ LargeAnyAmong(E, r) => LargeAnyAmong(F, r)
<1>1. /\ SendersAmong(E, r, v) \subseteq SendersAmong(F, r, v)
      /\ AnySendersAmong(E, r) \subseteq AnySendersAmong(F, r)
  BY DEF SendersAmong, AnySendersAmong
<1>2. /\ SendersAmong(F, r, v) \in SUBSET Processes
      /\ AnySendersAmong(F, r) \in SUBSET Processes
  BY AmongProcesses
<1>3. /\ SendersAmong(E, r, v) \in SUBSET Processes
      /\ AnySendersAmong(E, r) \in SUBSET Processes
  BY <1>1, <1>2
<1>4. /\ Cardinality(SendersAmong(E, r, v)) <= Cardinality(SendersAmong(F, r, v))
      /\ Cardinality(AnySendersAmong(E, r)) <= Cardinality(AnySendersAmong(F, r))
  BY <1>1, <1>2, SubsetOfProcesses, FS_Subset
<1>5. /\ Cardinality(SendersAmong(E, r, v)) \in Nat
      /\ Cardinality(SendersAmong(F, r, v)) \in Nat
      /\ Cardinality(AnySendersAmong(E, r)) \in Nat
      /\ Cardinality(AnySendersAmong(F, r)) \in Nat
  BY <1>2, <1>3, SubsetOfProcesses
<1>6. QED
  BY <1>4, <1>5, ProcessesFacts DEF SmallAmong, LargeAmong, LargeAnyAmong

\* A set of 2f + 1 senders has a correct sender.
LEMMA SmallAmongCorrect ==
  ASSUME NEW E, \A m \in E : m.sender \in Processes, NEW r, NEW v, SmallAmong(E, r, v)
  PROVE  \E m \in E : /\ m.type = "PRECOMMIT" /\ m.round = r /\ m.value = v
                      /\ m.sender \in Correct
<1>1. SendersAmong(E, r, v) \in SUBSET Processes
  BY AmongProcesses
<1>2. Cardinality(SendersAmong(E, r, v) \cap Correct) >= f + 1
  BY <1>1, SmallHasCorrect DEF SmallAmong
<1>3. SendersAmong(E, r, v) \cap Correct # {}
  <2>1. IsFiniteSet(SendersAmong(E, r, v) \cap Correct)
    BY <1>1, SubsetOfProcesses
  <2>2. QED
    BY <1>2, <2>1, ProcessesFacts, FS_EmptySet
<1>4. PICK q \in SendersAmong(E, r, v) \cap Correct : TRUE
  BY <1>3
<1>5. QED
  BY <1>4 DEF SendersAmong

\* A set of n - f senders has a correct sender.
LEMMA LargeAnyAmongCorrect ==
  ASSUME NEW E, \A m \in E : m.sender \in Processes, NEW r, LargeAnyAmong(E, r)
  PROVE  \E m \in E : m.type = "PRECOMMIT" /\ m.round = r /\ m.sender \in Correct
<1>1. AnySendersAmong(E, r) \in SUBSET Processes
  BY AmongProcesses
<1>2. Cardinality(AnySendersAmong(E, r)) >= 2 * f + 1
  BY <1>1, LargeIsSmall, SubsetOfProcesses, ProcessesFacts DEF LargeAnyAmong
<1>3. Cardinality(AnySendersAmong(E, r) \cap Correct) >= f + 1
  BY <1>1, <1>2, SmallHasCorrect
<1>4. AnySendersAmong(E, r) \cap Correct # {}
  <2>1. IsFiniteSet(AnySendersAmong(E, r) \cap Correct)
    BY <1>1, SubsetOfProcesses
  <2>2. QED
    BY <1>3, <2>1, ProcessesFacts, FS_EmptySet
<1>5. PICK q \in AnySendersAmong(E, r) \cap Correct : TRUE
  BY <1>4
<1>6. QED
  BY <1>5 DEF AnySendersAmong

\* If E has n - f senders and CanCommit is TRUE, then E has n - 3f senders for
\* v. Because n - 3f >= 2f + 1, these senders are a small quorum.
LEMMA CanCommitAmong ==
  ASSUME NEW S, NEW E, E \subseteq S, \A m \in S : m.sender \in Processes,
         NEW r, NEW v, CanCommit(S, r, v), LargeAnyAmong(E, r)
  PROVE  /\ Cardinality(SendersAmong(E, r, v)) >= n - 3 * f
         /\ SmallAmong(E, r, v)
<1> DEFINE All == AnySendersAmong(E, r)
           Yes == SendersAmong(E, r, v)
           No  == { m.sender : m \in { mm \in E : /\ mm.type  = "PRECOMMIT"
                                                  /\ mm.round = r
                                                  /\ mm.value # v } }
<1>1. /\ All \in SUBSET Processes /\ Yes \in SUBSET Processes
      /\ No \in SUBSET Processes
  BY DEF AnySendersAmong, SendersAmong
<1>2. All \subseteq Yes \cup No
  BY DEF AnySendersAmong, SendersAmong
<1>3. No \cap Correct \subseteq OtherVoters(S, r, v)
  BY DEF OtherVoters
<1>4. Cardinality(No \cap Correct) <= f
  <2>1. OtherVoters(S, r, v) \in SUBSET Correct
    BY DEF OtherVoters
  <2>2. Cardinality(No \cap Correct) <= Cardinality(OtherVoters(S, r, v))
    BY <1>3, <2>1, ProcessesFacts, FS_Subset
  <2>3. Cardinality(No \cap Correct) \in Nat /\ Cardinality(OtherVoters(S, r, v)) \in Nat
    BY <1>1, <2>1, SubsetOfProcesses DEF Correct
  <2>4. QED
    BY <2>2, <2>3, ProcessesFacts DEF CanCommit
<1>5. Cardinality(No) <= 2 * f
  <2>1. Cardinality(No \cap Correct) >= Cardinality(No) - Cardinality(Faulty)
    BY <1>1, CorrectShare
  <2>2. QED
    BY <1>1, <1>4, <2>1, ProcessesFacts, SubsetOfProcesses
<1>6. Cardinality(All) <= Cardinality(Yes) + Cardinality(No)
  <2>1. /\ IsFiniteSet(Yes) /\ IsFiniteSet(No) /\ IsFiniteSet(Yes \cup No)
        /\ Cardinality(Yes \cap No) \in Nat
    BY <1>1, SubsetOfProcesses
  <2>2. Cardinality(Yes \cup No) <= Cardinality(Yes) + Cardinality(No)
    BY <1>1, <2>1, FS_Union, SubsetOfProcesses
  <2>3. Cardinality(All) <= Cardinality(Yes \cup No)
    BY <1>2, <2>1, FS_Subset
  <2>4. QED
    BY <1>1, <2>2, <2>3, SubsetOfProcesses
<1>7. Cardinality(Yes) >= n - 3 * f
  BY <1>1, <1>5, <1>6, ProcessesFacts, SubsetOfProcesses DEF LargeAnyAmong
<1>8. QED
  BY <1>1, <1>7, ProcessesFacts, SubsetOfProcesses DEF SmallAmong

LEMMA FreshMono ==
  ASSUME NEW S, NEW T, S \subseteq T
  PROVE  /\ \A r : ProposalsFromProposerAmong(S, r) \subseteq ProposalsFromProposerAmong(T, r)
         /\ \A v : FreshProposalIn(S, v) => FreshProposalIn(T, v)
  BY DEF ProposalsFromProposerAmong, FreshProposalIn

LEMMA SentByMono ==
  ASSUME NEW E, NEW F, NEW st, NEW st2, NEW t, E \subseteq F, \A m \in E : st2[m] = st[m]
  PROVE  SentBy(E, st, t) \subseteq SentBy(F, st2, t)
  BY DEF SentBy

(***************************************************************************)
(* Steps that only add messages                                            *)
(***************************************************************************)

\* In a step that satisfies MsgGrow, `sent` and each rcvd[q] grow, and the
\* send time of an old message does not change.
MsgGrow ==
  /\ sent \subseteq sent'
  /\ \A m \in sent : sentTime'[m] = sentTime[m]
  /\ \A q \in Correct : rcvd[q] \subseteq rcvd'[q]
  /\ SentSenders'
  /\ RcvdInSent'

\* GrowOK says that the quorums and the proposals stay TRUE in a step that
\* only adds messages.
GrowOK ==
  /\ \A q \in Correct : \A r, v : SmallAmong(rcvd[q], r, v) => SmallAmong(rcvd'[q], r, v)
  /\ \A q \in Correct : \A r, v : LargeAmong(rcvd[q], r, v) => LargeAmong(rcvd'[q], r, v)
  /\ \A q \in Correct : \A r : LargeAnyAmong(rcvd[q], r) => LargeAnyAmong(rcvd'[q], r)
  /\ \A q \in Correct : \A r, t :
       LargeAnyAmong(SentBy(rcvd[q], sentTime, t), r) =>
         LargeAnyAmong(SentBy(rcvd'[q], sentTime', t), r)
  /\ \A v : FreshProposalIn(sent, v) => FreshProposalIn(sent', v)
  /\ \A q \in Correct : \A v : FreshProposalIn(rcvd[q], v) => FreshProposalIn(rcvd'[q], v)
  /\ \A r : ProposalsFromProposerAmong(sent, r) \subseteq ProposalsFromProposerAmong(sent', r)

LEMMA GrowFacts ==
  ASSUME TermInv, MsgGrow
  PROVE  GrowOK
<1>1. \A q \in Correct : \A m \in rcvd'[q] : m.sender \in Processes
  BY DEF MsgGrow, SentSenders, RcvdInSent
<1>2. ASSUME NEW q \in Correct, NEW r, NEW v
      PROVE  /\ SmallAmong(rcvd[q], r, v) => SmallAmong(rcvd'[q], r, v)
             /\ LargeAmong(rcvd[q], r, v) => LargeAmong(rcvd'[q], r, v)
             /\ LargeAnyAmong(rcvd[q], r) => LargeAnyAmong(rcvd'[q], r)
  <2>1. rcvd[q] \subseteq rcvd'[q]
    BY DEF MsgGrow
  <2>2. QED
    BY <1>1, <2>1, AmongMono
<1>3. ASSUME NEW q \in Correct, NEW r, NEW t,
             LargeAnyAmong(SentBy(rcvd[q], sentTime, t), r)
      PROVE  LargeAnyAmong(SentBy(rcvd'[q], sentTime', t), r)
  <2>1. \A m \in rcvd[q] : sentTime'[m] = sentTime[m]
    BY DEF MsgGrow, TermInv, RcvdInSent
  <2>2. SentBy(rcvd[q], sentTime, t) \subseteq SentBy(rcvd'[q], sentTime', t)
    BY <2>1, SentByMono DEF MsgGrow
  <2>3. \A m \in SentBy(rcvd'[q], sentTime', t) : m.sender \in Processes
    BY <1>1 DEF SentBy
  <2>4. QED
    BY <1>3, <2>2, <2>3, AmongMono
<1>4. \A v : FreshProposalIn(sent, v) => FreshProposalIn(sent', v)
  BY FreshMono DEF MsgGrow
<1>5. \A q \in Correct : \A v : FreshProposalIn(rcvd[q], v) => FreshProposalIn(rcvd'[q], v)
  BY FreshMono DEF MsgGrow
<1>6. \A r : ProposalsFromProposerAmong(sent, r) \subseteq ProposalsFromProposerAmong(sent', r)
  BY FreshMono DEF MsgGrow
<1>7. QED
  BY <1>2, <1>3, <1>4, <1>5, <1>6 DEF GrowOK

\* This lemma proves the predicates over received quorums, when only the
\* messages change.
LEMMA GrowConj ==
  ASSUME TermInv, MsgGrow, UNCHANGED <<decision, pc, pcDeadline>>
  PROVE  /\ valid' = valid => ValidRcvdQuorum' /\ ValidHasFresh'
         /\ ScheduledQuorum' /\ ScheduledQuorumEarly' /\ DecisionInRcvd'
<1>1. GrowOK
  BY GrowFacts
<1> USE DEF TermInv
<1>2. valid' = valid => ValidRcvdQuorum'
  BY <1>1 DEF GrowOK, ValidRcvdQuorum
<1>3. valid' = valid => ValidHasFresh'
  BY <1>1 DEF GrowOK, ValidHasFresh
<1>4. ScheduledQuorum'
  BY <1>1 DEF GrowOK, ScheduledQuorum
<1>5. ScheduledQuorumEarly'
  BY <1>1 DEF GrowOK, ScheduledQuorumEarly
<1>6. DecisionInRcvd'
  BY <1>1 DEF GrowOK, DecisionInRcvd
<1>7. QED
  BY <1>2, <1>3, <1>4, <1>5, <1>6

\* In TBroadcast(p, m), m goes to the correct process p at the time now. A
\* correct sender of m is p. TFaultyStep also has this form, with a faulty
\* sender.
LEMMA BroadcastFacts ==
  ASSUME TermInv, NEW p \in Correct, NEW m, m.sender \in Processes,
         m.sender \in Correct => m.sender = p, TBroadcast(p, m), now' = now
  PROVE  /\ MsgGrow
         /\ sent' = sent \cup {m}
         /\ m \notin sent => sentTime'[m] = now
         /\ sentTime' \in [sent' -> Nat]
         /\ rcvd' \in [Correct -> SUBSET sent']
         /\ rcvd'[p] = rcvd[p] \cup {m}
         /\ \A q \in Correct \ {p} : rcvd'[q] = rcvd[q]
         /\ SentTimeBounded' /\ DeliveredByDeadline' /\ OwnSentRcvd'
<1> USE DEF TermInv
<1>1. sent' = sent \cup {m}
  BY DEF TBroadcast
<1>2. rcvd \in [Correct -> SUBSET sent] /\ sentTime \in [sent -> Nat] /\ now \in Nat
  BY DEF TLocalTypeOK, TimedTypeOK
<1>3. sentTime' = [x \in sent \cup {m} |-> IF x \in sent THEN sentTime[x] ELSE now]
  BY DEF TBroadcast
<1>4. rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}]
  BY DEF TBroadcast
<1>5. sentTime' \in [sent' -> Nat]
  BY <1>1, <1>2, <1>3
<1>6. \A x \in sent : sentTime'[x] = sentTime[x]
  BY <1>3
<1>7. m \notin sent => sentTime'[m] = now
  BY <1>3
<1>8. rcvd'[p] = rcvd[p] \cup {m} /\ \A q \in Correct \ {p} : rcvd'[q] = rcvd[q]
  BY <1>2, <1>4
<1>9. rcvd' \in [Correct -> SUBSET sent']
  BY <1>1, <1>2, <1>4
<1>10. SentSenders'
  BY <1>1 DEF SentSenders
<1>11. RcvdInSent'
  BY <1>9 DEF RcvdInSent
<1>12. MsgGrow
  BY <1>1, <1>6, <1>8, <1>10, <1>11 DEF MsgGrow
<1>13. SentTimeBounded'
  BY <1>1, <1>2, <1>6, <1>7 DEF SentTimeBounded
<1>14. DeliveredByDeadline'
  <2>1. SUFFICES ASSUME NEW q \in Correct, NEW x \in sent', now' > DeliveryDeadline(x)'
                 PROVE  x \in rcvd'[q]
    BY DEF DeliveredByDeadline
  <2>2. CASE x \in sent
    <3>1. DeliveryDeadline(x)' = DeliveryDeadline(x)
      BY <1>6, <2>2 DEF DeliveryDeadline
    <3>2. x \in rcvd[q]
      BY <2>1, <2>2, <3>1 DEF DeliveredByDeadline
    <3>3. QED
      BY <3>2, <1>8
  <2>3. CASE x \notin sent
    <3>1. x = m
      BY <1>1, <2>3
    <3>2. sentTime'[x] = now
      BY <3>1, <2>3, <1>7
    <3>3. QED
      BY <3>2, <2>1, <1>2, TimeFacts DEF DeliveryDeadline
  <2>4. QED
    BY <2>2, <2>3
<1>15. OwnSentRcvd'
  <2>1. SUFFICES ASSUME NEW q \in Correct, NEW x \in sent', x.sender = q
                 PROVE  x \in rcvd'[q]
    BY DEF OwnSentRcvd
  <2>2. CASE x \in sent
    BY <2>1, <2>2, <1>8 DEF OwnSentRcvd
  <2>3. CASE x = m
    BY <2>1, <2>3, <1>8
  <2>4. QED
    BY <1>1, <2>2, <2>3
<1>16. QED
  BY <1>1, <1>5, <1>7, <1>8, <1>9, <1>12, <1>13, <1>14, <1>15

\* In this step, no correct process sends a precommit. The lemma proves the
\* predicates over correct precommits.
LEMMA NoNewCorrectPrecommit ==
  ASSUME TermInv, MsgGrow, UNCHANGED <<round, step, enteredAt>>,
         \A x \in sent' : x \in sent \/ x.type # "PRECOMMIT" \/ x.sender \notin Correct
  PROVE  /\ CorrectPrecommitRound' /\ ProposeStepFresh' /\ VoteUnique'
         /\ PrecommitEntered' /\ PrecommitStepSent' /\ PrecommitHasFresh'
         /\ PrecommitAfterProposalOrTimeout'
<1>1. GrowOK
  BY GrowFacts
<1> USE DEF TermInv
<1>2. CorrectPrecommitRound'
  BY DEF CorrectPrecommitRound
<1>3. ProposeStepFresh'
  BY DEF ProposeStepFresh
<1>4. VoteUnique'
  BY DEF VoteUnique
<1>5. PrecommitEntered'
  BY DEF PrecommitEntered
<1>6. PrecommitStepSent'
  BY DEF PrecommitStepSent, MsgGrow
<1>7. PrecommitHasFresh'
  BY <1>1 DEF GrowOK, PrecommitHasFresh
<1>8. PrecommitAfterProposalOrTimeout'
  <2>1. SUFFICES ASSUME NEW x \in sent', x.type = "PRECOMMIT", x.sender \in Correct
                 PROVE  \/ \E mp \in ProposalsFromProposerAmong(sent', x.round) :
                             sentTime'[mp] <= sentTime'[x]
                        \/ sentTime'[x] >= enteredAt'[x.sender][x.round] + TimeoutPropose(x.round)
    BY DEF PrecommitAfterProposalOrTimeout
  <2>2. x \in sent /\ sentTime'[x] = sentTime[x]
    BY <2>1 DEF MsgGrow
  <2>3. \A mp \in ProposalsFromProposerAmong(sent, x.round) :
          mp \in ProposalsFromProposerAmong(sent', x.round) /\ sentTime'[mp] = sentTime[mp]
    BY <1>1 DEF GrowOK, MsgGrow, ProposalsFromProposerAmong
  <2>4. QED
    BY <2>1, <2>2, <2>3 DEF PrecommitAfterProposalOrTimeout
<1>9. QED
  BY <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8

\* In this step, no correct process sends a proposal, and the rounds only
\* increase.
LEMMA NoNewCorrectProposal ==
  ASSUME TermInv, sent \subseteq sent',
         \A q \in Correct : round'[q] \in Rounds /\ round'[q] >= round[q],
         \A x \in sent' : x \in sent \/ x.type # "PROPOSAL" \/ x.sender \notin Correct
  PROVE  CorrectProposalRound'
<1>1. round \in [Correct -> Rounds]
  BY DEF TermInv, TLocalTypeOK, LocalTypeOK
<1>2. QED
  BY <1>1 DEF TermInv, CorrectProposalRound, Rounds

\* A new message in rcvd[q] that is a proposal from q is an old message.
\* So the wait timer of q keeps its owner.
LEMMA WaitOwnedFrame ==
  ASSUME TermInv, UNCHANGED <<round, waitTimer>>,
         \A q \in Correct : \A x \in rcvd'[q] :
           x \in sent \/ x.sender # q \/ x.type # "PROPOSAL"
  PROVE  TWaitTimerOwned'
<1>1. SUFFICES ASSUME NEW q \in Correct, waitTimer'[q] # OFF
               PROVE  /\ Proposer[round'[q]] = q
                      /\ round'[q] > 0
                      /\ ~ ProposedAmong(rcvd'[q], q, round'[q])
  BY DEF TWaitTimerOwned
<1>2. /\ Proposer[round[q]] = q
      /\ round[q] > 0
      /\ ~ ProposedAmong(rcvd[q], q, round[q])
  BY <1>1 DEF TermInv, TWaitTimerOwned
<1>3. ~ ProposedAmong(rcvd'[q], q, round[q])
  <2>1. SUFFICES ASSUME NEW x \in rcvd'[q], x.type = "PROPOSAL", x.sender = q,
                        x.round = round[q]
                 PROVE  FALSE
    BY DEF ProposedAmong
  <2>2. x \in sent
    BY <2>1
  <2>3. x \in rcvd[q]
    BY <2>1, <2>2 DEF TermInv, OwnSentRcvd
  <2>4. QED
    BY <1>2, <2>1, <2>3 DEF ProposedAmong
<1>4. QED
  BY <1>2, <1>3

\* This lemma is for a step that changes no message.
LEMMA NoMsgGrow ==
  ASSUME TermInv, UNCHANGED <<sent, sentTime, rcvd>>
  PROVE  MsgGrow
  BY DEF TermInv, MsgGrow, SentSenders, RcvdInSent

\* L33, L49, L27 and L41 set valid[p] from 2f + 1 precommits in rcvd[p].
LEMMA ValidUpdateGen ==
  ASSUME TermInv, MsgGrow,
         \A q \in Correct, s \in Rounds : enteredAt[q][s] # OFF => enteredAt'[q][s] # OFF,
         NEW p \in Correct, NEW r \in Rounds, NEW v \in Values,
         SmallAmong(rcvd[p], r, v),
         valid' = [valid EXCEPT ![p] = [round |-> r, value |-> v]]
  PROVE  /\ valid' \in [Correct -> [round : Rounds \cup {-1}, value : ValueUniverse(sent')]]
         /\ ValidRcvdQuorum' /\ ValidHasFresh' /\ ValidValueType' /\ ValidRoundEntered'
<1> USE DEF TermInv
<1>1. GrowOK
  BY GrowFacts
<1>2. valid \in [Correct -> [round : Rounds \cup {-1}, value : ValueUniverse(sent)]]
  BY DEF TLocalTypeOK, LocalTypeOK
<1>3. ValueUniverse(sent) \subseteq ValueUniverse(sent') /\ v \in ValueUniverse(sent')
  BY ValueUniverseMono DEF MsgGrow
<1>4. valid' \in [Correct -> [round : Rounds \cup {-1}, value : ValueUniverse(sent')]]
  BY <1>2, <1>3
<1>5. PICK m \in rcvd[p] : /\ m.type = "PRECOMMIT" /\ m.round = r /\ m.value = v
                           /\ m.sender \in Correct
  <2>1. \A x \in rcvd[p] : x.sender \in Processes
    BY DEF RcvdInSent, SentSenders
  <2>2. QED
    BY <2>1, SmallAmongCorrect
<1>6. m \in sent /\ v # nil
  BY <1>5, NilNotAValue DEF RcvdInSent
<1>7. FreshProposalIn(sent', v)
  BY <1>1, <1>5, <1>6 DEF PrecommitHasFresh, GrowOK
<1>8. enteredAt[m.sender][r] # OFF
  BY <1>5, <1>6 DEF PrecommitEntered
<1>9. ValidRcvdQuorum'
  BY <1>1, <1>2 DEF ValidRcvdQuorum, GrowOK
<1>10. ValidHasFresh'
  BY <1>1, <1>2, <1>7 DEF ValidHasFresh, GrowOK
<1>11. ValidValueType'
  BY <1>2 DEF ValidValueType, Rounds
<1>12. ValidRoundEntered'
  <2>1. SUFFICES ASSUME NEW q \in Correct, valid'[q].round >= 0
                 PROVE  \E q2 \in Correct : enteredAt'[q2][valid'[q].round] # OFF
    BY DEF ValidRoundEntered
  <2>2. CASE q = p
    BY <1>2, <1>5, <1>8, <2>2
  <2>3. CASE q # p
    <3>1. valid'[q] = valid[q] /\ valid[q].round \in Rounds
      BY <1>2, <2>1, <2>3 DEF Rounds
    <3>2. PICK q2 \in Correct : enteredAt[q2][valid[q].round] # OFF
      BY <2>1, <3>1 DEF ValidRoundEntered
    <3>3. QED
      BY <3>1, <3>2
  <2>4. QED
    BY <2>2, <2>3
<1>13. QED
  BY <1>4, <1>9, <1>10, <1>11, <1>12

LEMMA ValidUpdate ==
  ASSUME TermInv, MsgGrow, UNCHANGED enteredAt,
         NEW p \in Correct, NEW r \in Rounds, NEW v \in Values,
         SmallAmong(rcvd[p], r, v),
         valid' = [valid EXCEPT ![p] = [round |-> r, value |-> v]]
  PROVE  /\ valid' \in [Correct -> [round : Rounds \cup {-1}, value : ValueUniverse(sent')]]
         /\ ValidRcvdQuorum' /\ ValidHasFresh' /\ ValidValueType' /\ ValidRoundEntered'
<1>1. \A q \in Correct, s \in Rounds : enteredAt[q][s] # OFF => enteredAt'[q][s] # OFF
  OBVIOUS
<1>2. QED
  BY <1>1, ValidUpdateGen

(***************************************************************************)
(* The induction                                                           *)
(***************************************************************************)

LEMMA InitTermInv == ASSUME TInit PROVE TermInv
<1>1. /\ Init
      /\ pc = [q \in Correct |-> [r \in Rounds |-> "off"]]
      /\ now = 0
      /\ sentTime = [m \in {} |-> 0]
      /\ rcvd = [q \in Correct |-> {}]
      /\ proposeTimer = [q \in Correct |-> IF Proposer[0] = q THEN OFF ELSE TimeoutPropose(0)]
      /\ waitTimer = [q \in Correct |-> OFF]
      /\ pcDeadline = [q \in Correct |-> [r \in Rounds |-> 0]]
      /\ enteredAt = [q \in Correct |-> [r \in Rounds |-> IF r = 0 THEN 0 ELSE OFF]]
  BY DEF TInit, InitAsync
<1>2. /\ sent = {}
      /\ round = [q \in Correct |-> 0]
      /\ step = [q \in Correct |-> "propose"]
      /\ decision = [q \in Correct |-> nil]
      /\ valid = [q \in Correct |-> [round |-> -1, value |-> nil]]
  BY <1>1 DEF Init
<1>3. /\ TimeoutPropose(0) \in Nat /\ TimeoutPropose(0) >= 1 /\ OFF = -1 /\ 0 \in Rounds
  BY TimeFacts DEF Rounds
<1>4. TLocalTypeOK
  <2>1. LocalTypeOK
    BY <1>2 DEF LocalTypeOK, ValueUniverse, PValues, Rounds, Steps
  <2>2. PcTypeOK
    BY <1>1 DEF PcTypeOK, PcStates
  <2>3. /\ now \in Nat /\ sentTime \in [sent -> Nat] /\ rcvd \in [Correct -> SUBSET sent]
        /\ proposeTimer \in [Correct -> Nat \cup {OFF}]
        /\ waitTimer \in [Correct -> Nat \cup {OFF}]
        /\ pcDeadline \in [Correct -> [Rounds -> Nat]]
        /\ enteredAt \in [Correct -> [Rounds -> Nat \cup {OFF}]]
    BY <1>1, <1>2, <1>3
  <2>4. QED
    BY <2>1, <2>2, <2>3 DEF TLocalTypeOK, TimedTypeOK
<1>5. /\ SentSenders /\ RcvdInSent /\ SentTimeBounded /\ DeliveredByDeadline
      /\ OwnSentRcvd /\ CorrectProposalRound /\ CorrectPrecommitRound /\ ProposeStepFresh
      /\ VoteUnique /\ PrecommitHasFresh /\ SentFieldTypes /\ PrecommitEntered
      /\ PrecommitAfterProposalOrTimeout
  BY <1>1, <1>2
  DEF SentSenders, RcvdInSent, SentTimeBounded, DeliveredByDeadline, OwnSentRcvd,
      CorrectProposalRound, CorrectPrecommitRound, ProposeStepFresh, VoteUnique,
      PrecommitHasFresh, SentFieldTypes, PrecommitEntered, PrecommitAfterProposalOrTimeout
<1>6. /\ ValidRcvdQuorum /\ ValidHasFresh /\ ValidValueType /\ ValidRoundEntered
      /\ DecisionInRcvd /\ PrecommitStepSent
  BY <1>2 DEF ValidRcvdQuorum, ValidHasFresh, ValidValueType, ValidRoundEntered,
             DecisionInRcvd, PrecommitStepSent
<1>7. /\ ScheduledQuorum /\ ScheduledQuorumEarly /\ PcDeadlineBound /\ PcDeadlineLower
      /\ PcDoneLeft
  BY <1>1 DEF ScheduledQuorum, ScheduledQuorumEarly, PcDeadlineBound, PcDeadlineLower,
             PcDoneLeft
<1>8. /\ TTimerNotPassed /\ TWaitTimerOwned /\ ProposeTimerExact /\ WaitTimerExact
  BY <1>1, <1>2, <1>3 DEF TTimerNotPassed, TWaitTimerOwned, ProposeTimerExact, WaitTimerExact
<1>9. /\ EntryHistory /\ EntryChain
  BY <1>1, <1>2, <1>3 DEF EntryHistory, EntryChain, Rounds
<1>10. QED
  BY <1>4, <1>5, <1>6, <1>7, <1>8, <1>9 DEF TermInv

LEMMA StepStutter ==
  ASSUME TermInv, UNCHANGED tvars PROVE TermInv'
<1>1. UNCHANGED <<round, step, valid, decision, sent, pc,
                  now, sentTime, rcvd, proposeTimer, waitTimer, pcDeadline, enteredAt>>
  BY DEF tvars
<1> USE DEF TermInv
<1>2. TLocalTypeOK'
  BY <1>1 DEF TLocalTypeOK, LocalTypeOK, TimedTypeOK, PcTypeOK
<1>3. /\ SentSenders' /\ RcvdInSent' /\ SentTimeBounded' /\ DeliveredByDeadline'
      /\ OwnSentRcvd' /\ CorrectProposalRound' /\ CorrectPrecommitRound'
      /\ ProposeStepFresh' /\ VoteUnique'
  BY <1>1 DEF SentSenders, RcvdInSent, SentTimeBounded, DeliveredByDeadline, DeliveryDeadline,
              OwnSentRcvd, CorrectProposalRound, CorrectPrecommitRound, ProposeStepFresh,
              VoteUnique
<1>4. /\ ValidRcvdQuorum' /\ PrecommitHasFresh' /\ ValidHasFresh' /\ SentFieldTypes'
      /\ ValidValueType' /\ ScheduledQuorum' /\ ScheduledQuorumEarly' /\ DecisionInRcvd'
  BY <1>1 DEF ValidRcvdQuorum, PrecommitHasFresh, ValidHasFresh, SentFieldTypes,
              ValidValueType, ScheduledQuorum, ScheduledQuorumEarly, DecisionInRcvd
<1>5. /\ TTimerNotPassed' /\ TWaitTimerOwned' /\ ProposeTimerExact' /\ WaitTimerExact'
      /\ PcDeadlineBound' /\ PcDeadlineLower' /\ EntryHistory' /\ EntryChain'
  BY <1>1 DEF TTimerNotPassed, TWaitTimerOwned, ProposeTimerExact, WaitTimerExact,
              PcDeadlineBound, PcDeadlineLower, EntryHistory, EntryChain
<1>6. /\ PrecommitEntered' /\ ValidRoundEntered' /\ PrecommitStepSent' /\ PcDoneLeft'
      /\ PrecommitAfterProposalOrTimeout'
  BY <1>1 DEF PrecommitEntered, ValidRoundEntered, PrecommitStepSent, PcDoneLeft,
              PrecommitAfterProposalOrTimeout
<1>7. QED
  BY <1>2, <1>3, <1>4, <1>5, <1>6

LEMMA StepTDecision ==
  ASSUME TermInv, NEW p \in Correct, NEW v \in Values, TDecision(p, v) PROVE TermInv'
<1>1. /\ decision' = [decision EXCEPT ![p] = v]
      /\ UNCHANGED <<round, step, valid, sent, pc,
                     now, sentTime, rcvd, proposeTimer, waitTimer, pcDeadline, enteredAt>>
  BY DEF TDecision
<1>2. /\ FreshProposalIn(rcvd[p], v)
      /\ \E r \in Rounds : LargeAmong(rcvd[p], r, v)
  BY DEF TDecision, FreshProposalIn
<1> USE DEF TermInv
<1>3. decision \in [Correct -> Values \cup {nil}]
  BY DEF TLocalTypeOK, LocalTypeOK
<1>4. TLocalTypeOK'
  BY <1>1, <1>3 DEF TLocalTypeOK, LocalTypeOK, TimedTypeOK, PcTypeOK
<1>5. DecisionInRcvd'
  BY <1>1, <1>2, <1>3 DEF DecisionInRcvd
<1>6. PcDoneLeft'
  BY <1>1, <1>3, NilNotAValue DEF PcDoneLeft
<1>7. /\ SentSenders' /\ RcvdInSent' /\ SentTimeBounded' /\ DeliveredByDeadline'
      /\ OwnSentRcvd' /\ CorrectProposalRound' /\ CorrectPrecommitRound'
      /\ ProposeStepFresh' /\ VoteUnique'
  BY <1>1 DEF SentSenders, RcvdInSent, SentTimeBounded, DeliveredByDeadline, DeliveryDeadline,
              OwnSentRcvd, CorrectProposalRound, CorrectPrecommitRound, ProposeStepFresh,
              VoteUnique
<1>8. /\ ValidRcvdQuorum' /\ PrecommitHasFresh' /\ ValidHasFresh' /\ SentFieldTypes'
      /\ ValidValueType' /\ ScheduledQuorum' /\ ScheduledQuorumEarly'
  BY <1>1 DEF ValidRcvdQuorum, PrecommitHasFresh, ValidHasFresh, SentFieldTypes,
              ValidValueType, ScheduledQuorum, ScheduledQuorumEarly
<1>9. /\ TTimerNotPassed' /\ TWaitTimerOwned' /\ ProposeTimerExact' /\ WaitTimerExact'
      /\ PcDeadlineBound' /\ PcDeadlineLower' /\ EntryHistory' /\ EntryChain'
  BY <1>1 DEF TTimerNotPassed, TWaitTimerOwned, ProposeTimerExact, WaitTimerExact,
              PcDeadlineBound, PcDeadlineLower, EntryHistory, EntryChain
<1>10. /\ PrecommitEntered' /\ ValidRoundEntered' /\ PrecommitStepSent'
       /\ PrecommitAfterProposalOrTimeout'
  BY <1>1 DEF PrecommitEntered, ValidRoundEntered, PrecommitStepSent,
              PrecommitAfterProposalOrTimeout
<1>11. QED
  BY <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10

\* In L32 and L33, and in L39 to L41, only valid[p] changes.
LEMMA ValidOnlyStep ==
  ASSUME TermInv, NEW p \in Correct, NEW r \in Rounds, NEW v \in Values,
         SmallAmong(rcvd[p], r, v),
         valid' = [valid EXCEPT ![p] = [round |-> r, value |-> v]],
         UNCHANGED <<round, step, decision, sent, pc,
                     now, sentTime, rcvd, proposeTimer, waitTimer, pcDeadline, enteredAt>>
  PROVE  TermInv'
<1>1. MsgGrow
  BY NoMsgGrow
<1>2. /\ valid' \in [Correct -> [round : Rounds \cup {-1}, value : ValueUniverse(sent')]]
      /\ ValidRcvdQuorum' /\ ValidHasFresh' /\ ValidValueType' /\ ValidRoundEntered'
  BY <1>1, ValidUpdate
<1> USE DEF TermInv
<1>3. TLocalTypeOK'
  BY <1>2 DEF TLocalTypeOK, LocalTypeOK, TimedTypeOK, PcTypeOK
<1>4. /\ SentSenders' /\ RcvdInSent' /\ SentTimeBounded' /\ DeliveredByDeadline'
      /\ OwnSentRcvd' /\ CorrectProposalRound' /\ CorrectPrecommitRound'
      /\ ProposeStepFresh' /\ VoteUnique'
  BY DEF SentSenders, RcvdInSent, SentTimeBounded, DeliveredByDeadline, DeliveryDeadline,
         OwnSentRcvd, CorrectProposalRound, CorrectPrecommitRound, ProposeStepFresh,
         VoteUnique
<1>5. /\ PrecommitHasFresh' /\ SentFieldTypes' /\ ScheduledQuorum' /\ ScheduledQuorumEarly'
      /\ DecisionInRcvd'
  BY DEF PrecommitHasFresh, SentFieldTypes, ScheduledQuorum, ScheduledQuorumEarly,
         DecisionInRcvd
<1>6. /\ TTimerNotPassed' /\ TWaitTimerOwned' /\ ProposeTimerExact' /\ WaitTimerExact'
      /\ PcDeadlineBound' /\ PcDeadlineLower' /\ EntryHistory' /\ EntryChain'
  BY DEF TTimerNotPassed, TWaitTimerOwned, ProposeTimerExact, WaitTimerExact,
         PcDeadlineBound, PcDeadlineLower, EntryHistory, EntryChain
<1>7. /\ PrecommitEntered' /\ PrecommitStepSent' /\ PcDoneLeft'
      /\ PrecommitAfterProposalOrTimeout'
  BY DEF PrecommitEntered, PrecommitStepSent, PcDoneLeft, PrecommitAfterProposalOrTimeout
<1>8. QED
  BY <1>2, <1>3, <1>4, <1>5, <1>6, <1>7

LEMMA StepTObservation ==
  ASSUME TermInv, NEW p \in Correct, TObservation(p) PROVE TermInv'
<1>1. PICK v \in Values :
        /\ SmallAmong(rcvd[p], round[p], v)
        /\ valid' = [valid EXCEPT ![p] = [round |-> round[p], value |-> v]]
  BY DEF TObservation
<1>2. round[p] \in Rounds
  BY DEF TermInv, TLocalTypeOK, LocalTypeOK
<1>3. QED
  BY <1>1, <1>2, ValidOnlyStep DEF TObservation

LEMMA StepTWaitForValidStep ==
  ASSUME TermInv, NEW p \in Correct, TWaitForValidStep(p) PROVE TermInv'
<1>1. PICK r \in Rounds, v \in Values :
        /\ SmallAmong(rcvd[p], r, v)
        /\ valid' = [valid EXCEPT ![p] = [round |-> r, value |-> v]]
  BY DEF TWaitForValidStep
<1>2. QED
  BY <1>1, ValidOnlyStep DEF TWaitForValidStep

\* This lemma proves the predicates over timers, entries and valid, when none
\* of them changes.
LEMMA ClockFrame ==
  ASSUME TermInv,
         UNCHANGED <<round, valid, decision, pc, now, proposeTimer, waitTimer, pcDeadline, enteredAt>>
  PROVE  /\ ValidValueType' /\ TTimerNotPassed' /\ ProposeTimerExact' /\ WaitTimerExact'
         /\ PcDeadlineBound' /\ PcDeadlineLower' /\ EntryHistory' /\ EntryChain'
         /\ ValidRoundEntered' /\ PcDoneLeft'
  BY DEF TermInv, ValidValueType, TTimerNotPassed, ProposeTimerExact, WaitTimerExact,
         PcDeadlineBound, PcDeadlineLower, EntryHistory, EntryChain, ValidRoundEntered,
         PcDoneLeft

LEMMA StepDeliver ==
  ASSUME TermInv, NEW p \in Correct, Deliver(p) PROVE TermInv'
<1>1. /\ rcvd' = [rcvd EXCEPT ![p] = @ \cup Available(p)]
      /\ UNCHANGED <<round, step, valid, decision, sent, pc,
                     now, sentTime, proposeTimer, waitTimer, pcDeadline, enteredAt>>
  BY DEF Deliver
<1>2. /\ rcvd \in [Correct -> SUBSET sent]
      /\ round \in [Correct -> Rounds]
  BY DEF TermInv, TLocalTypeOK, TimedTypeOK, LocalTypeOK
<1>3. Available(p) \subseteq sent
  BY DEF Available
<1>4. /\ rcvd'[p] = rcvd[p] \cup Available(p)
      /\ \A q \in Correct \ {p} : rcvd'[q] = rcvd[q]
      /\ \A q \in Correct : rcvd[q] \subseteq rcvd'[q]
      /\ rcvd' \in [Correct -> SUBSET sent']
  BY <1>1, <1>2, <1>3
<1>5. RcvdInSent'
  BY <1>4 DEF RcvdInSent
<1>6. MsgGrow
  BY <1>1, <1>4, <1>5 DEF MsgGrow, TermInv, SentSenders
<1>7. /\ ValidRcvdQuorum' /\ ValidHasFresh' /\ ScheduledQuorum'
      /\ ScheduledQuorumEarly' /\ DecisionInRcvd'
  BY <1>1, <1>6, GrowConj
<1>8. /\ CorrectPrecommitRound' /\ ProposeStepFresh' /\ VoteUnique'
      /\ PrecommitEntered' /\ PrecommitStepSent' /\ PrecommitHasFresh'
      /\ PrecommitAfterProposalOrTimeout'
  BY <1>1, <1>6, NoNewCorrectPrecommit
<1>9. CorrectProposalRound'
  <2>1. \A q \in Correct : round'[q] \in Rounds /\ round'[q] >= round[q]
    BY <1>1, <1>2 DEF Rounds
  <2>2. QED
    BY <1>1, <2>1, NoNewCorrectProposal
<1>10. TWaitTimerOwned'
  BY <1>1, <1>4, WaitOwnedFrame
<1>11. /\ ValidValueType' /\ TTimerNotPassed' /\ ProposeTimerExact' /\ WaitTimerExact'
       /\ PcDeadlineBound' /\ PcDeadlineLower' /\ EntryHistory' /\ EntryChain'
       /\ ValidRoundEntered' /\ PcDoneLeft'
  BY <1>1, ClockFrame
<1> USE DEF TermInv
<1>12. TLocalTypeOK'
  BY <1>1, <1>4 DEF TLocalTypeOK, LocalTypeOK, TimedTypeOK, PcTypeOK
<1>13. /\ SentSenders' /\ SentTimeBounded' /\ SentFieldTypes'
  BY <1>1 DEF SentSenders, SentTimeBounded, SentFieldTypes
<1>14. DeliveredByDeadline' /\ OwnSentRcvd'
  BY <1>1, <1>4 DEF DeliveredByDeadline, DeliveryDeadline, OwnSentRcvd
<1>15. QED
  BY <1>5, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14

LEMMA StepTFaultyStep ==
  ASSUME TermInv, NEW p \in Faulty, TFaultyStep(p) PROVE TermInv'
<1>1. PICK m \in Messages, c \in Correct :
        /\ m.sender = p
        /\ m \notin sent
        /\ TBroadcast(c, m)
  BY DEF TFaultyStep, TBroadcast
<1>2. UNCHANGED <<round, step, valid, decision, pc,
                  now, proposeTimer, waitTimer, pcDeadline, enteredAt>>
  BY DEF TFaultyStep
<1>3. /\ m.type   \in {"PROPOSAL", "PRECOMMIT"}
      /\ m.sender \in Processes
      /\ m.round  \in Rounds
      /\ m.type = "PROPOSAL"  => m.value \in Values /\ m.vr \in Rounds \cup {-1}
      /\ m.type = "PRECOMMIT" => m.value \in Values \cup {nil}
  BY <1>1, MessageFields
<1>4. m.sender \notin Correct
  BY <1>1, CorrectFaulty
<1>5. /\ MsgGrow
      /\ sent' = sent \cup {m}
      /\ sentTime' \in [sent' -> Nat]
      /\ rcvd' \in [Correct -> SUBSET sent']
      /\ rcvd'[c] = rcvd[c] \cup {m}
      /\ \A q \in Correct \ {c} : rcvd'[q] = rcvd[q]
      /\ SentTimeBounded' /\ DeliveredByDeadline' /\ OwnSentRcvd'
  BY <1>1, <1>2, <1>3, <1>4, BroadcastFacts
<1>6. /\ ValidRcvdQuorum' /\ ValidHasFresh' /\ ScheduledQuorum'
      /\ ScheduledQuorumEarly' /\ DecisionInRcvd'
  BY <1>2, <1>5, GrowConj
<1>7. /\ CorrectPrecommitRound' /\ ProposeStepFresh' /\ VoteUnique'
      /\ PrecommitEntered' /\ PrecommitStepSent' /\ PrecommitHasFresh'
      /\ PrecommitAfterProposalOrTimeout'
  BY <1>2, <1>4, <1>5, NoNewCorrectPrecommit
<1>8. round \in [Correct -> Rounds]
  BY DEF TermInv, TLocalTypeOK, LocalTypeOK
<1>9. CorrectProposalRound'
  <2>1. \A q \in Correct : round'[q] \in Rounds /\ round'[q] >= round[q]
    BY <1>2, <1>8 DEF Rounds
  <2>2. QED
    BY <1>4, <1>5, <2>1, NoNewCorrectProposal
<1>10. TWaitTimerOwned'
  <2>1. \A q \in Correct : \A x \in rcvd'[q] : x \in sent \/ x.sender # q \/ x.type # "PROPOSAL"
    BY <1>4, <1>5 DEF TermInv, RcvdInSent
  <2>2. QED
    BY <1>2, <2>1, WaitOwnedFrame
<1>11. /\ ValidValueType' /\ TTimerNotPassed' /\ ProposeTimerExact' /\ WaitTimerExact'
       /\ PcDeadlineBound' /\ PcDeadlineLower' /\ EntryHistory' /\ EntryChain'
       /\ ValidRoundEntered' /\ PcDoneLeft'
  BY <1>2, ClockFrame
<1>12. SentFieldTypes'
  BY <1>3, <1>5 DEF TermInv, SentFieldTypes
<1>13. SentSenders' /\ RcvdInSent'
  BY <1>5 DEF MsgGrow
<1>14. TLocalTypeOK'
  <2>1. ValueUniverse(sent) \subseteq ValueUniverse(sent')
    BY <1>5, ValueUniverseMono DEF MsgGrow
  <2>2. QED
    BY <1>2, <1>5, <2>1 DEF TermInv, TLocalTypeOK, LocalTypeOK, TimedTypeOK, PcTypeOK
<1>15. QED
  BY <1>5, <1>6, <1>7, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14 DEF TermInv

LEMMA StepTick ==
  ASSUME TermInv, Tick PROVE TermInv'
<1>1. /\ now' = now + 1
      /\ UNCHANGED <<round, step, valid, decision, sent, pc,
                     sentTime, rcvd, proposeTimer, waitTimer, pcDeadline, enteredAt>>
  BY DEF Tick
<1>2. /\ \A q \in Correct : ~ CanCompute(q)
      /\ \A pm \in PendingDeliveries : now < DeliveryDeadline(pm[2])
  BY DEF Tick
<1> USE DEF TermInv
<1>3. /\ now \in Nat /\ sentTime \in [sent -> Nat]
      /\ rcvd \in [Correct -> SUBSET sent]
      /\ proposeTimer \in [Correct -> Nat \cup {OFF}]
      /\ waitTimer \in [Correct -> Nat \cup {OFF}]
      /\ pcDeadline \in [Correct -> [Rounds -> Nat]]
      /\ enteredAt \in [Correct -> [Rounds -> Nat \cup {OFF}]]
  BY DEF TLocalTypeOK, TimedTypeOK
<1>4. TLocalTypeOK'
  BY <1>1, <1>3 DEF TLocalTypeOK, LocalTypeOK, TimedTypeOK, PcTypeOK
<1>5. SentTimeBounded'
  BY <1>1, <1>3 DEF SentTimeBounded
<1>6. DeliveredByDeadline'
  <2>1. SUFFICES ASSUME NEW q \in Correct, NEW m \in sent, now + 1 > DeliveryDeadline(m),
                        m \notin rcvd[q]
                 PROVE  FALSE
    BY <1>1 DEF DeliveredByDeadline, DeliveryDeadline
  <2>2. <<q, m>> \in PendingDeliveries
    BY <2>1 DEF PendingDeliveries
  <2>3. now < DeliveryDeadline(m)
    BY <1>2, <2>2
  <2>4. DeliveryDeadline(m) \in Nat
    BY <1>3, TimeFacts DEF DeliveryDeadline
  <2>5. QED
    BY <1>3, <2>1, <2>3, <2>4
<1>7. TTimerNotPassed'
  <2>1. SUFFICES ASSUME NEW q \in Correct
                 PROVE  /\ proposeTimer[q] # OFF => now + 1 <= proposeTimer[q]
                        /\ waitTimer[q] # OFF => now + 1 <= waitTimer[q]
                        /\ \A r \in Rounds : pc[q][r] = "on" => now + 1 <= pcDeadline[q][r]
    BY <1>1 DEF TTimerNotPassed
  <2>2. ~ CanCompute(q)
    BY <1>2
  <2>3. ASSUME proposeTimer[q] # OFF PROVE now + 1 <= proposeTimer[q]
    <3>1. now <= proposeTimer[q] /\ proposeTimer[q] \in Nat
      BY <2>3, <1>3 DEF TTimerNotPassed
    <3>2. now # proposeTimer[q]
      <4>1. SUFFICES ASSUME now = proposeTimer[q] PROVE FALSE
        OBVIOUS
      <4>2. CanCompute(q)
        BY <2>3, <3>1, <4>1 DEF CanCompute
      <4>3. QED
        BY <2>2, <4>2
    <3>3. QED
      BY <1>3, <3>1, <3>2
  <2>4. ASSUME waitTimer[q] # OFF PROVE now + 1 <= waitTimer[q]
    <3>1. now <= waitTimer[q] /\ waitTimer[q] \in Nat
      BY <2>4, <1>3 DEF TTimerNotPassed
    <3>2. /\ Proposer[round[q]] = q
          /\ round[q] > 0
          /\ ~ ProposedAmong(rcvd[q], q, round[q])
      BY <2>4 DEF TWaitTimerOwned
    <3>3. now # waitTimer[q]
      <4>1. SUFFICES ASSUME now = waitTimer[q] PROVE FALSE
        OBVIOUS
      <4>2. CanCompute(q)
        BY <3>1, <3>2, <4>1 DEF CanCompute
      <4>3. QED
        BY <2>2, <4>2
    <3>4. QED
      BY <1>3, <3>1, <3>3
  <2>5. ASSUME NEW r \in Rounds, pc[q][r] = "on" PROVE now + 1 <= pcDeadline[q][r]
    <3>1. now <= pcDeadline[q][r] /\ pcDeadline[q][r] \in Nat
      BY <2>5, <1>3 DEF TTimerNotPassed
    <3>2. now # pcDeadline[q][r]
      <4>1. SUFFICES ASSUME now = pcDeadline[q][r] PROVE FALSE
        OBVIOUS
      <4>2. CanCompute(q)
        BY <2>5, <3>1, <4>1 DEF CanCompute
      <4>3. QED
        BY <2>2, <4>2
    <3>3. QED
      BY <1>3, <3>1, <3>2
  <2>6. QED
    BY <2>3, <2>4, <2>5
<1>8. PcDeadlineBound'
  BY <1>1, <1>3, TimeFacts DEF PcDeadlineBound
<1>9. EntryHistory'
  BY <1>1, <1>3, TimeFacts DEF EntryHistory
<1>10. /\ SentSenders' /\ RcvdInSent' /\ OwnSentRcvd' /\ CorrectProposalRound'
       /\ CorrectPrecommitRound' /\ ProposeStepFresh' /\ VoteUnique'
  BY <1>1 DEF SentSenders, RcvdInSent, OwnSentRcvd, CorrectProposalRound,
              CorrectPrecommitRound, ProposeStepFresh, VoteUnique
<1>11. /\ ValidRcvdQuorum' /\ PrecommitHasFresh' /\ ValidHasFresh' /\ SentFieldTypes'
       /\ ValidValueType' /\ ScheduledQuorum' /\ ScheduledQuorumEarly' /\ DecisionInRcvd'
  BY <1>1 DEF ValidRcvdQuorum, PrecommitHasFresh, ValidHasFresh, SentFieldTypes,
              ValidValueType, ScheduledQuorum, ScheduledQuorumEarly, DecisionInRcvd
<1>12. /\ TWaitTimerOwned' /\ ProposeTimerExact' /\ WaitTimerExact'
       /\ PcDeadlineLower' /\ EntryChain'
  BY <1>1 DEF TWaitTimerOwned, ProposeTimerExact, WaitTimerExact, PcDeadlineLower, EntryChain
<1>13. /\ PrecommitEntered' /\ ValidRoundEntered' /\ PrecommitStepSent' /\ PcDoneLeft'
       /\ PrecommitAfterProposalOrTimeout'
  BY <1>1 DEF PrecommitEntered, ValidRoundEntered, PrecommitStepSent, PcDoneLeft,
              PrecommitAfterProposalOrTimeout
<1>14. QED
  BY <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13

\* This lemma is for valid after a step that changes no message and no entry.
\* Either valid does not change, or L33, L49, L27 or L41 sets it.
LEMMA ValidStep ==
  ASSUME TermInv, UNCHANGED <<sent, sentTime, rcvd, enteredAt>>, NEW p \in Correct,
         \/ valid' = valid
         \/ \E r \in Rounds, v \in Values :
              /\ SmallAmong(rcvd[p], r, v)
              /\ valid' = [valid EXCEPT ![p] = [round |-> r, value |-> v]]
  PROVE  /\ valid' \in [Correct -> [round : Rounds \cup {-1}, value : ValueUniverse(sent')]]
         /\ ValidRcvdQuorum' /\ ValidHasFresh' /\ ValidValueType' /\ ValidRoundEntered'
<1>1. MsgGrow
  BY NoMsgGrow
<1>2. CASE valid' = valid
  BY <1>2 DEF TermInv, TLocalTypeOK, LocalTypeOK, ValidRcvdQuorum, ValidHasFresh,
              ValidValueType, ValidRoundEntered
<1>3. CASE \E r \in Rounds, v \in Values :
             /\ SmallAmong(rcvd[p], r, v)
             /\ valid' = [valid EXCEPT ![p] = [round |-> r, value |-> v]]
  BY <1>1, <1>3, ValidUpdate
<1>4. QED
  BY <1>2, <1>3

LEMMA StepTQuorumAny ==
  ASSUME TermInv, NEW p \in Correct, NEW r \in Rounds, TQuorumAny(p, r) PROVE TermInv'
<1> DEFINE E == PrecommitsAmong(rcvd[p], r)
<1>1. /\ pc[p][r] = "off"
      /\ LargeAnyAmong(E, r)
      /\ valid' = valid
      /\ pc' = [pc EXCEPT ![p][r] = "on"]
      /\ pcDeadline' = [pcDeadline EXCEPT ![p][r] = now + TimeoutPrecommit(r)]
      /\ UNCHANGED <<round, step, decision, sent,
                     now, sentTime, rcvd, proposeTimer, waitTimer, enteredAt>>
  BY DEF TQuorumAny
<1>2. /\ E \subseteq rcvd[p]
      /\ \A m \in rcvd[p] : m.sender \in Processes
  BY DEF PrecommitsAmong, TermInv, RcvdInSent, SentSenders
<1>3. /\ LargeAnyAmong(rcvd[p], r)
      /\ \A v : SmallAmong(E, r, v) => SmallAmong(rcvd[p], r, v)
  BY <1>1, <1>2, AmongMono
<1>4. /\ valid' \in [Correct -> [round : Rounds \cup {-1}, value : ValueUniverse(sent')]]
      /\ ValidRcvdQuorum' /\ ValidHasFresh' /\ ValidValueType' /\ ValidRoundEntered'
  BY <1>1, <1>3, ValidStep
<1> USE DEF TermInv
<1>5. /\ now \in Nat
      /\ pc \in [Correct -> [Rounds -> PcStates]]
      /\ pcDeadline \in [Correct -> [Rounds -> Nat]]
      /\ enteredAt \in [Correct -> [Rounds -> Nat \cup {OFF}]]
      /\ now + TimeoutPrecommit(r) \in Nat
  BY TimeFacts DEF TLocalTypeOK, TimedTypeOK, PcTypeOK
<1>6. /\ pc' \in [Correct -> [Rounds -> PcStates]]
      /\ pcDeadline' \in [Correct -> [Rounds -> Nat]]
      /\ pc'[p][r] = "on" /\ pcDeadline'[p][r] = now + TimeoutPrecommit(r)
      /\ \A q \in Correct, s \in Rounds : <<q, s>> # <<p, r>> =>
           pc'[q][s] = pc[q][s] /\ pcDeadline'[q][s] = pcDeadline[q][s]
  BY <1>1, <1>5 DEF PcStates
<1>7. TLocalTypeOK'
  BY <1>1, <1>4, <1>6 DEF TLocalTypeOK, LocalTypeOK, TimedTypeOK, PcTypeOK
<1>8. ScheduledQuorum'
  BY <1>1, <1>3, <1>6 DEF ScheduledQuorum
<1>9. ScheduledQuorumEarly'
  <2>1. SentBy(rcvd[p], sentTime, now) = rcvd[p]
    BY DEF SentBy, SentTimeBounded, RcvdInSent
  <2>2. LargeAnyAmong(SentBy(rcvd[p], sentTime, (now + TimeoutPrecommit(r)) - TimeoutPrecommit(r)), r)
    BY <1>3, <1>5, <2>1, TimeFacts
  <2>3. QED
    BY <1>1, <1>6, <2>2 DEF ScheduledQuorumEarly
<1>10. TTimerNotPassed' /\ PcDeadlineBound'
  BY <1>1, <1>5, <1>6, TimeFacts DEF TTimerNotPassed, PcDeadlineBound
<1>11. PcDeadlineLower'
  <2>1. PICK m \in rcvd[p] : m.type = "PRECOMMIT" /\ m.round = r /\ m.sender \in Correct
    BY <1>2, <1>3, LargeAnyAmongCorrect
  <2>2. /\ enteredAt[m.sender][r] # OFF
        /\ enteredAt[m.sender][r] <= now
    BY <2>1 DEF RcvdInSent, PrecommitEntered, EntryHistory
  <2>3. enteredAt[m.sender][r] + TimeoutPrecommit(r) <= pcDeadline'[p][r]
    <3>1. enteredAt[m.sender][r] \in Nat
      BY <1>5, <2>1, <2>2
    <3>2. TimeoutPrecommit(r) \in Nat
      BY TimeFacts
    <3>3. QED
      BY <1>5, <1>6, <2>2, <3>1, <3>2
  <2>4. SUFFICES ASSUME NEW q \in Correct, NEW s \in Rounds, pc'[q][s] # "off"
                 PROVE  \E q2 \in Correct :
                          /\ enteredAt'[q2][s] # OFF
                          /\ enteredAt'[q2][s] + TimeoutPrecommit(s) <= pcDeadline'[q][s]
    BY DEF PcDeadlineLower
  <2>5. CASE q = p /\ s = r
    BY <1>1, <2>1, <2>2, <2>3, <2>5
  <2>6. CASE ~ (q = p /\ s = r)
    <3>1. pc[q][s] # "off" /\ pcDeadline'[q][s] = pcDeadline[q][s]
      BY <1>6, <2>4, <2>6
    <3>2. QED
      BY <1>1, <2>4, <3>1 DEF PcDeadlineLower
  <2>7. QED
    BY <2>5, <2>6
<1>12. PcDoneLeft'
  BY <1>1, <1>6 DEF PcDoneLeft
<1>13. /\ SentSenders' /\ RcvdInSent' /\ SentTimeBounded' /\ DeliveredByDeadline'
       /\ OwnSentRcvd' /\ CorrectProposalRound' /\ CorrectPrecommitRound'
       /\ ProposeStepFresh' /\ VoteUnique'
  BY <1>1 DEF SentSenders, RcvdInSent, SentTimeBounded, DeliveredByDeadline, DeliveryDeadline,
              OwnSentRcvd, CorrectProposalRound, CorrectPrecommitRound, ProposeStepFresh,
              VoteUnique
<1>14. /\ PrecommitHasFresh' /\ SentFieldTypes' /\ DecisionInRcvd'
       /\ TWaitTimerOwned' /\ ProposeTimerExact' /\ WaitTimerExact'
       /\ EntryHistory' /\ EntryChain'
  BY <1>1 DEF PrecommitHasFresh, SentFieldTypes, DecisionInRcvd, TWaitTimerOwned,
              ProposeTimerExact, WaitTimerExact, EntryHistory, EntryChain
<1>15. /\ PrecommitEntered' /\ PrecommitStepSent' /\ PrecommitAfterProposalOrTimeout'
  BY <1>1 DEF PrecommitEntered, PrecommitStepSent, PrecommitAfterProposalOrTimeout
<1>16. QED
  BY <1>4, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15

\* L20, L22, L28, L30 and L44: p broadcasts its precommit of round_p.
LEMMA PrecommitBroadcast ==
  ASSUME TermInv, NEW p \in Correct, NEW x, step[p] = "propose",
         TBroadcast(p, Precommit(p, round[p], x)),
         step' = [step EXCEPT ![p] = "precommit"],
         UNCHANGED <<round, now, enteredAt, waitTimer>>
  PROVE  /\ Precommit(p, round[p], x) \notin sent
         /\ sentTime'[Precommit(p, round[p], x)] = now
         /\ MsgGrow
         /\ sent' = sent \cup {Precommit(p, round[p], x)}
         /\ sentTime' \in [sent' -> Nat]
         /\ rcvd' \in [Correct -> SUBSET sent']
         /\ step' \in [Correct -> Steps]
         /\ SentTimeBounded' /\ DeliveredByDeadline' /\ OwnSentRcvd'
         /\ CorrectProposalRound' /\ CorrectPrecommitRound' /\ ProposeStepFresh'
         /\ VoteUnique' /\ PrecommitEntered' /\ PrecommitStepSent' /\ TWaitTimerOwned'
<1> DEFINE M == Precommit(p, round[p], x)
<1>1. M.type = "PRECOMMIT" /\ M.sender = p /\ M.round = round[p] /\ M.value = x
  BY MsgFields
<1>2. /\ MsgGrow
      /\ sent' = sent \cup {M}
      /\ M \notin sent => sentTime'[M] = now
      /\ sentTime' \in [sent' -> Nat]
      /\ rcvd' \in [Correct -> SUBSET sent']
      /\ rcvd'[p] = rcvd[p] \cup {M}
      /\ \A q \in Correct \ {p} : rcvd'[q] = rcvd[q]
      /\ SentTimeBounded' /\ DeliveredByDeadline' /\ OwnSentRcvd'
  BY <1>1, CorrectFaulty, BroadcastFacts
<1> USE DEF TermInv
<1>3. round \in [Correct -> Rounds] /\ step \in [Correct -> Steps]
  BY DEF TLocalTypeOK, LocalTypeOK
<1>4. M \notin sent
  BY <1>1 DEF ProposeStepFresh
<1>5. step' \in [Correct -> Steps] /\ step'[p] = "precommit"
      /\ \A q \in Correct \ {p} : step'[q] = step[q]
  BY <1>3 DEF Steps
<1>6. CorrectProposalRound'
  <2>1. \A q \in Correct : round'[q] \in Rounds /\ round'[q] >= round[q]
    BY <1>3 DEF Rounds
  <2>2. QED
    BY <1>1, <1>2, <2>1, NoNewCorrectProposal
<1>7. CorrectPrecommitRound'
  BY <1>1, <1>2, <1>3 DEF CorrectPrecommitRound, Rounds
<1>8. ProposeStepFresh'
  <2>1. SUFFICES ASSUME NEW q \in Correct, step'[q] = "propose", NEW m \in sent',
                        m.type = "PRECOMMIT", m.sender = q, m.round = round'[q]
                 PROVE  FALSE
    BY DEF ProposeStepFresh
  <2>2. q # p /\ step[q] = "propose"
    BY <1>5, <2>1
  <2>3. m \in sent
    BY <1>1, <1>2, <2>1, <2>2
  <2>4. QED
    BY <2>1, <2>2, <2>3 DEF ProposeStepFresh
<1>9. VoteUnique'
  <2>1. SUFFICES ASSUME NEW m1 \in sent', NEW m2 \in sent',
                        m1.type = "PRECOMMIT", m2.type = "PRECOMMIT",
                        m1.sender = m2.sender, m1.sender \in Correct, m1.round = m2.round
                 PROVE  m1.value = m2.value
    BY DEF VoteUnique
  <2>2. CASE m1 \in sent /\ m2 \in sent
    BY <2>1, <2>2 DEF VoteUnique
  <2>3. CASE m1 = M /\ m2 = M
    BY <2>3
  <2>4. CASE m1 = M /\ m2 \in sent
    BY <2>1, <2>4, <1>1 DEF ProposeStepFresh
  <2>5. CASE m1 \in sent /\ m2 = M
    BY <2>1, <2>5, <1>1 DEF ProposeStepFresh
  <2>6. QED
    BY <1>2, <2>2, <2>3, <2>4, <2>5
<1>10. PrecommitEntered'
  BY <1>1, <1>2 DEF PrecommitEntered, EntryHistory
<1>11. PrecommitStepSent'
  <2>1. SUFFICES ASSUME NEW q \in Correct, step'[q] = "precommit"
                 PROVE  \E m \in sent' : /\ m.type   = "PRECOMMIT"
                                         /\ m.sender = q
                                         /\ m.round  = round'[q]
    BY DEF PrecommitStepSent
  <2>2. CASE q = p
    BY <1>1, <1>2, <2>2
  <2>3. CASE q # p
    BY <1>2, <1>5, <2>1, <2>3 DEF PrecommitStepSent, MsgGrow
  <2>4. QED
    BY <2>2, <2>3
<1>12. TWaitTimerOwned'
  <2>1. \A q \in Correct : \A y \in rcvd'[q] : y \in sent \/ y.sender # q \/ y.type # "PROPOSAL"
    BY <1>1, <1>2 DEF RcvdInSent
  <2>2. QED
    BY <2>1, WaitOwnedFrame
<1>13. QED
  BY <1>2, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12

\* This lemma is for the three precommit actions. x is the payload. Either
\* valid does not change, or L27 sets it. Either the propose timer does not
\* change, or L44 stops it.
LEMMA PrecommitAction ==
  ASSUME TermInv, NEW p \in Correct, NEW x, step[p] = "propose",
         TBroadcast(p, Precommit(p, round[p], x)),
         step' = [step EXCEPT ![p] = "precommit"],
         UNCHANGED <<round, decision, pc, now, waitTimer, pcDeadline, enteredAt>>,
         \/ proposeTimer' = proposeTimer
         \/ proposeTimer' = [proposeTimer EXCEPT ![p] = OFF],
         x \in Values \cup {nil},
         x # nil => FreshProposalIn(sent, x),
         \/ \E mp \in ProposalsFromProposerAmong(sent, round[p]) : sentTime[mp] <= now
         \/ now >= enteredAt[p][round[p]] + TimeoutPropose(round[p]),
         \/ valid' = valid
         \/ \E r \in Rounds, v \in Values :
              /\ SmallAmong(rcvd[p], r, v)
              /\ valid' = [valid EXCEPT ![p] = [round |-> r, value |-> v]]
  PROVE  TermInv'
<1> DEFINE M == Precommit(p, round[p], x)
<1>1. M.type = "PRECOMMIT" /\ M.sender = p /\ M.round = round[p] /\ M.value = x
  BY MsgFields
<1>2. /\ M \notin sent
      /\ sentTime'[M] = now
      /\ MsgGrow
      /\ sent' = sent \cup {M}
      /\ sentTime' \in [sent' -> Nat]
      /\ rcvd' \in [Correct -> SUBSET sent']
      /\ step' \in [Correct -> Steps]
      /\ SentTimeBounded' /\ DeliveredByDeadline' /\ OwnSentRcvd'
      /\ CorrectProposalRound' /\ CorrectPrecommitRound' /\ ProposeStepFresh'
      /\ VoteUnique' /\ PrecommitEntered' /\ PrecommitStepSent' /\ TWaitTimerOwned'
  BY PrecommitBroadcast
<1>3. GrowOK
  BY <1>2, GrowFacts
<1>4. /\ valid' = valid => ValidRcvdQuorum' /\ ValidHasFresh'
      /\ ScheduledQuorum' /\ ScheduledQuorumEarly' /\ DecisionInRcvd'
  BY <1>2, GrowConj
<1>5. /\ valid' \in [Correct -> [round : Rounds \cup {-1}, value : ValueUniverse(sent')]]
      /\ ValidRcvdQuorum' /\ ValidHasFresh' /\ ValidValueType' /\ ValidRoundEntered'
  <2>1. CASE valid' = valid
    <3>1. ValueUniverse(sent) \subseteq ValueUniverse(sent')
      BY <1>2, ValueUniverseMono DEF MsgGrow
    <3>2. QED
      BY <1>4, <2>1, <3>1 DEF TermInv, TLocalTypeOK, LocalTypeOK, ValidValueType,
                              ValidRoundEntered
  <2>2. CASE \E r \in Rounds, v \in Values :
               /\ SmallAmong(rcvd[p], r, v)
               /\ valid' = [valid EXCEPT ![p] = [round |-> r, value |-> v]]
    BY <1>2, <2>2, ValidUpdate
  <2>3. QED
    BY <2>1, <2>2
<1> USE DEF TermInv
<1>6. PrecommitHasFresh'
  <2>1. SUFFICES ASSUME NEW m \in sent', m.type = "PRECOMMIT", m.sender \in Correct,
                        m.value # nil
                 PROVE  FreshProposalIn(sent', m.value)
    BY DEF PrecommitHasFresh
  <2>2. CASE m \in sent
    BY <1>3, <2>1, <2>2 DEF PrecommitHasFresh, GrowOK
  <2>3. CASE m = M
    BY <1>1, <1>3, <2>1, <2>3 DEF GrowOK
  <2>4. QED
    BY <1>2, <2>2, <2>3
<1>7. SentFieldTypes'
  <2>1. p \in Processes /\ round[p] \in Rounds
    BY CorrectFaulty DEF TLocalTypeOK, LocalTypeOK
  <2>2. QED
    BY <1>1, <1>2, <2>1 DEF SentFieldTypes
<1>8. PrecommitAfterProposalOrTimeout'
  <2>1. SUFFICES ASSUME NEW m \in sent', m.type = "PRECOMMIT", m.sender \in Correct
                 PROVE  \/ \E mp \in ProposalsFromProposerAmong(sent', m.round) :
                             sentTime'[mp] <= sentTime'[m]
                        \/ sentTime'[m] >= enteredAt'[m.sender][m.round] + TimeoutPropose(m.round)
    BY DEF PrecommitAfterProposalOrTimeout
  <2>2. \A r : \A mp \in ProposalsFromProposerAmong(sent, r) :
          mp \in ProposalsFromProposerAmong(sent', r) /\ sentTime'[mp] = sentTime[mp]
    BY <1>2, <1>3 DEF GrowOK, MsgGrow, ProposalsFromProposerAmong
  <2>3. CASE m \in sent
    <3>1. sentTime'[m] = sentTime[m]
      BY <1>2, <2>3 DEF MsgGrow
    <3>2. QED
      BY <2>1, <2>2, <2>3, <3>1 DEF PrecommitAfterProposalOrTimeout
  <2>4. CASE m = M
    BY <1>1, <1>2, <2>2, <2>4
  <2>5. QED
    BY <1>2, <2>3, <2>4
<1>9. /\ proposeTimer' \in [Correct -> Nat \cup {OFF}]
      /\ \A q \in Correct : proposeTimer'[q] = proposeTimer[q] \/ proposeTimer'[q] = OFF
  BY DEF TLocalTypeOK, TimedTypeOK
<1>10. TTimerNotPassed' /\ ProposeTimerExact'
  BY <1>9 DEF TTimerNotPassed, ProposeTimerExact
<1>11. /\ WaitTimerExact' /\ PcDeadlineBound' /\ PcDeadlineLower' /\ EntryHistory'
       /\ EntryChain' /\ PcDoneLeft'
  BY DEF WaitTimerExact, PcDeadlineBound, PcDeadlineLower, EntryHistory, EntryChain, PcDoneLeft
<1>12. TLocalTypeOK'
  BY <1>2, <1>5, <1>9 DEF TLocalTypeOK, LocalTypeOK, TimedTypeOK, PcTypeOK
<1>13. SentSenders' /\ RcvdInSent'
  BY <1>2 DEF MsgGrow
<1>14. QED
  BY <1>2, <1>4, <1>5, <1>6, <1>7, <1>8, <1>10, <1>11, <1>12, <1>13

LEMMA StepTFreshProposal ==
  ASSUME TermInv, NEW p \in Correct, TFreshProposal(p) PROVE TermInv'
<1>1. PICK m \in ProposalsFromProposerAmong(rcvd[p], round[p]) :
        /\ m.vr = -1
        /\ \/ TBroadcast(p, Precommit(p, round[p], m.value))
           \/ TBroadcast(p, Precommit(p, round[p], nil))
  BY DEF TFreshProposal
<1>2. /\ step[p] = "propose"
      /\ step' = [step EXCEPT ![p] = "precommit"]
      /\ UNCHANGED <<round, valid, decision, pc,
                     now, proposeTimer, waitTimer, pcDeadline, enteredAt>>
  BY DEF TFreshProposal
<1>3. /\ m \in sent
      /\ m.type = "PROPOSAL" /\ m.round = round[p] /\ m.sender = Proposer[round[p]]
      /\ m.value \in Values
      /\ sentTime[m] <= now
      /\ round[p] \in Rounds
  BY DEF ProposalsFromProposerAmong, TermInv, RcvdInSent, SentFieldTypes, SentTimeBounded,
         TLocalTypeOK, LocalTypeOK
<1>4. FreshProposalIn(sent, m.value)
  BY <1>1, <1>3 DEF FreshProposalIn, ProposalsFromProposerAmong
<1>5. \E mp \in ProposalsFromProposerAmong(sent, round[p]) : sentTime[mp] <= now
  BY <1>3 DEF ProposalsFromProposerAmong
<1>6. CASE TBroadcast(p, Precommit(p, round[p], m.value))
  BY <1>2, <1>3, <1>4, <1>5, <1>6, PrecommitAction
<1>7. CASE TBroadcast(p, Precommit(p, round[p], nil))
  BY <1>2, <1>5, <1>7, PrecommitAction
<1>8. QED
  BY <1>1, <1>6, <1>7

LEMMA StepTReProposal ==
  ASSUME TermInv, NEW p \in Correct, TReProposal(p) PROVE TermInv'
<1>1. PICK m \in ProposalsFromProposerAmong(rcvd[p], round[p]) :
        /\ 0 <= m.vr
        /\ SmallAmong(rcvd[p], m.vr, m.value)
        /\ \/ /\ valid' = [valid EXCEPT ![p] = [round |-> m.vr, value |-> m.value]]
              /\ TBroadcast(p, Precommit(p, round[p], m.value))
           \/ /\ valid' = valid
              /\ TBroadcast(p, Precommit(p, round[p], m.value))
           \/ /\ valid' = valid
              /\ TBroadcast(p, Precommit(p, round[p], nil))
  BY DEF TReProposal
<1>2. /\ step[p] = "propose"
      /\ step' = [step EXCEPT ![p] = "precommit"]
      /\ UNCHANGED <<round, decision, pc,
                     now, proposeTimer, waitTimer, pcDeadline, enteredAt>>
  BY DEF TReProposal
<1>3. /\ m \in sent
      /\ m.type = "PROPOSAL" /\ m.round = round[p] /\ m.sender = Proposer[round[p]]
      /\ m.value \in Values /\ m.vr \in Rounds
      /\ sentTime[m] <= now
  BY <1>1 DEF ProposalsFromProposerAmong, TermInv, RcvdInSent, SentFieldTypes, SentTimeBounded,
              Rounds
<1>4. FreshProposalIn(sent, m.value)
  <2>1. PICK c \in rcvd[p] : /\ c.type = "PRECOMMIT" /\ c.round = m.vr /\ c.value = m.value
                             /\ c.sender \in Correct
    <3>1. \A y \in rcvd[p] : y.sender \in Processes
      BY DEF TermInv, RcvdInSent, SentSenders
    <3>2. QED
      BY <1>1, <3>1, SmallAmongCorrect
  <2>2. c \in sent /\ c.value # nil
    BY <1>3, <2>1, NilNotAValue DEF TermInv, RcvdInSent
  <2>3. QED
    BY <2>1, <2>2 DEF TermInv, PrecommitHasFresh
<1>5. \E mp \in ProposalsFromProposerAmong(sent, round[p]) : sentTime[mp] <= now
  BY <1>3 DEF ProposalsFromProposerAmong
<1>6. \E r \in Rounds, v \in Values :
        /\ SmallAmong(rcvd[p], r, v)
        /\ [valid EXCEPT ![p] = [round |-> m.vr, value |-> m.value]]
             = [valid EXCEPT ![p] = [round |-> r, value |-> v]]
  BY <1>1, <1>3
<1>7. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, PrecommitAction

LEMMA StepTOnTimeoutPropose ==
  ASSUME TermInv, NEW p \in Correct, TOnTimeoutPropose(p) PROVE TermInv'
<1>1. /\ proposeTimer[p] # OFF
      /\ now >= proposeTimer[p]
      /\ proposeTimer' = [proposeTimer EXCEPT ![p] = OFF]
      /\ UNCHANGED <<round, valid, decision, pc, now, waitTimer, pcDeadline, enteredAt>>
  BY DEF TOnTimeoutPropose
<1>2. CASE step[p] = "propose"
  <2>1. /\ TBroadcast(p, Precommit(p, round[p], nil))
        /\ step' = [step EXCEPT ![p] = "precommit"]
    BY <1>2 DEF TOnTimeoutPropose
  <2>2. now >= enteredAt[p][round[p]] + TimeoutPropose(round[p])
    BY <1>1 DEF TermInv, ProposeTimerExact
  <2>3. QED
    BY <1>1, <1>2, <2>1, <2>2, PrecommitAction
<1>3. CASE step[p] # "propose"
  <2>1. UNCHANGED <<step, sent, sentTime, rcvd>>
    BY <1>3 DEF TOnTimeoutPropose
  <2> USE DEF TermInv
  <2>2. /\ proposeTimer' \in [Correct -> Nat \cup {OFF}]
        /\ \A q \in Correct : proposeTimer'[q] = proposeTimer[q] \/ proposeTimer'[q] = OFF
    BY <1>1 DEF TLocalTypeOK, TimedTypeOK
  <2>3. TLocalTypeOK'
    BY <1>1, <2>1, <2>2 DEF TLocalTypeOK, LocalTypeOK, TimedTypeOK, PcTypeOK
  <2>4. TTimerNotPassed' /\ ProposeTimerExact'
    BY <1>1, <2>2 DEF TTimerNotPassed, ProposeTimerExact
  <2>5. /\ SentSenders' /\ RcvdInSent' /\ SentTimeBounded' /\ DeliveredByDeadline'
        /\ OwnSentRcvd' /\ CorrectProposalRound' /\ CorrectPrecommitRound'
        /\ ProposeStepFresh' /\ VoteUnique'
    BY <1>1, <2>1 DEF SentSenders, RcvdInSent, SentTimeBounded, DeliveredByDeadline,
                      DeliveryDeadline, OwnSentRcvd, CorrectProposalRound,
                      CorrectPrecommitRound, ProposeStepFresh, VoteUnique
  <2>6. /\ ValidRcvdQuorum' /\ PrecommitHasFresh' /\ ValidHasFresh' /\ SentFieldTypes'
        /\ ValidValueType' /\ ScheduledQuorum' /\ ScheduledQuorumEarly' /\ DecisionInRcvd'
    BY <1>1, <2>1 DEF ValidRcvdQuorum, PrecommitHasFresh, ValidHasFresh, SentFieldTypes,
                      ValidValueType, ScheduledQuorum, ScheduledQuorumEarly, DecisionInRcvd
  <2>7. /\ TWaitTimerOwned' /\ WaitTimerExact' /\ PcDeadlineBound' /\ PcDeadlineLower'
        /\ EntryHistory' /\ EntryChain'
    BY <1>1, <2>1 DEF TWaitTimerOwned, WaitTimerExact, PcDeadlineBound, PcDeadlineLower,
                      EntryHistory, EntryChain
  <2>8. /\ PrecommitEntered' /\ ValidRoundEntered' /\ PrecommitStepSent' /\ PcDoneLeft'
        /\ PrecommitAfterProposalOrTimeout'
    BY <1>1, <2>1 DEF PrecommitEntered, ValidRoundEntered, PrecommitStepSent, PcDoneLeft,
                      PrecommitAfterProposalOrTimeout
  <2>9. QED
    BY <2>3, <2>4, <2>5, <2>6, <2>7, <2>8
<1>4. QED
  BY <1>2, <1>3

LEMMA StepTPropose ==
  ASSUME TermInv, NEW p \in Correct, TPropose(p) PROVE TermInv'
<1>1. PICK v \in IF valid[p].value = nil THEN getValue ELSE {valid[p].value} :
        TBroadcast(p, Proposal(p, round[p], v, valid[p].round))
  BY DEF TPropose
<1>2. /\ waitTimer' = [waitTimer EXCEPT ![p] = OFF]
      /\ UNCHANGED <<round, step, valid, decision, pc,
                     now, proposeTimer, pcDeadline, enteredAt>>
  BY DEF TPropose
<1> DEFINE M == Proposal(p, round[p], v, valid[p].round)
<1>3. /\ M.type = "PROPOSAL" /\ M.sender = p /\ M.round = round[p] /\ M.value = v
      /\ M.vr = valid[p].round
  BY MsgFields
<1>4. /\ round[p] \in Rounds
      /\ valid[p].round \in Rounds \cup {-1}
      /\ v \in Values
  <2>1. round[p] \in Rounds /\ valid[p].round \in Rounds \cup {-1}
    BY DEF TermInv, TLocalTypeOK, LocalTypeOK
  <2>2. v \in Values
    <3>1. CASE valid[p].value = nil
      BY <1>1, <3>1 DEF getValue
    <3>2. CASE valid[p].value # nil
      BY <1>1, <2>1, <3>2 DEF TermInv, ValidValueType, Rounds
    <3>3. QED
      BY <3>1, <3>2
  <2>3. QED
    BY <2>1, <2>2
<1>5. /\ MsgGrow
      /\ sent' = sent \cup {M}
      /\ sentTime' \in [sent' -> Nat]
      /\ rcvd' \in [Correct -> SUBSET sent']
      /\ rcvd'[p] = rcvd[p] \cup {M}
      /\ \A q \in Correct \ {p} : rcvd'[q] = rcvd[q]
      /\ SentTimeBounded' /\ DeliveredByDeadline' /\ OwnSentRcvd'
  BY <1>1, <1>2, <1>3, CorrectFaulty, BroadcastFacts
<1>6. /\ ValidRcvdQuorum' /\ ValidHasFresh' /\ ScheduledQuorum'
      /\ ScheduledQuorumEarly' /\ DecisionInRcvd'
  BY <1>2, <1>5, GrowConj
<1>7. /\ CorrectPrecommitRound' /\ ProposeStepFresh' /\ VoteUnique'
      /\ PrecommitEntered' /\ PrecommitStepSent' /\ PrecommitHasFresh'
      /\ PrecommitAfterProposalOrTimeout'
  BY <1>2, <1>3, <1>5, NoNewCorrectPrecommit
<1> USE DEF TermInv
<1>8. CorrectProposalRound'
  BY <1>2, <1>3, <1>4, <1>5 DEF CorrectProposalRound, Rounds
<1>9. SentFieldTypes'
  BY <1>3, <1>4, <1>5, CorrectFaulty DEF SentFieldTypes
<1>10. /\ waitTimer' \in [Correct -> Nat \cup {OFF}]
       /\ waitTimer'[p] = OFF
       /\ \A q \in Correct \ {p} : waitTimer'[q] = waitTimer[q]
  BY <1>2 DEF TLocalTypeOK, TimedTypeOK
<1>11. TWaitTimerOwned'
  BY <1>2, <1>5, <1>10 DEF TWaitTimerOwned
<1>12. TTimerNotPassed' /\ WaitTimerExact'
  BY <1>2, <1>10 DEF TTimerNotPassed, WaitTimerExact
<1>13. /\ ValidValueType' /\ ProposeTimerExact' /\ PcDeadlineBound' /\ PcDeadlineLower'
       /\ EntryHistory' /\ EntryChain' /\ ValidRoundEntered' /\ PcDoneLeft'
  BY <1>2 DEF ValidValueType, ProposeTimerExact, PcDeadlineBound, PcDeadlineLower,
              EntryHistory, EntryChain, ValidRoundEntered, PcDoneLeft
<1>14. TLocalTypeOK'
  <2>1. ValueUniverse(sent) \subseteq ValueUniverse(sent')
    BY <1>5, ValueUniverseMono DEF MsgGrow
  <2>2. QED
    BY <1>2, <1>5, <1>10, <2>1 DEF TLocalTypeOK, LocalTypeOK, TimedTypeOK, PcTypeOK
<1>15. SentSenders' /\ RcvdInSent'
  BY <1>5 DEF MsgGrow
<1>16. QED
  BY <1>5, <1>6, <1>7, <1>8, <1>9, <1>11, <1>12, <1>13, <1>14, <1>15

\* L48: p enters round r + 1 at the expiry of its precommit timer of round r.
LEMMA StartRoundStep ==
  ASSUME TermInv, NEW p \in Correct, NEW r \in Rounds,
         pc[p][r] = "on", now >= pcDeadline[p][r],
         pc' = [pc EXCEPT ![p][r] = "done"],
         r >= round[p], decision[p] = nil,
         TStartRound(p, r + 1),
         \/ valid' = valid
         \/ \E w \in Values : /\ SmallAmong(rcvd[p], r, w)
                              /\ valid' = [valid EXCEPT ![p] = [round |-> r, value |-> w]],
         UNCHANGED <<decision, sent, now, sentTime, rcvd, pcDeadline>>
  PROVE  TermInv'
<1> DEFINE R == r + 1
<1> USE DEF TermInv
<1>1. /\ round \in [Correct -> Rounds]
      /\ step \in [Correct -> Steps]
      /\ now \in Nat
      /\ pc \in [Correct -> [Rounds -> PcStates]]
      /\ pcDeadline \in [Correct -> [Rounds -> Nat]]
      /\ proposeTimer \in [Correct -> Nat \cup {OFF}]
      /\ waitTimer \in [Correct -> Nat \cup {OFF}]
      /\ enteredAt \in [Correct -> [Rounds -> Nat \cup {OFF}]]
      /\ R \in Rounds /\ R > round[p] /\ R > 0
      /\ now + TimeoutPrecommit(R) \in Nat /\ now + TimeoutPropose(R) \in Nat
      /\ OFF = -1
  BY TimeFacts DEF TLocalTypeOK, LocalTypeOK, TimedTypeOK, PcTypeOK, Rounds
<1>2. /\ round' = [round EXCEPT ![p] = R]
      /\ step' = [step EXCEPT ![p] = "propose"]
      /\ enteredAt' = [enteredAt EXCEPT ![p][R] = now]
      /\ \/ /\ Proposer[R] = p
            /\ waitTimer' = [waitTimer EXCEPT ![p] = now + TimeoutPrecommit(R)]
            /\ proposeTimer' = [proposeTimer EXCEPT ![p] = OFF]
         \/ /\ Proposer[R] # p
            /\ proposeTimer' = [proposeTimer EXCEPT ![p] = now + TimeoutPropose(R)]
            /\ waitTimer' = [waitTimer EXCEPT ![p] = OFF]
  BY DEF TStartRound
<1>3. /\ round' \in [Correct -> Rounds] /\ round'[p] = R
      /\ \A q \in Correct \ {p} : round'[q] = round[q]
      /\ \A q \in Correct : round'[q] >= round[q]
      /\ step' \in [Correct -> Steps] /\ step'[p] = "propose"
      /\ \A q \in Correct \ {p} : step'[q] = step[q]
  <2>1. round' \in [Correct -> Rounds] /\ round'[p] = R
    BY <1>1, <1>2
  <2>2. \A q \in Correct \ {p} : round'[q] = round[q]
    BY <1>1, <1>2
  <2>3. \A q \in Correct : round'[q] >= round[q]
    BY <1>1, <2>1, <2>2 DEF Rounds
  <2>4. step' \in [Correct -> Steps] /\ step'[p] = "propose"
        /\ \A q \in Correct \ {p} : step'[q] = step[q]
    BY <1>1, <1>2 DEF Steps
  <2>5. QED
    BY <2>1, <2>2, <2>3, <2>4
<1>4. /\ enteredAt' \in [Correct -> [Rounds -> Nat \cup {OFF}]]
      /\ enteredAt'[p][R] = now
      /\ \A q \in Correct, s \in Rounds : <<q, s>> # <<p, R>> => enteredAt'[q][s] = enteredAt[q][s]
  BY <1>1, <1>2
<1>5. enteredAt[p][R] = OFF
  BY <1>1 DEF EntryHistory
\* An entry that is not OFF does not change.
<1>6. \A q \in Correct, s \in Rounds : enteredAt[q][s] # OFF => enteredAt'[q][s] = enteredAt[q][s]
  BY <1>4, <1>5
<1>7. /\ pc' \in [Correct -> [Rounds -> PcStates]]
      /\ pc'[p][r] = "done"
      /\ \A q \in Correct, s \in Rounds : <<q, s>> # <<p, r>> => pc'[q][s] = pc[q][s]
      /\ \A q \in Correct, s \in Rounds : pc[q][s] # "off" => pc'[q][s] # "off"
      /\ \A q \in Correct, s \in Rounds : pc'[q][s] # "off" => pc[q][s] # "off"
      /\ \A q \in Correct, s \in Rounds : pc'[q][s] = "on" => pc[q][s] = "on"
  BY <1>1 DEF PcStates
<1>8. /\ proposeTimer' \in [Correct -> Nat \cup {OFF}]
      /\ waitTimer' \in [Correct -> Nat \cup {OFF}]
      /\ \A q \in Correct \ {p} : proposeTimer'[q] = proposeTimer[q] /\ waitTimer'[q] = waitTimer[q]
  BY <1>1, <1>2
\* L49: the new valid pair has its quorum in rcvd[p], and the round of each
\* valid pair stays entered.
<1>v. /\ valid' \in [Correct -> [round : Rounds \cup {-1}, value : ValueUniverse(sent')]]
      /\ ValidRcvdQuorum' /\ ValidHasFresh' /\ ValidValueType' /\ ValidRoundEntered'
  <2>1. MsgGrow
    BY NoMsgGrow
  <2>2. \A q \in Correct, s \in Rounds : enteredAt[q][s] # OFF => enteredAt'[q][s] # OFF
    BY <1>6
  <2>3. CASE valid' = valid
    <3>1. ValidRoundEntered'
      <4>1. SUFFICES ASSUME NEW q \in Correct, valid[q].round >= 0
                     PROVE  \E q2 \in Correct : enteredAt'[q2][valid[q].round] # OFF
        BY <2>3 DEF ValidRoundEntered
      <4>2. valid[q].round \in Rounds
        BY <4>1 DEF TLocalTypeOK, LocalTypeOK, Rounds
      <4>3. QED
        BY <1>6, <4>1, <4>2 DEF ValidRoundEntered
    <3>2. QED
      BY <2>3, <3>1 DEF TLocalTypeOK, LocalTypeOK, ValidRcvdQuorum, ValidHasFresh,
                        ValidValueType
  <2>4. CASE \E w \in Values : /\ SmallAmong(rcvd[p], r, w)
                              /\ valid' = [valid EXCEPT ![p] = [round |-> r, value |-> w]]
    BY <2>1, <2>2, <2>4, ValidUpdateGen
  <2>5. QED
    BY <2>3, <2>4
<1>9. TLocalTypeOK'
  BY <1>1, <1>3, <1>4, <1>7, <1>8, <1>v DEF TLocalTypeOK, LocalTypeOK, TimedTypeOK, PcTypeOK
<1>10. /\ SentSenders' /\ RcvdInSent' /\ SentTimeBounded' /\ DeliveredByDeadline'
       /\ OwnSentRcvd' /\ VoteUnique' /\ PrecommitHasFresh' /\ SentFieldTypes'
  BY DEF SentSenders, RcvdInSent, SentTimeBounded, DeliveredByDeadline, DeliveryDeadline,
         OwnSentRcvd, VoteUnique, PrecommitHasFresh, SentFieldTypes
<1>11. /\ ValidRcvdQuorum' /\ ValidHasFresh' /\ ValidValueType' /\ DecisionInRcvd'
  BY <1>v DEF DecisionInRcvd
<1>12. ScheduledQuorum' /\ ScheduledQuorumEarly'
  BY <1>7 DEF ScheduledQuorum, ScheduledQuorumEarly
<1>13. CorrectProposalRound' /\ CorrectPrecommitRound'
  BY <1>1, <1>3 DEF CorrectProposalRound, CorrectPrecommitRound, Rounds
<1>14. ProposeStepFresh'
  <2>1. SUFFICES ASSUME NEW q \in Correct, step'[q] = "propose", NEW m \in sent,
                        m.type = "PRECOMMIT", m.sender = q, m.round = round'[q]
                 PROVE  FALSE
    BY DEF ProposeStepFresh
  <2>2. CASE q = p
    BY <1>1, <1>3, <2>1, <2>2 DEF CorrectPrecommitRound, Rounds
  <2>3. CASE q # p
    BY <1>3, <2>1, <2>3 DEF ProposeStepFresh
  <2>4. QED
    BY <2>2, <2>3
<1>15. PrecommitStepSent'
  BY <1>3 DEF PrecommitStepSent
<1>16. TTimerNotPassed'
  BY <1>1, <1>2, <1>7, <1>8, TimeFacts DEF TTimerNotPassed
<1>17. TWaitTimerOwned'
  <2>1. SUFFICES ASSUME NEW q \in Correct, waitTimer'[q] # OFF
                 PROVE  /\ Proposer[round'[q]] = q
                        /\ round'[q] > 0
                        /\ ~ ProposedAmong(rcvd[q], q, round'[q])
    BY DEF TWaitTimerOwned
  <2>2. CASE q = p
    <3>1. Proposer[R] = p
      BY <1>1, <1>2, <2>1, <2>2
    <3>2. ~ ProposedAmong(rcvd[p], p, R)
      BY <1>1, <1>3 DEF ProposedAmong, RcvdInSent, CorrectProposalRound, Rounds
    <3>3. QED
      BY <1>1, <1>3, <2>2, <3>1, <3>2
  <2>3. CASE q # p
    BY <1>3, <1>8, <2>1, <2>3 DEF TWaitTimerOwned
  <2>4. QED
    BY <2>2, <2>3
<1>18. ProposeTimerExact' /\ WaitTimerExact'
  <2>1. SUFFICES ASSUME NEW q \in Correct
                 PROVE  /\ proposeTimer'[q] # OFF =>
                             /\ Proposer[round'[q]] # q
                             /\ proposeTimer'[q] = enteredAt'[q][round'[q]] + TimeoutPropose(round'[q])
                        /\ waitTimer'[q] # OFF =>
                             waitTimer'[q] = enteredAt'[q][round'[q]] + TimeoutPrecommit(round'[q])
    BY DEF ProposeTimerExact, WaitTimerExact
  <2>2. CASE q = p
    BY <1>1, <1>2, <1>3, <1>4, <2>2
  <2>3. CASE q # p
    <3>1. enteredAt'[q][round[q]] = enteredAt[q][round[q]]
      BY <1>1, <1>4, <2>3
    <3>2. QED
      BY <1>3, <1>8, <2>3, <3>1 DEF ProposeTimerExact, WaitTimerExact
  <2>4. QED
    BY <2>2, <2>3
<1>19. PcDeadlineBound'
  BY <1>7 DEF PcDeadlineBound
<1>20. PcDeadlineLower'
  BY <1>6, <1>7 DEF PcDeadlineLower
<1>21. EntryHistory'
  <2>1. SUFFICES ASSUME NEW q \in Correct
                 PROVE  /\ enteredAt'[q][round'[q]] # OFF
                        /\ \A s \in Rounds :
                             /\ enteredAt'[q][s] # OFF => enteredAt'[q][s] <= now
                             /\ s > round'[q] => enteredAt'[q][s] = OFF
    BY DEF EntryHistory
  <2>2. CASE q = p
    <3>1. \A s \in Rounds : s # R => enteredAt'[p][s] = enteredAt[p][s]
      BY <1>4
    <3>2. QED
      BY <1>1, <1>3, <1>4, <2>2, <3>1 DEF EntryHistory, Rounds
  <2>3. CASE q # p
    BY <1>3, <1>4, <2>3 DEF EntryHistory
  <2>4. QED
    BY <2>2, <2>3
<1>22. EntryChain'
  <2>1. SUFFICES ASSUME NEW q \in Correct, NEW s \in Rounds, s > 0, enteredAt'[q][s] # OFF
                 PROVE  \E q2 \in Correct :
                          /\ enteredAt'[q2][s - 1] # OFF
                          /\ enteredAt'[q2][s - 1] + TimeoutPrecommit(s - 1) <= enteredAt'[q][s]
    BY DEF EntryChain
  <2>2. CASE q = p /\ s = R
    <3>1. PICK q2 \in Correct :
            /\ enteredAt[q2][r] # OFF
            /\ enteredAt[q2][r] + TimeoutPrecommit(r) <= pcDeadline[p][r]
      BY DEF PcDeadlineLower
    <3>2. enteredAt'[q2][r] = enteredAt[q2][r]
      BY <1>6, <3>1
    <3>3. enteredAt[q2][r] \in Nat /\ TimeoutPrecommit(r) \in Nat
      BY <1>1, <3>1, TimeFacts
    <3>4. enteredAt[q2][r] + TimeoutPrecommit(r) <= enteredAt'[p][R]
      BY <1>1, <1>4, <3>1, <3>3
    <3>5. s - 1 = r
      BY <2>2 DEF Rounds
    <3>6. QED
      BY <2>2, <3>1, <3>2, <3>4, <3>5
  <2>3. CASE ~ (q = p /\ s = R)
    <3>1. enteredAt'[q][s] = enteredAt[q][s] /\ enteredAt[q][s] # OFF
      BY <1>4, <2>1, <2>3
    <3>2. PICK q2 \in Correct :
            /\ enteredAt[q2][s - 1] # OFF
            /\ enteredAt[q2][s - 1] + TimeoutPrecommit(s - 1) <= enteredAt[q][s]
      BY <2>1, <3>1 DEF EntryChain
    <3>3. s - 1 \in Rounds
      BY <2>1 DEF Rounds
    <3>4. QED
      BY <1>6, <3>1, <3>2, <3>3
  <2>4. QED
    BY <2>2, <2>3
<1>23. PrecommitEntered' /\ ValidRoundEntered'
  <2>1. PrecommitEntered'
    BY <1>6 DEF PrecommitEntered, CorrectPrecommitRound
  <2>2. ValidRoundEntered'
    BY <1>v
  <2>3. QED
    BY <2>1, <2>2
<1>24. PcDoneLeft'
  <2>1. SUFFICES ASSUME NEW q \in Correct, NEW s \in Rounds, pc'[q][s] = "done"
                 PROVE  decision[q] # nil \/ round'[q] > s
    BY DEF PcDoneLeft
  <2>2. CASE q = p /\ s = r
    BY <1>3, <2>2 DEF Rounds
  <2>3. CASE ~ (q = p /\ s = r)
    BY <1>1, <1>3, <1>7, <2>1, <2>3 DEF PcDoneLeft, Rounds
  <2>4. QED
    BY <2>2, <2>3
<1>25. PrecommitAfterProposalOrTimeout'
  <2>1. SUFFICES ASSUME NEW m \in sent, m.type = "PRECOMMIT", m.sender \in Correct
                 PROVE  \/ \E mp \in ProposalsFromProposerAmong(sent, m.round) :
                             sentTime[mp] <= sentTime[m]
                        \/ sentTime[m] >= enteredAt'[m.sender][m.round] + TimeoutPropose(m.round)
    BY DEF PrecommitAfterProposalOrTimeout
  <2>2. enteredAt'[m.sender][m.round] = enteredAt[m.sender][m.round]
    BY <1>6, <2>1 DEF PrecommitEntered, CorrectPrecommitRound
  <2>3. QED
    BY <2>1, <2>2 DEF PrecommitAfterProposalOrTimeout
<1>26. QED
  BY <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, <1>18, <1>19,
     <1>20, <1>21, <1>22, <1>23, <1>24, <1>25

LEMMA StepTOnTimeoutPrecommit ==
  ASSUME TermInv, NEW p \in Correct, NEW r \in Rounds, TOnTimeoutPrecommit(p, r)
  PROVE  TermInv'
<1>1. /\ pc[p][r] = "on"
      /\ now >= pcDeadline[p][r]
      /\ pc' = [pc EXCEPT ![p][r] = "done"]
      /\ UNCHANGED <<decision, sent, now, sentTime, rcvd, pcDeadline>>
  BY DEF TOnTimeoutPrecommit
<1>2. CASE r >= round[p] /\ decision[p] = nil
  <2> DEFINE E == PrecommitsAmong(rcvd[p], r)
  <2>1. TStartRound(p, r + 1)
    BY <1>2 DEF TOnTimeoutPrecommit
  <2>2. \/ valid' = valid
        \/ \E w \in Values : /\ SmallAmong(E, r, w)
                             /\ valid' = [valid EXCEPT ![p] = [round |-> r, value |-> w]]
    BY <1>2 DEF TOnTimeoutPrecommit
  <2>3. \A w : SmallAmong(E, r, w) => SmallAmong(rcvd[p], r, w)
    <3>1. E \subseteq rcvd[p] /\ \A m \in rcvd[p] : m.sender \in Processes
      BY DEF PrecommitsAmong, TermInv, RcvdInSent, SentSenders
    <3>2. QED
      BY <3>1, AmongMono
  <2>4. \/ valid' = valid
        \/ \E w \in Values : /\ SmallAmong(rcvd[p], r, w)
                             /\ valid' = [valid EXCEPT ![p] = [round |-> r, value |-> w]]
    BY <2>2, <2>3
  <2>5. QED
    BY <1>1, <1>2, <2>1, <2>4, StartRoundStep
<1>3. CASE ~ (r >= round[p] /\ decision[p] = nil)
  <2>1. UNCHANGED <<round, step, valid, proposeTimer, waitTimer, enteredAt>>
    BY <1>3 DEF TOnTimeoutPrecommit
  <2> USE DEF TermInv
  <2>2. /\ pc \in [Correct -> [Rounds -> PcStates]]
        /\ round \in [Correct -> Rounds]
    BY DEF TLocalTypeOK, TimedTypeOK, PcTypeOK, LocalTypeOK
  <2>3. /\ pc' \in [Correct -> [Rounds -> PcStates]]
        /\ pc'[p][r] = "done"
        /\ \A q \in Correct, s \in Rounds : <<q, s>> # <<p, r>> => pc'[q][s] = pc[q][s]
        /\ \A q \in Correct, s \in Rounds : pc[q][s] # "off" => pc'[q][s] # "off"
        /\ \A q \in Correct, s \in Rounds : pc'[q][s] # "off" => pc[q][s] # "off"
        /\ \A q \in Correct, s \in Rounds : pc'[q][s] = "on" => pc[q][s] = "on"
    BY <1>1, <2>2 DEF PcStates
  <2>4. TLocalTypeOK'
    BY <1>1, <2>1, <2>3 DEF TLocalTypeOK, LocalTypeOK, TimedTypeOK, PcTypeOK
  <2>5. /\ ScheduledQuorum' /\ ScheduledQuorumEarly' /\ TTimerNotPassed'
        /\ PcDeadlineBound' /\ PcDeadlineLower'
    BY <1>1, <2>1, <2>3 DEF ScheduledQuorum, ScheduledQuorumEarly, TTimerNotPassed,
                            PcDeadlineBound, PcDeadlineLower
  <2>6. PcDoneLeft'
    <3>1. SUFFICES ASSUME NEW q \in Correct, NEW s \in Rounds, pc'[q][s] = "done"
                   PROVE  decision[q] # nil \/ round[q] > s
      BY <1>1, <2>1 DEF PcDoneLeft
    <3>2. CASE q = p /\ s = r
      BY <1>3, <2>2, <3>2 DEF Rounds
    <3>3. CASE ~ (q = p /\ s = r)
      BY <2>3, <3>1, <3>3 DEF PcDoneLeft
    <3>4. QED
      BY <3>2, <3>3
  <2>7. /\ SentSenders' /\ RcvdInSent' /\ SentTimeBounded' /\ DeliveredByDeadline'
        /\ OwnSentRcvd' /\ CorrectProposalRound' /\ CorrectPrecommitRound'
        /\ ProposeStepFresh' /\ VoteUnique'
    BY <1>1, <2>1 DEF SentSenders, RcvdInSent, SentTimeBounded, DeliveredByDeadline,
                      DeliveryDeadline, OwnSentRcvd, CorrectProposalRound,
                      CorrectPrecommitRound, ProposeStepFresh, VoteUnique
  <2>8. /\ ValidRcvdQuorum' /\ PrecommitHasFresh' /\ ValidHasFresh' /\ SentFieldTypes'
        /\ ValidValueType' /\ DecisionInRcvd'
    BY <1>1, <2>1 DEF ValidRcvdQuorum, PrecommitHasFresh, ValidHasFresh, SentFieldTypes,
                      ValidValueType, DecisionInRcvd
  <2>9. /\ TWaitTimerOwned' /\ ProposeTimerExact' /\ WaitTimerExact'
        /\ EntryHistory' /\ EntryChain'
    BY <1>1, <2>1 DEF TWaitTimerOwned, ProposeTimerExact, WaitTimerExact,
                      EntryHistory, EntryChain
  <2>10. /\ PrecommitEntered' /\ ValidRoundEntered' /\ PrecommitStepSent'
         /\ PrecommitAfterProposalOrTimeout'
    BY <1>1, <2>1 DEF PrecommitEntered, ValidRoundEntered, PrecommitStepSent,
                      PrecommitAfterProposalOrTimeout
  <2>11. QED
    BY <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10
<1>4. QED
  BY <1>2, <1>3

LEMMA TermInvStep ==
  ASSUME TermInv, [TNext]_tvars PROVE TermInv'
<1>1. CASE UNCHANGED tvars
  BY <1>1, StepStutter
<1>2. ASSUME NEW p \in Correct, TCorrectStep(p) PROVE TermInv'
  <2>1. CASE TPropose(p)
    BY <2>1, StepTPropose
  <2>2. CASE TWaitForValidStep(p)
    BY <2>2, StepTWaitForValidStep
  <2>3. CASE TFreshProposal(p)
    BY <2>3, StepTFreshProposal
  <2>4. CASE TReProposal(p)
    BY <2>4, StepTReProposal
  <2>5. CASE TObservation(p)
    BY <2>5, StepTObservation
  <2>6. CASE \E r \in Rounds : TQuorumAny(p, r)
    BY <2>6, StepTQuorumAny
  <2>7. CASE \E v \in Values : TDecision(p, v)
    BY <2>7, StepTDecision
  <2>8. CASE TOnTimeoutPropose(p)
    BY <2>8, StepTOnTimeoutPropose
  <2>9. CASE \E r \in Rounds : TOnTimeoutPrecommit(p, r)
    BY <2>9, StepTOnTimeoutPrecommit
  <2>10. QED
    BY <1>2, <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9 DEF TCorrectStep
<1>3. ASSUME NEW p \in Correct, Deliver(p) PROVE TermInv'
  BY <1>3, StepDeliver
<1>4. ASSUME NEW p \in Faulty, TFaultyStep(p) PROVE TermInv'
  BY <1>4, StepTFaultyStep
<1>5. CASE Tick
  BY <1>5, StepTick
<1>6. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF TNext

THEOREM TermInvThm == TSpec => []TermInv
<1>1. TInit => TermInv
  BY InitTermInv
<1>2. TermInv /\ [TNext]_tvars => TermInv'
  BY TermInvStep
<1>3. QED
  BY <1>1, <1>2, PTL DEF TSpec

(***************************************************************************)
(* The time of the entry into a round                                      *)
(***************************************************************************)

\* Each entry into round r is at time r or later. EntryChain gives this,
\* because each timeout of a round is 1 or more.
LEMMA EntryLate ==
  ASSUME TermInv
  PROVE  \A p \in Correct, r \in Rounds : enteredAt[p][r] # OFF => enteredAt[p][r] >= r
<1> DEFINE P(k) == \A p \in Correct : enteredAt[p][k] # OFF => enteredAt[p][k] >= k
<1>1. enteredAt \in [Correct -> [Rounds -> Nat \cup {OFF}]]
  BY DEF TermInv, TLocalTypeOK, TimedTypeOK
<1>2. P(0)
  BY <1>1 DEF Rounds
<1>3. \A k \in Nat : P(k) => P(k + 1)
  <2>1. SUFFICES ASSUME NEW k \in Nat, P(k), NEW p \in Correct, enteredAt[p][k + 1] # OFF
                 PROVE  enteredAt[p][k + 1] >= k + 1
    OBVIOUS
  <2>2. PICK q \in Correct :
          /\ enteredAt[q][k] # OFF
          /\ enteredAt[q][k] + TimeoutPrecommit(k) <= enteredAt[p][k + 1]
    <3>1. k + 1 \in Rounds /\ k + 1 > 0 /\ (k + 1) - 1 = k
      BY DEF Rounds
    <3>2. QED
      BY <2>1, <3>1 DEF TermInv, EntryChain
  <2>3. enteredAt[q][k] >= k /\ enteredAt[q][k] \in Nat
    BY <1>1, <2>1, <2>2 DEF Rounds
  <2>4. TimeoutPrecommit(k) \in Nat /\ TimeoutPrecommit(k) >= 1
    BY TimeFacts DEF Rounds
  <2>5. enteredAt[p][k + 1] \in Nat
    BY <1>1, <2>1 DEF Rounds
  <2>6. QED
    BY <2>2, <2>3, <2>4, <2>5
<1>4. \A k \in Nat : P(k)
  BY <1>2, <1>3, NatInduction
<1>5. QED
  BY <1>4 DEF Rounds

=============================================================================
