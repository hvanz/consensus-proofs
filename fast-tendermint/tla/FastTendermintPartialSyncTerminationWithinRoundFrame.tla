---- MODULE FastTendermintPartialSyncTerminationWithinRoundFrame -----
(***************************************************************************)
(* The frame of a step and the state facts of one good round.              *)
(* The induction is in the module                                          *)
(* FastTendermintPartialSyncTerminationWithinRoundInv.                     *)
(*                                                                         *)
(* 1. Constants. GoodRound(r) follows from Good(r) and                     *)
(*    TerminationConditions.                                               *)
(* 2. The first entry. First(enteredAt, r) is the least entry time, and a  *)
(*    step does not change it.                                             *)
(* 3. The frame. In a step that is not Tick, QFrame(q) gives the changes   *)
(*    of the local state of q. NewPrecommit and NewProposal give the       *)
(*    actions that send a correct message.                                 *)
(* 4. State facts. The catch-up bound, the absence of a correct process    *)
(*    above round r before the proposal and before tp + Tc, and the time   *)
(*    bounds of delivery.                                                  *)
(*                                                                         *)
(* NO PROOF HERE UNFOLDS Messages, Proposals OR Precommits.                *)
(***************************************************************************)
EXTENDS FastTendermintPartialSyncTerminationRoundProgress,
        FastTendermintPartialSyncInvWithinRound

(***************************************************************************)
(* Definitions                                                             *)
(***************************************************************************)

\* The frame of one correct process q in a step that is not Tick.
QFrame(q) ==
  /\ \A s \in Rounds :
       enteredAt'[q][s] # enteredAt[q][s] =>
         /\ enteredAt[q][s] = OFF /\ enteredAt'[q][s] = now
         /\ round'[q] = s /\ round[q] < s
  /\ round'[q] # round[q] =>
       \E s \in Rounds :
         /\ round'[q] = s + 1 /\ s >= round[q]
         /\ pc[q][s] = "on" /\ now >= pcDeadline[q][s]
         /\ step'[q] = "propose"
         /\ Proposer[s + 1] = q => waitTimer'[q] = now + TimeoutPrecommit(s + 1)
  /\ \A s \in Rounds :
       pc[q][s] # "off" => pc'[q][s] # "off" /\ pcDeadline'[q][s] = pcDeadline[q][s]
  /\ waitTimer'[q] # waitTimer[q] =>
       round'[q] # round[q] \/ ProposedAmong(rcvd'[q], q, round[q])
  /\ valid'[q] # valid[q] =>
       /\ valid'[q].round \in Rounds /\ valid'[q].value \in Values
       /\ valid'[q].round >= valid[q].round
       /\ SmallAmong(rcvd[q], valid'[q].round, valid'[q].value)
       /\ \/ /\ round'[q] = round[q]
             /\ \/ step'[q] = "precommit"
                \/ valid'[q].round >= round[q]
                \/ Proposer[round[q]] = q /\ ~ ProposedAmong(rcvd[q], q, round[q])
          \* L49 and L50: the timer of round s writes (s, v) and enters s + 1.
          \/ /\ round'[q] = valid'[q].round + 1
             /\ valid'[q].round >= round[q]

\* A step that does not change the local state of q, except its step.
QSame(q) ==
  /\ round'[q] = round[q] /\ valid'[q] = valid[q] /\ waitTimer'[q] = waitTimer[q]
  /\ enteredAt'[q] = enteredAt[q] /\ pc'[q] = pc[q] /\ pcDeadline'[q] = pcDeadline[q]

(***************************************************************************)
(* 1. Constants                                                            *)
(***************************************************************************)

LEMMA GoodRoundFacts ==
  ASSUME NEW r \in Rounds, GoodRound(r)
  PROVE  /\ r \in Nat /\ r > 0 /\ r - 1 \in Rounds /\ r + 1 \in Rounds
         /\ GST \in Nat /\ r > GST
         /\ Proposer[r] \in Correct
         /\ Delta \in Nat /\ Delta >= 1
         /\ TimeoutPrecommit(r) \in Nat /\ TimeoutPropose(r) \in Nat
         /\ TimeoutPrecommit(r) >= 2 * Delta + 2
         /\ TimeoutPropose(r) >= TimeoutPrecommit(r) + 2 * Delta + 2
         /\ TimeoutPrecommit(r - 1) \in Nat /\ TimeoutPrecommit(r - 1) >= 1
<1>1. r \in Nat /\ GST \in Nat /\ r > GST
  BY TimeFacts DEF GoodRound, Rounds
<1>2. r > 0 /\ r - 1 \in Rounds /\ r + 1 \in Rounds
  BY <1>1 DEF Rounds
<1>3. QED
  BY <1>1, <1>2, TimeFacts DEF GoodRound

LEMMA GoodRoundFromGood ==
  ASSUME TerminationConditions, NEW r \in Rounds, Good(r)
  PROVE  GoodRound(r)
<1>1. /\ TDeltaPropose \in Nat /\ TDeltaPrecommit \in Nat /\ TDeltaPrecommit >= 1
      /\ TDeltaPropose >= TDeltaPrecommit + 1
      /\ T0Propose \in Nat /\ T0Propose >= 1 /\ T0Precommit \in Nat /\ Delta \in Nat
      /\ T0Precommit >= 1 /\ GST \in Nat
  BY TDeltaProposeType, TDeltaPrecommitType, T0ProposeType, T0PrecommitType, DeltaType,
     GSTType DEF TerminationConditions
<1>2. r * TDeltaPrecommit >= r /\ r * TDeltaPrecommit \in Nat
  BY <1>1 DEF Rounds
<1>3. r * TDeltaPropose >= r * TDeltaPrecommit + r /\ r * TDeltaPropose \in Nat
  <2>1. r * TDeltaPropose >= r * (TDeltaPrecommit + 1)
    BY <1>1 DEF Rounds
  <2>2. QED
    BY <1>1, <2>1 DEF Rounds
<1>4. r \in Nat /\ r >= 2 * Delta + T0Precommit + 1 /\ r > GST + 1
  BY <1>1 DEF Good, Rounds
<1>5. PICK a \in Nat, b \in Nat :
        /\ a = r * TDeltaPrecommit /\ b = r * TDeltaPropose
        /\ a >= r /\ b >= a + r
  BY <1>2, <1>3
<1>6. /\ TimeoutPropose(r) = T0Propose + b
      /\ TimeoutPrecommit(r) = T0Precommit + a
  BY <1>5 DEF TimeoutPropose, TimeoutPrecommit
<1>7. /\ T0Precommit + a >= 2 * Delta + 2
      /\ T0Propose + b >= T0Precommit + a + 2 * Delta + 2
  BY <1>1, <1>4, <1>5
<1>8. QED
  BY <1>1, <1>4, <1>6, <1>7 DEF GoodRound, Good

(***************************************************************************)
(* 2. The first entry                                                      *)
(***************************************************************************)

\* A least entry time is the value of First.
LEMMA FirstUnique ==
  ASSUME NEW ea, NEW r, \A q \in Correct : ea[q][r] \in Nat \cup {OFF}, OFF = -1,
         NEW t \in EntryTimes(ea, r),
         \A q \in Correct : ea[q][r] # OFF => t <= ea[q][r]
  PROVE  First(ea, r) = t
<1>1. /\ First(ea, r) \in EntryTimes(ea, r)
      /\ \A q \in Correct : ea[q][r] # OFF => First(ea, r) <= ea[q][r]
  BY DEF First
<1>2. PICK q0 \in Correct : ea[q0][r] = t /\ t # OFF
  BY DEF EntryTimes
<1>3. PICK q1 \in Correct : ea[q1][r] = First(ea, r) /\ First(ea, r) # OFF
  BY <1>1 DEF EntryTimes
<1>4. t \in Nat /\ First(ea, r) \in Nat
  BY <1>2, <1>3
<1>5. QED
  BY <1>1, <1>2, <1>3, <1>4

LEMMA FirstFacts ==
  ASSUME TermInv, NEW r \in Rounds, EnteredIn(enteredAt, r)
  PROVE  /\ First(enteredAt, r) \in Nat
         /\ \E q \in Correct : enteredAt[q][r] = First(enteredAt, r)
         /\ \A q \in Correct :
              enteredAt[q][r] # OFF => First(enteredAt, r) <= enteredAt[q][r]
         /\ First(enteredAt, r) <= now
         /\ First(enteredAt, r) >= r
<1>0. /\ \A q \in Correct : enteredAt[q][r] \in Nat \cup {OFF}
      /\ OFF = -1 /\ now \in Nat
  BY TypeFacts
<1>1. PICK q0 \in Correct : enteredAt[q0][r] # OFF
  BY DEF EnteredIn
<1>2. enteredAt[q0][r] \in Nat /\ enteredAt[q0][r] \in EntryTimes(enteredAt, r)
  BY <1>0, <1>1 DEF EntryTimes
<1> DEFINE P(x) == x \in EntryTimes(enteredAt, r)
<1>3. \E m \in Nat : P(m) /\ \A k \in 0 .. m-1 : ~ P(k)
  <2>1. P(enteredAt[q0][r])
    BY <1>2
  <2> HIDE DEF P
  <2>2. QED
    BY <1>2, <2>1, SmallestNatural, IsaM("blast")
<1>4. PICK m \in Nat : P(m) /\ \A k \in 0 .. m-1 : ~ P(k)
  BY <1>3
<1>5. \A q \in Correct : enteredAt[q][r] # OFF => m <= enteredAt[q][r]
  <2>1. SUFFICES ASSUME NEW q \in Correct, enteredAt[q][r] # OFF
                 PROVE  m <= enteredAt[q][r]
    OBVIOUS
  <2>2. enteredAt[q][r] \in Nat /\ P(enteredAt[q][r])
    BY <1>0, <2>1 DEF EntryTimes
  <2>3. ~ (enteredAt[q][r] \in 0 .. m-1)
    BY <1>4, <2>2
  <2>4. QED
    BY <2>2, <2>3
<1>6. First(enteredAt, r) = m
  BY <1>0, <1>4, <1>5, FirstUnique
<1>7. PICK q1 \in Correct : enteredAt[q1][r] = m /\ m # OFF
  BY <1>4 DEF EntryTimes
<1>8. m <= now /\ m >= r
  <2>1. enteredAt[q1][r] <= now
    BY <1>7 DEF TermInv, EntryHistory
  <2>2. enteredAt[q1][r] >= r
    BY <1>7, EntryLate
  <2>3. QED
    BY <1>7, <2>1, <2>2
<1>9. QED
  BY <1>5, <1>6, <1>7, <1>8

(***************************************************************************)
(* 3. The frame                                                            *)
(***************************************************************************)

LEMMA SameQFrame ==
  ASSUME NEW q, QSame(q) PROVE QFrame(q)
BY DEF QSame, QFrame

\* A correct step of p does not change the local state of another process.
LEMMA OtherSame ==
  ASSUME TermInv, NEW p \in Correct, TCorrectStep(p), NEW q \in Correct, q # p
  PROVE  QSame(q)
<1>0. /\ round \in [Correct -> Rounds] /\ step \in [Correct -> Steps]
      /\ valid \in [Correct -> [round : Rounds \cup {-1}, value : ValueUniverse(sent)]]
      /\ pc \in [Correct -> [Rounds -> PcStates]]
      /\ waitTimer \in [Correct -> Nat \cup {OFF}]
      /\ pcDeadline \in [Correct -> [Rounds -> Nat]]
      /\ enteredAt \in [Correct -> [Rounds -> Nat \cup {OFF}]]
  BY TypeFacts
<1>1. CASE TPropose(p)
  BY <1>0, <1>1 DEF TPropose, QSame
<1>2. CASE TWaitForValidStep(p)
  BY <1>0, <1>2 DEF TWaitForValidStep, QSame
<1>3. CASE TFreshProposal(p)
  BY <1>0, <1>3 DEF TFreshProposal, QSame
<1>4. CASE TReProposal(p)
  <2>1. valid'[q] = valid[q]
    BY <1>0, <1>4 DEF TReProposal
  <2>2. QED
    BY <1>0, <1>4, <2>1 DEF TReProposal, QSame
<1>5. CASE TObservation(p)
  BY <1>0, <1>5 DEF TObservation, QSame
<1>6. CASE \E r \in Rounds : TQuorumAny(p, r)
  <2>1. PICK r \in Rounds : TQuorumAny(p, r)
    BY <1>6
  <2>2. valid'[q] = valid[q]
    BY <1>0, <2>1 DEF TQuorumAny
  <2>3. QED
    BY <1>0, <2>1, <2>2 DEF TQuorumAny, QSame
<1>7. CASE \E v \in Values : TDecision(p, v)
  BY <1>0, <1>7 DEF TDecision, QSame
<1>8. CASE TOnTimeoutPropose(p)
  BY <1>0, <1>8 DEF TOnTimeoutPropose, QSame
<1>9. CASE \E r \in Rounds : TOnTimeoutPrecommit(p, r)
  <2>1. PICK r \in Rounds : TOnTimeoutPrecommit(p, r)
    BY <1>9
  <2>2. CASE r >= round[p] /\ decision[p] = nil
    BY <1>0, <2>1, <2>2 DEF TOnTimeoutPrecommit, TStartRound, QSame
  <2>3. CASE ~ (r >= round[p] /\ decision[p] = nil)
    BY <1>0, <2>1, <2>3 DEF TOnTimeoutPrecommit, QSame
  <2>4. QED
    BY <2>2, <2>3
<1>10. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9 DEF TCorrectStep

LEMMA OwnTPropose ==
  ASSUME TermInv, NEW p \in Correct, TPropose(p) PROVE QFrame(p)
<1>1. PICK v \in IF valid[p].value = nil THEN getValue ELSE {valid[p].value} :
        TBroadcast(p, Proposal(p, round[p], v, valid[p].round))
  BY DEF TPropose
<1>2. Proposal(p, round[p], v, valid[p].round) \in rcvd'[p]
  BY <1>1, TypeFacts DEF TBroadcast
<1>3. ProposedAmong(rcvd'[p], p, round[p])
  BY <1>2, MsgFields DEF ProposedAmong
<1>4. UNCHANGED <<round, valid, enteredAt, pc, pcDeadline>>
  BY DEF TPropose
<1>5. QED
  BY <1>3, <1>4 DEF QFrame

LEMMA OwnTWaitForValidStep ==
  ASSUME TermInv, NEW p \in Correct, TWaitForValidStep(p) PROVE QFrame(p)
<1>1. PICK r \in Rounds, v \in Values :
        /\ r > valid[p].round
        /\ SmallAmong(rcvd[p], r, v)
        /\ valid' = [valid EXCEPT ![p] = [round |-> r, value |-> v]]
  BY DEF TWaitForValidStep
<1>2. valid'[p] = [round |-> r, value |-> v]
  BY <1>1, TypeFacts
<1>3. /\ Proposer[round[p]] = p /\ ~ ProposedAmong(rcvd[p], p, round[p])
      /\ UNCHANGED <<round, enteredAt, pc, pcDeadline, waitTimer>>
  BY DEF TWaitForValidStep
<1>4. QED
  BY <1>1, <1>2, <1>3 DEF QFrame

LEMMA OwnTReProposal ==
  ASSUME TermInv, NEW p \in Correct, TReProposal(p) PROVE QFrame(p)
<1>1. PICK m \in ProposalsFromProposerAmong(rcvd[p], round[p]) :
        /\ 0 <= m.vr /\ m.vr < round[p]
        /\ SmallAmong(rcvd[p], m.vr, m.value)
        /\ IF \/ valid[p].round <= m.vr
              \/ valid[p].value = m.value
           THEN /\ IF valid[p].round <= m.vr
                   THEN valid' = [valid EXCEPT ![p] = [round |-> m.vr, value |-> m.value]]
                   ELSE UNCHANGED valid
                /\ TBroadcast(p, Precommit(p, round[p], m.value))
           ELSE /\ UNCHANGED valid
                /\ TBroadcast(p, Precommit(p, round[p], nil))
  BY DEF TReProposal
<1>2. /\ step' = [step EXCEPT ![p] = "precommit"]
      /\ UNCHANGED <<round, enteredAt, pc, pcDeadline, waitTimer>>
  BY DEF TReProposal
<1>3. step'[p] = "precommit"
  BY <1>2, TypeFacts
<1>4. /\ m \in sent /\ m.type = "PROPOSAL"
      /\ m.vr \in Rounds \cup {-1} /\ m.value \in Values
  BY DEF TermInv, RcvdInSent, SentFieldTypes, ProposalsFromProposerAmong
<1>5. m.vr \in Rounds
  BY <1>1, <1>4 DEF Rounds
<1>6. valid' = valid \/ (valid[p].round <= m.vr /\ valid'[p] = [round |-> m.vr, value |-> m.value])
  BY <1>1, TypeFacts
<1>7. QED
  BY <1>1, <1>2, <1>3, <1>5, <1>4, <1>6 DEF QFrame

LEMMA OwnTObservation ==
  ASSUME TermInv, NEW p \in Correct, TObservation(p) PROVE QFrame(p)
<1>1. PICK v \in Values :
        /\ SmallAmong(rcvd[p], round[p], v)
        /\ valid' = [valid EXCEPT ![p] = [round |-> round[p], value |-> v]]
  BY DEF TObservation
<1>2. valid'[p] = [round |-> round[p], value |-> v]
  BY <1>1, TypeFacts
<1>3. /\ round[p] > valid[p].round /\ round[p] \in Rounds
      /\ UNCHANGED <<round, enteredAt, pc, pcDeadline, waitTimer>>
  BY TypeFacts DEF TObservation
<1>4. QED
  BY <1>1, <1>2, <1>3 DEF QFrame, Rounds

LEMMA OwnTQuorumAny ==
  ASSUME TermInv, NEW p \in Correct, NEW r \in Rounds, TQuorumAny(p, r) PROVE QFrame(p)
<1>0. /\ pc[p][r] = "off"
      /\ r >= round[p]
      /\ pc' = [pc EXCEPT ![p][r] = "on"]
      /\ pcDeadline' = [pcDeadline EXCEPT ![p][r] = now + TimeoutPrecommit(r)]
      /\ UNCHANGED <<round, enteredAt, waitTimer>>
  BY DEF TQuorumAny
<1>1. \A s \in Rounds : pc[p][s] # "off" => pc'[p][s] # "off" /\ pcDeadline'[p][s] = pcDeadline[p][s]
  BY <1>0, TypeFacts
<1>2. valid' = valid
  BY DEF TQuorumAny
<1>3. round'[p] = round[p] /\ waitTimer'[p] = waitTimer[p] /\ enteredAt'[p] = enteredAt[p]
  BY <1>0
<1>4. QED
  BY <1>1, <1>2, <1>3 DEF QFrame

LEMMA OwnTOnTimeoutPrecommit ==
  ASSUME TermInv, NEW p \in Correct, NEW r \in Rounds, TOnTimeoutPrecommit(p, r)
  PROVE  QFrame(p)
<1>0. /\ pc[p][r] = "on" /\ now >= pcDeadline[p][r]
      /\ pc' = [pc EXCEPT ![p][r] = "done"]
      /\ UNCHANGED pcDeadline
  BY DEF TOnTimeoutPrecommit
<1>1. \A s \in Rounds : pc[p][s] # "off" => pc'[p][s] # "off" /\ pcDeadline'[p][s] = pcDeadline[p][s]
  BY <1>0, TypeFacts
<1>2. CASE r >= round[p] /\ decision[p] = nil
  <2>1. /\ round' = [round EXCEPT ![p] = r + 1]
        /\ step' = [step EXCEPT ![p] = "propose"]
        /\ enteredAt' = [enteredAt EXCEPT ![p][r + 1] = now]
        /\ Proposer[r + 1] = p => waitTimer' = [waitTimer EXCEPT ![p] = now + TimeoutPrecommit(r + 1)]
    BY <1>2 DEF TOnTimeoutPrecommit, TStartRound
  <2>2. /\ r + 1 \in Rounds /\ round[p] \in Nat /\ r + 1 > round[p]
        /\ round'[p] = r + 1 /\ step'[p] = "propose"
    BY <1>2, <2>1, TypeFacts DEF Rounds
  <2>3. Proposer[r + 1] = p => waitTimer'[p] = now + TimeoutPrecommit(r + 1)
    BY <2>1, TypeFacts
  <2>4. enteredAt[p][r + 1] = OFF
    BY <2>2 DEF TermInv, EntryHistory
  <2>5. \A s \in Rounds :
          enteredAt'[p][s] # enteredAt[p][s] =>
            /\ enteredAt[p][s] = OFF /\ enteredAt'[p][s] = now
            /\ round'[p] = s /\ round[p] < s
    BY <2>1, <2>2, <2>4, TypeFacts
  \* L48 and L49: a new valid pair is (r, v), with its quorum in rcvd[p].
  <2>6. valid'[p] # valid[p] =>
          /\ valid'[p].round \in Rounds /\ valid'[p].value \in Values
          /\ valid'[p].round >= valid[p].round
          /\ SmallAmong(rcvd[p], valid'[p].round, valid'[p].value)
          /\ round'[p] = valid'[p].round + 1
          /\ valid'[p].round >= round[p]
    <3>1. \/ valid' = valid
          \/ /\ r > valid[p].round
             /\ \E v \in Values :
                  /\ SmallAmong(PrecommitsAmong(rcvd[p], r), r, v)
                  /\ valid' = [valid EXCEPT ![p] = [round |-> r, value |-> v]]
      BY <1>2 DEF TOnTimeoutPrecommit
    <3>2. \A v : SmallAmong(PrecommitsAmong(rcvd[p], r), r, v) => SmallAmong(rcvd[p], r, v)
      <4>1. PrecommitsAmong(rcvd[p], r) \subseteq rcvd[p]
        BY DEF PrecommitsAmong
      <4>2. \A m \in rcvd[p] : m.sender \in Processes
        BY DEF TermInv, RcvdInSent, SentSenders
      <4>3. QED
        BY <4>1, <4>2, AmongMono
    <3>3. QED
      BY <1>2, <2>2, <3>1, <3>2, TypeFacts DEF Rounds
  <2>7. QED
    BY <1>0, <1>1, <1>2, <2>2, <2>3, <2>5, <2>6 DEF QFrame
<1>3. CASE ~ (r >= round[p] /\ decision[p] = nil)
  <2>1. UNCHANGED <<round, valid, waitTimer, enteredAt>>
    BY <1>3 DEF TOnTimeoutPrecommit
  <2>2. QED
    BY <1>0, <1>1, <2>1 DEF QFrame
<1>4. QED
  BY <1>2, <1>3

\* A correct step of p and the local state of p.
LEMMA OwnFrame ==
  ASSUME TermInv, NEW p \in Correct, TCorrectStep(p)
  PROVE  QFrame(p)
<1>1. CASE TPropose(p)
  BY <1>1, OwnTPropose
<1>2. CASE TWaitForValidStep(p)
  BY <1>2, OwnTWaitForValidStep
<1>3. CASE TFreshProposal(p)
  <2>1. QSame(p)
    BY <1>3 DEF TFreshProposal, QSame
  <2>2. QED
    BY <2>1, SameQFrame
<1>4. CASE TReProposal(p)
  BY <1>4, OwnTReProposal
<1>5. CASE TObservation(p)
  BY <1>5, OwnTObservation
<1>6. CASE \E r \in Rounds : TQuorumAny(p, r)
  BY <1>6, OwnTQuorumAny
<1>7. CASE \E v \in Values : TDecision(p, v)
  <2>1. QSame(p)
    BY <1>7 DEF TDecision, QSame
  <2>2. QED
    BY <2>1, SameQFrame
<1>8. CASE TOnTimeoutPropose(p)
  <2>1. QSame(p)
    BY <1>8 DEF TOnTimeoutPropose, QSame
  <2>2. QED
    BY <2>1, SameQFrame
<1>9. CASE \E r \in Rounds : TOnTimeoutPrecommit(p, r)
  BY <1>9, OwnTOnTimeoutPrecommit
<1>10. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9 DEF TCorrectStep

LEMMA QFrameStep ==
  ASSUME TermInv, [TNext]_tvars, ~ Tick, NEW q \in Correct
  PROVE  QFrame(q)
<1>1. CASE UNCHANGED tvars
  <2>1. QSame(q)
    BY <1>1 DEF tvars, QSame
  <2>2. QED
    BY <2>1, SameQFrame
<1>2. CASE NetStep
  <2>1. QSame(q)
    BY <1>2, NetFrame DEF QSame
  <2>2. QED
    BY <2>1, SameQFrame
<1>3. ASSUME NEW p \in Correct, TCorrectStep(p) PROVE QFrame(q)
  <2>1. CASE q # p
    BY <1>3, <2>1, OtherSame, SameQFrame
  <2>2. CASE q = p
    BY <1>3, <2>2, OwnFrame
  <2>3. QED
    BY <2>1, <2>2
<1>4. QED
  BY <1>1, <1>2, <1>3 DEF TNext, NetStep

\* A step does not change the first entry into round r.
LEMMA FirstStable ==
  ASSUME TermInv, TermInv', [TNext]_tvars, NEW r \in Rounds, EnteredIn(enteredAt, r)
  PROVE  /\ EnteredIn(enteredAt', r)
         /\ First(enteredAt', r) = First(enteredAt, r)
<1>1. CASE Tick
  BY <1>1 DEF Tick
<1>2. CASE ~ Tick
  <2>0. /\ \A q \in Correct : enteredAt'[q][r] \in Nat \cup {OFF}
        /\ OFF = -1
    BY TypeFactsPrime, TypeFacts
  <2>1. \A q \in Correct :
          \/ enteredAt'[q][r] = enteredAt[q][r]
          \/ enteredAt[q][r] = OFF /\ enteredAt'[q][r] = now
    BY <1>2, QFrameStep DEF QFrame
  <2>2. /\ First(enteredAt, r) \in Nat
        /\ \E q \in Correct : enteredAt[q][r] = First(enteredAt, r)
        /\ \A q \in Correct :
             enteredAt[q][r] # OFF => First(enteredAt, r) <= enteredAt[q][r]
        /\ First(enteredAt, r) <= now
    BY FirstFacts
  <2>3. PICK q0 \in Correct : enteredAt[q0][r] = First(enteredAt, r)
    BY <2>2
  <2>4. enteredAt'[q0][r] = First(enteredAt, r)
    BY <2>0, <2>1, <2>2, <2>3
  <2>5. First(enteredAt, r) \in EntryTimes(enteredAt', r)
    BY <2>0, <2>2, <2>4 DEF EntryTimes
  <2>6. \A q \in Correct :
          enteredAt'[q][r] # OFF => First(enteredAt, r) <= enteredAt'[q][r]
    BY <2>1, <2>2
  <2>7. EnteredIn(enteredAt', r)
    BY <2>0, <2>2, <2>4 DEF EnteredIn
  <2>8. QED
    BY <2>0, <2>5, <2>6, <2>7, FirstUnique
<1>3. QED
  BY <1>1, <1>2

\* The step of the first entry into round r.
LEMMA FirstNew ==
  ASSUME TermInv, TermInv', [TNext]_tvars, NEW r \in Rounds,
         ~ EnteredIn(enteredAt, r), EnteredIn(enteredAt', r)
  PROVE  /\ ~ Tick
         /\ First(enteredAt', r) = now
<1>1. ~ Tick
  BY DEF Tick
<1>2. /\ \A q \in Correct : enteredAt'[q][r] \in Nat \cup {OFF}
      /\ OFF = -1 /\ now \in Nat
  BY TypeFactsPrime, TypeFacts
<1>3. \A q \in Correct : enteredAt'[q][r] # OFF => enteredAt'[q][r] = now
  <2>1. \A q \in Correct : enteredAt[q][r] = OFF
    BY DEF EnteredIn
  <2>2. QED
    BY <1>1, <2>1, QFrameStep DEF QFrame
<1>4. PICK q1 \in Correct : enteredAt'[q1][r] # OFF
  BY DEF EnteredIn
<1>5. now \in EntryTimes(enteredAt', r)
  BY <1>2, <1>3, <1>4 DEF EntryTimes
<1>6. QED
  BY <1>1, <1>2, <1>3, <1>5, FirstUnique

\* The actions that send a correct precommit: L20 or L22, L28 or L30, L44.
LEMMA NewPrecommit ==
  ASSUME TermInv, [TNext]_tvars, NEW m \in sent', m \notin sent,
         m.type = "PRECOMMIT", NEW q \in Correct, m.sender = q
  PROVE  /\ m.round = round[q]
         /\ step[q] = "propose"
         /\ \/ \E mp \in ProposalsFromProposerAmong(rcvd[q], round[q]) :
                 /\ mp.vr = -1
                 /\ m.value = mp.value \/ m.value = nil
                 /\ Validate(mp.value) /\ (valid[q].round = -1 \/ valid[q].value = mp.value)
                      => m.value = mp.value
            \/ \E mp \in ProposalsFromProposerAmong(rcvd[q], round[q]) :
                 /\ 0 <= mp.vr /\ mp.vr < round[q]
                 /\ SmallAmong(rcvd[q], mp.vr, mp.value)
                 /\ m.value = mp.value \/ m.value = nil
                 /\ valid[q].round <= mp.vr \/ valid[q].value = mp.value
                      => m.value = mp.value
            \/ /\ proposeTimer[q] # OFF /\ now >= proposeTimer[q]
               /\ m.value = nil
<1>1. CASE UNCHANGED tvars
  BY <1>1 DEF tvars
<1>2. CASE Tick
  BY <1>2 DEF Tick
<1>3. CASE \E p \in Correct : Deliver(p)
  BY <1>3 DEF Deliver
<1>4. CASE \E p \in Faulty : TFaultyStep(p)
  <2>1. PICK p \in Faulty, mm \in Messages :
          /\ mm.sender = p
          /\ sent' = sent \cup {mm}
    BY <1>4 DEF TFaultyStep
  <2>2. QED
    BY <2>1, CorrectFaulty
<1>5. ASSUME NEW p \in Correct, TCorrectStep(p)
      PROVE  /\ m.round = round[q]
             /\ step[q] = "propose"
             /\ \/ \E mp \in ProposalsFromProposerAmong(rcvd[q], round[q]) :
                     /\ mp.vr = -1
                     /\ m.value = mp.value \/ m.value = nil
                     /\ Validate(mp.value) /\ (valid[q].round = -1 \/ valid[q].value = mp.value)
                          => m.value = mp.value
                \/ \E mp \in ProposalsFromProposerAmong(rcvd[q], round[q]) :
                     /\ 0 <= mp.vr /\ mp.vr < round[q]
                     /\ SmallAmong(rcvd[q], mp.vr, mp.value)
                     /\ m.value = mp.value \/ m.value = nil
                     /\ valid[q].round <= mp.vr \/ valid[q].value = mp.value
                          => m.value = mp.value
                \/ /\ proposeTimer[q] # OFF /\ now >= proposeTimer[q]
                   /\ m.value = nil
  <2>1. CASE TPropose(p)
    <3>1. PICK v \in IF valid[p].value = nil THEN getValue ELSE {valid[p].value} :
            sent' = sent \cup {Proposal(p, round[p], v, valid[p].round)}
      BY <2>1 DEF TPropose, TBroadcast
    <3>2. QED
      BY <3>1, MsgFields
  <2>2. CASE TWaitForValidStep(p)
    BY <2>2 DEF TWaitForValidStep
  <2>3. CASE TFreshProposal(p)
    <3>1. PICK mp \in ProposalsFromProposerAmong(rcvd[p], round[p]) :
            /\ mp.vr = -1
            /\ IF /\ Validate(mp.value)
                  /\ \/ valid[p].round = -1
                     \/ valid[p].value = mp.value
               THEN TBroadcast(p, Precommit(p, round[p], mp.value))
               ELSE TBroadcast(p, Precommit(p, round[p], nil))
      BY <2>3 DEF TFreshProposal
    <3>2. step[p] = "propose"
      BY <2>3 DEF TFreshProposal
    <3>3. CASE /\ Validate(mp.value)
               /\ \/ valid[p].round = -1
                  \/ valid[p].value = mp.value
      <4>1. m = Precommit(p, round[p], mp.value)
        BY <3>1, <3>3 DEF TBroadcast
      <4>2. QED
        BY <3>1, <3>2, <3>3, <4>1, MsgFields
    <3>4. CASE ~ (/\ Validate(mp.value)
                  /\ \/ valid[p].round = -1
                     \/ valid[p].value = mp.value)
      <4>1. m = Precommit(p, round[p], nil)
        BY <3>1, <3>4 DEF TBroadcast
      <4>2. QED
        BY <3>1, <3>2, <3>4, <4>1, MsgFields
    <3>5. QED
      BY <3>3, <3>4
  <2>4. CASE TReProposal(p)
    <3>1. PICK mp \in ProposalsFromProposerAmong(rcvd[p], round[p]) :
            /\ 0 <= mp.vr /\ mp.vr < round[p]
            /\ SmallAmong(rcvd[p], mp.vr, mp.value)
            /\ IF \/ valid[p].round <= mp.vr
                  \/ valid[p].value = mp.value
               THEN TBroadcast(p, Precommit(p, round[p], mp.value))
               ELSE TBroadcast(p, Precommit(p, round[p], nil))
      BY <2>4 DEF TReProposal
    <3>2. step[p] = "propose"
      BY <2>4 DEF TReProposal
    <3>3. CASE \/ valid[p].round <= mp.vr
               \/ valid[p].value = mp.value
      <4>1. m = Precommit(p, round[p], mp.value)
        BY <3>1, <3>3 DEF TBroadcast
      <4>2. QED
        BY <3>1, <3>2, <3>3, <4>1, MsgFields
    <3>4. CASE ~ (\/ valid[p].round <= mp.vr
                  \/ valid[p].value = mp.value)
      <4>1. m = Precommit(p, round[p], nil)
        BY <3>1, <3>4 DEF TBroadcast
      <4>2. QED
        BY <3>1, <3>2, <3>4, <4>1, MsgFields
    <3>5. QED
      BY <3>3, <3>4
  <2>5. CASE TObservation(p)
    BY <2>5 DEF TObservation
  <2>6. CASE \E r \in Rounds : TQuorumAny(p, r)
    BY <2>6 DEF TQuorumAny
  <2>7. CASE \E v \in Values : TDecision(p, v)
    BY <2>7 DEF TDecision
  <2>8. CASE TOnTimeoutPropose(p)
    <3>1. CASE step[p] = "propose"
      <4>1. /\ sent' = sent \cup {Precommit(p, round[p], nil)}
            /\ proposeTimer[p] # OFF /\ now >= proposeTimer[p]
        BY <2>8, <3>1 DEF TOnTimeoutPropose, TBroadcast
      <4>2. m = Precommit(p, round[p], nil)
        BY <4>1
      <4>3. QED
        BY <3>1, <4>1, <4>2, MsgFields
    <3>2. CASE step[p] # "propose"
      BY <2>8, <3>2 DEF TOnTimeoutPropose
    <3>3. QED
      BY <3>1, <3>2
  <2>9. CASE \E r \in Rounds : TOnTimeoutPrecommit(p, r)
    BY <2>9 DEF TOnTimeoutPrecommit
  <2>10. QED
    BY <1>5, <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9 DEF TCorrectStep
<1>6. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF TNext

\* The action that sends a correct proposal: L15.
LEMMA NewProposal ==
  ASSUME TermInv, [TNext]_tvars, NEW m \in sent', m \notin sent,
         m.type = "PROPOSAL", NEW q \in Correct, m.sender = q
  PROVE  /\ TPropose(q)
         /\ m.round = round[q]
         /\ m.vr = valid[q].round
         /\ m.value \in IF valid[q].value = nil THEN getValue ELSE {valid[q].value}
         /\ sent' = sent \cup {m}
<1>1. CASE UNCHANGED tvars
  BY <1>1 DEF tvars
<1>2. CASE Tick
  BY <1>2 DEF Tick
<1>3. CASE \E p \in Correct : Deliver(p)
  BY <1>3 DEF Deliver
<1>4. CASE \E p \in Faulty : TFaultyStep(p)
  <2>1. PICK p \in Faulty, mm \in Messages :
          /\ mm.sender = p
          /\ sent' = sent \cup {mm}
    BY <1>4 DEF TFaultyStep
  <2>2. QED
    BY <2>1, CorrectFaulty
<1>5. ASSUME NEW p \in Correct, TCorrectStep(p)
      PROVE  /\ TPropose(q)
             /\ m.round = round[q]
             /\ m.vr = valid[q].round
             /\ m.value \in IF valid[q].value = nil THEN getValue ELSE {valid[q].value}
             /\ sent' = sent \cup {m}
  <2>1. /\ ~ TWaitForValidStep(p)
        /\ ~ TObservation(p)
        /\ ~ \E r \in Rounds : TQuorumAny(p, r)
        /\ ~ \E v \in Values : TDecision(p, v)
        /\ ~ \E r \in Rounds : TOnTimeoutPrecommit(p, r)
    BY DEF TWaitForValidStep, TObservation, TQuorumAny, TDecision, TOnTimeoutPrecommit
  <2>2. ~ TFreshProposal(p)
    <3>1. SUFFICES ASSUME TFreshProposal(p) PROVE FALSE
      OBVIOUS
    <3>2. PICK x : sent' = sent \cup {Precommit(p, round[p], x)}
      BY <3>1 DEF TFreshProposal, TBroadcast
    <3>3. QED
      BY <3>2, MsgFields
  <2>3. ~ TReProposal(p)
    <3>1. SUFFICES ASSUME TReProposal(p) PROVE FALSE
      OBVIOUS
    <3>2. PICK x : sent' = sent \cup {Precommit(p, round[p], x)}
      BY <3>1 DEF TReProposal, TBroadcast
    <3>3. QED
      BY <3>2, MsgFields
  <2>4. ~ TOnTimeoutPropose(p)
    <3>1. SUFFICES ASSUME TOnTimeoutPropose(p) PROVE FALSE
      OBVIOUS
    <3>2. CASE step[p] = "propose"
      <4>1. sent' = sent \cup {Precommit(p, round[p], nil)}
        BY <3>1, <3>2 DEF TOnTimeoutPropose, TBroadcast
      <4>2. QED
        BY <4>1, MsgFields
    <3>3. CASE step[p] # "propose"
      BY <3>1, <3>3 DEF TOnTimeoutPropose
    <3>4. QED
      BY <3>2, <3>3
  <2>5. TPropose(p)
    <3>1. TCorrectStep(p)
      BY <1>5
    <3>2. QED
      BY <3>1, <2>1, <2>2, <2>3, <2>4, Zenon DEF TCorrectStep
  <2>6. PICK v \in IF valid[p].value = nil THEN getValue ELSE {valid[p].value} :
          sent' = sent \cup {Proposal(p, round[p], v, valid[p].round)}
    BY <2>5 DEF TPropose, TBroadcast
  <2>7. m = Proposal(p, round[p], v, valid[p].round)
    BY <2>6
  <2>8. p = q
    BY <2>7, MsgFields
  <2>9. QED
    BY <2>5, <2>6, <2>7, <2>8, MsgFields
<1>6. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF TNext

(***************************************************************************)
(* 4. State facts                                                          *)
(***************************************************************************)

\* After GST, a message that is sent at the time t or before has its
\* delivery deadline at t + Delta or before.
LEMMA DeadlineLE ==
  ASSUME TermInv, NEW m \in sent, NEW t \in Int, sentTime[m] <= t, t >= GST
  PROVE  DeliveryDeadline(m) <= t + Delta
<1>1. sentTime[m] \in Nat /\ GST \in Nat /\ Delta \in Nat
  BY TypeFacts, TimeFacts
<1>2. QED
  BY <1>1 DEF DeliveryDeadline

\* Tick does not pass a delivery deadline.
LEMMA TickDelivered ==
  ASSUME TermInv, Tick, NEW q \in Correct, NEW m \in sent, DeliveryDeadline(m) <= now
  PROVE  m \in rcvd[q]
<1>1. SUFFICES ASSUME m \notin rcvd[q] PROVE FALSE
  OBVIOUS
<1>2. <<q, m>> \in PendingDeliveries
  BY <1>1 DEF PendingDeliveries
<1>3. now < DeliveryDeadline(m)
  BY <1>2 DEF Tick
<1>4. DeliveryDeadline(m) \in Nat /\ now \in Nat
  BY TypeFacts, TimeFacts DEF DeliveryDeadline
<1>5. QED
  BY <1>3, <1>4

\* A proposal of round r from a correct proposer means a correct entry
\* into round r.
LEMMA HasPropEntered ==
  ASSUME TermInv, NEW r \in Rounds, Proposer[r] \in Correct,
         NEW mp \in ProposalsFromProposerAmong(sent, r)
  PROVE  EnteredIn(enteredAt, r)
<1>1. /\ mp \in sent /\ mp.type = "PROPOSAL" /\ mp.sender = Proposer[r] /\ mp.round = r
  BY DEF ProposalsFromProposerAmong
<1>2. r <= round[Proposer[r]]
  BY <1>1 DEF TermInv, CorrectProposalRound
<1>3. SomeAtLeast(r)
  BY <1>2 DEF SomeAtLeast
<1>4. QED
  BY <1>3, SomeEnteredState DEF SomeEntered, EnteredIn

\* The correct proposer sends one proposal in round r, at most.
LEMMA PropUnique ==
  ASSUME ClockInv, NEW r \in Rounds, Proposer[r] \in Correct,
         NEW m1 \in ProposalsFromProposerAmong(sent, r),
         NEW m2 \in ProposalsFromProposerAmong(sent, r)
  PROVE  m1 = m2
BY DEF ClockInv, ProposalUnique, ProposalsFromProposerAmong

\* Below round r, the clock is at or below F + D + 1.
LEMMA CatchUpRound ==
  ASSUME RCore, EntryDeadline, NEW r \in Rounds, GoodRound(r),
         EnteredIn(enteredAt, r), NEW q \in Correct, round[q] < r
  PROVE  now <= First(enteredAt, r) + Delta + 1
<1>0. TermInv /\ RoundInv /\ NoDecision
  BY DEF RCore
<1>1. /\ r \in Nat /\ r > 0 /\ r - 1 \in Rounds /\ GST \in Nat /\ r > GST
      /\ Delta \in Nat /\ Delta >= 1
      /\ TimeoutPrecommit(r - 1) \in Nat /\ TimeoutPrecommit(r - 1) >= 1
  BY GoodRoundFacts
<1>2. /\ First(enteredAt, r) \in Nat
      /\ \E p0 \in Correct : enteredAt[p0][r] = First(enteredAt, r)
  BY <1>0, FirstFacts
<1>3. PICK p0 \in Correct : enteredAt[p0][r] = First(enteredAt, r)
  BY <1>2
<1>4. /\ enteredAt[p0][r] # OFF
      /\ now \in Nat /\ round[q] \in Nat
      /\ pcDeadline[p0][r - 1] \in Nat /\ pcDeadline[q][r - 1] \in Nat
      /\ sentTime \in [sent -> Nat]
  BY <1>0, <1>1, <1>2, <1>3, TypeFacts DEF Rounds
<1>5. pc[p0][r - 1] # "off" /\ pcDeadline[p0][r - 1] <= First(enteredAt, r)
  BY <1>1, <1>3, <1>4 DEF EntryDeadline
<1>6. LargeAnyAmong(SentBy(rcvd[p0], sentTime,
                           pcDeadline[p0][r - 1] - TimeoutPrecommit(r - 1)), r - 1)
  BY <1>0, <1>1, <1>5 DEF TermInv, ScheduledQuorumEarly
<1>7. GST + TimeoutPrecommit(r - 1) <= First(enteredAt, r)
  <2>1. PICK q1 \in Correct :
          /\ enteredAt[q1][r - 1] # OFF
          /\ enteredAt[q1][r - 1] + TimeoutPrecommit(r - 1) <= enteredAt[p0][r]
    BY <1>0, <1>1, <1>4 DEF TermInv, EntryChain
  <2>2. enteredAt[q1][r - 1] >= r - 1 /\ enteredAt[q1][r - 1] \in Nat
    BY <1>0, <1>1, <2>1, EntryLate, TypeFacts
  <2>3. QED
    BY <1>1, <1>2, <1>3, <2>1, <2>2
<1>8. PICK S \in Int : S = pcDeadline[p0][r - 1] - TimeoutPrecommit(r - 1)
  BY <1>1, <1>4
<1>9. PICK t \in Nat : t = MaxOf(S, GST) + Delta + 1
  BY <1>1, <1>8 DEF MaxOf
<1>10. t + TimeoutPrecommit(r - 1) <= First(enteredAt, r) + Delta + 1
  BY <1>1, <1>2, <1>4, <1>5, <1>7, <1>8, <1>9 DEF MaxOf
<1>11. SentBy(rcvd[p0], sentTime, S) \subseteq DueBefore(sent, sentTime, t)
  <2>1. SUFFICES ASSUME NEW m \in SentBy(rcvd[p0], sentTime, S)
                 PROVE  m \in DueBefore(sent, sentTime, t)
    OBVIOUS
  <2>2. m \in sent /\ sentTime[m] <= S /\ sentTime[m] \in Nat
    BY <1>0, <1>4 DEF SentBy, TermInv, RcvdInSent
  <2>3. (IF sentTime[m] >= GST THEN sentTime[m] ELSE GST) + Delta < t
    BY <1>1, <1>8, <1>9, <2>2 DEF MaxOf
  <2>4. QED
    BY <2>2, <2>3 DEF DueBefore
<1>12. LargeAnyAmong(DueBefore(sent, sentTime, t), r - 1)
  <2>1. \A m \in DueBefore(sent, sentTime, t) : m.sender \in Processes
    BY <1>0 DEF DueBefore, TermInv, SentSenders
  <2>2. QED
    BY <1>6, <1>8, <1>11, <2>1, AmongMono
<1>13. CASE t > now
  BY <1>1, <1>2, <1>4, <1>10, <1>13
<1>14. CASE t <= now
  <2>1. t \in 0..now
    BY <1>4, <1>14
  <2>2. \/ round[q] > r - 1
        \/ pc[q][r - 1] = "done"
        \/ pc[q][r - 1] = "on" /\ pcDeadline[q][r - 1] <= t + TimeoutPrecommit(r - 1)
    BY <1>0, <1>1, <1>12, <2>1 DEF RoundInv, CatchUpInv
  <2>3. ~ (round[q] > r - 1)
    BY <1>1, <1>4
  <2>4. pc[q][r - 1] # "done"
    <3>1. pc[q][r - 1] = "done" => decision[q] # nil \/ round[q] > r - 1
      BY <1>0, <1>1 DEF TermInv, PcDoneLeft
    <3>2. QED
      BY <1>0, <2>3, <3>1 DEF NoDecision
  <2>5. now <= pcDeadline[q][r - 1] \/ pc[q][r - 1] # "on"
    BY <1>0, <1>1 DEF TermInv, TTimerNotPassed
  <2>6. QED
    BY <1>1, <1>2, <1>4, <1>10, <2>2, <2>3, <2>4, <2>5
<1>15. QED
  BY <1>4, <1>13, <1>14

\* An entry into round r + 1 gives a scheduled timer of round r.
LEMMA EntryNext ==
  ASSUME TermInv, EntryDeadline, NEW r \in Rounds, NEW q \in Correct,
         enteredAt[q][r + 1] # OFF
  PROVE  /\ pc[q][r] # "off"
         /\ pcDeadline[q][r] <= enteredAt[q][r + 1]
<1>1. PICK rr \in Rounds : rr = r + 1
  BY DEF Rounds
<1>2. rr > 0 /\ rr - 1 = r
  BY <1>1 DEF Rounds
<1>3. enteredAt[q][rr] # OFF
  BY <1>1
<1>4. pc[q][rr - 1] # "off" /\ pcDeadline[q][rr - 1] <= enteredAt[q][rr]
  BY <1>2, <1>3 DEF EntryDeadline
<1>5. QED
  BY <1>1, <1>2, <1>4

\* A correct process above round r means a correct entry into round r + 1.
LEMMA AboveEntered ==
  ASSUME TermInv, NEW r \in Rounds, NEW q \in Correct, round[q] > r
  PROVE  \E q1 \in Correct : enteredAt[q1][r + 1] # OFF
<1>1. r + 1 \in Rounds /\ round[q] \in Nat
  BY TypeFacts DEF Rounds
<1>2. SomeAtLeast(r + 1)
  BY <1>1 DEF SomeAtLeast, Rounds
<1>3. SomeEntered(r + 1)
  BY <1>1, <1>2, SomeEnteredState
<1>4. QED
  BY <1>3 DEF SomeEntered

\* Before the proposal of round r, no correct process precommits
\* in round r or above, and no correct process is above round r.
LEMMA NoHighEarly ==
  ASSUME RCore, EntryDeadline, ProposeBy, NEW r \in Rounds, GoodRound(r),
         ProposalsFromProposerAmong(sent, r) = {}
  PROVE  /\ \A m \in sent : m.type = "PRECOMMIT" /\ m.sender \in Correct => m.round < r
         /\ \A q \in Correct : round[q] <= r
<1>0. TermInv
  BY DEF RCore
<1>1. /\ r \in Nat /\ Delta \in Nat
      /\ TimeoutPrecommit(r) \in Nat /\ TimeoutPropose(r) \in Nat
      /\ TimeoutPropose(r) >= TimeoutPrecommit(r) + 2 * Delta + 2
  BY GoodRoundFacts
<1>2. \A m \in sent : m.type = "PRECOMMIT" /\ m.sender \in Correct => m.round # r
  <2>1. SUFFICES ASSUME NEW m \in sent, m.type = "PRECOMMIT", m.sender \in Correct,
                        m.round = r
                 PROVE  FALSE
    OBVIOUS
  <2>2. enteredAt[m.sender][r] # OFF
    BY <1>0, <2>1 DEF TermInv, PrecommitEntered
  <2>3. EnteredIn(enteredAt, r)
    BY <2>1, <2>2 DEF EnteredIn
  <2>4. /\ First(enteredAt, r) \in Nat
        /\ First(enteredAt, r) <= enteredAt[m.sender][r]
    BY <1>0, <2>1, <2>2, <2>3, FirstFacts
  <2>5. now <= First(enteredAt, r) + Delta + 1 + TimeoutPrecommit(r)
    BY <2>3 DEF ProposeBy
  <2>6. sentTime[m] >= enteredAt[m.sender][r] + TimeoutPropose(r)
    <3>1. \/ \E mp \in ProposalsFromProposerAmong(sent, m.round) :
               sentTime[mp] <= sentTime[m]
          \/ sentTime[m] >= enteredAt[m.sender][m.round] + TimeoutPropose(m.round)
      BY <1>0, <2>1 DEF TermInv, PrecommitAfterProposalOrTimeout
    <3>2. QED
      BY <2>1, <3>1
  <2>7. sentTime[m] <= now /\ sentTime[m] \in Nat /\ now \in Nat
        /\ enteredAt[m.sender][r] \in Nat
    BY <1>0, <2>1, <2>2, TypeFacts DEF TermInv, SentTimeBounded
  <2>8. QED
    BY <1>1, <2>4, <2>5, <2>6, <2>7
<1>3. \A q \in Correct : round[q] <= r
  <2>1. SUFFICES ASSUME NEW q \in Correct, round[q] > r PROVE FALSE
    BY <1>0, TypeFacts DEF Rounds
  <2>2. PICK q1 \in Correct : enteredAt[q1][r + 1] # OFF
    BY <1>0, <2>1, AboveEntered
  <2>3. pc[q1][r] # "off"
    BY <1>0, <2>2, EntryNext
  <2>4. LargeAnyAmong(rcvd[q1], r)
    BY <1>0, <2>3 DEF TermInv, ScheduledQuorum
  <2>5. \A m \in rcvd[q1] : m.sender \in Processes
    BY <1>0 DEF TermInv, RcvdInSent, SentSenders
  <2>6. PICK mc \in rcvd[q1] : mc.type = "PRECOMMIT" /\ mc.round = r /\ mc.sender \in Correct
    BY <2>4, <2>5, LargeAnyAmongCorrect
  <2>7. mc \in sent
    BY <1>0 DEF TermInv, RcvdInSent
  <2>8. QED
    BY <1>2, <2>6, <2>7
<1>4. \A m \in sent : m.type = "PRECOMMIT" /\ m.sender \in Correct => m.round < r
  <2>1. SUFFICES ASSUME NEW m \in sent, m.type = "PRECOMMIT", m.sender \in Correct
                 PROVE  m.round < r
    OBVIOUS
  <2>2. m.round \in Rounds /\ m.round <= round[m.sender]
    BY <1>0, <2>1 DEF TermInv, CorrectPrecommitRound
  <2>3. round[m.sender] <= r /\ m.round # r /\ round[m.sender] \in Nat
    BY <1>0, <1>2, <1>3, <2>1, TypeFacts DEF Rounds
  <2>4. QED
    BY <1>1, <2>2, <2>3 DEF Rounds
<1>5. QED
  BY <1>3, <1>4

\* The timer of round r of each correct process expires at tp + Tc or
\* later. Its n - f precommits include a correct precommit, and each
\* correct precommit of round r is at tp or later.
LEMMA PcLate ==
  ASSUME RCore, ProposalFacts, NEW r \in Rounds, GoodRound(r), EnteredIn(enteredAt, r),
         NEW mp \in ProposalsFromProposerAmong(sent, r),
         NEW q \in Correct, pc[q][r] # "off"
  PROVE  pcDeadline[q][r] >= sentTime[mp] + TimeoutPrecommit(r)
<1>0. TermInv /\ ClockInv
  BY DEF RCore
<1>1. /\ r \in Nat /\ Delta \in Nat /\ Proposer[r] \in Correct
      /\ TimeoutPrecommit(r) \in Nat /\ TimeoutPropose(r) \in Nat
      /\ TimeoutPropose(r) >= TimeoutPrecommit(r) + 2 * Delta + 2
  BY GoodRoundFacts
<1>2. sentTime[mp] <= First(enteredAt, r) + Delta + 1 + TimeoutPrecommit(r)
  BY DEF ProposalFacts
<1>3. LargeAnyAmong(SentBy(rcvd[q], sentTime, pcDeadline[q][r] - TimeoutPrecommit(r)), r)
  BY <1>0 DEF TermInv, ScheduledQuorumEarly
<1>4. \A m \in SentBy(rcvd[q], sentTime, pcDeadline[q][r] - TimeoutPrecommit(r)) :
        m.sender \in Processes
  BY <1>0 DEF SentBy, TermInv, RcvdInSent, SentSenders
<1>5. PICK mc \in SentBy(rcvd[q], sentTime, pcDeadline[q][r] - TimeoutPrecommit(r)) :
        mc.type = "PRECOMMIT" /\ mc.round = r /\ mc.sender \in Correct
  BY <1>3, <1>4, LargeAnyAmongCorrect
<1>6. mc \in sent /\ sentTime[mc] <= pcDeadline[q][r] - TimeoutPrecommit(r)
  BY <1>0, <1>5 DEF SentBy, TermInv, RcvdInSent
<1>7. sentTime[mc] >= sentTime[mp]
  <2>1. \/ \E mp2 \in ProposalsFromProposerAmong(sent, r) : sentTime[mp2] <= sentTime[mc]
        \/ sentTime[mc] >= enteredAt[mc.sender][r] + TimeoutPropose(r)
    BY <1>0, <1>5, <1>6 DEF TermInv, PrecommitAfterProposalOrTimeout
  <2>2. CASE \E mp2 \in ProposalsFromProposerAmong(sent, r) : sentTime[mp2] <= sentTime[mc]
    <3>1. PICK mp2 \in ProposalsFromProposerAmong(sent, r) : sentTime[mp2] <= sentTime[mc]
      BY <2>2
    <3>2. mp2 = mp
      BY <1>0, <1>1, PropUnique
    <3>3. QED
      BY <3>1, <3>2
  <2>3. CASE sentTime[mc] >= enteredAt[mc.sender][r] + TimeoutPropose(r)
    <3>1. enteredAt[mc.sender][r] # OFF
      BY <1>0, <1>5, <1>6 DEF TermInv, PrecommitEntered
    <3>2. /\ First(enteredAt, r) \in Nat
          /\ First(enteredAt, r) <= enteredAt[mc.sender][r]
    BY <1>0, <1>5, <3>1, FirstFacts
    <3>3. /\ enteredAt[mc.sender][r] \in Nat /\ sentTime[mp] \in Nat
          /\ sentTime[mc] \in Nat
      BY <1>0, <1>5, <1>6, <3>1, TypeFacts DEF ProposalsFromProposerAmong
    <3>4. QED
      BY <1>1, <1>2, <2>3, <3>2, <3>3
  <2>4. QED
    BY <2>1, <2>2, <2>3
<1>8. /\ pcDeadline[q][r] \in Nat /\ sentTime[mc] \in Nat /\ sentTime[mp] \in Nat
  BY <1>0, <1>6, TypeFacts DEF ProposalsFromProposerAmong
<1>9. QED
  BY <1>1, <1>6, <1>7, <1>8

\* Before tp + Tc, no correct process is above round r.
LEMMA NoHighLate ==
  ASSUME RCore, EntryDeadline, ProposalFacts, NEW r \in Rounds, GoodRound(r),
         EnteredIn(enteredAt, r), NEW mp \in ProposalsFromProposerAmong(sent, r),
         now < sentTime[mp] + TimeoutPrecommit(r)
  PROVE  /\ \A q \in Correct : round[q] <= r
         /\ \A m \in sent : m.type = "PRECOMMIT" /\ m.sender \in Correct => m.round <= r
<1>0. TermInv
  BY DEF RCore
<1>1. \A q \in Correct : round[q] <= r
  <2>1. SUFFICES ASSUME NEW q \in Correct, round[q] > r PROVE FALSE
    BY <1>0, TypeFacts DEF Rounds
  <2>2. PICK q1 \in Correct : enteredAt[q1][r + 1] # OFF
    BY <1>0, <2>1, AboveEntered
  <2>3. pc[q1][r] # "off" /\ pcDeadline[q1][r] <= enteredAt[q1][r + 1]
    BY <1>0, <2>2, EntryNext
  <2>4. enteredAt[q1][r + 1] <= now
    <3>1. r + 1 \in Rounds
      BY DEF Rounds
    <3>2. QED
      BY <1>0, <2>2, <3>1 DEF TermInv, EntryHistory
  <2>5. pcDeadline[q1][r] >= sentTime[mp] + TimeoutPrecommit(r)
    BY <2>3, PcLate
  <2>6. /\ pcDeadline[q1][r] \in Nat /\ now \in Nat /\ sentTime[mp] \in Nat
        /\ TimeoutPrecommit(r) \in Nat
    BY <1>0, TypeFacts, TimeFacts DEF ProposalsFromProposerAmong
  <2>7. enteredAt[q1][r + 1] \in Nat
    <3>1. r + 1 \in Rounds
      BY DEF Rounds
    <3>2. QED
      BY <1>0, <2>2, <3>1, TypeFacts
  <2>8. QED
    BY <2>3, <2>4, <2>5, <2>6, <2>7
<1>2. \A m \in sent : m.type = "PRECOMMIT" /\ m.sender \in Correct => m.round <= r
  <2>1. SUFFICES ASSUME NEW m \in sent, m.type = "PRECOMMIT", m.sender \in Correct
                 PROVE  m.round <= r
    OBVIOUS
  <2>2. m.round \in Rounds /\ m.round <= round[m.sender]
    BY <1>0, <2>1 DEF TermInv, CorrectPrecommitRound
  <2>3. QED
    BY <1>0, <1>1, <2>1, <2>2, TypeFacts DEF Rounds
<1>3. QED
  BY <1>1, <1>2

=============================================================================
