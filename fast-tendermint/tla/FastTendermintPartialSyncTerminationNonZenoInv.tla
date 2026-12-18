------- MODULE FastTendermintPartialSyncTerminationNonZenoInv --------
(***************************************************************************)
(* This module proves TSpec => [](TermInv /\ ClockInv). ClockInv is in     *)
(* FastTendermintPartialSyncInv. The proof of clock progress uses          *)
(* it in FastTendermintPartialSyncTerminationNonZeno.                      *)
(*                                                                         *)
(* The proof is an induction. It uses TermInv in the old state, and the    *)
(* lemmas of FastTendermintPartialSyncTerminationBase.                     *)
(*                                                                         *)
(* NO PROOF HERE UNFOLDS Messages, Proposals OR Precommits.                *)
(***************************************************************************)
EXTENDS FastTendermintPartialSyncTerminationBase

(***************************************************************************)
(* Frame lemmas                                                            *)
(***************************************************************************)

\* The step sends no correct proposal.
LEMMA PBFrame ==
  ASSUME TermInv, ProposalBacked, MsgGrow,
         \A x \in sent' : x \in sent \/ x.type # "PROPOSAL" \/ x.sender \notin Correct
  PROVE  ProposalBacked'
<1>1. GrowOK
  BY GrowFacts
<1>2. QED
  BY <1>1 DEF GrowOK, ProposalBacked

\* The step sends no correct precommit for a value.
LEMMA PHPFrame ==
  ASSUME TermInv, PrecommitHasProposal, MsgGrow,
         \A x \in sent' : \/ x \in sent \/ x.type # "PRECOMMIT"
                          \/ x.sender \notin Correct \/ x.value = nil
  PROVE  PrecommitHasProposal'
<1>1. GrowOK
  BY GrowFacts
<1>2. QED
  BY <1>1 DEF GrowOK, PrecommitHasProposal

\* L20, L22, L28 and L30: the precommit of p in round_p, for the value of a
\* proposal with vr below round_p, or for nil.
LEMMA PHPNew ==
  ASSUME TermInv, PrecommitHasProposal, MsgGrow, NEW p \in Correct,
         NEW mp \in ProposalsFromProposerAmong(rcvd[p], round[p]), mp.vr < round[p],
         NEW x, x = mp.value \/ x = nil,
         sent' = sent \cup {Precommit(p, round[p], x)}
  PROVE  PrecommitHasProposal'
<1> DEFINE M == Precommit(p, round[p], x)
<1>1. M.type = "PRECOMMIT" /\ M.sender = p /\ M.round = round[p] /\ M.value = x
  BY MsgFields
<1>2. mp \in ProposalsFromProposerAmong(sent', round[p])
  BY DEF MsgGrow, TermInv, RcvdInSent, ProposalsFromProposerAmong
<1>3. GrowOK
  BY GrowFacts
<1>4. SUFFICES ASSUME NEW y \in sent', y.type = "PRECOMMIT", y.sender \in Correct, y.value # nil
               PROVE  \E z \in ProposalsFromProposerAmong(sent', y.round) :
                        z.value = y.value /\ z.vr < y.round
  BY DEF PrecommitHasProposal
<1>5. CASE y \in sent
  BY <1>3, <1>4, <1>5 DEF GrowOK, PrecommitHasProposal
<1>6. CASE y = M
  BY <1>1, <1>2, <1>4, <1>6
<1>7. QED
  BY <1>5, <1>6

\* The step sends no correct proposal.
LEMMA PUFrame ==
  ASSUME ProposalUnique, sent \subseteq sent',
         \A x \in sent' : x \in sent \/ x.type # "PROPOSAL" \/ x.sender \notin Correct
  PROVE  ProposalUnique'
BY DEF ProposalUnique

\* The step changes no variable that ClockInv reads.
LEMMA ClockInvFrame ==
  ASSUME ClockInv, UNCHANGED <<round, step, sent, rcvd, pc, proposeTimer>>
  PROVE  ClockInv'
BY DEF ClockInv, ProposeStepTimer, ProposalBacked, PrecommitHasProposal, ProposalUnique,
       RoundEnteredByTimer, ProposalsFromProposerAmong

(***************************************************************************)
(* The initial state                                                       *)
(***************************************************************************)

LEMMA InitClockInv == ASSUME TInit PROVE ClockInv
<1>1. /\ Init
      /\ pc = [q \in Correct |-> [r \in Rounds |-> "off"]]
      /\ proposeTimer = [q \in Correct |-> IF Proposer[0] = q THEN OFF ELSE TimeoutPropose(0)]
  BY DEF TInit, InitAsync
<1>2. /\ sent = {}
      /\ round = [q \in Correct |-> 0]
  BY <1>1 DEF Init
<1>3. TimeoutPropose(0) \in Nat /\ OFF = -1
  BY TimeFacts DEF Rounds
<1>4. QED
  BY <1>1, <1>2, <1>3
  DEF ClockInv, ProposeStepTimer, ProposalBacked, PrecommitHasProposal, ProposalUnique,
      RoundEnteredByTimer

(***************************************************************************)
(* The steps                                                               *)
(***************************************************************************)

\* L5 and L11 to L15.
LEMMA ClockStepTPropose ==
  ASSUME TermInv, ClockInv, NEW p \in Correct, TPropose(p) PROVE ClockInv'
<1>1. PICK v \in IF valid[p].value = nil THEN getValue ELSE {valid[p].value} :
        TBroadcast(p, Proposal(p, round[p], v, valid[p].round))
  BY DEF TPropose
<1>2. /\ ~ ProposedAmong(rcvd[p], p, round[p])
      /\ UNCHANGED <<round, step, pc, proposeTimer>>
  BY DEF TPropose
<1> DEFINE M == Proposal(p, round[p], v, valid[p].round)
<1>3. /\ M.type = "PROPOSAL" /\ M.sender = p /\ M.round = round[p] /\ M.value = v
      /\ M.vr = valid[p].round
  BY MsgFields
<1>4. /\ MsgGrow
      /\ sent' = sent \cup {M}
      /\ rcvd'[p] = rcvd[p] \cup {M}
  <2>1. now' = now
    BY DEF TPropose
  <2>2. QED
    BY <1>1, <1>3, <2>1, CorrectFaulty, BroadcastFacts
<1>5. GrowOK
  BY <1>4, GrowFacts
<1>6. ProposeStepTimer'
  BY <1>2 DEF ClockInv, ProposeStepTimer
<1>7. RoundEnteredByTimer'
  BY <1>2 DEF ClockInv, RoundEnteredByTimer
<1>8. PrecommitHasProposal'
  BY <1>3, <1>4, PHPFrame DEF ClockInv
<1>9. ProposalBacked'
  <2>1. SUFFICES ASSUME NEW y \in sent', y.type = "PROPOSAL", y.sender \in Correct, y.vr >= 0
                 PROVE  SmallAmong(rcvd'[y.sender], y.vr, y.value)
    BY DEF ProposalBacked
  <2>2. CASE y \in sent
    BY <1>5, <2>1, <2>2 DEF GrowOK, ClockInv, ProposalBacked
  <2>3. CASE y = M
    <3>1. valid[p].round >= 0
      BY <1>3, <2>1, <2>3
    <3>2. valid[p].value \in Values
      BY <3>1 DEF TermInv, ValidValueType
    <3>3. v = valid[p].value
      BY <1>1, <3>2, NilNotAValue
    <3>4. SmallAmong(rcvd[p], valid[p].round, valid[p].value)
      BY <3>1 DEF TermInv, ValidRcvdQuorum
    <3>5. QED
      BY <1>3, <1>5, <2>3, <3>3, <3>4 DEF GrowOK
  <2>4. QED
    BY <1>4, <2>2, <2>3
<1>10. ProposalUnique'
  <2>1. SUFFICES ASSUME NEW y1 \in sent', NEW y2 \in sent',
                        y1.type = "PROPOSAL", y2.type = "PROPOSAL",
                        y1.sender = y2.sender, y1.sender \in Correct, y1.round = y2.round
                 PROVE  y1 = y2
    BY DEF ProposalUnique
  <2>2. ASSUME NEW y \in sent, y.type = "PROPOSAL", y.sender = p, y.round = round[p]
        PROVE  FALSE
    <3>1. y \in rcvd[p]
      BY <2>2 DEF TermInv, OwnSentRcvd
    <3>2. QED
      BY <1>2, <2>2, <3>1 DEF ProposedAmong
  <2>3. CASE y1 \in sent /\ y2 \in sent
    BY <2>1, <2>3 DEF ClockInv, ProposalUnique
  <2>4. CASE y1 = M /\ y2 \in sent
    BY <1>3, <2>1, <2>2, <2>4
  <2>5. CASE y2 = M /\ y1 \in sent
    BY <1>3, <2>1, <2>2, <2>5
  <2>6. CASE y1 = M /\ y2 = M
    BY <2>6
  <2>7. QED
    BY <1>4, <2>3, <2>4, <2>5, <2>6
<1>11. QED
  BY <1>6, <1>7, <1>8, <1>9, <1>10 DEF ClockInv

\* L20, L22, L28 and L30, with L23 and L31: the step of p becomes
\* "precommit", and p sends its precommit for round_p.
LEMMA PrecommitClockStep ==
  ASSUME TermInv, ClockInv, NEW p \in Correct,
         NEW mp \in ProposalsFromProposerAmong(rcvd[p], round[p]), mp.vr < round[p],
         NEW x, x = mp.value \/ x = nil,
         TBroadcast(p, Precommit(p, round[p], x)),
         step' = [step EXCEPT ![p] = "precommit"],
         UNCHANGED <<round, pc, proposeTimer, now>>
  PROVE  ClockInv'
<1> DEFINE M == Precommit(p, round[p], x)
<1>1. M.type = "PRECOMMIT" /\ M.sender = p /\ M.round = round[p] /\ M.value = x
  BY MsgFields
<1>2. /\ MsgGrow
      /\ sent' = sent \cup {M}
  BY <1>1, CorrectFaulty, BroadcastFacts
<1>3. step \in [Correct -> Steps]
  BY DEF TermInv, TLocalTypeOK, LocalTypeOK
<1>4. ProposeStepTimer'
  BY <1>3 DEF ClockInv, ProposeStepTimer
<1>5. RoundEnteredByTimer'
  BY DEF ClockInv, RoundEnteredByTimer
<1>6. ProposalBacked'
  BY <1>1, <1>2, PBFrame DEF ClockInv
<1>7. PrecommitHasProposal'
  BY <1>2, PHPNew DEF ClockInv
<1>8. ProposalUnique'
  BY <1>1, <1>2, PUFrame DEF ClockInv, MsgGrow
<1>9. QED
  BY <1>4, <1>5, <1>6, <1>7, <1>8 DEF ClockInv

LEMMA ClockStepTFreshProposal ==
  ASSUME TermInv, ClockInv, NEW p \in Correct, TFreshProposal(p) PROVE ClockInv'
<1>1. PICK m \in ProposalsFromProposerAmong(rcvd[p], round[p]) :
        /\ m.vr = -1
        /\ \/ TBroadcast(p, Precommit(p, round[p], m.value))
           \/ TBroadcast(p, Precommit(p, round[p], nil))
  BY DEF TFreshProposal
<1>2. /\ step' = [step EXCEPT ![p] = "precommit"]
      /\ UNCHANGED <<round, pc, proposeTimer, now>>
  BY DEF TFreshProposal
<1>3. m.vr < round[p]
  BY <1>1 DEF TermInv, TLocalTypeOK, LocalTypeOK, Rounds
<1>4. QED
  BY <1>1, <1>2, <1>3, PrecommitClockStep

LEMMA ClockStepTReProposal ==
  ASSUME TermInv, ClockInv, NEW p \in Correct, TReProposal(p) PROVE ClockInv'
<1>1. PICK m \in ProposalsFromProposerAmong(rcvd[p], round[p]) :
        /\ m.vr < round[p]
        /\ \/ TBroadcast(p, Precommit(p, round[p], m.value))
           \/ TBroadcast(p, Precommit(p, round[p], nil))
  BY DEF TReProposal
<1>2. /\ step' = [step EXCEPT ![p] = "precommit"]
      /\ UNCHANGED <<round, pc, proposeTimer, now>>
  BY DEF TReProposal
<1>3. QED
  BY <1>1, <1>2, PrecommitClockStep

\* L42 to L45.
LEMMA ClockStepTOnTimeoutPropose ==
  ASSUME TermInv, ClockInv, NEW p \in Correct, TOnTimeoutPropose(p) PROVE ClockInv'
<1>1. /\ proposeTimer' = [proposeTimer EXCEPT ![p] = OFF]
      /\ UNCHANGED <<round, pc, now>>
  BY DEF TOnTimeoutPropose
<1>2. /\ step \in [Correct -> Steps]
      /\ proposeTimer \in [Correct -> Nat \cup {OFF}]
  BY DEF TermInv, TLocalTypeOK, LocalTypeOK, TimedTypeOK
<1>3. CASE step[p] = "propose"
  <2> DEFINE M == Precommit(p, round[p], nil)
  <2>1. /\ TBroadcast(p, M)
        /\ step' = [step EXCEPT ![p] = "precommit"]
    BY <1>3 DEF TOnTimeoutPropose
  <2>2. M.type = "PRECOMMIT" /\ M.sender = p /\ M.value = nil
    BY MsgFields
  <2>3. /\ MsgGrow
        /\ sent' = sent \cup {M}
    BY <1>1, <2>1, <2>2, CorrectFaulty, BroadcastFacts
  <2>4. ProposeStepTimer'
    BY <1>1, <1>2, <2>1 DEF ClockInv, ProposeStepTimer
  <2>5. RoundEnteredByTimer'
    BY <1>1 DEF ClockInv, RoundEnteredByTimer
  <2>6. ProposalBacked'
    BY <2>2, <2>3, PBFrame DEF ClockInv
  <2>7. PrecommitHasProposal'
    BY <2>2, <2>3, PHPFrame DEF ClockInv
  <2>8. ProposalUnique'
    BY <2>2, <2>3, PUFrame DEF ClockInv, MsgGrow
  <2>9. QED
    BY <2>4, <2>5, <2>6, <2>7, <2>8 DEF ClockInv
<1>4. CASE step[p] # "propose"
  <2>1. UNCHANGED <<step, sent, rcvd>>
    BY <1>4 DEF TOnTimeoutPropose
  <2>2. ProposeStepTimer'
    BY <1>1, <1>2, <1>4, <2>1 DEF ClockInv, ProposeStepTimer
  <2>3. QED
    BY <1>1, <2>1, <2>2
    DEF ClockInv, ProposalBacked, PrecommitHasProposal, ProposalUnique, RoundEnteredByTimer,
        ProposalsFromProposerAmong
<1>5. QED
  BY <1>3, <1>4

\* L34 and L35: pc[p][r] goes from "off" to "on".
LEMMA ClockStepTQuorumAny ==
  ASSUME TermInv, ClockInv, NEW p \in Correct, NEW r \in Rounds, TQuorumAny(p, r)
  PROVE  ClockInv'
<1>1. /\ pc' = [pc EXCEPT ![p][r] = "on"]
      /\ UNCHANGED <<round, step, sent, rcvd, proposeTimer>>
  BY DEF TQuorumAny
<1>2. /\ pc \in [Correct -> [Rounds -> PcStates]]
      /\ round \in [Correct -> Rounds]
  BY DEF TermInv, TLocalTypeOK, TimedTypeOK, PcTypeOK, LocalTypeOK
<1>3. RoundEnteredByTimer'
  <2>1. SUFFICES ASSUME NEW q \in Correct, round[q] > 0
                 PROVE  pc'[q][round[q] - 1] # "off"
    BY <1>1 DEF RoundEnteredByTimer
  <2>2. round[q] - 1 \in Rounds
    BY <1>2, <2>1 DEF Rounds
  <2>3. QED
    BY <1>1, <1>2, <2>1, <2>2 DEF ClockInv, RoundEnteredByTimer
<1>4. QED
  BY <1>1, <1>3
  DEF ClockInv, ProposeStepTimer, ProposalBacked, PrecommitHasProposal, ProposalUnique,
      ProposalsFromProposerAmong

\* L46 to L48.
LEMMA ClockStepTOnTimeoutPrecommit ==
  ASSUME TermInv, ClockInv, NEW p \in Correct, NEW r \in Rounds, TOnTimeoutPrecommit(p, r)
  PROVE  ClockInv'
<1>1. /\ pc' = [pc EXCEPT ![p][r] = "done"]
      /\ UNCHANGED <<sent, rcvd, now>>
  BY DEF TOnTimeoutPrecommit
<1>2. /\ pc \in [Correct -> [Rounds -> PcStates]]
      /\ round \in [Correct -> Rounds]
      /\ step \in [Correct -> Steps]
      /\ proposeTimer \in [Correct -> Nat \cup {OFF}]
      /\ now \in Nat
  BY DEF TermInv, TLocalTypeOK, TimedTypeOK, PcTypeOK, LocalTypeOK
<1>3. /\ ProposalBacked' /\ PrecommitHasProposal' /\ ProposalUnique'
  BY <1>1 DEF ClockInv, ProposalBacked, PrecommitHasProposal, ProposalUnique,
              ProposalsFromProposerAmong
<1>4. \A q \in Correct, s \in Rounds : pc[q][s] # "off" => pc'[q][s] # "off"
  BY <1>1, <1>2
<1>5. CASE r >= round[p] /\ decision[p] = nil
  <2>1. TStartRound(p, r + 1)
    BY <1>5 DEF TOnTimeoutPrecommit
  <2>2. /\ round' = [round EXCEPT ![p] = r + 1]
        /\ step' = [step EXCEPT ![p] = "propose"]
        /\ \/ Proposer[r + 1] = p
           \/ proposeTimer' = [proposeTimer EXCEPT ![p] = now + TimeoutPropose(r + 1)]
    BY <2>1 DEF TStartRound
  <2>3. /\ r + 1 \in Rounds /\ (r + 1) - 1 = r /\ r + 1 > 0
        /\ now + TimeoutPropose(r + 1) \in Nat /\ OFF = -1
    BY <1>2, TimeFacts DEF Rounds
  <2>4. RoundEnteredByTimer'
    <3>1. SUFFICES ASSUME NEW q \in Correct, round'[q] > 0
                   PROVE  pc'[q][round'[q] - 1] # "off"
      BY DEF RoundEnteredByTimer
    <3>2. CASE q = p
      BY <1>1, <1>2, <2>2, <2>3, <3>2
    <3>3. CASE q # p
      <4>1. round'[q] = round[q] /\ round[q] - 1 \in Rounds
        BY <1>2, <2>2, <3>1, <3>3 DEF Rounds
      <4>2. QED
        BY <1>4, <3>1, <4>1 DEF ClockInv, RoundEnteredByTimer
    <3>4. QED
      BY <3>2, <3>3
  <2>5. ProposeStepTimer'
    <3>1. SUFFICES ASSUME NEW q \in Correct, step'[q] = "propose", Proposer[round'[q]] # q
                   PROVE  proposeTimer'[q] # OFF
      BY DEF ProposeStepTimer
    <3>2. CASE q = p
      <4>1. round'[p] = r + 1 /\ Proposer[r + 1] # p
        BY <1>2, <2>2, <3>1, <3>2
      <4>2. proposeTimer'[p] = now + TimeoutPropose(r + 1)
        BY <1>2, <2>2, <4>1
      <4>3. QED
        BY <2>3, <3>2, <4>2
    <3>3. CASE q # p
      <4>1. step'[q] = step[q] /\ round'[q] = round[q]
        BY <1>2, <2>2, <3>3
      <4>2. proposeTimer'[q] = proposeTimer[q]
        <5>1. CASE Proposer[r + 1] = p
          <6>1. proposeTimer' = [proposeTimer EXCEPT ![p] = OFF]
            BY <2>1, <5>1 DEF TStartRound
          <6>2. QED
            BY <1>2, <3>3, <6>1
        <5>2. CASE Proposer[r + 1] # p
          BY <1>2, <2>2, <3>3, <5>2
        <5>3. QED
          BY <5>1, <5>2
      <4>3. QED
        BY <3>1, <4>1, <4>2 DEF ClockInv, ProposeStepTimer
    <3>4. QED
      BY <3>2, <3>3
  <2>6. QED
    BY <1>3, <2>4, <2>5 DEF ClockInv
<1>6. CASE ~ (r >= round[p] /\ decision[p] = nil)
  <2>1. UNCHANGED <<round, step, proposeTimer>>
    BY <1>6 DEF TOnTimeoutPrecommit
  <2>2. RoundEnteredByTimer'
    <3>1. SUFFICES ASSUME NEW q \in Correct, round[q] > 0
                   PROVE  pc'[q][round[q] - 1] # "off"
      BY <2>1 DEF RoundEnteredByTimer
    <3>2. round[q] - 1 \in Rounds
      BY <1>2, <3>1 DEF Rounds
    <3>3. QED
      BY <1>4, <3>1, <3>2 DEF ClockInv, RoundEnteredByTimer
  <2>3. QED
    BY <1>3, <2>1, <2>2 DEF ClockInv, ProposeStepTimer
<1>7. QED
  BY <1>5, <1>6

LEMMA ClockStepDeliver ==
  ASSUME TermInv, ClockInv, NEW p \in Correct, Deliver(p) PROVE ClockInv'
<1>1. /\ rcvd' = [rcvd EXCEPT ![p] = @ \cup Available(p)]
      /\ UNCHANGED <<round, step, sent, pc, sentTime, proposeTimer>>
  BY DEF Deliver
<1>2. rcvd \in [Correct -> SUBSET sent]
  BY DEF TermInv, TLocalTypeOK, TimedTypeOK
<1>3. /\ \A q \in Correct : rcvd[q] \subseteq rcvd'[q]
      /\ rcvd' \in [Correct -> SUBSET sent']
  BY <1>1, <1>2 DEF Available
<1>4. MsgGrow
  BY <1>1, <1>3 DEF MsgGrow, TermInv, SentSenders, RcvdInSent
<1>5. ProposalBacked'
  BY <1>1, <1>4, PBFrame DEF ClockInv
<1>6. QED
  BY <1>1, <1>5
  DEF ClockInv, ProposeStepTimer, PrecommitHasProposal, ProposalUnique, RoundEnteredByTimer,
      ProposalsFromProposerAmong

LEMMA ClockStepTFaultyStep ==
  ASSUME TermInv, ClockInv, NEW p \in Faulty, TFaultyStep(p) PROVE ClockInv'
<1>1. PICK m \in Messages, c \in Correct :
        /\ m.sender = p
        /\ m \notin sent
        /\ TBroadcast(c, m)
  BY DEF TFaultyStep, TBroadcast
<1>2. UNCHANGED <<round, step, pc, now, proposeTimer>>
  BY DEF TFaultyStep
<1>3. m.sender \in Processes /\ m.sender \notin Correct
  BY <1>1, MessageFields, CorrectFaulty
<1>4. /\ MsgGrow
      /\ sent' = sent \cup {m}
  BY <1>1, <1>2, <1>3, BroadcastFacts
<1>5. /\ ProposalBacked' /\ PrecommitHasProposal'
  BY <1>3, <1>4, PBFrame, PHPFrame DEF ClockInv
<1>6. ProposalUnique'
  BY <1>3, <1>4, PUFrame DEF ClockInv, MsgGrow
<1>7. QED
  BY <1>2, <1>5, <1>6 DEF ClockInv, ProposeStepTimer, RoundEnteredByTimer

LEMMA ClockInvStep ==
  ASSUME TermInv, ClockInv, [TNext]_tvars PROVE ClockInv'
<1>1. CASE UNCHANGED tvars
  BY <1>1, ClockInvFrame DEF tvars
<1>2. ASSUME NEW p \in Correct, TCorrectStep(p) PROVE ClockInv'
  <2>1. CASE TPropose(p)
    BY <2>1, ClockStepTPropose
  <2>2. CASE TWaitForValidStep(p)
    BY <2>2, ClockInvFrame DEF TWaitForValidStep
  <2>3. CASE TFreshProposal(p)
    BY <2>3, ClockStepTFreshProposal
  <2>4. CASE TReProposal(p)
    BY <2>4, ClockStepTReProposal
  <2>5. CASE TObservation(p)
    BY <2>5, ClockInvFrame DEF TObservation
  <2>6. CASE \E r \in Rounds : TQuorumAny(p, r)
    BY <2>6, ClockStepTQuorumAny
  <2>7. CASE \E v \in Values : TDecision(p, v)
    BY <2>7, ClockInvFrame DEF TDecision
  <2>8. CASE TOnTimeoutPropose(p)
    BY <2>8, ClockStepTOnTimeoutPropose
  <2>9. CASE \E r \in Rounds : TOnTimeoutPrecommit(p, r)
    BY <2>9, ClockStepTOnTimeoutPrecommit
  <2>10. QED
    BY <1>2, <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9 DEF TCorrectStep
<1>3. ASSUME NEW p \in Correct, Deliver(p) PROVE ClockInv'
  BY <1>3, ClockStepDeliver
<1>4. ASSUME NEW p \in Faulty, TFaultyStep(p) PROVE ClockInv'
  BY <1>4, ClockStepTFaultyStep
<1>5. CASE Tick
  BY <1>5, ClockInvFrame DEF Tick
<1>6. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF TNext

THEOREM ClockInvThm == TSpec => [](TermInv /\ ClockInv)
<1>1. TInit => TermInv /\ ClockInv
  BY InitTermInv, InitClockInv
<1>2. TermInv /\ ClockInv /\ [TNext]_tvars => (TermInv /\ ClockInv)'
  BY TermInvStep, ClockInvStep
<1>3. QED
  BY <1>1, <1>2, PTL DEF TSpec

=============================================================================
