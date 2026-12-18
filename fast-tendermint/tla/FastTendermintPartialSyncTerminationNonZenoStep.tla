------- MODULE FastTendermintPartialSyncTerminationNonZenoStep -------
(***************************************************************************)
(* The state and action facts of the proof of clock progress. The temporal *)
(* proof is in FastTendermintPartialSyncTerminationNonZeno.                *)
(*                                                                         *)
(* 1. Bounds. Each correct round, each valid round and each round of a     *)
(*    scheduled timer is at now or below.                                  *)
(* 2. The measure Work. At a fixed clock, no step adds an item of work,    *)
(*    and each correct step removes an item.                               *)
(* 3. The measure Undelivered. At a fixed clock, a step that is not a      *)
(*    correct step adds no process, and Deliver(q) removes q.              *)
(* 4. Quiescence. If no correct process decided or can compute, then an    *)
(*    event depends on time. So Tick is enabled when, in addition, each    *)
(*    old message and each correct message is delivered.                   *)
(* 5. The guards. Each disjunct of CanCompute enables its fair action, and *)
(*    Deliver and TFaultyStep keep it TRUE.                                *)
(*                                                                         *)
(* NO PROOF HERE UNFOLDS Messages, Proposals OR Precommits.                *)
(***************************************************************************)
EXTENDS FastTendermintPartialSyncTerminationNonZenoInv

(***************************************************************************)
(* Definitions                                                             *)
(***************************************************************************)

\* The invariants and the hypothesis of the proof.
Core == TermInv /\ ClockInv /\ NoDecision

\* The items of work, and the measures at the time c.
WorkDom(c)  == Correct \X (WorkTags \X ((0..c) \cap Rounds))
WorkNow(c)  == Work(round, step, valid, pc, rcvd, proposeTimer, c)
UndelNow(c) == Undelivered(sent, sentTime, rcvd, c)

\* The steps that are not correct steps and not Tick.
NetStep ==
  \/ \E q \in Correct : Deliver(q)
  \/ \E q \in Faulty : TFaultyStep(q)

\* A step that adds no item of work at the time c.
MonoQ(c, q) ==
    /\ round'[q] >= round[q]
    /\ round'[q] = round[q] /\ step'[q] = "propose" => step[q] = "propose"
    /\ rcvd[q] \subseteq rcvd'[q]
    /\ valid'[q].round >= valid[q].round
    /\ \A s \in Rounds :
         /\ pc'[q][s] = "off" => pc[q][s] = "off"
         /\ pc'[q][s] # "done" => pc[q][s] # "done"
    /\ proposeTimer'[q] # OFF /\ proposeTimer'[q] <= c =>
         proposeTimer[q] # OFF /\ proposeTimer[q] <= c

MonoFacts(c) == \A q \in Correct : MonoQ(c, q)

(***************************************************************************)
(* 1. Bounds                                                               *)
(***************************************************************************)

LEMMA TypeFacts ==
  ASSUME TermInv
  PROVE  /\ round \in [Correct -> Rounds]
         /\ step \in [Correct -> Steps]
         /\ valid \in [Correct -> [round : Rounds \cup {-1}, value : ValueUniverse(sent)]]
         /\ decision \in [Correct -> Values \cup {nil}]
         /\ pc \in [Correct -> [Rounds -> PcStates]]
         /\ now \in Nat
         /\ sentTime \in [sent -> Nat]
         /\ rcvd \in [Correct -> SUBSET sent]
         /\ proposeTimer \in [Correct -> Nat \cup {OFF}]
         /\ waitTimer \in [Correct -> Nat \cup {OFF}]
         /\ pcDeadline \in [Correct -> [Rounds -> Nat]]
         /\ enteredAt \in [Correct -> [Rounds -> Nat \cup {OFF}]]
         /\ OFF = -1
BY DEF TermInv, TLocalTypeOK, LocalTypeOK, TimedTypeOK, PcTypeOK, OFF

\* An entered round is at now or below.
LEMMA EnteredBound ==
  ASSUME TermInv, NEW q \in Correct, NEW r \in Rounds, enteredAt[q][r] # OFF
  PROVE  r <= now
<1>1. enteredAt[q][r] >= r
  BY EntryLate
<1>2. enteredAt[q][r] <= now
  BY DEF TermInv, EntryHistory
<1>3. QED
  BY <1>1, <1>2, TypeFacts DEF Rounds

LEMMA RoundBound ==
  ASSUME TermInv, NEW q \in Correct
  PROVE  round[q] <= now
BY TypeFacts, EnteredBound DEF TermInv, EntryHistory

\* A correct precommit of round r gives r <= now.
LEMMA PrecommitBound ==
  ASSUME TermInv, NEW m \in sent, m.type = "PRECOMMIT", m.sender \in Correct
  PROVE  m.round <= now
<1>1. m.round \in Rounds /\ m.round <= round[m.sender]
  BY DEF TermInv, CorrectPrecommitRound
<1>2. QED
  BY <1>1, RoundBound, TypeFacts DEF Rounds

LEMMA SmallBound ==
  ASSUME TermInv, NEW p \in Correct, NEW r, NEW v, SmallAmong(rcvd[p], r, v)
  PROVE  r <= now
<1>1. \A m \in rcvd[p] : m.sender \in Processes
  BY DEF TermInv, RcvdInSent, SentSenders
<1>2. PICK m \in rcvd[p] : m.type = "PRECOMMIT" /\ m.round = r /\ m.sender \in Correct
  BY <1>1, SmallAmongCorrect
<1>3. QED
  BY <1>2, PrecommitBound DEF TermInv, RcvdInSent

LEMMA LargeAnyBound ==
  ASSUME TermInv, NEW p \in Correct, NEW r, LargeAnyAmong(rcvd[p], r)
  PROVE  r <= now
<1>1. \A m \in rcvd[p] : m.sender \in Processes
  BY DEF TermInv, RcvdInSent, SentSenders
<1>2. PICK m \in rcvd[p] : m.type = "PRECOMMIT" /\ m.round = r /\ m.sender \in Correct
  BY <1>1, LargeAnyAmongCorrect
<1>3. QED
  BY <1>2, PrecommitBound DEF TermInv, RcvdInSent

\* L34 reads the precommits of round r. They have the same senders as rcvd.
LEMMA PrecommitsAmongSenders ==
  ASSUME NEW S, NEW r
  PROVE  /\ AnySendersAmong(PrecommitsAmong(S, r), r) = AnySendersAmong(S, r)
         /\ LargeAnyAmong(PrecommitsAmong(S, r), r) <=> LargeAnyAmong(S, r)
<1>1. AnySendersAmong(PrecommitsAmong(S, r), r) = AnySendersAmong(S, r)
  BY DEF AnySendersAmong, PrecommitsAmong
<1>2. QED
  BY <1>1 DEF LargeAnyAmong

LEMMA PcBound ==
  ASSUME TermInv, NEW p \in Correct, NEW r \in Rounds, pc[p][r] # "off"
  PROVE  r <= now
BY LargeAnyBound DEF TermInv, ScheduledQuorum

(***************************************************************************)
(* 2. The measure Work                                                     *)
(***************************************************************************)

LEMMA WorkFinite ==
  ASSUME NEW c \in Nat, NEW rd, NEW st, NEW vl, NEW pcv, NEW rc, NEW pt
  PROVE  /\ IsFiniteSet(Work(rd, st, vl, pcv, rc, pt, c))
         /\ Cardinality(Work(rd, st, vl, pcv, rc, pt, c)) \in Nat
<1>1. IsFiniteSet(WorkTags)
  <2>1. WorkTags = {"step", "prop", "valid", "off", "on", "timer"}
    BY DEF WorkTags
  <2>2. QED
    BY <2>1, FS_AddElement, FS_EmptySet
<1>2. IsFiniteSet((0..c) \cap Rounds)
  BY FS_Interval, FS_Subset
<1>3. IsFiniteSet(WorkDom(c))
  BY <1>1, <1>2, ProcessesFacts, FS_Product DEF WorkDom
<1>4. Work(rd, st, vl, pcv, rc, pt, c) \subseteq WorkDom(c)
  BY DEF Work, WorkDom
<1>5. QED
  BY <1>3, <1>4, FS_Subset, FS_CardinalityType

\* An item of Work is in WorkDom, and it is live.
LEMMA WorkMember ==
  ASSUME NEW c, NEW rd, NEW st, NEW vl, NEW pcv, NEW rc, NEW pt, NEW w
  PROVE  w \in Work(rd, st, vl, pcv, rc, pt, c) <=>
           \E q \in Correct, t \in WorkTags, r \in (0..c) \cap Rounds :
             /\ w = <<q, <<t, r>>>>
             /\ WorkLive(rd, st, vl, pcv, rc, pt, c, q, t, r)
<1>1. ASSUME w \in Work(rd, st, vl, pcv, rc, pt, c)
      PROVE  \E q \in Correct, t \in WorkTags, r \in (0..c) \cap Rounds :
               /\ w = <<q, <<t, r>>>>
               /\ WorkLive(rd, st, vl, pcv, rc, pt, c, q, t, r)
  <2>1. w \in Correct \X (WorkTags \X ((0..c) \cap Rounds))
        /\ WorkLive(rd, st, vl, pcv, rc, pt, c, w[1], w[2][1], w[2][2])
    BY <1>1 DEF Work
  <2>2. w = <<w[1], <<w[2][1], w[2][2]>>>>
        /\ w[1] \in Correct /\ w[2][1] \in WorkTags /\ w[2][2] \in (0..c) \cap Rounds
    BY <2>1
  <2>3. QED
    BY <2>1, <2>2
<1>2. ASSUME NEW q \in Correct, NEW t \in WorkTags, NEW r \in (0..c) \cap Rounds,
             w = <<q, <<t, r>>>>, WorkLive(rd, st, vl, pcv, rc, pt, c, q, t, r)
      PROVE  w \in Work(rd, st, vl, pcv, rc, pt, c)
  BY <1>2 DEF Work
<1>3. QED
  BY <1>1, <1>2

\* MonoFacts gives that the step adds no item of work.
LEMMA WorkMono ==
  ASSUME NEW c \in Nat, TermInv, TermInv', MonoFacts(c)
  PROVE  WorkNow(c)' \subseteq WorkNow(c)
<1>1. SUFFICES ASSUME NEW w \in WorkNow(c)' PROVE w \in WorkNow(c)
  OBVIOUS
<1>2. PICK q \in Correct, t \in WorkTags, r \in (0..c) \cap Rounds :
        /\ w = <<q, <<t, r>>>>
        /\ WorkLive(round', step', valid', pc', rcvd', proposeTimer', c, q, t, r)
  BY <1>1, WorkMember DEF WorkNow
<1>3. /\ round[q] \in Nat /\ round'[q] \in Nat
      /\ valid[q].round \in Int /\ valid'[q].round \in Int
      /\ r \in Nat
  <2>1. /\ round \in [Correct -> Rounds]
        /\ valid \in [Correct -> [round : Rounds \cup {-1}, value : ValueUniverse(sent)]]
    BY TypeFacts
  <2>2. /\ round' \in [Correct -> Rounds]
        /\ valid' \in [Correct -> [round : Rounds \cup {-1}, value : ValueUniverse(sent')]]
    BY DEF TermInv, TLocalTypeOK, LocalTypeOK
  <2>3. QED
    BY <2>1, <2>2 DEF Rounds
<1>4. /\ round'[q] >= round[q]
      /\ round'[q] = round[q] /\ step'[q] = "propose" => step[q] = "propose"
      /\ rcvd[q] \subseteq rcvd'[q]
      /\ valid'[q].round >= valid[q].round
      /\ pc'[q][r] = "off" => pc[q][r] = "off"
      /\ pc'[q][r] # "done" => pc[q][r] # "done"
      /\ proposeTimer'[q] # OFF /\ proposeTimer'[q] <= c =>
           proposeTimer[q] # OFF /\ proposeTimer[q] <= c
  BY DEF MonoFacts, MonoQ
<1>5. ~ ProposedAmong(rcvd'[q], q, r) => ~ ProposedAmong(rcvd[q], q, r)
  BY <1>4 DEF ProposedAmong
<1>6. WorkLive(round, step, valid, pc, rcvd, proposeTimer, c, q, t, r)
  <2>1. CASE t = "step"
    BY <1>2, <1>3, <1>4, <2>1 DEF WorkLive
  <2>2. CASE t = "prop"
    BY <1>2, <1>3, <1>4, <1>5, <2>2 DEF WorkLive
  <2>3. CASE t = "valid"
    BY <1>2, <1>3, <1>4, <2>3 DEF WorkLive
  <2>4. CASE t \in {"off", "on", "timer"}
    BY <1>2, <1>4, <2>4 DEF WorkLive
  <2>5. QED
    BY <2>1, <2>2, <2>3, <2>4 DEF WorkTags
<1>7. QED
  BY <1>2, <1>6, WorkMember DEF WorkNow

\* An item that is live before the step and not live after it.
LEMMA WorkRemove ==
  ASSUME NEW c, NEW q \in Correct, NEW t \in WorkTags, NEW r \in (0..c) \cap Rounds,
         WorkLive(round, step, valid, pc, rcvd, proposeTimer, c, q, t, r),
         ~ WorkLive(round', step', valid', pc', rcvd', proposeTimer', c, q, t, r)
  PROVE  WorkNow(c)' # WorkNow(c)
<1>1. <<q, <<t, r>>>> \in WorkNow(c)
  BY WorkMember DEF WorkNow
<1>2. <<q, <<t, r>>>> \notin WorkNow(c)'
  BY WorkMember DEF WorkNow
<1>3. QED
  BY <1>1, <1>2

(***************************************************************************)
(* The steps and the measure Work                                          *)
(***************************************************************************)

\* L5 and L11 to L15: the item "prop" of round_p goes.
LEMMA WorkTPropose ==
  ASSUME TermInv, NEW c \in Nat, now = c, NEW p \in Correct, TPropose(p)
  PROVE  MonoFacts(c) /\ WorkNow(c)' # WorkNow(c)
<1>1. PICK v \in IF valid[p].value = nil THEN getValue ELSE {valid[p].value} :
        TBroadcast(p, Proposal(p, round[p], v, valid[p].round))
  BY DEF TPropose
<1>2. /\ ~ ProposedAmong(rcvd[p], p, round[p])
      /\ UNCHANGED <<round, step, valid, pc, proposeTimer, now>>
  BY DEF TPropose
<1> DEFINE M == Proposal(p, round[p], v, valid[p].round)
<1>3. /\ M.type = "PROPOSAL" /\ M.sender = p /\ M.round = round[p]
  BY MsgFields
<1>4. /\ MsgGrow
      /\ rcvd'[p] = rcvd[p] \cup {M}
  BY <1>1, <1>2, <1>3, CorrectFaulty, BroadcastFacts
<1>5. MonoFacts(c)
  BY <1>2, <1>4, TypeFacts DEF MonoFacts, MonoQ, MsgGrow, Rounds
<1>6. /\ round[p] \in (0..c) \cap Rounds
      /\ "prop" \in WorkTags
  BY RoundBound, TypeFacts DEF Rounds, WorkTags
<1>7. ProposedAmong(rcvd'[p], p, round[p])
  BY <1>3, <1>4 DEF ProposedAmong
<1>8. WorkNow(c)' # WorkNow(c)
  BY <1>2, <1>6, <1>7, WorkRemove DEF WorkLive
<1>9. QED
  BY <1>5, <1>8

\* L39 to L41: the item "valid" of the new valid round goes.
LEMMA WorkTWaitForValidStep ==
  ASSUME TermInv, NEW c \in Nat, now = c, NEW p \in Correct, TWaitForValidStep(p)
  PROVE  MonoFacts(c) /\ WorkNow(c)' # WorkNow(c)
<1>1. PICK r \in Rounds, v \in Values :
        /\ r > valid[p].round
        /\ SmallAmong(rcvd[p], r, v)
        /\ valid' = [valid EXCEPT ![p] = [round |-> r, value |-> v]]
  BY DEF TWaitForValidStep
<1>2. UNCHANGED <<round, step, pc, rcvd, proposeTimer>>
  BY DEF TWaitForValidStep
<1>3. /\ valid'[p].round = r
      /\ \A q \in Correct \ {p} : valid'[q] = valid[q]
  BY <1>1, TypeFacts
<1>4. MonoFacts(c)
  BY <1>1, <1>2, <1>3, TypeFacts DEF MonoFacts, MonoQ, Rounds
<1>5. r \in (0..c) \cap Rounds /\ "valid" \in WorkTags
  BY <1>1, SmallBound DEF Rounds, WorkTags
<1>6. QED
  BY <1>1, <1>3, <1>4, <1>5, WorkRemove DEF WorkLive

\* L32 and L33: the item "valid" of round_p goes.
LEMMA WorkTObservation ==
  ASSUME TermInv, NEW c \in Nat, now = c, NEW p \in Correct, TObservation(p)
  PROVE  MonoFacts(c) /\ WorkNow(c)' # WorkNow(c)
<1>1. PICK v \in Values :
        valid' = [valid EXCEPT ![p] = [round |-> round[p], value |-> v]]
  BY DEF TObservation
<1>2. /\ round[p] > valid[p].round
      /\ UNCHANGED <<round, step, pc, rcvd, proposeTimer>>
  BY DEF TObservation
<1>3. /\ valid'[p].round = round[p]
      /\ \A q \in Correct \ {p} : valid'[q] = valid[q]
  BY <1>1, TypeFacts
<1>4. MonoFacts(c)
  BY <1>2, <1>3, TypeFacts DEF MonoFacts, MonoQ, Rounds
<1>5. round[p] \in (0..c) \cap Rounds /\ "valid" \in WorkTags
  BY RoundBound, TypeFacts DEF Rounds, WorkTags
<1>6. QED
  BY <1>2, <1>3, <1>4, <1>5, WorkRemove DEF WorkLive

\* L34 and L35: the item "off" of round r goes.
LEMMA WorkTQuorumAny ==
  ASSUME TermInv, NEW c \in Nat, now = c, NEW p \in Correct, NEW r \in Rounds,
         TQuorumAny(p, r)
  PROVE  MonoFacts(c) /\ WorkNow(c)' # WorkNow(c)
<1> DEFINE E == PrecommitsAmong(rcvd[p], r)
<1>1. /\ pc[p][r] = "off"
      /\ LargeAnyAmong(E, r)
      /\ \/ valid' = valid
         \/ \E v \in Values : valid' = [valid EXCEPT ![p] = [round |-> r, value |-> v]]
      /\ r > valid[p].round \/ valid' = valid
      /\ pc' = [pc EXCEPT ![p][r] = "on"]
      /\ UNCHANGED <<round, step, rcvd, proposeTimer>>
  BY DEF TQuorumAny
<1>2. /\ valid'[p].round >= valid[p].round
      /\ \A q \in Correct \ {p} : valid'[q] = valid[q]
  BY <1>1, TypeFacts DEF Rounds
<1>3. /\ pc'[p][r] = "on"
      /\ \A q \in Correct, s \in Rounds : <<q, s>> # <<p, r>> => pc'[q][s] = pc[q][s]
  BY <1>1, TypeFacts
<1>4. MonoFacts(c)
  <2>1. SUFFICES ASSUME NEW q \in Correct PROVE MonoQ(c, q)
    BY DEF MonoFacts
  <2>2. \A s \in Rounds :
          /\ pc'[q][s] = "off" => pc[q][s] = "off"
          /\ pc'[q][s] # "done" => pc[q][s] # "done"
    BY <1>1, <1>3
  <2>3. valid'[q].round >= valid[q].round
    <3>1. valid[q].round \in Int
      BY TypeFacts DEF Rounds
    <3>2. QED
      BY <1>2, <3>1
  <2>4. QED
    BY <1>1, <2>2, <2>3, TypeFacts DEF MonoQ, Rounds
<1>5. r <= now
  BY <1>1, LargeAnyBound, PrecommitsAmongSenders
<1>6. r \in (0..c) \cap Rounds /\ "off" \in WorkTags
  BY <1>5 DEF Rounds, WorkTags
<1>7. QED
  BY <1>1, <1>3, <1>4, <1>6, WorkRemove DEF WorkLive

\* L20 to L23 and L28 to L31: the item "step" of round_p goes. valid_p.round
\* does not decrease.
LEMMA WorkPrecommitStep ==
  ASSUME TermInv, NEW c \in Nat, now = c, NEW p \in Correct, NEW x,
         step[p] = "propose",
         TBroadcast(p, Precommit(p, round[p], x)),
         step' = [step EXCEPT ![p] = "precommit"],
         UNCHANGED <<round, pc, proposeTimer, now>>,
         valid'[p].round >= valid[p].round,
         \A q \in Correct \ {p} : valid'[q] = valid[q]
  PROVE  MonoFacts(c) /\ WorkNow(c)' # WorkNow(c)
<1> DEFINE M == Precommit(p, round[p], x)
<1>1. M.sender = p
  BY MsgFields
<1>2. MsgGrow
  BY <1>1, CorrectFaulty, BroadcastFacts
<1>3. MonoFacts(c)
  BY <1>2, TypeFacts DEF MonoFacts, MonoQ, MsgGrow, Rounds
<1>4. round[p] \in (0..c) \cap Rounds /\ "step" \in WorkTags
  BY RoundBound, TypeFacts DEF Rounds, WorkTags
<1>5. step'[p] = "precommit"
  BY TypeFacts
<1>6. QED
  BY <1>3, <1>4, <1>5, WorkRemove DEF WorkLive

LEMMA WorkTFreshProposal ==
  ASSUME TermInv, NEW c \in Nat, now = c, NEW p \in Correct, TFreshProposal(p)
  PROVE  MonoFacts(c) /\ WorkNow(c)' # WorkNow(c)
<1>1. PICK m \in ProposalsFromProposerAmong(rcvd[p], round[p]) :
        \/ TBroadcast(p, Precommit(p, round[p], m.value))
        \/ TBroadcast(p, Precommit(p, round[p], nil))
  BY DEF TFreshProposal
<1>2. /\ step[p] = "propose"
      /\ step' = [step EXCEPT ![p] = "precommit"]
      /\ UNCHANGED <<round, valid, pc, proposeTimer, now>>
  BY DEF TFreshProposal
<1>3. QED
  BY <1>1, <1>2, TypeFacts, WorkPrecommitStep DEF Rounds

LEMMA WorkTReProposal ==
  ASSUME TermInv, NEW c \in Nat, now = c, NEW p \in Correct, TReProposal(p)
  PROVE  MonoFacts(c) /\ WorkNow(c)' # WorkNow(c)
<1>1. PICK m \in ProposalsFromProposerAmong(rcvd[p], round[p]) :
        /\ \/ /\ valid[p].round <= m.vr
              /\ valid' = [valid EXCEPT ![p] = [round |-> m.vr, value |-> m.value]]
           \/ valid' = valid
        /\ \/ TBroadcast(p, Precommit(p, round[p], m.value))
           \/ TBroadcast(p, Precommit(p, round[p], nil))
  BY DEF TReProposal
<1>2. /\ step[p] = "propose"
      /\ step' = [step EXCEPT ![p] = "precommit"]
      /\ UNCHANGED <<round, pc, proposeTimer, now>>
  BY DEF TReProposal
<1>3. /\ valid'[p].round >= valid[p].round
      /\ \A q \in Correct \ {p} : valid'[q] = valid[q]
  <2>1. m.vr \in Int
    BY DEF ProposalsFromProposerAmong, TermInv, RcvdInSent, SentFieldTypes, Rounds
  <2>2. QED
    BY <1>1, <2>1, TypeFacts DEF Rounds
<1>4. QED
  BY <1>1, <1>2, <1>3, WorkPrecommitStep

\* L42 to L45: the item "timer" goes.
LEMMA WorkTOnTimeoutPropose ==
  ASSUME TermInv, NEW c \in Nat, now = c, NEW p \in Correct, TOnTimeoutPropose(p)
  PROVE  MonoFacts(c) /\ WorkNow(c)' # WorkNow(c)
<1>1. /\ proposeTimer[p] # OFF
      /\ now >= proposeTimer[p]
      /\ proposeTimer' = [proposeTimer EXCEPT ![p] = OFF]
      /\ UNCHANGED <<round, valid, pc>>
      /\ \/ step' = [step EXCEPT ![p] = "precommit"] /\ step[p] = "propose"
         \/ step' = step
      /\ \/ TBroadcast(p, Precommit(p, round[p], nil))
         \/ UNCHANGED <<sent, sentTime, rcvd>>
  BY DEF TOnTimeoutPropose
<1>2. \A q \in Correct : rcvd[q] \subseteq rcvd'[q]
  <2>1. CASE TBroadcast(p, Precommit(p, round[p], nil))
    <3>1. Precommit(p, round[p], nil).sender = p
      BY MsgFields
    <3>2. now' = now
      BY DEF TOnTimeoutPropose
    <3>3. QED
      BY <2>1, <3>1, <3>2, CorrectFaulty, BroadcastFacts DEF MsgGrow
  <2>2. QED
    BY <1>1, <2>1
<1>3. MonoFacts(c)
  BY <1>1, <1>2, TypeFacts DEF MonoFacts, MonoQ, Rounds
<1>4. 0 \in (0..c) \cap Rounds /\ "timer" \in WorkTags
  BY DEF Rounds, WorkTags
<1>5. QED
  BY <1>1, <1>3, <1>4, TypeFacts, WorkRemove DEF WorkLive

\* L46 to L50: the item "on" of round r goes. A new round sets the propose
\* timer after c, or to OFF. L49 only raises a valid round.
LEMMA WorkTOnTimeoutPrecommit ==
  ASSUME TermInv, NEW c \in Nat, now = c, NEW p \in Correct, NEW r \in Rounds,
         TOnTimeoutPrecommit(p, r)
  PROVE  MonoFacts(c) /\ WorkNow(c)' # WorkNow(c)
<1>0. \/ valid' = valid
      \/ /\ r > valid[p].round
         /\ \E v \in Values : valid' = [valid EXCEPT ![p] = [round |-> r, value |-> v]]
  BY DEF TOnTimeoutPrecommit
<1>1. /\ pc[p][r] = "on"
      /\ pc' = [pc EXCEPT ![p][r] = "done"]
      /\ UNCHANGED <<rcvd, now>>
      /\ \A q \in Correct : valid'[q].round >= valid[q].round
  <2>1. /\ pc[p][r] = "on"
        /\ pc' = [pc EXCEPT ![p][r] = "done"]
        /\ UNCHANGED <<rcvd, now>>
    BY DEF TOnTimeoutPrecommit
  <2>2. \A q \in Correct : valid'[q].round >= valid[q].round
    BY <1>0, TypeFacts DEF Rounds
  <2>3. QED
    BY <2>1, <2>2
<1>2. /\ pc'[p][r] = "done"
      /\ \A q \in Correct, s \in Rounds : <<q, s>> # <<p, r>> => pc'[q][s] = pc[q][s]
  BY <1>1, TypeFacts
<1>3. \A q \in Correct :
        /\ round'[q] >= round[q]
        /\ round'[q] = round[q] /\ step'[q] = "propose" => step[q] = "propose"
        /\ proposeTimer'[q] # OFF /\ proposeTimer'[q] <= c =>
             proposeTimer[q] # OFF /\ proposeTimer[q] <= c
  <2>1. CASE r >= round[p] /\ decision[p] = nil
    <3>1. /\ round' = [round EXCEPT ![p] = r + 1]
          /\ step' = [step EXCEPT ![p] = "propose"]
          /\ \/ proposeTimer' = [proposeTimer EXCEPT ![p] = OFF]
             \/ proposeTimer' = [proposeTimer EXCEPT ![p] = now + TimeoutPropose(r + 1)]
      BY <2>1 DEF TOnTimeoutPrecommit, TStartRound
    <3>2. TimeoutPropose(r + 1) \in Nat /\ TimeoutPropose(r + 1) >= 1
      BY TimeFacts DEF Rounds
    <3>3. QED
      BY <2>1, <3>1, <3>2, TypeFacts DEF Rounds
  <2>2. CASE ~ (r >= round[p] /\ decision[p] = nil)
    <3>1. UNCHANGED <<round, step, proposeTimer>>
      BY <2>2 DEF TOnTimeoutPrecommit
    <3>2. QED
      BY <3>1, TypeFacts DEF Rounds
  <2>3. QED
    BY <2>1, <2>2
<1>4. MonoFacts(c)
  <2>1. SUFFICES ASSUME NEW q \in Correct PROVE MonoQ(c, q)
    BY DEF MonoFacts
  <2>2. \A s \in Rounds :
          /\ pc'[q][s] = "off" => pc[q][s] = "off"
          /\ pc'[q][s] # "done" => pc[q][s] # "done"
    BY <1>1, <1>2
  <2>3. valid'[q].round >= valid[q].round /\ rcvd[q] \subseteq rcvd'[q]
    BY <1>1, TypeFacts DEF Rounds
  <2>4. /\ round'[q] >= round[q]
        /\ round'[q] = round[q] /\ step'[q] = "propose" => step[q] = "propose"
        /\ proposeTimer'[q] # OFF /\ proposeTimer'[q] <= c =>
             proposeTimer[q] # OFF /\ proposeTimer[q] <= c
    BY <1>3
  <2>5. QED
    <3>1. \A s \in Rounds :
            /\ pc'[q][s] = "off" => pc[q][s] = "off"
            /\ pc'[q][s] # "done" => pc[q][s] # "done"
      BY <2>2
    <3>2. valid'[q].round >= valid[q].round
      BY <2>3
    <3>3. rcvd[q] \subseteq rcvd'[q]
      BY <2>3
    <3>4. QED
      BY <3>1, <3>2, <3>3, <2>4 DEF MonoQ
<1>5. r \in (0..c) \cap Rounds /\ "on" \in WorkTags
  BY <1>1, PcBound DEF Rounds, WorkTags
<1>6. QED
  BY <1>1, <1>2, <1>4, <1>5, WorkRemove DEF WorkLive

\* A correct step at the time c that keeps NoDecision removes an item of
\* work and adds none.
LEMMA WorkCorrectStep ==
  ASSUME TermInv, TermInv', NoDecision', NEW c \in Nat, now = c,
         NEW p \in Correct, TCorrectStep(p)
  PROVE  /\ WorkNow(c)' \subseteq WorkNow(c)
         /\ WorkNow(c)' # WorkNow(c)
<1>1. MonoFacts(c) /\ WorkNow(c)' # WorkNow(c)
  <2>1. CASE TPropose(p)
    BY <2>1, WorkTPropose
  <2>2. CASE TWaitForValidStep(p)
    BY <2>2, WorkTWaitForValidStep
  <2>3. CASE TFreshProposal(p)
    BY <2>3, WorkTFreshProposal
  <2>4. CASE TReProposal(p)
    BY <2>4, WorkTReProposal
  <2>5. CASE TObservation(p)
    BY <2>5, WorkTObservation
  <2>6. CASE \E r \in Rounds : TQuorumAny(p, r)
    BY <2>6, WorkTQuorumAny
  <2>7. CASE \E v \in Values : TDecision(p, v)
    <3>1. PICK v \in Values : TDecision(p, v)
      BY <2>7
    <3>2. decision'[p] = v
      BY <3>1, TypeFacts DEF TDecision
    <3>3. QED
      BY <3>2, NilNotAValue DEF NoDecision
  <2>8. CASE TOnTimeoutPropose(p)
    BY <2>8, WorkTOnTimeoutPropose
  <2>9. CASE \E r \in Rounds : TOnTimeoutPrecommit(p, r)
    BY <2>9, WorkTOnTimeoutPrecommit
  <2>10. QED
    BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9 DEF TCorrectStep
<1>2. QED
  BY <1>1, WorkMono

\* Deliver and TFaultyStep change only sent, sentTime and rcvd. They add no
\* proposal of a correct process q to rcvd[q].
LEMMA NetFrame ==
  ASSUME TermInv, NetStep
  PROVE  /\ UNCHANGED <<round, step, valid, decision, pc,
                        now, proposeTimer, waitTimer, pcDeadline, enteredAt>>
         /\ MsgGrow
         /\ \A q \in Correct : \A x \in rcvd'[q] : x \in rcvd[q] \/ x.sender # q
<1>1. CASE \E q \in Correct : Deliver(q)
  <2>1. PICK q \in Correct : Deliver(q)
    BY <1>1
  <2>2. /\ rcvd' = [rcvd EXCEPT ![q] = @ \cup Available(q)]
        /\ UNCHANGED <<round, step, valid, decision, sent, pc,
                       now, sentTime, proposeTimer, waitTimer, pcDeadline, enteredAt>>
    BY <2>1 DEF Deliver
  <2>3. /\ \A s \in Correct : rcvd[s] \subseteq rcvd'[s]
        /\ rcvd' \in [Correct -> SUBSET sent']
        /\ rcvd'[q] = rcvd[q] \cup Available(q)
        /\ \A s \in Correct \ {q} : rcvd'[s] = rcvd[s]
    BY <2>2, TypeFacts DEF Available
  <2>4. MsgGrow
    BY <2>2, <2>3 DEF MsgGrow, TermInv, SentSenders, RcvdInSent
  <2>5. \A s \in Correct : \A x \in rcvd'[s] : x \in rcvd[s] \/ x.sender # s
    BY <2>3 DEF Available, TermInv, OwnSentRcvd
  <2>6. QED
    BY <2>2, <2>4, <2>5
<1>2. CASE \E q \in Faulty : TFaultyStep(q)
  <2>1. PICK q \in Faulty : TFaultyStep(q)
    BY <1>2
  <2>2. PICK m \in Messages, c \in Correct :
          /\ m.sender = q
          /\ m \notin sent
          /\ TBroadcast(c, m)
    BY <2>1 DEF TFaultyStep, TBroadcast
  <2>3. UNCHANGED <<round, step, valid, decision, pc,
                    now, proposeTimer, waitTimer, pcDeadline, enteredAt>>
    BY <2>1 DEF TFaultyStep
  <2>4. m.sender \in Processes /\ m.sender \notin Correct
    BY <2>2, MessageFields, CorrectFaulty
  <2>5. /\ MsgGrow
        /\ rcvd'[c] = rcvd[c] \cup {m}
        /\ \A s \in Correct \ {c} : rcvd'[s] = rcvd[s]
    BY <2>2, <2>3, <2>4, BroadcastFacts
  <2>6. QED
    BY <2>3, <2>4, <2>5
<1>3. QED
  BY <1>1, <1>2 DEF NetStep

\* Deliver, TFaultyStep and a stuttering step add no item of work.
LEMMA WorkNetStep ==
  ASSUME TermInv, TermInv', NEW c \in Nat, NetStep \/ UNCHANGED tvars
  PROVE  WorkNow(c)' \subseteq WorkNow(c)
<1>1. MonoFacts(c)
  <2>1. CASE NetStep
    BY <2>1, NetFrame, TypeFacts DEF MonoFacts, MonoQ, MsgGrow, Rounds
  <2>2. CASE UNCHANGED tvars
    BY <2>2, TypeFacts DEF MonoFacts, MonoQ, tvars, Rounds
  <2>3. QED
    BY <2>1, <2>2
<1>2. QED
  BY <1>1, WorkMono


(***************************************************************************)
(* 3. The measure Undelivered                                              *)
(***************************************************************************)

LEMMA UndelFinite ==
  ASSUME NEW c, NEW snt, NEW st, NEW rc
  PROVE  /\ IsFiniteSet(Undelivered(snt, st, rc, c))
         /\ Cardinality(Undelivered(snt, st, rc, c)) \in Nat
<1>1. Undelivered(snt, st, rc, c) \subseteq Correct
  BY DEF Undelivered
<1>2. QED
  BY <1>1, ProcessesFacts, FS_Subset, FS_CardinalityType

\* Deliver(q) gives q each message in `sent`, so q leaves Undelivered.
LEMMA UndelDeliver ==
  ASSUME TermInv, NEW c, NEW q \in Correct, Deliver(q)
  PROVE  /\ UndelNow(c)' \subseteq UndelNow(c)
         /\ q \notin UndelNow(c)'
<1>1. /\ rcvd' = [rcvd EXCEPT ![q] = @ \cup Available(q)]
      /\ UNCHANGED <<sent, sentTime>>
  BY DEF Deliver
<1>2. /\ rcvd'[q] = rcvd[q] \cup Available(q)
      /\ \A s \in Correct \ {q} : rcvd'[s] = rcvd[s]
  BY <1>1, TypeFacts
<1>3. sent \subseteq rcvd'[q]
  BY <1>2, TypeFacts DEF Available, TermInv, SentTimeBounded
<1>4. q \notin UndelNow(c)'
  BY <1>1, <1>3 DEF UndelNow, Undelivered
<1>5. UndelNow(c)' \subseteq UndelNow(c)
  <2>1. SUFFICES ASSUME NEW s \in UndelNow(c)' PROVE s \in UndelNow(c)
    OBVIOUS
  <2>2. s # q /\ s \in Correct
    BY <1>4 DEF UndelNow, Undelivered
  <2>3. QED
    BY <1>1, <1>2, <2>2 DEF UndelNow, Undelivered
<1>6. QED
  BY <1>4, <1>5

\* A faulty message becomes available at c, and its sender is faulty. So it
\* adds no process to Undelivered.
LEMMA UndelFaulty ==
  ASSUME TermInv, NEW c, now = c, NEW p \in Faulty, TFaultyStep(p)
  PROVE  UndelNow(c)' \subseteq UndelNow(c)
<1>1. PICK m \in Messages, d \in Correct :
        /\ m.sender = p
        /\ m \notin sent
        /\ TBroadcast(d, m)
  BY DEF TFaultyStep, TBroadcast
<1>2. now' = now
  BY DEF TFaultyStep
<1>3. m.sender \in Processes /\ m.sender \notin Correct
  BY <1>1, MessageFields, CorrectFaulty
<1>4. /\ MsgGrow
      /\ sent' = sent \cup {m}
      /\ sentTime'[m] = now
  BY <1>1, <1>2, <1>3, BroadcastFacts
<1>5. SUFFICES ASSUME NEW s \in UndelNow(c)' PROVE s \in UndelNow(c)
  OBVIOUS
<1>6. PICK x \in sent' : x \notin rcvd'[s] /\ (sentTime'[x] < c \/ x.sender \in Correct)
  BY DEF UndelNow, Undelivered
<1>7. x # m
  BY <1>3, <1>4, <1>6, TypeFacts
<1>8. x \in sent /\ sentTime'[x] = sentTime[x] /\ x \notin rcvd[s]
  BY <1>4, <1>6, <1>7 DEF MsgGrow, UndelNow, Undelivered
<1>9. QED
  BY <1>6, <1>8 DEF UndelNow, Undelivered

LEMMA UndelNetStep ==
  ASSUME TermInv, NEW c, now = c, NetStep \/ UNCHANGED tvars
  PROVE  UndelNow(c)' \subseteq UndelNow(c)
<1>1. CASE \E q \in Correct : Deliver(q)
  BY <1>1, UndelDeliver
<1>2. CASE \E q \in Faulty : TFaultyStep(q)
  BY <1>2, UndelFaulty
<1>3. CASE UNCHANGED tvars
  BY <1>3 DEF tvars, UndelNow, Undelivered
<1>4. QED
  BY <1>1, <1>2, <1>3 DEF NetStep

(***************************************************************************)
(* 4. Quiescence                                                           *)
(***************************************************************************)

LEMMA CorrectNonEmpty ==
  /\ Correct # {}
  /\ Cardinality(Correct) >= n - f
<1>1. /\ Cardinality(Correct) = n - Cardinality(Faulty)
      /\ Cardinality(Faulty) <= f /\ Cardinality(Faulty) \in Nat
      /\ n >= 5 * f + 1 /\ f \in Nat /\ n \in Nat
      /\ IsFiniteSet(Correct) /\ Cardinality(Correct) \in Nat
  BY ProcessesFacts
<1>2. Cardinality(Correct) >= n - f /\ Cardinality(Correct) # 0
  BY <1>1
<1>3. QED
  BY <1>1, <1>2, FS_EmptySet

\* If no correct process decided or can compute, then an event depends on
\* time: a message is not delivered, or a live timer has not expired.
\*
\* The proof assumes that each message is delivered and that no timer is
\* live. Then each correct process is in the same round R, and each one is
\* in the step "precommit". So n - f precommits of round R are delivered,
\* and L34 can fire for round R. This is a contradiction.
LEMMA QuiescentUseful ==
  ASSUME TermInv, ClockInv, NoDecision, \A p \in Correct : ~ CanCompute(p)
  PROVE  TickUseful
<1> SUFFICES ASSUME ~ TickUseful PROVE FALSE
  OBVIOUS
<1>0. /\ PendingDeliveries = {}
      /\ \A q \in Correct :
           /\ ~ (proposeTimer[q] # OFF /\ now < proposeTimer[q])
           /\ ~ (waitTimer[q] # OFF /\ now < waitTimer[q])
           /\ \A r \in Rounds : ~ (pc[q][r] = "on" /\ now < pcDeadline[q][r])
  BY DEF TickUseful
<1>1. \A q \in Correct : rcvd[q] = sent
  <2>1. SUFFICES ASSUME NEW q \in Correct, NEW m \in sent PROVE m \in rcvd[q]
    BY TypeFacts
  <2>2. <<q, m>> \in Correct \X sent
    OBVIOUS
  <2>3. QED
    BY <1>0, <2>2 DEF PendingDeliveries
<1>2. \A q \in Correct : proposeTimer[q] = OFF
  <2>1. SUFFICES ASSUME NEW q \in Correct, proposeTimer[q] # OFF PROVE FALSE
    OBVIOUS
  <2>2. now >= proposeTimer[q]
    BY <1>0, <2>1, TypeFacts
  <2>3. CanCompute(q)
    BY <2>1, <2>2 DEF CanCompute
  <2>4. QED
    BY <2>3
<1>3. \A q \in Correct, r \in Rounds : pc[q][r] # "on"
  <2>1. SUFFICES ASSUME NEW q \in Correct, NEW r \in Rounds, pc[q][r] = "on" PROVE FALSE
    OBVIOUS
  <2>2. now >= pcDeadline[q][r]
    BY <1>0, <2>1, TypeFacts
  <2>3. CanCompute(q)
    BY <2>1, <2>2 DEF CanCompute
  <2>4. QED
    BY <2>3
<1>4. \A q \in Correct : now >= waitTimer[q]
  BY <1>0, TypeFacts
<1>5. \A q \in Correct, r \in Rounds : r >= round[q] => ~ LargeAnyAmong(sent, r)
  <2>1. SUFFICES ASSUME NEW q \in Correct, NEW r \in Rounds, r >= round[q],
                        LargeAnyAmong(sent, r)
                 PROVE  FALSE
    OBVIOUS
  <2>2. LargeAnyAmong(PrecommitsAmong(rcvd[q], r), r)
    BY <1>1, <2>1, PrecommitsAmongSenders
  <2>3. pc[q][r] \in {"off", "on", "done"}
    BY TypeFacts DEF PcStates
  <2>4. CASE pc[q][r] = "off"
    <3>1. CanCompute(q)
      BY <2>1, <2>2, <2>4 DEF CanCompute
    <3>2. QED
      BY <3>1
  <2>5. CASE pc[q][r] = "on"
    BY <1>3, <2>5
  <2>6. CASE pc[q][r] = "done"
    <3>1. round[q] > r
      BY <2>6, TypeFacts DEF TermInv, PcDoneLeft, NoDecision
    <3>2. QED
      BY <2>1, <3>1, TypeFacts DEF Rounds
  <2>7. QED
    BY <2>3, <2>4, <2>5, <2>6
<1>6. \A q \in Correct : round[q] > 0 => LargeAnyAmong(sent, round[q] - 1)
  <2>1. SUFFICES ASSUME NEW q \in Correct, round[q] > 0 PROVE LargeAnyAmong(sent, round[q] - 1)
    OBVIOUS
  <2>2. round[q] - 1 \in Rounds
    BY <2>1, TypeFacts DEF Rounds
  <2>3. pc[q][round[q] - 1] # "off"
    BY <2>1 DEF ClockInv, RoundEnteredByTimer
  <2>4. QED
    BY <1>1, <2>2, <2>3 DEF TermInv, ScheduledQuorum
<1>7. \A p, q \in Correct : round[q] >= round[p]
  <2>1. SUFFICES ASSUME NEW p \in Correct, NEW q \in Correct PROVE round[q] >= round[p]
    OBVIOUS
  <2>2. CASE round[p] = 0
    BY <2>2, TypeFacts DEF Rounds
  <2>3. CASE round[p] > 0
    <3>1. LargeAnyAmong(sent, round[p] - 1) /\ round[p] - 1 \in Rounds
      BY <1>6, <2>3, TypeFacts DEF Rounds
    <3>2. ~ (round[p] - 1 >= round[q])
      BY <1>5, <3>1
    <3>3. QED
      BY <3>2, TypeFacts DEF Rounds
  <2>4. QED
    BY <2>2, <2>3, TypeFacts DEF Rounds
<1>8. PICK p0 \in Correct : TRUE
  BY CorrectNonEmpty
<1> DEFINE R == round[p0]
<1>9. \A q \in Correct : round[q] = R
  <2>1. SUFFICES ASSUME NEW q \in Correct PROVE round[q] = R
    OBVIOUS
  <2>2. round[q] >= round[p0] /\ round[p0] >= round[q]
    BY <1>7
  <2>3. round[q] \in Nat /\ round[p0] \in Nat
    BY TypeFacts DEF Rounds
  <2>4. QED
    BY <2>2, <2>3
<1>10. \A q \in Correct : step[q] = "precommit"
  <2>1. SUFFICES ASSUME NEW q \in Correct, step[q] # "precommit" PROVE FALSE
    OBVIOUS
  <2>2. step[q] = "propose"
    BY <2>1, TypeFacts DEF Steps
  <2>3. CASE Proposer[R] # q
    BY <1>2, <1>9, <2>2, <2>3 DEF ClockInv, ProposeStepTimer
  <2>4. CASE Proposer[R] = q
    <3>1. ProposedAmong(rcvd[q], q, R)
      <4>1. SUFFICES ASSUME ~ ProposedAmong(rcvd[q], q, round[q]) PROVE FALSE
        BY <1>9
      <4>2. CanCompute(q)
        BY <1>4, <1>9, <2>4, <4>1 DEF CanCompute
      <4>3. QED
        BY <4>2
    <3>2. PICK m \in rcvd[q] : m.type = "PROPOSAL" /\ m.sender = q /\ m.round = R
      BY <3>1 DEF ProposedAmong
    <3>3. /\ m \in sent
          /\ m.vr \in Rounds \cup {-1}
          /\ m.value \in Values
      BY <3>2 DEF TermInv, RcvdInSent, SentFieldTypes
    <3>4. m \in ProposalsFromProposerAmong(rcvd[q], round[q])
      BY <1>9, <2>4, <3>2 DEF ProposalsFromProposerAmong
    <3>5. CASE m.vr = -1
      <4>1. CanCompute(q)
        BY <2>2, <3>4, <3>5 DEF CanCompute
      <4>2. QED
        BY <4>1
    <3>6. CASE m.vr \in Rounds
      <4>1. SmallAmong(rcvd[q], m.vr, m.value)
        BY <3>2, <3>3, <3>6 DEF ClockInv, ProposalBacked, Rounds
      <4>2. CASE m.vr < R
        <5>1. CanCompute(q)
          BY <1>9, <2>2, <3>4, <3>6, <4>1, <4>2 DEF CanCompute, Rounds
        <5>2. QED
          BY <5>1
      <4>3. CASE m.vr >= R
        <5>1. \A y \in rcvd[q] : y.sender \in Processes
          BY DEF TermInv, RcvdInSent, SentSenders
        <5>2. PICK mc \in rcvd[q] : /\ mc.type = "PRECOMMIT" /\ mc.round = m.vr
                                    /\ mc.value = m.value /\ mc.sender \in Correct
          BY <4>1, <5>1, SmallAmongCorrect
        <5>3. mc \in sent /\ mc.round <= round[mc.sender]
          BY <5>2 DEF TermInv, RcvdInSent, CorrectPrecommitRound
        <5>4. m.vr = R
          BY <1>9, <3>6, <4>3, <5>2, <5>3, TypeFacts DEF Rounds
        <5>5. mc.value # nil
          BY <3>3, <5>2, NilNotAValue
        <5>6. PICK mp \in ProposalsFromProposerAmong(sent, mc.round) :
                mp.value = mc.value /\ mp.vr < mc.round
          BY <5>3, <5>2, <5>5 DEF ClockInv, PrecommitHasProposal
        <5>7. /\ mp \in sent /\ mp.type = "PROPOSAL" /\ mp.round = R
              /\ mp.sender = q
          BY <2>4, <5>2, <5>4, <5>6 DEF ProposalsFromProposerAmong
        <5>8. mp = m
          BY <3>2, <3>3, <5>7 DEF ClockInv, ProposalUnique
        <5>9. QED
          BY <5>2, <5>4, <5>6, <5>8, TypeFacts DEF Rounds
      <4>4. QED
        BY <3>6, <4>2, <4>3, TypeFacts DEF Rounds
    <3>7. QED
      BY <3>3, <3>5, <3>6
  <2>5. QED
    BY <2>3, <2>4
<1>11. Correct \subseteq AnySendersAmong(sent, R)
  <2>1. SUFFICES ASSUME NEW q \in Correct PROVE q \in AnySendersAmong(sent, R)
    OBVIOUS
  <2>2. PICK m \in sent : m.type = "PRECOMMIT" /\ m.sender = q /\ m.round = round[q]
    BY <1>10 DEF TermInv, PrecommitStepSent
  <2>3. QED
    BY <1>9, <2>2 DEF AnySendersAmong
<1>12. LargeAnyAmong(sent, R)
  <2>1. AnySendersAmong(sent, R) \in SUBSET Processes
    BY AmongProcesses DEF TermInv, SentSenders
  <2>2. /\ IsFiniteSet(AnySendersAmong(sent, R))
        /\ Cardinality(AnySendersAmong(sent, R)) \in Nat
    BY <2>1, SubsetOfProcesses
  <2>3. Cardinality(Correct) <= Cardinality(AnySendersAmong(sent, R))
    BY <1>11, <2>2, FS_Subset
  <2>4. QED
    BY <2>2, <2>3, CorrectNonEmpty, ProcessesFacts DEF LargeAnyAmong
<1>13. QED
  <2>1. R \in Rounds /\ R >= round[p0]
    BY TypeFacts DEF Rounds
  <2>2. ~ LargeAnyAmong(sent, R)
    BY <1>5, <2>1
  <2>3. QED
    BY <1>12, <2>2

\* If no correct process decided or can compute, and each old message and
\* each correct message is delivered, then Tick is enabled.
LEMMA TickEnabled ==
  ASSUME TermInv, ClockInv, NoDecision, NEW c \in Nat, now = c,
         \A p \in Correct : ~ CanCompute(p), UndelNow(c) = {}
  PROVE  ENABLED <<Tick>>_tvars
<1>1. TickUseful
  BY QuiescentUseful
<1>2. \A pm \in PendingDeliveries : now < DeliveryDeadline(pm[2])
  <2>1. SUFFICES ASSUME NEW q \in Correct, NEW m \in sent, m \notin rcvd[q]
                 PROVE  now < DeliveryDeadline(m)
    BY DEF PendingDeliveries
  <2>2. ~ (sentTime[m] < c)
    BY <2>1 DEF UndelNow, Undelivered
  <2>3. sentTime[m] = c
    BY <2>2, TypeFacts DEF TermInv, SentTimeBounded
  <2>4. QED
    BY <2>3, TypeFacts, TimeFacts DEF DeliveryDeadline
<1>3. now + 1 # now
  BY TypeFacts
<1>4. QED
  BY <1>1, <1>2, <1>3, ExpandENABLED DEF Tick, tvars

LEMMA DeliverEnabled ==
  ASSUME TermInv, NEW c, NEW q \in Correct, q \in UndelNow(c)
  PROVE  ENABLED <<Deliver(q)>>_tvars
<1>1. PICK m \in sent : m \notin rcvd[q]
  BY DEF UndelNow, Undelivered
<1>2. m \in Available(q)
  BY <1>1, TypeFacts DEF Available, TermInv, SentTimeBounded
<1>3. [rcvd EXCEPT ![q] = @ \cup Available(q)] # rcvd
  BY <1>1, <1>2, TypeFacts
<1>4. QED
  BY <1>2, <1>3, ExpandENABLED DEF Deliver, tvars


(***************************************************************************)
(* 5. The guards                                                           *)
(*                                                                         *)
(* Each guard is one disjunct of CanCompute, with its existential witness  *)
(* as a parameter.                                                         *)
(***************************************************************************)

GPropose(p) ==
  /\ ~ ProposedAmong(rcvd[p], p, round[p])
  /\ Proposer[round[p]] = p
  /\ \/ round[p] = 0
     \/ valid[p].round >= round[p] - 1
     \/ now >= waitTimer[p]

GWait(p) ==
  /\ Proposer[round[p]] = p
  /\ round[p] > 0
  /\ ~ ProposedAmong(rcvd[p], p, round[p])
  /\ now < waitTimer[p]
  /\ valid[p].round < round[p] - 1
  /\ \E r \in Rounds : \E v \in Values :
       r < round[p] /\ r > valid[p].round /\ SmallAmong(rcvd[p], r, v)

GFresh(p) ==
  /\ step[p] = "propose"
  /\ \E m \in ProposalsFromProposerAmong(rcvd[p], round[p]) : m.vr = -1

GRe(p) ==
  /\ step[p] = "propose"
  /\ \E m \in ProposalsFromProposerAmong(rcvd[p], round[p]) :
       /\ 0 <= m.vr /\ m.vr < round[p]
       /\ SmallAmong(rcvd[p], m.vr, m.value)

GObs(p) ==
  /\ round[p] > valid[p].round
  /\ \E v \in Values : SmallAmong(rcvd[p], round[p], v)

GQuorum(p, r) ==
  /\ pc[p][r] = "off"
  /\ r >= round[p]
  /\ LargeAnyAmong(PrecommitsAmong(rcvd[p], r), r)

GDecision(p, v) ==
  /\ decision[p] # v
  /\ \E r \in Rounds :
       \E m \in ProposalsFromProposerAmong(rcvd[p], r) :
         m.value = v /\ m.vr = -1
  /\ \E rp \in Rounds : LargeAmong(rcvd[p], rp, v)

GTimeoutPropose(p) ==
  /\ proposeTimer[p] # OFF
  /\ now >= proposeTimer[p]

GTimeoutPrecommit(p, r) ==
  /\ pc[p][r] = "on"
  /\ now >= pcDeadline[p][r]

LEMMA CanComputeSplit ==
  ASSUME NEW p
  PROVE  CanCompute(p) <=>
           \/ GPropose(p) \/ GWait(p) \/ GFresh(p) \/ GRe(p) \/ GObs(p)
           \/ \E r \in Rounds : GQuorum(p, r)
           \/ \E v \in Values : GDecision(p, v)
           \/ GTimeoutPropose(p)
           \/ \E r \in Rounds : GTimeoutPrecommit(p, r)
BY DEF CanCompute, GPropose, GWait, GFresh, GRe, GObs, GQuorum, GDecision,
       GTimeoutPropose, GTimeoutPrecommit

(***************************************************************************)
(* Each guard enables its fair action                                      *)
(***************************************************************************)

LEMMA EnabledTPropose ==
  ASSUME TermInv, NEW p \in Correct, GPropose(p)
  PROVE  ENABLED <<TPropose(p)>>_tvars
<1>1. PICK v \in IF valid[p].value = nil THEN getValue ELSE {valid[p].value} : TRUE
  <2>1. CASE valid[p].value = nil
    BY <2>1, ValidNonEmpty DEF getValue
  <2>2. CASE valid[p].value # nil
    BY <2>2
  <2>3. QED
    BY <2>1, <2>2
<1> DEFINE M == Proposal(p, round[p], v, valid[p].round)
<1>2. M.type = "PROPOSAL" /\ M.sender = p /\ M.round = round[p]
  BY MsgFields
<1>3. M \notin sent
  BY <1>2 DEF GPropose, ProposedAmong, TermInv, OwnSentRcvd
<1>4. sent \cup {M} # sent
  BY <1>3
<1>5. QED
  BY <1>1, <1>4, ExpandENABLED DEF TPropose, GPropose, TBroadcast, tvars

LEMMA EnabledTWaitForValidStep ==
  ASSUME TermInv, NEW p \in Correct, GWait(p)
  PROVE  ENABLED <<TWaitForValidStep(p)>>_tvars
<1>1. PICK r \in Rounds, v \in Values :
        r < round[p] /\ r > valid[p].round /\ SmallAmong(rcvd[p], r, v)
  BY DEF GWait
<1>2. [valid EXCEPT ![p] = [round |-> r, value |-> v]] # valid
  BY <1>1, TypeFacts
<1>3. QED
  BY <1>1, <1>2, ExpandENABLED DEF TWaitForValidStep, GWait, tvars

\* TFreshProposal and TReProposal choose a proposal m. FreshAt and ReAt are
\* the same steps for a fixed m, with no IF on the primed variables. tlapm
\* expands ENABLED of these steps, and the lemmas below then give ENABLED of
\* the fair action.
FreshVal(p, m) ==
  IF Validate(m.value) /\ (valid[p].round = -1 \/ valid[p].value = m.value)
  THEN m.value ELSE nil

FreshAt(p, m) ==
  /\ step[p] = "propose"
  /\ m.vr = -1
  /\ TBroadcast(p, Precommit(p, round[p], FreshVal(p, m)))
  /\ step' = [step EXCEPT ![p] = "precommit"]
  /\ UNCHANGED <<round, valid, decision, pc,
                 now, proposeTimer, waitTimer, pcDeadline, enteredAt>>

ReVal(p, m) ==
  IF valid[p].round <= m.vr \/ valid[p].value = m.value THEN m.value ELSE nil

ReValid(p, m) ==
  IF valid[p].round <= m.vr
  THEN [valid EXCEPT ![p] = [round |-> m.vr, value |-> m.value]]
  ELSE valid

ReAt(p, m) ==
  /\ step[p] = "propose"
  /\ 0 <= m.vr /\ m.vr < round[p]
  /\ SmallAmong(rcvd[p], m.vr, m.value)
  /\ valid' = ReValid(p, m)
  /\ TBroadcast(p, Precommit(p, round[p], ReVal(p, m)))
  /\ step' = [step EXCEPT ![p] = "precommit"]
  /\ UNCHANGED <<round, decision, pc,
                 now, proposeTimer, waitTimer, pcDeadline, enteredAt>>

LEMMA EnabledTFreshProposal ==
  ASSUME TermInv, NEW p \in Correct, GFresh(p)
  PROVE  ENABLED <<TFreshProposal(p)>>_tvars
<1>1. PICK m \in ProposalsFromProposerAmong(rcvd[p], round[p]) : m.vr = -1
  BY DEF GFresh
<1>2. ENABLED <<FreshAt(p, m)>>_tvars
  <2>1. [step EXCEPT ![p] = "precommit"] # step
    BY TypeFacts DEF GFresh
  <2>2. QED
    BY <1>1, <2>1, ExpandENABLED DEF FreshAt, GFresh, TBroadcast, tvars
<1>3. <<TFreshProposal(p)>>_tvars <=> (<<FreshAt(p, m)>>_tvars \/ <<TFreshProposal(p)>>_tvars)
  <2>1. FreshAt(p, m) => TFreshProposal(p)
    BY <1>1 DEF FreshAt, TFreshProposal, FreshVal
  <2>2. QED
    BY <2>1
<1>4. ENABLED <<TFreshProposal(p)>>_tvars <=>
        ENABLED (<<FreshAt(p, m)>>_tvars \/ <<TFreshProposal(p)>>_tvars)
  BY <1>3, ENABLEDaxioms
<1>5. ENABLED (<<FreshAt(p, m)>>_tvars \/ <<TFreshProposal(p)>>_tvars)
  BY <1>2, AutoUSE, ExpandENABLED
<1>6. QED
  BY <1>4, <1>5

LEMMA EnabledTReProposal ==
  ASSUME TermInv, NEW p \in Correct, GRe(p)
  PROVE  ENABLED <<TReProposal(p)>>_tvars
<1>1. PICK m \in ProposalsFromProposerAmong(rcvd[p], round[p]) :
        /\ 0 <= m.vr /\ m.vr < round[p]
        /\ SmallAmong(rcvd[p], m.vr, m.value)
  BY DEF GRe
<1>2. ENABLED <<ReAt(p, m)>>_tvars
  <2>1. [step EXCEPT ![p] = "precommit"] # step
    BY TypeFacts DEF GRe
  <2>2. QED
    BY <1>1, <2>1, ExpandENABLED DEF ReAt, GRe, TBroadcast, tvars
<1>3. <<TReProposal(p)>>_tvars <=> (<<ReAt(p, m)>>_tvars \/ <<TReProposal(p)>>_tvars)
  <2>1. ReAt(p, m) => TReProposal(p)
    <3>1. CASE valid[p].round <= m.vr
      BY <1>1, <3>1 DEF ReAt, TReProposal, ReVal, ReValid
    <3>2. CASE ~ (valid[p].round <= m.vr) /\ valid[p].value = m.value
      BY <1>1, <3>2 DEF ReAt, TReProposal, ReVal, ReValid
    <3>3. CASE ~ (valid[p].round <= m.vr) /\ valid[p].value # m.value
      BY <1>1, <3>3 DEF ReAt, TReProposal, ReVal, ReValid
    <3>4. QED
      BY <3>1, <3>2, <3>3
  <2>2. QED
    BY <2>1
<1>4. ENABLED <<TReProposal(p)>>_tvars <=>
        ENABLED (<<ReAt(p, m)>>_tvars \/ <<TReProposal(p)>>_tvars)
  BY <1>3, ENABLEDaxioms
<1>5. ENABLED (<<ReAt(p, m)>>_tvars \/ <<TReProposal(p)>>_tvars)
  BY <1>2, AutoUSE, ExpandENABLED
<1>6. QED
  BY <1>4, <1>5

LEMMA EnabledTObservation ==
  ASSUME TermInv, NEW p \in Correct, GObs(p)
  PROVE  ENABLED <<TObservation(p)>>_tvars
<1>1. PICK v \in Values : SmallAmong(rcvd[p], round[p], v)
  BY DEF GObs
<1>2. [valid EXCEPT ![p] = [round |-> round[p], value |-> v]] # valid
  BY TypeFacts DEF GObs
<1>3. QED
  BY <1>1, <1>2, ExpandENABLED DEF TObservation, GObs, tvars

LEMMA EnabledTQuorumAny ==
  ASSUME TermInv, NEW p \in Correct, NEW r \in Rounds, GQuorum(p, r)
  PROVE  ENABLED <<TQuorumAny(p, r)>>_tvars
<1>1. [pc EXCEPT ![p][r] = "on"] # pc
  BY TypeFacts DEF GQuorum
<1>2. CASE /\ r > valid[p].round
           /\ \E v \in Values : SmallAmong(PrecommitsAmong(rcvd[p], r), r, v)
  <2>1. PICK v \in Values : SmallAmong(PrecommitsAmong(rcvd[p], r), r, v)
    BY <1>2
  <2>2. QED
    BY <1>1, <1>2, <2>1, ExpandENABLED DEF TQuorumAny, GQuorum, tvars
<1>3. CASE ~ (/\ r > valid[p].round
              /\ \E v \in Values : SmallAmong(PrecommitsAmong(rcvd[p], r), r, v))
  BY <1>1, <1>3, ExpandENABLED DEF TQuorumAny, GQuorum, tvars
<1>4. QED
  BY <1>2, <1>3

LEMMA EnabledTDecision ==
  ASSUME TermInv, NEW p \in Correct, NEW v \in Values, GDecision(p, v)
  PROVE  ENABLED <<TDecision(p, v)>>_tvars
<1>1. [decision EXCEPT ![p] = v] # decision
  BY TypeFacts DEF GDecision
<1>2. QED
  BY <1>1, ExpandENABLED DEF TDecision, GDecision, tvars

LEMMA EnabledTOnTimeoutPropose ==
  ASSUME TermInv, NEW p \in Correct, GTimeoutPropose(p)
  PROVE  ENABLED <<TOnTimeoutPropose(p)>>_tvars
<1>1. [proposeTimer EXCEPT ![p] = OFF] # proposeTimer
  BY TypeFacts DEF GTimeoutPropose
<1>2. CASE step[p] = "propose"
  BY <1>1, <1>2, ExpandENABLED DEF TOnTimeoutPropose, GTimeoutPropose, TBroadcast, tvars
<1>3. CASE step[p] # "propose"
  BY <1>1, <1>3, ExpandENABLED DEF TOnTimeoutPropose, GTimeoutPropose, TBroadcast, tvars
<1>4. QED
  BY <1>2, <1>3

LEMMA EnabledTOnTimeoutPrecommit ==
  ASSUME TermInv, NEW p \in Correct, NEW r \in Rounds, GTimeoutPrecommit(p, r)
  PROVE  ENABLED <<TOnTimeoutPrecommit(p, r)>>_tvars
<1>1. [pc EXCEPT ![p][r] = "done"] # pc
  BY TypeFacts DEF GTimeoutPrecommit
<1>2. CASE r >= round[p] /\ decision[p] = nil /\ Proposer[r + 1] = p
  BY <1>1, <1>2, ExpandENABLED DEF TOnTimeoutPrecommit, GTimeoutPrecommit, TStartRound, tvars
<1>3. CASE r >= round[p] /\ decision[p] = nil /\ Proposer[r + 1] # p
  BY <1>1, <1>3, ExpandENABLED DEF TOnTimeoutPrecommit, GTimeoutPrecommit, TStartRound, tvars
<1>4. CASE ~ (r >= round[p] /\ decision[p] = nil)
  BY <1>1, <1>4, ExpandENABLED DEF TOnTimeoutPrecommit, GTimeoutPrecommit, TStartRound, tvars
<1>5. QED
  BY <1>2, <1>3, <1>4

(***************************************************************************)
(* Deliver and TFaultyStep keep each guard TRUE                            *)
(***************************************************************************)

\* The facts that the stability lemmas use. A stuttering step also has them.
LEMMA NetMono ==
  ASSUME TermInv, NetStep \/ UNCHANGED tvars
  PROVE  /\ UNCHANGED <<round, step, valid, decision, pc,
                        now, proposeTimer, waitTimer, pcDeadline, enteredAt>>
         /\ \A q \in Correct : \A x \in rcvd'[q] : x \in rcvd[q] \/ x.sender # q
         /\ \A q \in Correct : rcvd[q] \subseteq rcvd'[q]
         /\ GrowOK
<1>1. CASE NetStep
  <2>1. /\ UNCHANGED <<round, step, valid, decision, pc,
                       now, proposeTimer, waitTimer, pcDeadline, enteredAt>>
        /\ MsgGrow
        /\ \A q \in Correct : \A x \in rcvd'[q] : x \in rcvd[q] \/ x.sender # q
    BY <1>1, NetFrame
  <2>2. GrowOK
    BY <2>1, GrowFacts
  <2>3. QED
    BY <2>1, <2>2 DEF MsgGrow
<1>2. CASE UNCHANGED tvars
  <2>1. MsgGrow
    BY <1>2, NoMsgGrow DEF tvars
  <2>2. GrowOK
    BY <2>1, GrowFacts
  <2>3. QED
    BY <1>2, <2>2 DEF tvars
<1>3. QED
  BY <1>1, <1>2

\* A guard keeps its value when the local state is the same and each rcvd
\* only grows. This lemma gives the proposal sets and the quorums.
LEMMA RcvdGrowFacts ==
  ASSUME TermInv, NEW p \in Correct, rcvd[p] \subseteq rcvd'[p], GrowOK
  PROVE  /\ \A r : ProposalsFromProposerAmong(rcvd[p], r)
                     \subseteq ProposalsFromProposerAmong(rcvd'[p], r)
         /\ \A r, v : SmallAmong(rcvd[p], r, v) => SmallAmong(rcvd'[p], r, v)
         /\ \A r, v : LargeAmong(rcvd[p], r, v) => LargeAmong(rcvd'[p], r, v)
         /\ \A r : LargeAnyAmong(PrecommitsAmong(rcvd[p], r), r) =>
                     LargeAnyAmong(PrecommitsAmong(rcvd'[p], r), r)
<1>1. \A r : ProposalsFromProposerAmong(rcvd[p], r)
               \subseteq ProposalsFromProposerAmong(rcvd'[p], r)
  BY FreshMono
<1>2. \A r : LargeAnyAmong(PrecommitsAmong(rcvd[p], r), r) =>
               LargeAnyAmong(PrecommitsAmong(rcvd'[p], r), r)
  <2>1. SUFFICES ASSUME NEW r, LargeAnyAmong(PrecommitsAmong(rcvd[p], r), r)
                 PROVE  LargeAnyAmong(PrecommitsAmong(rcvd'[p], r), r)
    OBVIOUS
  <2>2. LargeAnyAmong(rcvd[p], r)
    BY <2>1, PrecommitsAmongSenders
  <2>3. LargeAnyAmong(rcvd'[p], r)
    BY <2>2 DEF GrowOK
  <2>4. QED
    BY <2>3, PrecommitsAmongSenders
<1>3. QED
  BY <1>1, <1>2 DEF GrowOK

\* L5: a step that is not a step of p adds no proposal of p to rcvd[p].
LEMMA NotProposedStable ==
  ASSUME NEW p \in Correct, NEW r, ~ ProposedAmong(rcvd[p], p, r),
         \A x \in rcvd'[p] : x \in rcvd[p] \/ x.sender # p
  PROVE  ~ ProposedAmong(rcvd'[p], p, r)
BY DEF ProposedAmong

LEMMA StableGPropose ==
  ASSUME TermInv, NEW p \in Correct, GPropose(p), NetStep \/ UNCHANGED tvars
  PROVE  GPropose(p)'
<1>1. ~ ProposedAmong(rcvd'[p], p, round[p])
  BY NetMono, NotProposedStable DEF GPropose
<1>2. QED
  BY <1>1, NetMono DEF GPropose

LEMMA StableGWait ==
  ASSUME TermInv, NEW p \in Correct, GWait(p), NetStep \/ UNCHANGED tvars
  PROVE  GWait(p)'
<1>1. ~ ProposedAmong(rcvd'[p], p, round[p])
  BY NetMono, NotProposedStable DEF GWait
<1>2. \A r, v : SmallAmong(rcvd[p], r, v) => SmallAmong(rcvd'[p], r, v)
  BY NetMono, RcvdGrowFacts
<1>3. QED
  BY <1>1, <1>2, NetMono DEF GWait

LEMMA StableGFresh ==
  ASSUME TermInv, NEW p \in Correct, GFresh(p), NetStep \/ UNCHANGED tvars
  PROVE  GFresh(p)'
<1>1. \A r : ProposalsFromProposerAmong(rcvd[p], r)
               \subseteq ProposalsFromProposerAmong(rcvd'[p], r)
  BY NetMono, RcvdGrowFacts
<1>2. QED
  BY <1>1, NetMono DEF GFresh

LEMMA StableGRe ==
  ASSUME TermInv, NEW p \in Correct, GRe(p), NetStep \/ UNCHANGED tvars
  PROVE  GRe(p)'
<1>1. /\ \A r : ProposalsFromProposerAmong(rcvd[p], r)
                  \subseteq ProposalsFromProposerAmong(rcvd'[p], r)
      /\ \A r, v : SmallAmong(rcvd[p], r, v) => SmallAmong(rcvd'[p], r, v)
  BY NetMono, RcvdGrowFacts
<1>2. QED
  BY <1>1, NetMono DEF GRe

LEMMA StableGObs ==
  ASSUME TermInv, NEW p \in Correct, GObs(p), NetStep \/ UNCHANGED tvars
  PROVE  GObs(p)'
<1>1. \A r, v : SmallAmong(rcvd[p], r, v) => SmallAmong(rcvd'[p], r, v)
  BY NetMono, RcvdGrowFacts
<1>2. QED
  BY <1>1, NetMono DEF GObs

LEMMA StableGQuorum ==
  ASSUME TermInv, NEW p \in Correct, NEW r \in Rounds, GQuorum(p, r),
         NetStep \/ UNCHANGED tvars
  PROVE  GQuorum(p, r)'
<1>1. LargeAnyAmong(PrecommitsAmong(rcvd'[p], r), r)
  BY NetMono, RcvdGrowFacts DEF GQuorum
<1>2. QED
  BY <1>1, NetMono DEF GQuorum

LEMMA StableGDecision ==
  ASSUME TermInv, NEW p \in Correct, NEW v \in Values, GDecision(p, v),
         NetStep \/ UNCHANGED tvars
  PROVE  GDecision(p, v)'
<1>1. /\ \A r : ProposalsFromProposerAmong(rcvd[p], r)
                  \subseteq ProposalsFromProposerAmong(rcvd'[p], r)
      /\ \A r, w : LargeAmong(rcvd[p], r, w) => LargeAmong(rcvd'[p], r, w)
  BY NetMono, RcvdGrowFacts
<1>2. QED
  BY <1>1, NetMono DEF GDecision

LEMMA StableGTimeoutPropose ==
  ASSUME TermInv, NEW p \in Correct, GTimeoutPropose(p), NetStep \/ UNCHANGED tvars
  PROVE  GTimeoutPropose(p)'
BY NetMono DEF GTimeoutPropose

LEMMA StableGTimeoutPrecommit ==
  ASSUME TermInv, NEW p \in Correct, NEW r \in Rounds, GTimeoutPrecommit(p, r),
         NetStep \/ UNCHANGED tvars
  PROVE  GTimeoutPrecommit(p, r)'
BY NetMono DEF GTimeoutPrecommit

=============================================================================
