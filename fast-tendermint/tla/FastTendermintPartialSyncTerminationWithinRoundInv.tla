----- MODULE FastTendermintPartialSyncTerminationWithinRoundInv ------
(***************************************************************************)
(* The invariants of one good round, under []NoDecision.                   *)
(*                                                                         *)
(* The main theorem is WithinRoundBox, at the end of this module:          *)
(*   ASSUME TSpec, []NoDecision PROVE [](RCore /\ WithinRoundInv)          *)
(*                                                                         *)
(* The definitions and the reasons are in                                  *)
(* FastTendermintPartialSyncInvWithinRound.tla. The frame lemmas           *)
(* and the state facts are in                                              *)
(* FastTendermintPartialSyncTerminationWithinRoundFrame.                   *)
(*                                                                         *)
(* Each step lemma proves one conjunct in the next state. It uses the      *)
(* conjuncts in the current state, RCore in both states, and the state     *)
(* facts of FastTendermintPartialSyncTerminationWithinRoundFrame in        *)
(* the current state. tlapm cannot apply a state lemma to the next state,  *)
(* so no step lemma needs a conjunct in the next state.                    *)
(*                                                                         *)
(* NO PROOF HERE UNFOLDS Messages, Proposals OR Precommits.                *)
(***************************************************************************)
EXTENDS FastTendermintPartialSyncTerminationWithinRoundFrame

(***************************************************************************)
(* The bodies of the invariants for one round r                            *)
(*                                                                         *)
(* Each invariant of round r is                                            *)
(*   \A r \in Rounds : GoodRound(r) /\ EnteredIn(enteredAt, r) => ..At(r)  *)
(* The bodies are the bodies of the definitions module, with no change.    *)
(***************************************************************************)

EBAt(r) ==
  \A q \in Correct :
    enteredAt[q][r] # OFF => enteredAt[q][r] <= First(enteredAt, r) + Delta + 1

PBAt(r) ==
  ProposalsFromProposerAmong(sent, r) = {} =>
    now <= First(enteredAt, r) + Delta + 1 + TimeoutPrecommit(r)

WLFact(r) ==
  \/ valid[Proposer[r]].round >= r - 1
  \/ QuorumsBelow(sent, sentTime, First(enteredAt, r) + Delta + 1, r,
                  valid[Proposer[r]].round)

WLAt(r) ==
  round[Proposer[r]] = r /\ ProposalsFromProposerAmong(sent, r) = {} =>
    /\ waitTimer[Proposer[r]] # OFF
    /\ now >= waitTimer[Proposer[r]] => WLFact(r)

PFOne(r, mp) ==
  /\ First(enteredAt, r) <= sentTime[mp]
  /\ sentTime[mp] <= First(enteredAt, r) + Delta + 1 + TimeoutPrecommit(r)
  /\ mp.vr < r
  /\ mp.vr >= r - 1 \/ sentTime[mp] > First(enteredAt, r) + Delta + 1
  /\ QuorumsBelow(sent, sentTime, First(enteredAt, r) + Delta + 1, r, mp.vr)
  /\ mp.vr >= 0 =>
       SmallAmong(SentBy(rcvd[Proposer[r]], sentTime, sentTime[mp]), mp.vr, mp.value)
  /\ mp.vr = -1 => Validate(mp.value)

VEPre(r, q) ==
  \/ round[q] < r
  \/ round[q] = r /\ step[q] = "propose" /\ q # Proposer[r]

VEOne(r, q) ==
  VEPre(r, q) /\ 0 <= valid[q].round /\ valid[q].round < r =>
    SmallAmong(SentBy(rcvd[q], sentTime, First(enteredAt, r) + Delta + 1),
               valid[q].round, valid[q].value)

VCPre(r, q) == round[q] < r \/ (round[q] = r /\ step[q] = "propose")

APDone(r, mp) ==
  \A q \in Correct : \E m \in sent :
    /\ m.type = "PRECOMMIT" /\ m.sender = q /\ m.round = r
    /\ sentTime[m] <= PrecommitDue(First(enteredAt, r), sentTime[mp])

\* The facts of the next state that the step lemmas use most.
NextFrame ==
  /\ now' = now
  /\ sent \subseteq sent'
  /\ \A m \in sent : sentTime'[m] = sentTime[m]
  /\ \A m \in sent' : m \notin sent => sentTime'[m] = now
  /\ \A q \in Correct : rcvd[q] \subseteq rcvd'[q]
  /\ \A q \in Correct : round'[q] >= round[q]
  /\ \A q \in Correct :
       round'[q] = round[q] /\ step'[q] = "propose" => step[q] = "propose"

(***************************************************************************)
(* Helper facts                                                            *)
(***************************************************************************)

LEMMA NextFrameStep ==
  ASSUME TermInv, [TNext]_tvars, ~ Tick
  PROVE  NextFrame
<1>1. RFrame
  BY FrameStep
<1>2. QED
  BY <1>1 DEF RFrame, RFrameQ, MsgGrow, NextFrame

\* `sent` grows in each step.
LEMMA SentGrows ==
  ASSUME TermInv, [TNext]_tvars
  PROVE  /\ sent \subseteq sent'
         /\ \A r : ProposalsFromProposerAmong(sent, r) \subseteq ProposalsFromProposerAmong(sent', r)
<1>1. sent \subseteq sent'
  <2>1. CASE Tick
    BY <2>1 DEF Tick
  <2>2. CASE ~ Tick
    BY <2>2, NextFrameStep DEF NextFrame
  <2>3. QED
    BY <2>1, <2>2
<1>2. QED
  BY <1>1, FreshMono

\* A quorum below r with more messages keeps its bound.
LEMMA QBMono ==
  ASSUME NEW S1, NEW S2, NEW st1, NEW st2, NEW t, NEW r, NEW x \in Int, NEW y \in Int,
         SentBy(S2, st2, t) \subseteq SentBy(S1, st1, t),
         \A m \in SentBy(S1, st1, t) : m.sender \in Processes,
         x <= y, QuorumsBelow(S1, st1, t, r, x)
  PROVE  QuorumsBelow(S2, st2, t, r, y)
<1>1. SUFFICES ASSUME NEW rr \in Rounds, NEW vv \in Values, rr < r,
                      SmallAmong(SentBy(S2, st2, t), rr, vv)
               PROVE  rr <= y
  BY DEF QuorumsBelow
<1> USE <1>1
<1>2. SmallAmong(SentBy(S1, st1, t), rr, vv)
  BY <1>1, AmongMono
<1>3. rr <= x
  BY <1>1, <1>2 DEF QuorumsBelow
<1>4. QED
  BY <1>3 DEF Rounds

\* The bound of QuorumsBelow when x is r - 1 or more.
LEMMA QBHigh ==
  ASSUME NEW S, NEW st, NEW t, NEW r \in Int, NEW x \in Int, x >= r - 1
  PROVE  QuorumsBelow(S, st, t, r, x)
BY DEF QuorumsBelow, Rounds

\* The correct proposer of round r has no proposal of round r in rcvd when
\* `sent` has none.
LEMMA NotProposed ==
  ASSUME TermInv, NEW r \in Rounds, NEW p \in Correct, Proposer[r] = p,
         ProposalsFromProposerAmong(sent, r) = {}
  PROVE  ~ ProposedAmong(rcvd[p], p, r)
BY DEF TermInv, RcvdInSent, ProposedAmong, ProposalsFromProposerAmong

\* A step that sends the proposal of round r: before it, `sent` has no
\* proposal of round r from the proposer.
LEMMA NewProposalFirst ==
  ASSUME TermInv, [TNext]_tvars, NEW r \in Rounds, Proposer[r] \in Correct,
         NEW mp \in ProposalsFromProposerAmong(sent', r), mp \notin sent
  PROVE  /\ TPropose(Proposer[r])
         /\ round[Proposer[r]] = r
         /\ mp.vr = valid[Proposer[r]].round
         /\ mp.value \in IF valid[Proposer[r]].value = nil
                         THEN getValue ELSE {valid[Proposer[r]].value}
         /\ sent' = sent \cup {mp}
         /\ ProposalsFromProposerAmong(sent, r) = {}
<1>1. /\ mp \in sent' /\ mp.type = "PROPOSAL" /\ mp.sender = Proposer[r] /\ mp.round = r
  BY DEF ProposalsFromProposerAmong
<1>2. /\ TPropose(Proposer[r])
      /\ mp.round = round[Proposer[r]]
      /\ mp.vr = valid[Proposer[r]].round
      /\ mp.value \in IF valid[Proposer[r]].value = nil
                      THEN getValue ELSE {valid[Proposer[r]].value}
      /\ sent' = sent \cup {mp}
  BY <1>1, NewProposal
<1>3. ProposalsFromProposerAmong(sent, r) = {}
  <2>1. SUFFICES ASSUME NEW m2 \in ProposalsFromProposerAmong(sent, r) PROVE FALSE
    OBVIOUS
  <2> USE <2>1
  <2>2. m2 \in rcvd[Proposer[r]]
    BY DEF TermInv, OwnSentRcvd, ProposalsFromProposerAmong
  <2>3. ProposedAmong(rcvd[Proposer[r]], Proposer[r], round[Proposer[r]])
    BY <1>1, <1>2, <2>2 DEF ProposedAmong, ProposalsFromProposerAmong
  <2>4. QED
    BY <1>2, <2>3 DEF TPropose
<1>4. QED
  BY <1>1, <1>2, <1>3

\* The timeout arithmetic of Lemma 6: the propose timer of round r expires
\* after PrecommitDue(F, tp), and PrecommitDue(F, tp) is before tp + Tc.
LEMMA DueArith ==
  ASSUME NEW r \in Rounds, GoodRound(r), NEW F \in Nat, NEW tp \in Nat,
         F <= tp, tp <= F + Delta + 1 + TimeoutPrecommit(r)
  PROVE  /\ PrecommitDue(F, tp) \in Nat
         /\ PrecommitDue(F, tp) >= tp + Delta
         /\ PrecommitDue(F, tp) >= F + Delta + 2
         /\ PrecommitDue(F, tp) < F + TimeoutPropose(r)
         /\ PrecommitDue(F, tp) < tp + TimeoutPrecommit(r)
         /\ PrecommitDue(F, tp) + Delta <= F + DecisionBound(r)
<1>1. /\ Delta \in Nat /\ Delta >= 1
      /\ TimeoutPrecommit(r) \in Nat /\ TimeoutPropose(r) \in Nat
      /\ TimeoutPrecommit(r) >= 2 * Delta + 2
      /\ TimeoutPropose(r) >= TimeoutPrecommit(r) + 2 * Delta + 2
  BY GoodRoundFacts
<1>2. QED
  BY <1>1 DEF PrecommitDue, MaxOf, DecisionBound

\* The first entry into round r in the next state.
LEMMA FirstNext ==
  ASSUME TermInv, TermInv', [TNext]_tvars, NEW r \in Rounds, EnteredIn(enteredAt', r)
  PROVE  /\ First(enteredAt', r) \in Nat
         /\ EnteredIn(enteredAt, r) => First(enteredAt', r) = First(enteredAt, r)
         /\ ~ EnteredIn(enteredAt, r) => First(enteredAt', r) = now /\ ~ Tick
<1>1. CASE EnteredIn(enteredAt, r)
  BY <1>1, FirstStable, FirstFacts
<1>2. CASE ~ EnteredIn(enteredAt, r)
  BY <1>2, FirstNew, TypeFacts
<1>3. QED
  BY <1>1, <1>2

(***************************************************************************)
(* The induction step of each conjunct                                     *)
(***************************************************************************)

LEMMA InitWithinRound ==
  ASSUME TInit PROVE WithinRoundInv
<1>1. /\ sent = {}
      /\ enteredAt = [q \in Correct |-> [r \in Rounds |-> IF r = 0 THEN 0 ELSE OFF]]
  BY DEF TInit, InitAsync, Init
<1>2. \A r \in Rounds : GoodRound(r) => ~ EnteredIn(enteredAt, r)
  <2>1. SUFFICES ASSUME NEW r \in Rounds, GoodRound(r) PROVE ~ EnteredIn(enteredAt, r)
    OBVIOUS
  <2> USE <2>1
  <2>2. r > 0
    BY GoodRoundFacts
  <2>3. QED
    BY <1>1, <2>2 DEF EnteredIn
<1>3. EntryDeadline
  BY <1>1 DEF EntryDeadline
<1>4. PrecommitFreshEarly
  BY <1>1 DEF PrecommitFreshEarly
<1>5. QED
  BY <1>2, <1>3, <1>4
  DEF WithinRoundInv, EntryBound, ProposeBy, WaitLearned, ProposalFacts, ValidEarly,
      ValidCompatible, OnlyProposalValue, AllPrecommitBy, DecideBy

LEMMA EntryDeadlineStep ==
  ASSUME TermInv, TermInv', EntryDeadline, [TNext]_tvars
  PROVE  EntryDeadline'
<1>1. SUFFICES ASSUME NEW q \in Correct, NEW s \in Rounds, s > 0, enteredAt'[q][s] # OFF
               PROVE  pc'[q][s - 1] # "off" /\ pcDeadline'[q][s - 1] <= enteredAt'[q][s]
  BY DEF EntryDeadline
<1> USE <1>1
<1>2. s - 1 \in Rounds /\ round[q] \in Nat
  BY TypeFacts DEF Rounds
<1>3. CASE Tick
  BY <1>3 DEF Tick, EntryDeadline
<1>4. CASE ~ Tick
  <2>1. QFrame(q)
    BY <1>4, QFrameStep
  <2>2. CASE enteredAt'[q][s] = enteredAt[q][s]
    <3>1. pc[q][s - 1] # "off" /\ pcDeadline[q][s - 1] <= enteredAt[q][s]
      BY <2>2 DEF EntryDeadline
    <3>2. QED
      BY <1>2, <2>1, <2>2, <3>1 DEF QFrame
  <2>3. CASE enteredAt'[q][s] # enteredAt[q][s]
    <3>1. enteredAt'[q][s] = now /\ round'[q] = s /\ round[q] < s
      BY <2>1, <2>3 DEF QFrame
    <3>2. PICK s0 \in Rounds : /\ round'[q] = s0 + 1 /\ s0 >= round[q]
                               /\ pc[q][s0] = "on" /\ now >= pcDeadline[q][s0]
      BY <1>2, <2>1, <3>1 DEF QFrame
    <3>3. s0 = s - 1
      BY <3>1, <3>2 DEF Rounds
    <3>4. pc'[q][s0] # "off" /\ pcDeadline'[q][s0] = pcDeadline[q][s0]
      BY <2>1, <3>2 DEF QFrame
    <3>5. QED
      BY <3>1, <3>2, <3>3, <3>4
  <2>4. QED
    BY <2>2, <2>3
<1>5. QED
  BY <1>3, <1>4

LEMMA PrecommitFreshEarlyStep ==
  ASSUME TermInv, TermInv', PrecommitFreshEarly, [TNext]_tvars
  PROVE  PrecommitFreshEarly'
<1>1. SUFFICES ASSUME NEW m \in sent', m.type = "PRECOMMIT", m.sender \in Correct,
                      m.value # nil
               PROVE  \E rr \in Rounds : \E mf \in ProposalsFromProposerAmong(sent', rr) :
                        /\ mf.value = m.value
                        /\ mf.vr = -1
                        /\ sentTime'[mf] <= sentTime'[m]
  BY DEF PrecommitFreshEarly
<1> USE <1>1
<1>2. CASE Tick
  BY <1>2 DEF Tick, PrecommitFreshEarly
<1>3. CASE ~ Tick
  <2>0. NextFrame
    BY <1>3, NextFrameStep
  <2>1. CASE m \in sent
    <3>1. PICK rr \in Rounds :
            \E mf \in ProposalsFromProposerAmong(sent, rr) :
              mf.value = m.value /\ mf.vr = -1 /\ sentTime[mf] <= sentTime[m]
      BY <2>1 DEF PrecommitFreshEarly
    <3>2. PICK mf \in ProposalsFromProposerAmong(sent, rr) :
            mf.value = m.value /\ mf.vr = -1 /\ sentTime[mf] <= sentTime[m]
      BY <3>1
    <3>3. mf \in ProposalsFromProposerAmong(sent', rr) /\ mf \in sent
      BY <2>0, <3>2 DEF NextFrame, ProposalsFromProposerAmong
    <3>4. QED
      BY <2>0, <2>1, <3>2, <3>3 DEF NextFrame
  <2>2. CASE m \notin sent
    <3>0. PICK q \in Correct : q = m.sender
      OBVIOUS
    <3>1. sentTime'[m] = now
      BY <2>0, <2>2 DEF NextFrame
    <3>2. \/ \E mp \in ProposalsFromProposerAmong(rcvd[q], round[q]) :
               /\ mp.vr = -1
               /\ m.value = mp.value \/ m.value = nil
          \/ \E mp \in ProposalsFromProposerAmong(rcvd[q], round[q]) :
               /\ 0 <= mp.vr /\ mp.vr < round[q]
               /\ SmallAmong(rcvd[q], mp.vr, mp.value)
               /\ m.value = mp.value \/ m.value = nil
          \/ m.value = nil
      BY <2>2, <3>0, NewPrecommit
    <3>3. CASE \E mp \in ProposalsFromProposerAmong(rcvd[q], round[q]) :
                 /\ mp.vr = -1
                 /\ m.value = mp.value \/ m.value = nil
      <4>1. PICK mp \in ProposalsFromProposerAmong(rcvd[q], round[q]) :
              mp.vr = -1 /\ m.value = mp.value
        BY <3>3
      <4>2. mp \in sent /\ mp \in ProposalsFromProposerAmong(sent', round[q])
        BY <2>0, <4>1 DEF TermInv, RcvdInSent, NextFrame, ProposalsFromProposerAmong
      <4>3. sentTime'[mp] = sentTime[mp] /\ sentTime[mp] <= now
        BY <2>0, <4>2 DEF NextFrame, TermInv, SentTimeBounded
      <4>4. round[q] \in Rounds
        BY TypeFacts
      <4>5. QED
        BY <3>1, <4>1, <4>2, <4>3, <4>4
    <3>4. CASE \E mp \in ProposalsFromProposerAmong(rcvd[q], round[q]) :
                 /\ 0 <= mp.vr /\ mp.vr < round[q]
                 /\ SmallAmong(rcvd[q], mp.vr, mp.value)
                 /\ m.value = mp.value \/ m.value = nil
      <4>1. PICK mp \in ProposalsFromProposerAmong(rcvd[q], round[q]) :
              /\ SmallAmong(rcvd[q], mp.vr, mp.value)
              /\ m.value = mp.value
        BY <3>4
      <4>2. \A x \in rcvd[q] : x.sender \in Processes
        BY DEF TermInv, RcvdInSent, SentSenders
      <4>3. PICK mc \in rcvd[q] : /\ mc.type = "PRECOMMIT" /\ mc.round = mp.vr
                                  /\ mc.value = mp.value /\ mc.sender \in Correct
        BY <4>1, <4>2, SmallAmongCorrect
      <4>4. mc \in sent /\ sentTime[mc] <= now
        BY <4>3 DEF TermInv, RcvdInSent, SentTimeBounded
      <4>5. PICK rr \in Rounds :
              \E mf \in ProposalsFromProposerAmong(sent, rr) :
                mf.value = mc.value /\ mf.vr = -1 /\ sentTime[mf] <= sentTime[mc]
        BY <4>1, <4>3, <4>4 DEF PrecommitFreshEarly
      <4>6. PICK mf \in ProposalsFromProposerAmong(sent, rr) :
              mf.value = mc.value /\ mf.vr = -1 /\ sentTime[mf] <= sentTime[mc]
        BY <4>5
      <4>7. mf \in ProposalsFromProposerAmong(sent', rr) /\ sentTime'[mf] = sentTime[mf]
        BY <2>0, <4>6 DEF NextFrame, ProposalsFromProposerAmong
      <4>8. /\ sentTime[mf] \in Nat /\ sentTime[mc] \in Nat /\ now \in Nat
        BY <4>4, <4>6, TypeFacts DEF ProposalsFromProposerAmong
      <4>9. /\ mf.value = m.value /\ mf.vr = -1 /\ sentTime'[mf] <= sentTime'[m]
        BY <3>1, <4>1, <4>3, <4>4, <4>6, <4>7, <4>8
      <4>10. QED
        BY <4>5, <4>7, <4>9
    <3>5. QED
      BY <3>2, <3>3, <3>4
  <2>3. QED
    BY <2>1, <2>2
<1>4. QED
  BY <1>2, <1>3

LEMMA EntryBoundStep ==
  ASSUME RCore, RCore', EntryDeadline, EntryBound, [TNext]_tvars
  PROVE  EntryBound'
<1>0. TermInv /\ TermInv'
  BY DEF RCore
<1> USE <1>0
<1>1. SUFFICES ASSUME NEW r \in Rounds, GoodRound(r), EnteredIn(enteredAt', r),
                      NEW q \in Correct, enteredAt'[q][r] # OFF
               PROVE  enteredAt'[q][r] <= First(enteredAt', r) + Delta + 1
  BY DEF EntryBound
<1> USE <1>1
<1>2. CASE EnteredIn(enteredAt, r)
  <2>1. First(enteredAt', r) = First(enteredAt, r)
    BY <1>0, <1>2, FirstStable
  <2>2. CASE enteredAt'[q][r] = enteredAt[q][r]
    BY <1>2, <2>1, <2>2 DEF EntryBound
  <2>3. CASE enteredAt'[q][r] # enteredAt[q][r]
    <3>1. ~ Tick
      BY <2>3 DEF Tick
    <3>2. enteredAt'[q][r] = now /\ round[q] < r
      BY <1>0, <2>3, <3>1, QFrameStep DEF QFrame
    <3>3. now <= First(enteredAt, r) + Delta + 1
      BY <1>2, <3>2, CatchUpRound
    <3>4. QED
      BY <2>1, <3>2, <3>3
  <2>4. QED
    BY <2>2, <2>3
<1>3. CASE ~ EnteredIn(enteredAt, r)
  <2>1. ~ Tick /\ First(enteredAt', r) = now
    BY <1>0, <1>3, FirstNew
  <2>2. enteredAt'[q][r] = now
    <3>1. enteredAt[q][r] = OFF
      BY <1>3 DEF EnteredIn
    <3>2. QED
      BY <1>0, <2>1, <3>1, QFrameStep DEF QFrame
  <2>3. QED
    BY <2>1, <2>2, TypeFacts, TimeFacts
<1>4. QED
  BY <1>2, <1>3

LEMMA ProposeByStep ==
  ASSUME RCore, RCore', EntryDeadline, EntryBound, ProposeBy, [TNext]_tvars
  PROVE  ProposeBy'
<1>0. TermInv /\ TermInv' /\ ClockInv
  BY DEF RCore
<1> USE <1>0
<1>1. SUFFICES ASSUME NEW r \in Rounds, GoodRound(r), EnteredIn(enteredAt', r),
                      ProposalsFromProposerAmong(sent', r) = {}
               PROVE  now' <= First(enteredAt', r) + Delta + 1 + TimeoutPrecommit(r)
  BY DEF ProposeBy
<1> USE <1>1
<1>2. /\ r \in Nat /\ r > 0 /\ Proposer[r] \in Correct
      /\ Delta \in Nat /\ Delta >= 1
      /\ TimeoutPrecommit(r) \in Nat /\ TimeoutPrecommit(r) >= 2 * Delta + 2
  BY GoodRoundFacts
<1> USE <1>2
<1>3. ProposalsFromProposerAmong(sent, r) = {}
  BY <1>0, SentGrows
<1>4. CASE ~ EnteredIn(enteredAt, r)
  <2>1. ~ Tick /\ First(enteredAt', r) = now
    BY <1>0, <1>4, FirstNew
  <2>2. now' = now
    BY <1>0, <2>1, NextFrameStep DEF NextFrame
  <2>3. QED
    BY <1>2, <2>1, <2>2, TypeFacts
<1>5. CASE EnteredIn(enteredAt, r)
  <2>1. First(enteredAt', r) = First(enteredAt, r) /\ First(enteredAt, r) \in Nat
    BY <1>0, <1>5, FirstStable, FirstFacts
  <2>2. now <= First(enteredAt, r) + Delta + 1 + TimeoutPrecommit(r)
    BY <1>3, <1>5 DEF ProposeBy
  <2>3. CASE ~ Tick
    <3>1. now' = now
      BY <1>0, <2>3, NextFrameStep DEF NextFrame
    <3>2. QED
      BY <2>1, <2>2, <3>1
  <2>4. CASE Tick
    <3>0. /\ now' = now + 1
          /\ UNCHANGED <<round, step, valid, decision, sent, pc,
                         sentTime, rcvd, proposeTimer, waitTimer, pcDeadline, enteredAt>>
          /\ ~ \E q \in Correct : CanCompute(q)
      BY <2>4 DEF Tick
    <3>1. SUFFICES ASSUME now = First(enteredAt, r) + Delta + 1 + TimeoutPrecommit(r)
                   PROVE  FALSE
      BY <2>1, <2>2, <3>0, TypeFacts
    <3> USE <3>1
    <3>2. \A q \in Correct : round[q] >= r
      <4>1. SUFFICES ASSUME NEW q \in Correct, round[q] < r PROVE FALSE
        BY TypeFacts DEF Rounds
      <4> USE <4>1
      <4>2. now <= First(enteredAt, r) + Delta + 1
        BY <1>5, <4>1, CatchUpRound
      <4>3. QED
        BY <1>2, <2>1, <3>1, <4>2
    <3>3. round[Proposer[r]] <= r
      BY <1>2, <1>3, NoHighEarly
    <3>4. round[Proposer[r]] = r
      BY <1>2, <3>2, <3>3, TypeFacts DEF Rounds
    <3>5. ~ ProposedAmong(rcvd[Proposer[r]], Proposer[r], r)
      BY <1>2, <1>3, NotProposed
    <3>6. ~ GPropose(Proposer[r])
      BY <1>2, <3>0, CanComputeSplit
    <3>7. now < waitTimer[Proposer[r]]
      BY <1>2, <3>4, <3>5, <3>6, TypeFacts DEF GPropose
    <3>8. waitTimer[Proposer[r]] # OFF
      BY <3>7, TypeFacts
    <3>9. waitTimer[Proposer[r]] = enteredAt[Proposer[r]][r] + TimeoutPrecommit(r)
      BY <1>2, <3>4, <3>8 DEF TermInv, WaitTimerExact
    <3>10. enteredAt[Proposer[r]][r] # OFF
      BY <1>2, <3>4 DEF TermInv, EntryHistory
    <3>11. enteredAt[Proposer[r]][r] <= First(enteredAt, r) + Delta + 1
      BY <1>2, <1>5, <3>10 DEF EntryBound
    <3>12. enteredAt[Proposer[r]][r] \in Nat
      BY <1>2, <3>10, TypeFacts
    <3>13. QED
      BY <1>2, <2>1, <3>1, <3>7, <3>9, <3>11, <3>12
  <2>5. QED
    BY <2>3, <2>4
<1>6. QED
  BY <1>4, <1>5

LEMMA WaitLearnedStep ==
  ASSUME RCore, RCore', EntryDeadline, EntryBound, ProposeBy, WaitLearned, [TNext]_tvars
  PROVE  WaitLearned'
<1>0. TermInv /\ TermInv' /\ ClockInv
  BY DEF RCore
<1> USE <1>0
<1>1. SUFFICES ASSUME NEW r \in Rounds, GoodRound(r), EnteredIn(enteredAt', r),
                      round'[Proposer[r]] = r,
                      ProposalsFromProposerAmong(sent', r) = {}
               PROVE  /\ waitTimer'[Proposer[r]] # OFF
                      /\ now' >= waitTimer'[Proposer[r]] => WLFact(r)'
  BY DEF WaitLearned, WLFact
<1> USE <1>1
<1>2. /\ r \in Nat /\ r > 0 /\ Proposer[r] \in Correct /\ r > GST /\ GST \in Nat
      /\ Delta \in Nat /\ Delta >= 1
      /\ TimeoutPrecommit(r) \in Nat /\ TimeoutPrecommit(r) >= 2 * Delta + 2
  BY GoodRoundFacts
<1> USE <1>2
<1>3. ProposalsFromProposerAmong(sent, r) = {}
  BY <1>0, SentGrows
<1> DEFINE p == Proposer[r]
<1> USE DEF p
<1>4. CASE round[p] # r
  <2>1. ~ Tick
    BY <1>4 DEF Tick
  <2>2. QFrame(p)
    BY <1>0, <1>2, <2>1, QFrameStep
  <2>3. PICK s \in Rounds : /\ round'[p] = s + 1
                            /\ Proposer[s + 1] = p =>
                                 waitTimer'[p] = now + TimeoutPrecommit(s + 1)
    BY <1>4, <2>2 DEF QFrame
  <2>4. waitTimer'[p] = now + TimeoutPrecommit(r)
    BY <2>3
  <2>5. now' = now /\ now \in Nat
    BY <1>0, <2>1, NextFrameStep, TypeFacts DEF NextFrame
  <2>6. QED
    BY <1>2, <2>4, <2>5, TypeFacts
<1>5. CASE round[p] = r
  <2>1. EnteredIn(enteredAt, r)
    BY <1>2, <1>5 DEF TermInv, EntryHistory, EnteredIn
  <2>2. /\ First(enteredAt', r) = First(enteredAt, r)
        /\ First(enteredAt, r) \in Nat
        /\ First(enteredAt, r) <= enteredAt[p][r]
        /\ First(enteredAt, r) >= r
    <3>1. enteredAt[p][r] # OFF
      BY <1>2, <1>5 DEF TermInv, EntryHistory
    <3>2. QED
      BY <1>0, <1>2, <2>1, <3>1, FirstStable, FirstFacts
  <2>3. /\ waitTimer[p] # OFF
        /\ now >= waitTimer[p] => WLFact(r)
    BY <1>3, <1>5, <2>1 DEF WaitLearned, WLFact
  <2>4. /\ waitTimer[p] = enteredAt[p][r] + TimeoutPrecommit(r)
        /\ enteredAt[p][r] \in Nat /\ now \in Nat
    BY <1>2, <1>5, <2>3, TypeFacts DEF TermInv, WaitTimerExact, EntryHistory
  <2>5. CASE Tick
    <3>0. /\ now' = now + 1
          /\ UNCHANGED <<round, step, valid, decision, sent, pc,
                         sentTime, rcvd, proposeTimer, waitTimer, pcDeadline, enteredAt>>
          /\ ~ \E q \in Correct : CanCompute(q)
      BY <2>5 DEF Tick
    <3>1. WLFact(r)' = WLFact(r)
      BY <3>0 DEF WLFact
    <3>2. CASE now >= waitTimer[p]
      BY <2>3, <3>0, <3>1, <3>2
    <3>3. CASE now + 1 < waitTimer[p]
      BY <2>3, <2>4, <3>0, <3>3
    <3>4. CASE now + 1 = waitTimer[p]
      <4>1. ~ GWait(p)
        BY <1>2, <3>0, CanComputeSplit
      <4>2. ~ ProposedAmong(rcvd[p], p, round[p])
        BY <1>2, <1>3, <1>5, NotProposed
      <4>3. \/ valid[p].round >= r - 1
            \/ \A rr \in Rounds, vv \in Values :
                 rr < r /\ SmallAmong(rcvd[p], rr, vv) => rr <= valid[p].round
        <5>1. valid[p].round \in Int
          BY TypeFacts DEF Rounds
        <5>2. QED
          BY <1>2, <1>5, <2>4, <3>4, <4>1, <4>2, <5>1 DEF GWait, Rounds
      <4>4. WLFact(r)
        <5>1. CASE valid[p].round >= r - 1
          BY <5>1 DEF WLFact
        <5>2. CASE \A rr \in Rounds, vv \in Values :
                     rr < r /\ SmallAmong(rcvd[p], rr, vv) => rr <= valid[p].round
          <6>1. SentBy(sent, sentTime, First(enteredAt, r) + Delta + 1) \subseteq rcvd[p]
            <7>1. SUFFICES ASSUME NEW m \in SentBy(sent, sentTime,
                                                   First(enteredAt, r) + Delta + 1)
                           PROVE  m \in rcvd[p]
              OBVIOUS
            <7> USE <7>1
            <7>2. m \in sent /\ sentTime[m] <= First(enteredAt, r) + Delta + 1
              BY DEF SentBy
            <7>3. /\ DeliveryDeadline(m) <= First(enteredAt, r) + Delta + 1 + Delta
                  /\ DeliveryDeadline(m) \in Nat
              BY <1>2, <2>2, <7>2, DeadlineLE, TypeFacts, TimeFacts DEF DeliveryDeadline
            <7>4. DeliveryDeadline(m) <= now
              BY <1>2, <2>2, <2>4, <3>4, <7>3
            <7>5. QED
              BY <1>2, <2>5, <7>2, <7>4, TickDelivered
          <6>2. \A m \in rcvd[p] : m.sender \in Processes
            BY <1>2 DEF TermInv, RcvdInSent, SentSenders
          <6>3. QuorumsBelow(sent, sentTime, First(enteredAt, r) + Delta + 1, r,
                             valid[p].round)
            <7>1. SUFFICES ASSUME NEW rr \in Rounds, NEW vv \in Values, rr < r,
                                  SmallAmong(SentBy(sent, sentTime,
                                                    First(enteredAt, r) + Delta + 1), rr, vv)
                           PROVE  rr <= valid[p].round
              BY DEF QuorumsBelow
            <7> USE <7>1
            <7>2. SmallAmong(rcvd[p], rr, vv)
              BY <6>1, <6>2, <7>1, AmongMono
            <7>3. QED
              BY <5>2, <7>1, <7>2
          <6>4. QED
            BY <6>3 DEF WLFact
        <5>3. QED
          BY <4>3, <5>1, <5>2
      <4>5. QED
        BY <2>3, <3>0, <3>1, <4>4
    <3>5. QED
      BY <2>4, <3>2, <3>3, <3>4
  <2>6. CASE ~ Tick
    <3>0. NextFrame /\ QFrame(p)
      BY <1>0, <1>2, <2>6, NextFrameStep, QFrameStep
    <3>1. waitTimer'[p] = waitTimer[p]
      <4>1. SUFFICES ASSUME waitTimer'[p] # waitTimer[p] PROVE FALSE
        OBVIOUS
      <4> USE <4>1
      <4>2. ProposedAmong(rcvd'[p], p, round[p])
        BY <1>5, <3>0, <4>1 DEF QFrame
      <4>3. ~ ProposedAmong(rcvd'[p], p, r)
        BY <1>0, <1>1, <1>2 DEF TermInv, RcvdInSent, ProposedAmong, ProposalsFromProposerAmong
      <4>4. QED
        BY <1>5, <4>2, <4>3
    <3>2. ASSUME now >= waitTimer[p] PROVE WLFact(r)'
      <4>1. WLFact(r)
        BY <2>3, <3>2
      <4>2. valid'[p].round >= valid[p].round /\ valid[p].round \in Int
            /\ valid'[p].round \in Int
        BY <1>0, <1>2, <3>0, TypeFacts DEF QFrame, TermInv, TLocalTypeOK, LocalTypeOK, Rounds
      <4>3. CASE valid[p].round >= r - 1
        BY <1>2, <2>2, <4>2, <4>3, QBHigh DEF WLFact
      <4>4. CASE QuorumsBelow(sent, sentTime, First(enteredAt, r) + Delta + 1, r,
                              valid[p].round)
        <5>1. SentBy(sent', sentTime', First(enteredAt, r) + Delta + 1)
                \subseteq SentBy(sent, sentTime, First(enteredAt, r) + Delta + 1)
          <6>1. SUFFICES ASSUME NEW m \in SentBy(sent', sentTime',
                                                 First(enteredAt, r) + Delta + 1)
                         PROVE  m \in SentBy(sent, sentTime, First(enteredAt, r) + Delta + 1)
            OBVIOUS
          <6> USE <6>1
          <6>2. m \in sent' /\ sentTime'[m] <= First(enteredAt, r) + Delta + 1
            BY DEF SentBy
          <6>3. m \in sent
            BY <1>2, <2>2, <2>4, <3>0, <3>2, <6>2 DEF NextFrame
          <6>4. QED
            BY <3>0, <6>2, <6>3 DEF NextFrame, SentBy
        <5>2. \A m \in SentBy(sent, sentTime, First(enteredAt, r) + Delta + 1) :
                m.sender \in Processes
          BY DEF SentBy, TermInv, SentSenders
        <5>3. QED
          BY <2>2, <4>2, <4>4, <5>1, <5>2, QBMono DEF WLFact
      <4>5. QED
        BY <4>1, <4>3, <4>4 DEF WLFact
    <3>3. QED
      BY <2>3, <3>0, <3>1, <3>2 DEF NextFrame
  <2>7. QED
    BY <2>5, <2>6
<1>6. QED
  BY <1>4, <1>5

LEMMA ProposalFactsStep ==
  ASSUME RCore, RCore', EntryDeadline, ProposeBy, WaitLearned, ProposalFacts, [TNext]_tvars
  PROVE  ProposalFacts'
<1>0. TermInv /\ TermInv' /\ ClockInv
  BY DEF RCore
<1> USE <1>0
<1>1. SUFFICES ASSUME NEW r \in Rounds, GoodRound(r), EnteredIn(enteredAt', r),
                      NEW mp \in ProposalsFromProposerAmong(sent', r)
               PROVE  PFOne(r, mp)'
  BY DEF ProposalFacts, PFOne
<1> USE <1>1
<1>2. /\ r \in Nat /\ r > 0 /\ Proposer[r] \in Correct /\ r > GST /\ GST \in Nat
      /\ Delta \in Nat /\ Delta >= 1
      /\ TimeoutPrecommit(r) \in Nat /\ TimeoutPrecommit(r) >= 2 * Delta + 2
  BY GoodRoundFacts
<1> USE <1>2
<1> DEFINE p == Proposer[r]
<1> USE DEF p
<1>3. CASE Tick
  <2>0. /\ now' = now + 1
        /\ UNCHANGED <<round, step, valid, decision, sent, pc,
                       sentTime, rcvd, proposeTimer, waitTimer, pcDeadline, enteredAt>>
    BY <1>3 DEF Tick
  <2>1. EnteredIn(enteredAt, r) /\ mp \in ProposalsFromProposerAmong(sent, r)
    BY <2>0
  <2>2. PFOne(r, mp)
    BY <2>1 DEF ProposalFacts, PFOne
  <2>3. QED
    BY <2>0, <2>2 DEF PFOne
<1>4. CASE ~ Tick /\ mp \in sent
  <2>0. NextFrame
    BY <1>0, <1>4, NextFrameStep
  <2>1. mp \in ProposalsFromProposerAmong(sent, r)
    BY <1>4 DEF ProposalsFromProposerAmong
  <2>2. EnteredIn(enteredAt, r)
    BY <1>0, <1>2, <2>1, HasPropEntered
  <2>3. First(enteredAt', r) = First(enteredAt, r) /\ First(enteredAt, r) \in Nat
    BY <1>0, <2>2, FirstStable, FirstFacts
  <2>4. PFOne(r, mp)
    BY <2>1, <2>2 DEF ProposalFacts, PFOne
  <2>5. /\ sentTime'[mp] = sentTime[mp] /\ sentTime[mp] \in Nat /\ sentTime[mp] <= now
        /\ mp.vr \in Rounds \cup {-1}
    BY <1>4, <2>0, TypeFacts
    DEF NextFrame, TermInv, SentTimeBounded, SentFieldTypes, ProposalsFromProposerAmong
  <2>6. QuorumsBelow(sent', sentTime', First(enteredAt, r) + Delta + 1, r, mp.vr)
    <3>1. CASE mp.vr >= r - 1
      BY <1>2, <2>5, <3>1, QBHigh DEF Rounds
    <3>2. CASE sentTime[mp] > First(enteredAt, r) + Delta + 1
      <4>1. SentBy(sent', sentTime', First(enteredAt, r) + Delta + 1)
              \subseteq SentBy(sent, sentTime, First(enteredAt, r) + Delta + 1)
        <5>1. SUFFICES ASSUME NEW m \in SentBy(sent', sentTime',
                                               First(enteredAt, r) + Delta + 1)
                       PROVE  m \in SentBy(sent, sentTime, First(enteredAt, r) + Delta + 1)
          OBVIOUS
        <5> USE <5>1
        <5>2. m \in sent' /\ sentTime'[m] <= First(enteredAt, r) + Delta + 1
          BY DEF SentBy
        <5>3. m \in sent
          BY <2>0, <2>3, <2>5, <3>2, <5>2, TypeFacts DEF NextFrame
        <5>4. QED
          BY <2>0, <5>2, <5>3 DEF NextFrame, SentBy
      <4>2. \A m \in SentBy(sent, sentTime, First(enteredAt, r) + Delta + 1) :
              m.sender \in Processes
        BY DEF SentBy, TermInv, SentSenders
      <4>3. QED
        BY <2>4, <2>5, <4>1, <4>2, QBMono DEF PFOne, Rounds
    <3>3. QED
      BY <2>4, <3>1, <3>2 DEF PFOne
  <2>7. mp.vr >= 0 =>
          SmallAmong(SentBy(rcvd'[p], sentTime', sentTime'[mp]), mp.vr, mp.value)
    <4>1. SentBy(rcvd[p], sentTime, sentTime[mp]) \subseteq
            SentBy(rcvd'[p], sentTime', sentTime[mp])
      <5>1. rcvd[p] \subseteq rcvd'[p] /\ \A m \in rcvd[p] : sentTime'[m] = sentTime[m]
        BY <1>2, <2>0 DEF NextFrame, TermInv, RcvdInSent
      <5>2. QED
        BY <5>1, SentByMono
    <4>2. \A m \in SentBy(rcvd'[p], sentTime', sentTime[mp]) : m.sender \in Processes
      BY <1>2 DEF SentBy, TermInv, RcvdInSent, SentSenders
    <4>3. QED
      BY <2>4, <2>5, <4>1, <4>2, AmongMono DEF PFOne
  <2>8. QED
    BY <2>3, <2>4, <2>5, <2>6, <2>7 DEF PFOne
<1>5. CASE ~ Tick /\ mp \notin sent
  <2>0. NextFrame
    BY <1>0, <1>5, NextFrameStep
  <2>1. /\ TPropose(p)
        /\ round[p] = r
        /\ mp.vr = valid[p].round
        /\ mp.value \in IF valid[p].value = nil THEN getValue ELSE {valid[p].value}
        /\ sent' = sent \cup {mp}
        /\ ProposalsFromProposerAmong(sent, r) = {}
    BY <1>0, <1>2, <1>5, NewProposalFirst
  <2>2. /\ sentTime'[mp] = now /\ now' = now /\ now \in Nat
        /\ UNCHANGED <<valid, enteredAt, round>>
        /\ rcvd'[p] = rcvd[p] \cup {mp}
    BY <1>2, <1>5, <2>0, <2>1, TypeFacts DEF NextFrame, TPropose, TBroadcast
  <2>3. /\ EnteredIn(enteredAt, r)
        /\ enteredAt[p][r] # OFF /\ enteredAt[p][r] <= now
    BY <1>2, <2>1 DEF TermInv, EntryHistory, EnteredIn
  <2>4. /\ First(enteredAt', r) = First(enteredAt, r) /\ First(enteredAt, r) \in Nat
        /\ First(enteredAt, r) <= enteredAt[p][r]
        /\ enteredAt[p][r] \in Nat
    BY <1>0, <1>2, <2>3, FirstStable, FirstFacts, TypeFacts
  <2>5. now <= First(enteredAt, r) + Delta + 1 + TimeoutPrecommit(r)
    BY <2>1, <2>3 DEF ProposeBy
  <2>6. /\ valid[p].round \in Rounds \cup {-1}
        /\ valid[p].round >= 0 => valid[p].value \in Values
        /\ valid[p].round = -1 => valid[p].value = nil
        /\ valid[p].round >= 0 =>
             SmallAmong(rcvd[p], valid[p].round, valid[p].value)
    BY <1>2, TypeFacts DEF TermInv, ValidValueType, ValidRcvdQuorum
  <2>7. valid[p].round < r
    <3>1. SUFFICES ASSUME valid[p].round >= r PROVE FALSE
      BY <1>2, <2>6 DEF Rounds
    <3> USE <3>1
    <3>2. SmallAmong(rcvd[p], valid[p].round, valid[p].value)
      BY <1>2, <2>6, <3>1 DEF Rounds
    <3>3. \A m \in rcvd[p] : m.sender \in Processes
      BY <1>2 DEF TermInv, RcvdInSent, SentSenders
    <3>4. PICK mc \in rcvd[p] : mc.type = "PRECOMMIT" /\ mc.round = valid[p].round
                                /\ mc.sender \in Correct
      BY <3>2, <3>3, SmallAmongCorrect
    <3>5. mc \in sent
      BY <1>2 DEF TermInv, RcvdInSent
    <3>6. mc.round < r
      BY <1>2, <2>1, <3>4, <3>5, NoHighEarly
    <3>7. QED
      BY <2>6, <3>1, <3>4, <3>6 DEF Rounds
  <2>11. mp.vr >= 0 =>
           SmallAmong(SentBy(rcvd'[p], sentTime', sentTime'[mp]), mp.vr, mp.value)
    <3>1. SUFFICES ASSUME mp.vr >= 0
                   PROVE  SmallAmong(SentBy(rcvd'[p], sentTime', now), mp.vr, mp.value)
      BY <2>2
    <3> USE <3>1
    <3>2. mp.value = valid[p].value /\ mp.vr = valid[p].round
      BY <2>1, <2>6, <3>1, NilNotAValue
    <3>3. rcvd[p] \subseteq SentBy(rcvd'[p], sentTime', now)
      <4>1. SUFFICES ASSUME NEW x \in rcvd[p] PROVE x \in SentBy(rcvd'[p], sentTime', now)
        OBVIOUS
      <4> USE <4>1
      <4>2. x \in sent /\ sentTime[x] <= now
        BY <1>2 DEF TermInv, RcvdInSent, SentTimeBounded
      <4>3. x \in rcvd'[p] /\ sentTime'[x] = sentTime[x]
        BY <1>2, <2>0, <4>2 DEF NextFrame
      <4>4. QED
        BY <4>2, <4>3 DEF SentBy
    <3>4. \A x \in SentBy(rcvd'[p], sentTime', now) : x.sender \in Processes
      BY <1>2 DEF SentBy, TermInv, RcvdInSent, SentSenders
    <3>5. QED
      BY <2>6, <3>1, <3>2, <3>3, <3>4, AmongMono
  <2>12. mp.vr = -1 => Validate(mp.value)
    <3>1. SUFFICES ASSUME mp.vr = -1 PROVE Validate(mp.value)
      OBVIOUS
    <3> USE <3>1
    <3>2. valid[p].value = nil
      BY <2>1, <2>6, <3>1
    <3>3. mp.value \in getValue
      BY <2>1, <3>2
    <3>4. QED
      BY <3>3 DEF getValue
  <2>13. /\ First(enteredAt', r) <= sentTime'[mp]
         /\ sentTime'[mp] <= First(enteredAt', r) + Delta + 1 + TimeoutPrecommit(r)
         /\ mp.vr < r
    BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>7
  <2>8. CASE valid[p].round >= r - 1
    <3>1. QuorumsBelow(sent', sentTime', First(enteredAt, r) + Delta + 1, r, mp.vr)
      BY <1>2, <2>1, <2>6, <2>8, QBHigh DEF Rounds
    <3>2. QED
      BY <2>1, <2>4, <2>8, <2>11, <2>12, <2>13, <3>1 DEF PFOne
  <2>9. CASE valid[p].round < r - 1
    <3>1. now >= waitTimer[p]
      BY <1>2, <2>1, <2>6, <2>9 DEF TPropose, Rounds
    <3>2. waitTimer[p] # OFF /\ WLFact(r)
      BY <1>2, <2>1, <2>3, <3>1 DEF WaitLearned, WLFact
    <3>3. waitTimer[p] = enteredAt[p][r] + TimeoutPrecommit(r) /\ enteredAt[p][r] \in Nat
      BY <1>2, <2>1, <2>3, <3>2, TypeFacts DEF TermInv, WaitTimerExact
    <3>4. now > First(enteredAt, r) + Delta + 1
      BY <1>2, <2>2, <2>4, <3>1, <3>3
    <3>5. QuorumsBelow(sent, sentTime, First(enteredAt, r) + Delta + 1, r, valid[p].round)
      BY <2>6, <2>9, <3>2 DEF WLFact, Rounds
    <3>6. SentBy(sent', sentTime', First(enteredAt, r) + Delta + 1)
            \subseteq SentBy(sent, sentTime, First(enteredAt, r) + Delta + 1)
      <4>1. SUFFICES ASSUME NEW m \in SentBy(sent', sentTime',
                                             First(enteredAt, r) + Delta + 1)
                     PROVE  m \in SentBy(sent, sentTime, First(enteredAt, r) + Delta + 1)
        OBVIOUS
      <4> USE <4>1
      <4>2. m \in sent' /\ sentTime'[m] <= First(enteredAt, r) + Delta + 1
        BY DEF SentBy
      <4>3. m \in sent
        BY <2>0, <2>2, <2>4, <3>4, <4>2 DEF NextFrame
      <4>4. QED
        BY <2>0, <4>2, <4>3 DEF NextFrame, SentBy
    <3>7. \A m \in SentBy(sent, sentTime, First(enteredAt, r) + Delta + 1) :
            m.sender \in Processes
      BY DEF SentBy, TermInv, SentSenders
    <3>8. QuorumsBelow(sent', sentTime', First(enteredAt, r) + Delta + 1, r, mp.vr)
      BY <2>1, <2>6, <3>5, <3>6, <3>7, QBMono DEF Rounds
    <3>9. QED
      BY <2>2, <2>4, <2>11, <2>12, <2>13, <3>4, <3>8 DEF PFOne
  <2>10. QED
    BY <1>2, <2>6, <2>8, <2>9 DEF Rounds
<1>6. QED
  BY <1>3, <1>4, <1>5

LEMMA ValidEarlyStep ==
  ASSUME RCore, RCore', EntryDeadline, ValidEarly, [TNext]_tvars
  PROVE  ValidEarly'
<1>0. TermInv /\ TermInv'
  BY DEF RCore
<1> USE <1>0
<1>1. SUFFICES ASSUME NEW r \in Rounds, GoodRound(r), EnteredIn(enteredAt', r),
                      NEW q \in Correct, VEPre(r, q)',
                      0 <= valid'[q].round, valid'[q].round < r
               PROVE  SmallAmong(SentBy(rcvd'[q], sentTime', First(enteredAt', r) + Delta + 1),
                                 valid'[q].round, valid'[q].value)
  BY DEF ValidEarly, VEPre
<1> USE <1>1
<1>2. /\ r \in Nat /\ r > 0 /\ Proposer[r] \in Correct
      /\ Delta \in Nat /\ Delta >= 1
  BY GoodRoundFacts
<1> USE <1>2
<1>3. /\ First(enteredAt', r) \in Nat
      /\ \A x \in rcvd'[q] : x \in sent' /\ sentTime'[x] <= now' /\ x.sender \in Processes
      /\ SmallAmong(rcvd'[q], valid'[q].round, valid'[q].value)
      /\ now' \in Nat /\ sentTime' \in [sent' -> Nat] /\ valid'[q].round \in Int
  <2>1. First(enteredAt', r) \in Nat
    BY <1>0, <1>1, FirstNext
  <2>2. QED
    BY <1>0, <1>1, <2>1
    DEF TermInv, RcvdInSent, SentTimeBounded, SentSenders, ValidRcvdQuorum, TLocalTypeOK,
        TimedTypeOK, LocalTypeOK, Rounds
<1>4. \A x \in SentBy(rcvd'[q], sentTime', First(enteredAt', r) + Delta + 1) :
        x.sender \in Processes
  BY <1>3 DEF SentBy
<1>5. CASE now' <= First(enteredAt', r) + Delta + 1
  <2>1. rcvd'[q] \subseteq SentBy(rcvd'[q], sentTime', First(enteredAt', r) + Delta + 1)
    BY <1>3, <1>5 DEF SentBy
  <2>2. QED
    BY <1>3, <1>4, <2>1, AmongMono
<1>6. CASE now' > First(enteredAt', r) + Delta + 1
  <2>1. CASE Tick
    <3>0. /\ UNCHANGED <<round, step, valid, decision, sent, pc,
                         sentTime, rcvd, proposeTimer, waitTimer, pcDeadline, enteredAt>>
      BY <2>1 DEF Tick
    <3>1. EnteredIn(enteredAt, r) /\ VEPre(r, q)
      BY <1>1, <3>0 DEF VEPre
    <3>2. QED
      BY <1>1, <3>0, <3>1 DEF ValidEarly, VEPre
  <2>2. CASE ~ Tick
    <3>0. NextFrame /\ QFrame(q)
      BY <1>0, <2>2, NextFrameStep, QFrameStep
    <3>1. EnteredIn(enteredAt, r)
      <4>1. SUFFICES ASSUME ~ EnteredIn(enteredAt, r) PROVE FALSE
        OBVIOUS
      <4> USE <4>1
      <4>2. First(enteredAt', r) = now
        BY <1>0, <4>1, FirstNew
      <4>3. QED
        BY <1>2, <1>3, <1>6, <3>0, <4>2 DEF NextFrame
    <3>2. First(enteredAt', r) = First(enteredAt, r)
      BY <1>0, <3>1, FirstStable
    <3>3. round[q] >= r
      <4>1. SUFFICES ASSUME round[q] < r PROVE FALSE
        BY TypeFacts DEF Rounds
      <4> USE <4>1
      <4>2. now <= First(enteredAt, r) + Delta + 1
        BY <3>1, <4>1, CatchUpRound
      <4>3. QED
        BY <1>3, <1>6, <3>0, <3>2, <4>2 DEF NextFrame
    <3>4. /\ round[q] \in Nat /\ round'[q] \in Nat
      BY <1>0, TypeFacts, TypeFactsPrime DEF Rounds
    <3>5. round'[q] = r /\ step'[q] = "propose" /\ q # Proposer[r]
      BY <1>1, <3>0, <3>3, <3>4 DEF NextFrame, VEPre
    <3>6. round[q] = r /\ step[q] = "propose"
      BY <3>0, <3>3, <3>4, <3>5 DEF NextFrame
    <3>7. valid'[q] = valid[q]
      <4>1. SUFFICES ASSUME valid'[q] # valid[q] PROVE FALSE
        OBVIOUS
      <4> USE <4>1
      <4>2. \/ step'[q] = "precommit"
            \/ valid'[q].round >= round[q]
            \/ Proposer[round[q]] = q /\ ~ ProposedAmong(rcvd[q], q, round[q])
        BY <3>0, <3>4, <3>5, <3>6, <4>1 DEF QFrame, Rounds
      <4>3. QED
        BY <1>1, <1>3, <3>4, <3>5, <3>6, <4>2 DEF Rounds
    <3>8. SmallAmong(SentBy(rcvd[q], sentTime, First(enteredAt, r) + Delta + 1),
                     valid[q].round, valid[q].value)
      BY <1>1, <3>1, <3>5, <3>6, <3>7 DEF ValidEarly, VEPre
    <3>9. SentBy(rcvd[q], sentTime, First(enteredAt, r) + Delta + 1)
            \subseteq SentBy(rcvd'[q], sentTime', First(enteredAt, r) + Delta + 1)
      <4>1. rcvd[q] \subseteq rcvd'[q] /\ \A x \in rcvd[q] : sentTime'[x] = sentTime[x]
        BY <1>0, <3>0 DEF NextFrame, TermInv, RcvdInSent
      <4>2. QED
        BY <4>1, SentByMono
    <3>10. QED
      BY <1>4, <3>2, <3>7, <3>8, <3>9, AmongMono
  <2>3. QED
    BY <2>1, <2>2
<1>7. QED
  BY <1>3, <1>5, <1>6

LEMMA AllPrecommitByStep ==
  ASSUME RCore, RCore', EntryDeadline, ProposalFacts, AllPrecommitBy, [TNext]_tvars
  PROVE  AllPrecommitBy'
<1>0. TermInv /\ TermInv' /\ ClockInv
  BY DEF RCore
<1> USE <1>0
<1>1. SUFFICES ASSUME NEW r \in Rounds, GoodRound(r), EnteredIn(enteredAt', r),
                      NEW mp \in ProposalsFromProposerAmong(sent', r),
                      now' > PrecommitDue(First(enteredAt', r), sentTime'[mp]),
                      NEW q \in Correct
               PROVE  \E m \in sent' :
                        /\ m.type = "PRECOMMIT" /\ m.sender = q /\ m.round = r
                        /\ sentTime'[m] <= PrecommitDue(First(enteredAt', r), sentTime'[mp])
  BY DEF AllPrecommitBy
<1> USE <1>1
<1>2. /\ r \in Nat /\ r > 0 /\ Proposer[r] \in Correct /\ r > GST /\ GST \in Nat
      /\ Delta \in Nat /\ Delta >= 1
  BY GoodRoundFacts
<1> USE <1>2
<1>3. CASE ~ Tick /\ mp \notin sent
  <2>1. NextFrame
    BY <1>0, <1>3, NextFrameStep
  <2>2. sentTime'[mp] = now /\ now' = now /\ now \in Nat
    BY <1>3, <2>1, TypeFacts DEF NextFrame, ProposalsFromProposerAmong
  <2>3. First(enteredAt', r) \in Nat
    BY <1>0, <1>1, FirstNext
  <2>4. QED
    BY <1>1, <1>2, <2>2, <2>3 DEF PrecommitDue, MaxOf
<1>4. CASE ~ Tick /\ mp \in sent
  <2>1. NextFrame
    BY <1>0, <1>4, NextFrameStep
  <2>2. mp \in ProposalsFromProposerAmong(sent, r)
    BY <1>4 DEF ProposalsFromProposerAmong
  <2>3. EnteredIn(enteredAt, r)
    BY <1>0, <1>2, <2>2, HasPropEntered
  <2>4. First(enteredAt', r) = First(enteredAt, r)
    BY <1>0, <2>3, FirstStable
  <2>5. now > PrecommitDue(First(enteredAt, r), sentTime[mp])
    BY <1>1, <1>4, <2>1, <2>4 DEF NextFrame
  <2>6. PICK m \in sent :
          /\ m.type = "PRECOMMIT" /\ m.sender = q /\ m.round = r
          /\ sentTime[m] <= PrecommitDue(First(enteredAt, r), sentTime[mp])
    BY <2>2, <2>3, <2>5 DEF AllPrecommitBy
  <2>7. QED
    BY <1>4, <2>1, <2>4, <2>6 DEF NextFrame
<1>5. CASE Tick
  <2>0. /\ now' = now + 1
        /\ UNCHANGED <<round, step, valid, decision, sent, pc,
                       sentTime, rcvd, proposeTimer, waitTimer, pcDeadline, enteredAt>>
        /\ ~ \E x \in Correct : CanCompute(x)
    BY <1>5 DEF Tick
  <2>1. mp \in ProposalsFromProposerAmong(sent, r) /\ EnteredIn(enteredAt, r)
    BY <1>1, <2>0
  <2>2. PFOne(r, mp)
    BY <2>1 DEF ProposalFacts, PFOne
  <2>3. /\ First(enteredAt, r) \in Nat /\ sentTime[mp] \in Nat /\ now \in Nat
        /\ First(enteredAt, r) >= r
        /\ mp \in sent /\ mp.type = "PROPOSAL"
        /\ mp.vr \in Rounds \cup {-1} /\ mp.value \in Values
    BY <2>1, FirstFacts, TypeFacts
    DEF ProposalsFromProposerAmong, TermInv, SentFieldTypes
  <2>4. /\ PrecommitDue(First(enteredAt, r), sentTime[mp]) \in Nat
        /\ PrecommitDue(First(enteredAt, r), sentTime[mp]) >= sentTime[mp] + Delta
        /\ PrecommitDue(First(enteredAt, r), sentTime[mp]) >= First(enteredAt, r) + Delta + 2
        /\ PrecommitDue(First(enteredAt, r), sentTime[mp]) < sentTime[mp] + TimeoutPrecommit(r)
    BY <2>2, <2>3, DueArith DEF PFOne
  <2>5. CASE now > PrecommitDue(First(enteredAt, r), sentTime[mp])
    BY <2>0, <2>1, <2>5 DEF AllPrecommitBy
  <2>6. CASE now = PrecommitDue(First(enteredAt, r), sentTime[mp])
    <3>1. SUFFICES \E m \in sent : m.type = "PRECOMMIT" /\ m.sender = q /\ m.round = r
      BY <2>0, <2>6 DEF TermInv, SentTimeBounded
    <3>2. round[q] >= r
      <4>1. SUFFICES ASSUME round[q] < r PROVE FALSE
        BY TypeFacts DEF Rounds
      <4> USE <4>1
      <4>2. now <= First(enteredAt, r) + Delta + 1
        BY <2>1, <4>1, CatchUpRound
      <4>3. QED
        BY <2>3, <2>4, <2>6, <4>2
    <3>3. round[q] <= r
      BY <2>1, <2>4, <2>6, NoHighLate
    <3>4. round[q] = r
      BY <3>2, <3>3, TypeFacts DEF Rounds
    <3>5. CASE step[q] = "precommit"
      BY <3>4, <3>5 DEF TermInv, PrecommitStepSent
    <3>6. CASE step[q] = "propose"
      <4>0. ~ CanCompute(q)
        BY <2>0
      <4>1. mp \in rcvd[q]
        <5>1. DeliveryDeadline(mp) <= sentTime[mp] + Delta
          BY <1>2, <2>2, <2>3, DeadlineLE DEF PFOne
        <5>2. DeliveryDeadline(mp) \in Nat
          BY <2>3, TypeFacts, TimeFacts DEF DeliveryDeadline
        <5>3. DeliveryDeadline(mp) <= now
          BY <2>3, <2>4, <2>6, <5>1, <5>2
        <5>4. QED
          BY <1>5, <2>3, <5>3, TickDelivered
      <4>2. mp \in ProposalsFromProposerAmong(rcvd[q], round[q])
        BY <2>1, <3>4, <4>1 DEF ProposalsFromProposerAmong
      <4>3. CASE mp.vr = -1
        <5>1. GFresh(q)
          BY <3>6, <4>2, <4>3 DEF GFresh
        <5>2. QED
          BY <4>0, <5>1, CanComputeSplit
      <4>4. CASE mp.vr \in Rounds
        <5>1. mp.vr < r /\ mp.vr >= 0
          BY <2>2, <4>4 DEF PFOne, Rounds
        <5>2. SmallAmong(SentBy(rcvd[Proposer[r]], sentTime, sentTime[mp]), mp.vr, mp.value)
          BY <2>2, <5>1 DEF PFOne
        <5>3. SentBy(rcvd[Proposer[r]], sentTime, sentTime[mp]) \subseteq rcvd[q]
          <6>1. SUFFICES ASSUME NEW x \in SentBy(rcvd[Proposer[r]], sentTime, sentTime[mp])
                         PROVE  x \in rcvd[q]
            OBVIOUS
          <6> USE <6>1
          <6>2. x \in sent /\ sentTime[x] <= sentTime[mp]
            BY <1>2 DEF SentBy, TermInv, RcvdInSent
          <6>3. DeliveryDeadline(x) <= sentTime[mp] + Delta
            BY <1>2, <2>2, <2>3, <6>2, DeadlineLE DEF PFOne
          <6>4. DeliveryDeadline(x) \in Nat
            BY <6>2, TypeFacts, TimeFacts DEF DeliveryDeadline
          <6>5. DeliveryDeadline(x) <= now
            BY <2>3, <2>4, <2>6, <6>3, <6>4
          <6>6. QED
            BY <1>5, <6>2, <6>5, TickDelivered
        <5>4. \A x \in rcvd[q] : x.sender \in Processes
          BY DEF TermInv, RcvdInSent, SentSenders
        <5>5. SmallAmong(rcvd[q], mp.vr, mp.value)
          BY <5>2, <5>3, <5>4, AmongMono
        <5>6. GRe(q)
          BY <3>4, <3>6, <4>2, <5>1, <5>5 DEF GRe
        <5>7. QED
          BY <4>0, <5>6, CanComputeSplit
      <4>5. QED
        BY <2>3, <4>3, <4>4
    <3>7. QED
      BY <3>5, <3>6, TypeFacts DEF Steps
  <2>7. QED
    BY <1>1, <2>0, <2>3, <2>4, <2>5, <2>6, FirstStable
<1>6. QED
  BY <1>3, <1>4, <1>5

LEMMA OnlyProposalValueStep ==
  ASSUME RCore, RCore', EntryDeadline, ProposeBy, ProposalFacts, ValidCompatible,
         OnlyProposalValue, AllPrecommitBy, [TNext]_tvars
  PROVE  OnlyProposalValue'
<1>0. TermInv /\ TermInv' /\ ClockInv
  BY DEF RCore
<1> USE <1>0
<1>1. SUFFICES ASSUME NEW r \in Rounds, GoodRound(r), EnteredIn(enteredAt', r),
                      NEW mp \in ProposalsFromProposerAmong(sent', r),
                      NEW m \in sent', m.type = "PRECOMMIT", m.sender \in Correct,
                      m.round = r
               PROVE  m.value = mp.value
  BY DEF OnlyProposalValue
<1> USE <1>1
<1>2. /\ r \in Nat /\ r > 0 /\ Proposer[r] \in Correct
      /\ Delta \in Nat /\ Delta >= 1
      /\ TimeoutPropose(r) \in Nat
  BY GoodRoundFacts
<1> USE <1>2
<1>3. CASE Tick
  <2>0. UNCHANGED <<sent, enteredAt>>
    BY <1>3 DEF Tick
  <2>1. QED
    BY <1>1, <2>0 DEF OnlyProposalValue
<1>4. CASE ~ Tick /\ mp \notin sent
  <2>1. /\ sent' = sent \cup {mp}
        /\ ProposalsFromProposerAmong(sent, r) = {}
    BY <1>0, <1>2, <1>4, NewProposalFirst
  <2>2. m \in sent
    BY <1>1, <2>1 DEF ProposalsFromProposerAmong
  <2>3. m.round < r
    BY <1>1, <1>2, <2>1, <2>2, NoHighEarly
  <2>4. QED
    BY <1>1, <1>2, <2>3
<1>5. CASE ~ Tick /\ mp \in sent
  <2>0. NextFrame
    BY <1>0, <1>5, NextFrameStep
  <2>1. mp \in ProposalsFromProposerAmong(sent, r)
    BY <1>5 DEF ProposalsFromProposerAmong
  <2>2. EnteredIn(enteredAt, r)
    BY <1>0, <1>2, <2>1, HasPropEntered
  <2>3. CASE m \in sent
    BY <1>1, <2>1, <2>2, <2>3 DEF OnlyProposalValue
  <2>4. CASE m \notin sent
    <3>0. PICK q \in Correct : q = m.sender
      BY <1>1
    <3>1. /\ m.round = round[q]
          /\ step[q] = "propose"
          /\ \/ \E mp1 \in ProposalsFromProposerAmong(rcvd[q], round[q]) :
                  /\ mp1.vr = -1
                  /\ Validate(mp1.value) /\ (valid[q].round = -1 \/ valid[q].value = mp1.value)
                       => m.value = mp1.value
             \/ \E mp1 \in ProposalsFromProposerAmong(rcvd[q], round[q]) :
                  /\ valid[q].round <= mp1.vr \/ valid[q].value = mp1.value
                       => m.value = mp1.value
             \/ proposeTimer[q] # OFF /\ now >= proposeTimer[q]
      BY <1>1, <2>4, <3>0, NewPrecommit
    <3>2. round[q] = r
      BY <1>1, <3>0, <3>1
    <3>3. valid[q].round <= mp.vr \/ valid[q].value = mp.value
      <4>1. VCPre(r, q)
        BY <3>1, <3>2 DEF VCPre
      <4>2. QED
        BY <2>1, <2>2, <4>1 DEF ValidCompatible, VCPre
    <3>4. PFOne(r, mp)
      BY <2>1, <2>2 DEF ProposalFacts, PFOne
    <3>5. \A mp1 \in ProposalsFromProposerAmong(rcvd[q], round[q]) : mp1 = mp
      <4>1. SUFFICES ASSUME NEW mp1 \in ProposalsFromProposerAmong(rcvd[q], round[q])
                     PROVE  mp1 = mp
        OBVIOUS
      <4> USE <4>1
      <4>2. mp1 \in ProposalsFromProposerAmong(sent, r)
        BY <3>2 DEF TermInv, RcvdInSent, ProposalsFromProposerAmong
      <4>3. QED
        BY <1>0, <1>2, <2>1, <4>2, PropUnique
    <3>6. CASE \E mp1 \in ProposalsFromProposerAmong(rcvd[q], round[q]) :
                 /\ mp1.vr = -1
                 /\ Validate(mp1.value) /\ (valid[q].round = -1 \/ valid[q].value = mp1.value)
                      => m.value = mp1.value
      <4>1. PICK mp1 \in ProposalsFromProposerAmong(rcvd[q], round[q]) :
              /\ mp1.vr = -1
              /\ Validate(mp1.value) /\ (valid[q].round = -1 \/ valid[q].value = mp1.value)
                   => m.value = mp1.value
        BY <3>6
      <4>2. mp1 = mp
        BY <3>5
      <4>3. Validate(mp.value)
        BY <3>4, <4>1, <4>2 DEF PFOne
      <4>4. valid[q].round = -1 \/ valid[q].value = mp.value
        BY <3>3, <4>1, <4>2, TypeFacts DEF Rounds
      <4>5. QED
        BY <4>1, <4>2, <4>3, <4>4
    <3>7. CASE \E mp1 \in ProposalsFromProposerAmong(rcvd[q], round[q]) :
                 /\ valid[q].round <= mp1.vr \/ valid[q].value = mp1.value
                      => m.value = mp1.value
      <4>1. PICK mp1 \in ProposalsFromProposerAmong(rcvd[q], round[q]) :
              /\ valid[q].round <= mp1.vr \/ valid[q].value = mp1.value
                   => m.value = mp1.value
        BY <3>7
      <4>2. QED
        BY <3>3, <3>5, <4>1
    <3>8. CASE proposeTimer[q] # OFF /\ now >= proposeTimer[q]
      <4>1. proposeTimer[q] = enteredAt[q][r] + TimeoutPropose(r)
        BY <3>2, <3>8 DEF TermInv, ProposeTimerExact
      <4>2. enteredAt[q][r] # OFF
        BY <3>2 DEF TermInv, EntryHistory
      <4>3. /\ First(enteredAt, r) \in Nat /\ First(enteredAt, r) <= enteredAt[q][r]
            /\ enteredAt[q][r] \in Nat /\ now \in Nat /\ sentTime[mp] \in Nat
        BY <1>0, <2>1, <2>2, <4>2, FirstFacts, TypeFacts DEF ProposalsFromProposerAmong
      <4>4. now > PrecommitDue(First(enteredAt, r), sentTime[mp])
        <5>1. /\ PrecommitDue(First(enteredAt, r), sentTime[mp]) < First(enteredAt, r) + TimeoutPropose(r)
              /\ PrecommitDue(First(enteredAt, r), sentTime[mp]) \in Nat
          BY <3>4, <4>3, DueArith DEF PFOne
        <5>2. QED
          BY <1>2, <3>8, <4>1, <4>3, <5>1
      <4>5. PICK m2 \in sent : m2.type = "PRECOMMIT" /\ m2.sender = q /\ m2.round = r
        BY <2>1, <2>2, <4>4 DEF AllPrecommitBy
      <4>6. QED
        BY <3>1, <3>2, <4>5 DEF TermInv, ProposeStepFresh
    <3>9. QED
      BY <3>1, <3>6, <3>7, <3>8
  <2>5. QED
    BY <2>3, <2>4
<1>6. QED
  BY <1>3, <1>4, <1>5

LEMMA ValidCompatibleStep ==
  ASSUME RCore, RCore', EntryDeadline, ProposeBy, WaitLearned, ProposalFacts, ValidEarly,
         ValidCompatible, OnlyProposalValue, AllPrecommitBy, [TNext]_tvars
  PROVE  ValidCompatible'
<1>0. TermInv /\ TermInv' /\ ClockInv
  BY DEF RCore
<1> USE <1>0
<1>1. SUFFICES ASSUME NEW r \in Rounds, GoodRound(r), EnteredIn(enteredAt', r),
                      NEW mp \in ProposalsFromProposerAmong(sent', r),
                      NEW q \in Correct, VCPre(r, q)'
               PROVE  valid'[q].round <= mp.vr \/ valid'[q].value = mp.value
  BY DEF ValidCompatible, VCPre
<1> USE <1>1
<1>2. /\ r \in Nat /\ r > 0 /\ Proposer[r] \in Correct
      /\ Delta \in Nat /\ Delta >= 1
      /\ TimeoutPrecommit(r) \in Nat /\ TimeoutPrecommit(r) >= 2 * Delta + 2
  BY GoodRoundFacts
<1> USE <1>2
<1>3. /\ mp \in sent' /\ mp.type = "PROPOSAL" /\ mp.sender = Proposer[r] /\ mp.round = r
      /\ mp.vr \in Rounds \cup {-1} /\ mp.value \in Values
  BY <1>0 DEF ProposalsFromProposerAmong, TermInv, SentFieldTypes
<1>4. CASE Tick
  <2>0. UNCHANGED <<round, step, valid, sent, enteredAt>>
    BY <1>4 DEF Tick
  <2>1. EnteredIn(enteredAt, r) /\ mp \in ProposalsFromProposerAmong(sent, r) /\ VCPre(r, q)
    BY <1>1, <2>0 DEF VCPre
  <2>2. valid[q].round <= mp.vr \/ valid[q].value = mp.value
    BY <2>1 DEF ValidCompatible, VCPre
  <2>3. QED
    BY <2>0, <2>2
<1>5. CASE ~ Tick /\ mp \notin sent
  <2>1. /\ TPropose(Proposer[r])
        /\ round[Proposer[r]] = r
        /\ mp.vr = valid[Proposer[r]].round
        /\ ProposalsFromProposerAmong(sent, r) = {}
    BY <1>0, <1>2, <1>5, NewProposalFirst
  <2>2. UNCHANGED <<round, step, valid, enteredAt>>
    BY <2>1 DEF TPropose
  <2>3. /\ valid[q].round \in Rounds \cup {-1}
        /\ valid[Proposer[r]].round \in Rounds \cup {-1}
        /\ valid[q].round >= 0 => SmallAmong(rcvd[q], valid[q].round, valid[q].value)
        /\ \A x \in rcvd[q] : x \in sent /\ x.sender \in Processes
    BY <1>2, TypeFacts DEF TermInv, ValidRcvdQuorum, RcvdInSent, SentSenders
  <2>4. EnteredIn(enteredAt, r)
    BY <1>2, <2>1 DEF TermInv, EntryHistory, EnteredIn
  <2>5. CASE q = Proposer[r]
    BY <2>1, <2>2, <2>3, <2>5 DEF Rounds
  <2>6. CASE valid[q].round = -1
    BY <2>1, <2>2, <2>3, <2>6 DEF Rounds
  <2>7. CASE valid[q].round >= r
    <3>1. PICK mc \in rcvd[q] : /\ mc.type = "PRECOMMIT" /\ mc.round = valid[q].round
                                /\ mc.sender \in Correct
      BY <1>2, <2>3, <2>7, SmallAmongCorrect DEF Rounds
    <3>2. mc.round < r
      BY <1>2, <2>1, <2>3, <3>1, NoHighEarly
    <3>3. QED
      BY <2>3, <2>7, <3>1, <3>2 DEF Rounds
  <2>8. CASE q # Proposer[r] /\ 0 <= valid[q].round /\ valid[q].round < r
    <3>1. VEPre(r, q)
      BY <1>1, <2>2, <2>8 DEF VCPre, VEPre
    <3>2. SmallAmong(SentBy(rcvd[q], sentTime, First(enteredAt, r) + Delta + 1),
                     valid[q].round, valid[q].value)
      BY <2>4, <2>8, <3>1 DEF ValidEarly, VEPre
    <3>3. SmallAmong(SentBy(sent, sentTime, First(enteredAt, r) + Delta + 1),
                     valid[q].round, valid[q].value)
      <4>1. SentBy(rcvd[q], sentTime, First(enteredAt, r) + Delta + 1)
              \subseteq SentBy(sent, sentTime, First(enteredAt, r) + Delta + 1)
        BY <2>3 DEF SentBy
      <4>2. \A x \in SentBy(sent, sentTime, First(enteredAt, r) + Delta + 1) :
              x.sender \in Processes
        BY DEF SentBy, TermInv, SentSenders
      <4>3. QED
        BY <3>2, <4>1, <4>2, AmongMono
    <3>4. valid[q].value \in Values
      BY <2>8 DEF TermInv, ValidValueType
    <3>5. CASE valid[Proposer[r]].round >= r - 1
      BY <1>2, <2>1, <2>2, <2>3, <2>8, <3>5 DEF Rounds
    <3>6. CASE valid[Proposer[r]].round < r - 1
      <4>1. now >= waitTimer[Proposer[r]]
        BY <1>2, <2>1, <2>3, <3>6 DEF TPropose, Rounds
      <4>2. WLFact(r)
        BY <1>2, <2>1, <2>4, <4>1 DEF WaitLearned, WLFact
      <4>3. QuorumsBelow(sent, sentTime, First(enteredAt, r) + Delta + 1, r,
                         valid[Proposer[r]].round)
        BY <2>3, <3>6, <4>2 DEF WLFact, Rounds
      <4>4. QED
        BY <2>1, <2>2, <2>3, <2>8, <3>3, <3>4, <4>3 DEF QuorumsBelow, Rounds
    <3>7. QED
      BY <1>2, <2>3, <3>5, <3>6 DEF Rounds
  <2>9. QED
    BY <1>2, <2>3, <2>5, <2>6, <2>7, <2>8 DEF Rounds
<1>6. CASE ~ Tick /\ mp \in sent
  <2>0. NextFrame /\ QFrame(q)
    BY <1>0, <1>6, NextFrameStep, QFrameStep
  <2>1. mp \in ProposalsFromProposerAmong(sent, r)
    BY <1>6 DEF ProposalsFromProposerAmong
  <2>2. EnteredIn(enteredAt, r)
    BY <1>0, <1>2, <2>1, HasPropEntered
  <2>3. PFOne(r, mp)
    BY <2>1, <2>2 DEF ProposalFacts, PFOne
  <2>4. /\ round[q] \in Nat /\ round'[q] \in Nat
        /\ valid[q].round \in Rounds \cup {-1}
        /\ First(enteredAt, r) \in Nat /\ sentTime[mp] \in Nat /\ now \in Nat
        /\ \A x \in rcvd[q] : x \in sent /\ x.sender \in Processes
                              /\ sentTime[x] <= now
    BY <1>0, <2>1, <2>2, FirstFacts, TypeFacts, TypeFactsPrime
    DEF Rounds, ProposalsFromProposerAmong, TermInv, RcvdInSent, SentSenders, SentTimeBounded
  <2>5. VCPre(r, q)
    BY <1>1, <2>0, <2>4 DEF VCPre, NextFrame
  <2>6. CASE valid'[q] = valid[q]
    <3>1. valid[q].round <= mp.vr \/ valid[q].value = mp.value
      BY <2>1, <2>2, <2>5 DEF ValidCompatible, VCPre
    <3>2. QED
      BY <2>6, <3>1
  <2>7. CASE valid'[q] # valid[q]
    <3>1. /\ valid'[q].round \in Rounds /\ valid'[q].value \in Values
          /\ SmallAmong(rcvd[q], valid'[q].round, valid'[q].value)
          /\ \/ /\ round'[q] = round[q]
                /\ \/ step'[q] = "precommit"
                   \/ valid'[q].round >= round[q]
                   \/ Proposer[round[q]] = q /\ ~ ProposedAmong(rcvd[q], q, round[q])
             \/ /\ round'[q] = valid'[q].round + 1
                /\ valid'[q].round >= round[q]
      BY <2>0, <2>7 DEF QFrame
    <3>2. round[q] < r \/ (round[q] = r /\ step[q] = "propose" /\ step'[q] = "propose")
      <4>1. CASE round'[q] = round[q]
        BY <1>1, <2>0, <2>4, <4>1 DEF VCPre, NextFrame
      \* L49: q leaves round valid'[q].round, which is at most r - 1.
      <4>2. CASE round'[q] # round[q]
        <5>1. round'[q] = valid'[q].round + 1 /\ valid'[q].round >= round[q]
          BY <3>1, <4>2
        <5>2. round'[q] <= r
          BY <1>1, <2>4 DEF VCPre
        <5>3. QED
          BY <2>4, <3>1, <5>1, <5>2 DEF Rounds
      <4>3. QED
        BY <4>1, <4>2
    <3>3. PICK mc \in rcvd[q] : /\ mc.type = "PRECOMMIT" /\ mc.round = valid'[q].round
                                /\ mc.value = valid'[q].value /\ mc.sender \in Correct
      BY <2>4, <3>1, SmallAmongCorrect
    <3>4. now < sentTime[mp] + TimeoutPrecommit(r)
      <4>1. /\ PrecommitDue(First(enteredAt, r), sentTime[mp]) < sentTime[mp] + TimeoutPrecommit(r)
            /\ First(enteredAt, r) + Delta + 1 < sentTime[mp] + TimeoutPrecommit(r)
        BY <1>2, <2>3, <2>4, DueArith DEF PFOne
      <4>2. CASE round[q] < r
        <5>1. now <= First(enteredAt, r) + Delta + 1
          BY <2>2, <4>2, CatchUpRound
        <5>2. QED
          BY <2>4, <4>1, <5>1
      <4>3. CASE round[q] = r /\ step[q] = "propose"
        <5>1. SUFFICES ASSUME now > PrecommitDue(First(enteredAt, r), sentTime[mp])
                       PROVE  FALSE
          BY <1>2, <2>3, <2>4, <4>1, DueArith DEF PFOne
        <5> USE <5>1
        <5>2. PICK m2 \in sent : m2.type = "PRECOMMIT" /\ m2.sender = q /\ m2.round = r
          BY <2>1, <2>2, <5>1 DEF AllPrecommitBy
        <5>3. QED
          BY <4>3, <5>2 DEF TermInv, ProposeStepFresh
      <4>4. QED
        BY <3>2, <4>2, <4>3
    <3>5. CASE valid'[q].round > r
      <4>1. mc \in sent
        BY <2>4, <3>3
      <4>2. mc.round <= r
        BY <1>0, <1>2, <2>1, <2>2, <3>4, <4>1, <3>3, NoHighLate
      <4>3. QED
        BY <3>1, <3>3, <3>5, <4>2 DEF Rounds
    <3>6. CASE valid'[q].round = r
      <4>1. mc \in sent
        BY <2>4, <3>3
      <4>2. mc.value = mp.value
        BY <2>1, <2>2, <3>3, <3>6, <4>1 DEF OnlyProposalValue
      <4>3. QED
        BY <3>3, <4>2
    <3>7. CASE valid'[q].round < r
      <4>1. round[q] < r
        <5>1. SUFFICES ASSUME round[q] = r /\ step'[q] = "propose" PROVE FALSE
          BY <3>2
        <5> USE <5>1
        <5>2. mp \in rcvd[q] \/ q # Proposer[r]
          BY <2>1 DEF TermInv, OwnSentRcvd, ProposalsFromProposerAmong
        <5>3. q = Proposer[r] => ProposedAmong(rcvd[q], q, round[q])
          BY <1>3, <5>1, <5>2 DEF ProposedAmong
        <5>4. QED
          BY <3>1, <3>7, <5>1, <5>3, TypeFacts DEF Rounds
      <4>2. now <= First(enteredAt, r) + Delta + 1
        BY <2>2, <4>1, CatchUpRound
      <4>3. rcvd[q] \subseteq SentBy(sent, sentTime, First(enteredAt, r) + Delta + 1)
        BY <2>4, <4>2, TypeFacts DEF SentBy
      <4>4. \A x \in SentBy(sent, sentTime, First(enteredAt, r) + Delta + 1) :
              x.sender \in Processes
        BY DEF SentBy, TermInv, SentSenders
      <4>5. SmallAmong(SentBy(sent, sentTime, First(enteredAt, r) + Delta + 1),
                       valid'[q].round, valid'[q].value)
        BY <3>1, <4>3, <4>4, AmongMono
      <4>6. QuorumsBelow(sent, sentTime, First(enteredAt, r) + Delta + 1, r, mp.vr)
        BY <2>3 DEF PFOne
      <4>7. QED
        BY <3>1, <3>7, <4>5, <4>6 DEF QuorumsBelow
    <3>8. QED
      BY <1>2, <3>1, <3>5, <3>6, <3>7 DEF Rounds
  <2>8. QED
    BY <2>6, <2>7
<1>7. QED
  BY <1>4, <1>5, <1>6

LEMMA DecideByStep ==
  ASSUME RCore, RCore', ProposalFacts, OnlyProposalValue, AllPrecommitBy,
         PrecommitFreshEarly, DecideBy, [TNext]_tvars
  PROVE  DecideBy'
<1>0. TermInv /\ TermInv' /\ ClockInv /\ NoDecision
  BY DEF RCore
<1> USE <1>0
<1>1. SUFFICES ASSUME NEW r \in Rounds, GoodRound(r), EnteredIn(enteredAt', r),
                      NEW mp \in ProposalsFromProposerAmong(sent', r)
               PROVE  now' <= PrecommitDue(First(enteredAt', r), sentTime'[mp]) + Delta
  BY DEF DecideBy
<1> USE <1>1
<1>2. /\ r \in Nat /\ r > 0 /\ Proposer[r] \in Correct /\ r > GST /\ GST \in Nat
      /\ Delta \in Nat /\ Delta >= 1
  BY GoodRoundFacts
<1> USE <1>2
<1>3. CASE ~ Tick /\ mp \notin sent
  <2>1. NextFrame
    BY <1>0, <1>3, NextFrameStep
  <2>2. sentTime'[mp] = now /\ now' = now /\ now \in Nat
    BY <1>3, <2>1, TypeFacts DEF NextFrame, ProposalsFromProposerAmong
  <2>3. First(enteredAt', r) \in Nat
    BY <1>0, <1>1, FirstNext
  <2>4. QED
    BY <1>2, <2>2, <2>3 DEF PrecommitDue, MaxOf
<1>4. CASE ~ Tick /\ mp \in sent
  <2>1. NextFrame
    BY <1>0, <1>4, NextFrameStep
  <2>2. mp \in ProposalsFromProposerAmong(sent, r)
    BY <1>4 DEF ProposalsFromProposerAmong
  <2>3. EnteredIn(enteredAt, r)
    BY <1>0, <1>2, <2>2, HasPropEntered
  <2>4. First(enteredAt', r) = First(enteredAt, r)
    BY <1>0, <2>3, FirstStable
  <2>5. now <= PrecommitDue(First(enteredAt, r), sentTime[mp]) + Delta
    BY <2>2, <2>3 DEF DecideBy
  <2>6. QED
    BY <1>4, <2>1, <2>4, <2>5 DEF NextFrame
<1>5. CASE Tick
  <2>0. /\ now' = now + 1
        /\ UNCHANGED <<round, step, valid, decision, sent, pc,
                       sentTime, rcvd, proposeTimer, waitTimer, pcDeadline, enteredAt>>
        /\ ~ \E x \in Correct : CanCompute(x)
    BY <1>5 DEF Tick
  <2>1. mp \in ProposalsFromProposerAmong(sent, r) /\ EnteredIn(enteredAt, r)
    BY <1>1, <2>0
  <2>2. PFOne(r, mp)
    BY <2>1 DEF ProposalFacts, PFOne
  <2>3. /\ First(enteredAt, r) \in Nat /\ sentTime[mp] \in Nat /\ now \in Nat
        /\ First(enteredAt, r) >= r
        /\ mp \in sent /\ mp.type = "PROPOSAL" /\ mp.value \in Values
    BY <2>1, FirstFacts, TypeFacts
    DEF ProposalsFromProposerAmong, TermInv, SentFieldTypes
  <2> DEFINE X == PrecommitDue(First(enteredAt, r), sentTime[mp])
  <2>4. /\ X \in Nat
        /\ X >= First(enteredAt, r) + Delta + 2
    BY <2>2, <2>3, DueArith DEF PFOne
  <2>5. now <= X + Delta
    BY <2>1 DEF DecideBy
  <2>6. CASE now < X + Delta
    BY <2>0, <2>3, <2>4, <2>6 DEF PrecommitDue
  <2>7. CASE now = X + Delta
    <3>1. PICK q0 \in Correct : TRUE
      BY CorrectNonEmpty
    <3>2. \A q \in Correct : \E m \in sent :
            /\ m.type = "PRECOMMIT" /\ m.sender = q /\ m.round = r
            /\ sentTime[m] <= X
      <4>1. now > X
        BY <1>2, <2>4, <2>7
      <4>2. QED
        BY <2>1, <4>1 DEF AllPrecommitBy
    <3>3. \A m \in sent : m.type = "PRECOMMIT" /\ m.sender \in Correct /\ m.round = r =>
            m.value = mp.value
      BY <2>1 DEF OnlyProposalValue
    <3>4. \A m \in sent : sentTime[m] <= X => m \in rcvd[q0]
      <4>1. SUFFICES ASSUME NEW m \in sent, sentTime[m] <= X PROVE m \in rcvd[q0]
        OBVIOUS
      <4> USE <4>1
      <4>2. DeliveryDeadline(m) <= X + Delta
        BY <1>2, <2>3, <2>4, <4>1, DeadlineLE
      <4>3. DeliveryDeadline(m) \in Nat
        BY <4>1, TypeFacts, TimeFacts DEF DeliveryDeadline
      <4>4. QED
        BY <1>5, <2>4, <2>7, <3>1, <4>2, <4>3, TickDelivered
    <3>5. LargeAmong(rcvd[q0], r, mp.value)
      <4>1. Correct \subseteq SendersAmong(rcvd[q0], r, mp.value)
        <5>1. SUFFICES ASSUME NEW q \in Correct PROVE q \in SendersAmong(rcvd[q0], r, mp.value)
          OBVIOUS
        <5> USE <5>1
        <5>2. PICK m \in sent : /\ m.type = "PRECOMMIT" /\ m.sender = q /\ m.round = r
                                /\ sentTime[m] <= X
          BY <3>2
        <5>3. m \in rcvd[q0] /\ m.value = mp.value
          BY <3>3, <3>4, <5>2
        <5>4. QED
          BY <5>2, <5>3 DEF SendersAmong
      <4>2. SendersAmong(rcvd[q0], r, mp.value) \in SUBSET Processes
        BY AmongProcesses DEF TermInv, RcvdInSent, SentSenders
      <4>3. /\ IsFiniteSet(SendersAmong(rcvd[q0], r, mp.value))
            /\ Cardinality(SendersAmong(rcvd[q0], r, mp.value)) \in Nat
        BY <4>2, SubsetOfProcesses
      <4>4. Cardinality(Correct) <= Cardinality(SendersAmong(rcvd[q0], r, mp.value))
        BY <4>1, <4>3, FS_Subset
      <4>5. QED
        BY <4>3, <4>4, CorrectNonEmpty, ProcessesFacts DEF LargeAmong
    <3>6. PICK m0 \in sent : /\ m0.type = "PRECOMMIT" /\ m0.sender = q0 /\ m0.round = r
                             /\ sentTime[m0] <= X
      BY <3>2
    <3>7. m0.value = mp.value /\ m0.value # nil
      BY <2>3, <3>3, <3>6, NilNotAValue
    <3>8. PICK rr \in Rounds :
            \E mf \in ProposalsFromProposerAmong(sent, rr) :
              mf.value = m0.value /\ mf.vr = -1 /\ sentTime[mf] <= sentTime[m0]
      BY <3>6, <3>7 DEF PrecommitFreshEarly
    <3>9. PICK mf \in ProposalsFromProposerAmong(sent, rr) :
            mf.value = m0.value /\ mf.vr = -1 /\ sentTime[mf] <= sentTime[m0]
      BY <3>8
    <3>10. mf \in rcvd[q0]
      <4>1. mf \in sent /\ sentTime[mf] \in Nat /\ sentTime[m0] \in Nat
        BY <3>9, TypeFacts DEF ProposalsFromProposerAmong
      <4>2. QED
        BY <2>4, <3>4, <3>6, <3>9, <4>1
    <3>11. GDecision(q0, mp.value)
      <4>1. decision[q0] # mp.value
        BY <1>0, <2>3, NilNotAValue DEF NoDecision
      <4>2. mf \in ProposalsFromProposerAmong(rcvd[q0], rr)
        BY <3>9, <3>10 DEF ProposalsFromProposerAmong
      <4>3. QED
        BY <1>1, <3>5, <3>7, <3>8, <3>9, <4>1, <4>2 DEF GDecision
    <3>12. CanCompute(q0)
      BY <2>3, <3>11, CanComputeSplit
    <3>13. QED
      BY <2>0, <3>12
  <2>8. QED
    BY <2>4, <2>5, <2>6, <2>7
<1>6. QED
  BY <1>3, <1>4, <1>5

LEMMA RCoreStutter ==
  ASSUME RCore, UNCHANGED tvars PROVE RCore'
<1>1. TermInv' /\ ClockInv' /\ NoDecision'
  BY StepStutter, ClockInvFrame DEF RCore, tvars, NoDecision
<1>2. RFrame
  BY FrameStutter DEF RCore
<1>3. RoundInv'
  BY <1>1, <1>2, CatchUpFrame, StepBoundFrame DEF RCore, RoundInv
<1>4. QED
  BY <1>1, <1>3 DEF RCore

LEMMA WithinRoundStep ==
  ASSUME RCore, RCore', WithinRoundInv, [TNext]_tvars
  PROVE  WithinRoundInv'
<1>0. /\ TermInv /\ TermInv'
      /\ EntryDeadline /\ PrecommitFreshEarly /\ EntryBound /\ ProposeBy /\ WaitLearned
      /\ ProposalFacts /\ ValidEarly /\ ValidCompatible /\ OnlyProposalValue
      /\ AllPrecommitBy /\ DecideBy
  BY DEF RCore, WithinRoundInv
<1> USE <1>0
<1>1. EntryDeadline'
  BY <1>0, EntryDeadlineStep
<1>2. PrecommitFreshEarly'
  BY <1>0, PrecommitFreshEarlyStep
<1>3. EntryBound'
  BY <1>0, EntryBoundStep
<1>4. ProposeBy'
  BY <1>0, ProposeByStep
<1>5. WaitLearned'
  BY <1>0, WaitLearnedStep
<1>6. ProposalFacts'
  BY <1>0, ProposalFactsStep
<1>7. ValidEarly'
  BY <1>0, ValidEarlyStep
<1>8. AllPrecommitBy'
  BY <1>0, AllPrecommitByStep
<1>9. OnlyProposalValue'
  BY <1>0, OnlyProposalValueStep
<1>10. ValidCompatible'
  BY <1>0, ValidCompatibleStep
<1>11. DecideBy'
  BY <1>0, DecideByStep
<1>12. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11
  DEF WithinRoundInv

(***************************************************************************)
(* The invariant under []NoDecision                                        *)
(***************************************************************************)

LEMMA WithinRoundNext ==
  ASSUME RCore, WithinRoundInv, [RNext]_tvars
  PROVE  WithinRoundInv'
<1>1. CASE RNext
  BY <1>1, WithinRoundStep DEF RNext
<1>2. CASE UNCHANGED tvars
  <2>1. RCore'
    BY <1>2, RCoreStutter
  <2>2. QED
    BY <1>2, <2>1, WithinRoundStep
<1>3. QED
  BY <1>1, <1>2

LEMMA BoxWithinRoundNext ==
  [](RCore /\ WithinRoundInv /\ [RNext]_tvars => WithinRoundInv')
<1>1. RCore /\ WithinRoundInv /\ [RNext]_tvars => WithinRoundInv'
  BY WithinRoundNext
<1>2. QED
  BY <1>1, PTL

THEOREM WithinRoundBox ==
  ASSUME TSpec, []NoDecision
  PROVE  [](RCore /\ WithinRoundInv)
<1>1. []RCore /\ [][RNext]_tvars
  BY RBox
<1>2. TInit
  BY DEF TSpec
<1>3. WithinRoundInv
  BY <1>2, InitWithinRound
<1>4. [](RCore /\ WithinRoundInv /\ [RNext]_tvars => WithinRoundInv')
  BY BoxWithinRoundNext
<1>5. []WithinRoundInv
  BY <1>1, <1>3, <1>4, PTL
<1>6. QED
  BY <1>1, <1>5, PTL

=============================================================================
