----------- MODULE FastTendermintPartialSyncInvWithinRound -----------
(***************************************************************************)
(* The invariants of one good round. Definitions only.                     *)
(*                                                                         *)
(* TLC checks these definitions in FastTendermintPartialSyncInvMC.         *)
(* The module FastTendermintPartialSyncTerminationWithinRoundInv           *)
(* proves them in TLAPS under []NoDecision. The rules of                   *)
(* FastTendermintPartialSyncInv.tla apply here.                            *)
(*                                                                         *)
(* NOTATION. For a round r, p is Proposer[r], F is First(enteredAt, r),    *)
(* D is Delta, Tc is TimeoutPrecommit(r) and Tp is TimeoutPropose(r). mp   *)
(* is the proposal of p in round r, and tp is its send time.               *)
(*                                                                         *)
(* THE INVARIANTS                                                          *)
(*                                                                         *)
(*   EntryDeadline      an entry follows the expiry of a timer.            *)
(*   EntryBound         each correct entry is by F + D + 1.                *)
(*   ProposeBy          p proposes by F + D + 1 + Tc.                      *)
(*   WaitLearned        Lemma 5: at the end of the wait, p has             *)
(*                      each quorum that was sent by F + D + 1.            *)
(*   ProposalFacts      Lemma 5: the time and the vr of mp.                *)
(*   ValidEarly         Lemma 5: the valid quorum of a process             *)
(*                      that waits for mp was sent by F + D + 1.           *)
(*   ValidCompatible    Lemma 5: before its precommit of round r,          *)
(*                      each correct process accepts mp (L19, L25).        *)
(*   OnlyProposalValue  Lemma 6: each correct precommit of round           *)
(*                      r is for the value of mp.                          *)
(*   AllPrecommitBy     Lemma 6: each correct process precommits           *)
(*                      in round r by PrecommitDue(F, tp).                 *)
(*   DecideBy           Lemma 6: with no decision, the clock is            *)
(*                      at or below PrecommitDue(F, tp) + D.               *)
(*   PrecommitFreshEarly a fresh proposal for the value of a               *)
(*                      correct precommit was sent before it.              *)
(*                                                                         *)
(* The time bounds have the form of the Tendermint proofs: a fact holds    *)
(* after a bound (maximal progress), or the clock is below a bound. Each   *)
(* one has the hypothesis GoodRound(r), and not Good(r). Good(r) gives     *)
(* GoodRound(r) under TerminationConditions. With GoodRound(r), TLC can    *)
(* check the invariants at round 1, where Good(1) is FALSE.                *)
(*                                                                         *)
(* DISCRETE TIME. The bounds of GoodRound are one unit above conditions    *)
(* (3) and (4) of Lemma 6. The catch-up bound of CatchUpInv is one unit    *)
(* late, and a message is sure to be in rcvd only after its deadline.      *)
(*                                                                         *)
(* THE INVARIANTS HOLD UNDER NoDecision. A decided process does not go to  *)
(* the next round (L47), so DecideBy is FALSE after a decision. TLC checks *)
(* NoDecision => WithinRoundInv. ~NoDecision is stable, so this is the     *)
(* same check.                                                             *)
(***************************************************************************)
EXTENDS FastTendermintPartialSyncInvRound

(***************************************************************************)
(* The round and its first entry                                           *)
(***************************************************************************)

\* The good round of the proof: after GST, above the timeout bound,
\* and with a correct proposer.
Good(r) ==
  /\ r > GST + 1
  /\ r > 2 * Delta + T0Precommit
  /\ Proposer[r] \in Correct

\* The conditions that the invariants use. Lemma GoodRoundFromGood gives
\* them from Good(r) and TerminationConditions.
GoodRound(r) ==
  /\ r > GST
  /\ Proposer[r] \in Correct
  /\ TimeoutPrecommit(r) >= 2 * Delta + 2
  /\ TimeoutPropose(r) >= TimeoutPrecommit(r) + 2 * Delta + 2

\* A correct process entered round r.
EnteredIn(ea, r) == \E q \in Correct : ea[q][r] # OFF

\* The entry times of the correct processes into round r.
EntryTimes(ea, r) == { ea[q][r] : q \in Correct } \ {OFF}

\* The first entry time of a correct process into round r.
First(ea, r) ==
  CHOOSE t \in EntryTimes(ea, r) :
    \A q \in Correct : ea[q][r] # OFF => t <= ea[q][r]

\* The larger of two numbers.
MaxOf(a, b) == IF a >= b THEN a ELSE b

\* Each quorum of 2f + 1 precommits for a value in a round below r, in the
\* messages of snt that were sent at the time t or before, has its round at
\* or below x.
QuorumsBelow(snt, st, t, r, x) ==
  \A rr \in Rounds, vv \in Values :
    rr < r /\ SmallAmong(SentBy(snt, st, t), rr, vv) => rr <= x

\* Each correct process precommits in round r by this time. F is the first
\* entry, and t is the send time of the proposal.
PrecommitDue(F, t) == MaxOf(t + Delta, F + Delta + 2)

(***************************************************************************)
(* Invariants that do not depend on a round                                *)
(***************************************************************************)

\* L46 to L48: a process enters round r > 0 when its timer of round r - 1
\* expires. So the timer was scheduled, and its deadline is at or before
\* the entry.
EntryDeadline ==
  \A q \in Correct : \A r \in Rounds :
    r > 0 /\ enteredAt[q][r] # OFF =>
      /\ pc[q][r - 1] # "off"
      /\ pcDeadline[q][r - 1] <= enteredAt[q][r]

\* L20 and L28: a correct precommit for a value comes after a fresh
\* proposal for that value. L28 uses the 2f + 1 precommits of L24, and one
\* of them is correct.
PrecommitFreshEarly ==
  \A m \in sent :
    m.type = "PRECOMMIT" /\ m.sender \in Correct /\ m.value # nil =>
      \E rr \in Rounds : \E mf \in ProposalsFromProposerAmong(sent, rr) :
        /\ mf.value = m.value
        /\ mf.vr = -1
        /\ sentTime[mf] <= sentTime[m]

(***************************************************************************)
(* Invariants of one good round r                                          *)
(***************************************************************************)

\* Each correct process enters round r by F + D + 1. CatchUpInv
\* gives the bound from the n - f precommits of round r - 1 that started
\* the timer of the first entrant. They were sent at F - Tc(r - 1) or
\* before, and that time is after GST.
EntryBound ==
  \A r \in Rounds :
    GoodRound(r) /\ EnteredIn(enteredAt, r) =>
      \A q \in Correct :
        enteredAt[q][r] # OFF => enteredAt[q][r] <= First(enteredAt, r) + Delta + 1

\* p enters round r by F + D + 1, and its wait (L10, L39) ends Tc
\* later. Then TPropose is enabled, and Tick is not.
ProposeBy ==
  \A r \in Rounds :
    /\ GoodRound(r) /\ EnteredIn(enteredAt, r)
    /\ ProposalsFromProposerAmong(sent, r) = {}
    => now <= First(enteredAt, r) + Delta + 1 + TimeoutPrecommit(r)

\* Lemma 5. A quorum that was sent by F + D + 1 has its deadline at
\* F + 2D + 1 or before. The wait of p ends at F + Tc or later, which is
\* after that deadline. At the Tick to the end of the wait, L40 is not
\* enabled. So the valid round of p is r - 1 or more, or it is at or
\* above the round of each such quorum.
WaitLearned ==
  \A r \in Rounds :
    /\ GoodRound(r) /\ EnteredIn(enteredAt, r)
    /\ round[Proposer[r]] = r
    /\ ProposalsFromProposerAmong(sent, r) = {}
    => /\ waitTimer[Proposer[r]] # OFF
       /\ now >= waitTimer[Proposer[r]] =>
            \/ valid[Proposer[r]].round >= r - 1
            \/ QuorumsBelow(sent, sentTime, First(enteredAt, r) + Delta + 1, r,
                            valid[Proposer[r]].round)

\* Lemma 5. The facts about mp:
\* 1. it is sent between F and F + D + 1 + Tc (ProposeBy);
\* 2. its vr is below r, because no correct process precommits in round r
\*    or above before mp;
\* 3. its vr is r - 1 or more, or it is sent after F + D + 1;
\* 4. its vr is at or above the round of each quorum of a round below r
\*    that was sent by F + D + 1 (WaitLearned);
\* 5. the 2f + 1 precommits of its vr were in rcvd[p] when p sent mp;
\* 6. a fresh proposal has a value that Validate accepts (L12).
ProposalFacts ==
  \A r \in Rounds :
    GoodRound(r) /\ EnteredIn(enteredAt, r) =>
      \A mp \in ProposalsFromProposerAmong(sent, r) :
        /\ First(enteredAt, r) <= sentTime[mp]
        /\ sentTime[mp] <= First(enteredAt, r) + Delta + 1 + TimeoutPrecommit(r)
        /\ mp.vr < r
        /\ mp.vr >= r - 1 \/ sentTime[mp] > First(enteredAt, r) + Delta + 1
        /\ QuorumsBelow(sent, sentTime, First(enteredAt, r) + Delta + 1, r, mp.vr)
        /\ mp.vr >= 0 =>
             SmallAmong(SentBy(rcvd[Proposer[r]], sentTime, sentTime[mp]), mp.vr, mp.value)
        /\ mp.vr = -1 => Validate(mp.value)

\* Lemma 5. A correct process that is below round r, or in round r
\* in the step "propose" and not the proposer, holds a valid round below r
\* only from a quorum that was in rcvd by F + D + 1. Below round r, the
\* clock is at or below F + D + 1. In round r, before L23 or L31,
\* only L33 and L49 change valid, and they set a round of r or more.
ValidEarly ==
  \A r \in Rounds :
    GoodRound(r) /\ EnteredIn(enteredAt, r) =>
      \A q \in Correct :
        /\ \/ round[q] < r
           \/ round[q] = r /\ step[q] = "propose" /\ q # Proposer[r]
        /\ 0 <= valid[q].round /\ valid[q].round < r
        => SmallAmong(SentBy(rcvd[q], sentTime, First(enteredAt, r) + Delta + 1),
                      valid[q].round, valid[q].value)

\* Lemma 5. Before its precommit of round r, each correct process
\* has a valid round at or below the vr of mp, or the value of mp. So L19
\* and L25 are TRUE when it receives mp.
ValidCompatible ==
  \A r \in Rounds :
    GoodRound(r) /\ EnteredIn(enteredAt, r) =>
      \A mp \in ProposalsFromProposerAmong(sent, r) : \A q \in Correct :
        round[q] < r \/ (round[q] = r /\ step[q] = "propose") =>
          valid[q].round <= mp.vr \/ valid[q].value = mp.value

\* Lemma 6. Each correct precommit of round r is for the value of
\* mp. L20 and L28 send that value (ValidCompatible). L44 does not fire,
\* because the propose timer expires at F + Tp or later, after
\* PrecommitDue(F, tp).
OnlyProposalValue ==
  \A r \in Rounds :
    GoodRound(r) /\ EnteredIn(enteredAt, r) =>
      \A mp \in ProposalsFromProposerAmong(sent, r) : \A m \in sent :
        m.type = "PRECOMMIT" /\ m.sender \in Correct /\ m.round = r =>
          m.value = mp.value

\* Lemma 6. mp and the 2f + 1 precommits of its vr arrive by
\* tp + D. Each correct process is in round r after F + D + 1, and no
\* correct process is above round r before tp + Tc. So at the Tick after
\* PrecommitDue(F, tp), L18 or L24 is not enabled, and each correct
\* process sent its precommit of round r.
AllPrecommitBy ==
  \A r \in Rounds :
    GoodRound(r) /\ EnteredIn(enteredAt, r) =>
      \A mp \in ProposalsFromProposerAmong(sent, r) :
        now > PrecommitDue(First(enteredAt, r), sentTime[mp]) =>
          \A q \in Correct : \E m \in sent :
            /\ m.type = "PRECOMMIT" /\ m.sender = q /\ m.round = r
            /\ sentTime[m] <= PrecommitDue(First(enteredAt, r), sentTime[mp])

\* Lemma 6. With no decision, the clock is at or below
\* PrecommitDue(F, tp) + D. At that time each correct process holds the
\* n - f precommits for the value of mp and a fresh proposal for it. Then
\* L36 is enabled, and Tick is not.
DecideBy ==
  \A r \in Rounds :
    GoodRound(r) /\ EnteredIn(enteredAt, r) =>
      \A mp \in ProposalsFromProposerAmong(sent, r) :
        now <= PrecommitDue(First(enteredAt, r), sentTime[mp]) + Delta

(***************************************************************************)
(* The conjunction                                                         *)
(***************************************************************************)
WithinRoundInv ==
  /\ EntryDeadline
  /\ PrecommitFreshEarly
  /\ EntryBound
  /\ ProposeBy
  /\ WaitLearned
  /\ ProposalFacts
  /\ ValidEarly
  /\ ValidCompatible
  /\ OnlyProposalValue
  /\ AllPrecommitBy
  /\ DecideBy

\* The bound of GoodRoundDecides. With no decision, the clock does not
\* pass F + Tc + 3D + 1.
DecisionBound(r) == TimeoutPrecommit(r) + 3 * Delta + 1

=============================================================================
