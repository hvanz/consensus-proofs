---------------- MODULE FastTendermintPartialSyncInv -----------------
(***************************************************************************)
(* The invariants of the termination proof. Definitions only.              *)
(*                                                                         *)
(* TLC checks these definitions in FastTendermintPartialSyncInvMC.         *)
(* The later proof modules prove them in TLAPS from TSpec. Both read this  *)
(* module, so the two tools check the same text. README.md gives the       *)
(* outline of the proof.                                                   *)
(*                                                                         *)
(* THE RULES OF FastTendermintInv.tla APPLY HERE.                          *)
(*                                                                         *)
(* 1. An operator that takes a round or a value also takes the state that  *)
(*    it reads as parameters. So its primed form has no primed             *)
(*    set-builder.                                                         *)
(* 2. An operator reads the fields of a message and never its shape. No    *)
(*    operator refers to Messages.                                         *)
(* 3. No set-builder has more than one bound variable.                     *)
(*                                                                         *)
(* No predicate here gives valid[p].round <= round[p]. That bound is       *)
(* ValidBounded, a separate theorem of FastTendermintSafetyProofs,         *)
(* and TLC checks it as MCValidAboveRound.                                 *)
(*                                                                         *)
(* THE T PREFIX. FastTendermintPartialSyncMC already defines               *)
(* TimerNotPassed and WaitTimerOwned. The harness extends both modules, so *)
(* the versions here have the names TTimerNotPassed and TWaitTimerOwned.   *)
(***************************************************************************)
EXTENDS FastTendermintPartialSync, FastTendermintInv

(***************************************************************************)
(* Operators over a message set                                            *)
(***************************************************************************)

\* L36: a proposal in S from the proposer of its round, with the value v and
\* vr = -1. The body is the first conjunct of TDecision with S = rcvd[p].
FreshProposalIn(S, v) ==
  \E r \in Rounds :
    \E m \in ProposalsFromProposerAmong(S, r) : m.value = v /\ m.vr = -1

\* The messages in E that became available at time t or earlier.
SentBy(E, st, t) == { m \in E : st[m] <= t }

(***************************************************************************)
(* Types                                                                   *)
(***************************************************************************)

\* LocalTypeOK, and the types of pc and of the seven timed variables. The
\* proofs use this in place of TypeOK, because TypeOK refers to Messages.
TLocalTypeOK ==
  /\ LocalTypeOK
  /\ TimedTypeOK

(***************************************************************************)
(* Messages and time                                                       *)
(***************************************************************************)

\* Each received message is in `sent`. All items use this. The quorums are
\* in rcvd[p], and the facts of FastTendermintInv are about `sent`.
RcvdInSent == \A p \in Correct : rcvd[p] \subseteq sent

\* Each message became available at now or earlier.
SentTimeBounded == \A m \in sent : sentTime[m] <= now

\* After its delivery deadline, a message is at each correct process.
\* Tick keeps this TRUE, because it cannot pass the
\* deadline of a pending message.
DeliveredByDeadline ==
  \A p \in Correct : \A m \in sent :
    now > DeliveryDeadline(m) => m \in rcvd[p]

\* TBroadcast delivers each message to its sender. Only a correct process
\* sends a message with a correct sender. The guards of TPropose and
\* TWaitForValidStep read rcvd[p], so the proofs need this.
OwnSentRcvd ==
  \A p \in Correct : \A m \in sent : m.sender = p => m \in rcvd[p]

\* A correct process proposes only in its current round. TWaitTimerOwned
\* needs this when TStartRound sets the wait timer.
CorrectProposalRound ==
  \A m \in sent :
    m.type = "PROPOSAL" /\ m.sender \in Correct =>
      m.round \in Rounds /\ m.round <= round[m.sender]

(***************************************************************************)
(* Quorums in rcvd                                                         *)
(***************************************************************************)

\* A valid round has its 2f + 1 precommits in rcvd[p]. L24 needs these
\* precommits at each receiver of a re-proposal.
ValidRcvdQuorum ==
  \A p \in Correct :
    valid[p].round >= 0 =>
      SmallAmong(rcvd[p], valid[p].round, valid[p].value)

\* A correct precommit for a value has a fresh proposal for that value in
\* `sent`. L36 needs this for a value that a re-proposal carries.
\* The induction step for TReProposal needs RcvdInSent, the 2f + 1
\* precommits of L24 with FaultBound, and this predicate itself. The
\* premise is m.value # nil, so the step needs no type of m.value.
PrecommitHasFresh ==
  \A m \in sent :
    m.type = "PRECOMMIT" /\ m.sender \in Correct /\ m.value # nil =>
      FreshProposalIn(sent, m.value)

\* The valid value has a fresh proposal in `sent`. The induction
\* step for this predicate needs PrecommitHasFresh, RcvdInSent and
\* FaultBound, because the valid value comes from 2f + 1 precommits.
ValidHasFresh ==
  \A p \in Correct :
    valid[p].round >= 0 /\ valid[p].value # nil =>
      FreshProposalIn(sent, valid[p].value)

\* The types of the fields of each message in `sent`. The
\* induction step for TFaultyStep needs the assumption MessageFields.
SentFieldTypes ==
  \A m \in sent :
    /\ m.type   \in {"PROPOSAL", "PRECOMMIT"}
    /\ m.sender \in Processes
    /\ m.round  \in Rounds
    /\ m.type = "PROPOSAL"  => m.value \in Values /\ m.vr \in Rounds \cup {-1}
    /\ m.type = "PRECOMMIT" => m.value \in Values \cup {nil}

\* A valid round of 0 or more has a value, and the valid round -1 has nil.
\* Lemma 6 needs this for the value of the correct proposer. The
\* induction step for TReProposal needs SentFieldTypes and RcvdInSent.
ValidValueType ==
  \A p \in Correct :
    /\ valid[p].round >= 0  => valid[p].value \in Values
    /\ valid[p].round = -1 => valid[p].value = nil

\* L34: a precommit timer that L35 scheduled has its n - f precommits of
\* round r in rcvd[p].
ScheduledQuorum ==
  \A p \in Correct : \A r \in Rounds :
    pc[p][r] # "off" => LargeAnyAmong(rcvd[p], r)

\* The n - f precommits of ScheduledQuorum became available before L35
\* scheduled the timer, that is at pcDeadline[p][r] - TimeoutPrecommit(r)
\* or earlier.
ScheduledQuorumEarly ==
  \A p \in Correct : \A r \in Rounds :
    pc[p][r] # "off" =>
      LargeAnyAmong(SentBy(rcvd[p], sentTime,
                           pcDeadline[p][r] - TimeoutPrecommit(r)), r)

\* A decided process holds the fresh proposal and the n - f precommits of
\* L36 in rcvd[p], so also in `sent`.
DecisionInRcvd ==
  \A p \in Correct :
    decision[p] # nil =>
      /\ FreshProposalIn(rcvd[p], decision[p])
      /\ \E r \in Rounds : LargeAmong(rcvd[p], r, decision[p])

(***************************************************************************)
(* Timers                                                                  *)
(***************************************************************************)

\* The clock is at or below the deadline of each live timer. The
\* induction step for Tick needs TWaitTimerOwned, because an expired wait
\* timer must enable TPropose and so stop Tick.
TTimerNotPassed ==
  \A p \in Correct :
    /\ proposeTimer[p] # OFF => now <= proposeTimer[p]
    /\ waitTimer[p] # OFF => now <= waitTimer[p]
    /\ \A r \in Rounds : pc[p][r] = "on" => now <= pcDeadline[p][r]

\* Only the proposer of a round above 0 that did not propose waits. A stale
\* wait cannot enable TPropose in a new round. The induction step
\* for this predicate needs OwnSentRcvd, RcvdInSent and CorrectProposalRound.
TWaitTimerOwned ==
  \A p \in Correct :
    waitTimer[p] # OFF =>
      /\ Proposer[round[p]] = p
      /\ round[p] > 0
      /\ ~ ProposedAmong(rcvd[p], p, round[p])

\* L17: the propose timer expires TimeoutPropose(round_p) after the entry
\* into round_p. The proposer of round_p has no propose timer.
ProposeTimerExact ==
  \A p \in Correct :
    proposeTimer[p] # OFF =>
      /\ Proposer[round[p]] # p
      /\ proposeTimer[p] = enteredAt[p][round[p]] + TimeoutPropose(round[p])

\* L10: the wait ends TimeoutPrecommit(round_p) after the entry into
\* round_p.
WaitTimerExact ==
  \A p \in Correct :
    waitTimer[p] # OFF =>
      waitTimer[p] = enteredAt[p][round[p]] + TimeoutPrecommit(round[p])

\* L35: an armed precommit timer expires at most TimeoutPrecommit(r) after
\* now.
PcDeadlineBound ==
  \A p \in Correct : \A r \in Rounds :
    pc[p][r] = "on" => pcDeadline[p][r] <= now + TimeoutPrecommit(r)

\* L35: a scheduled precommit timer of round r expires at least
\* TimeoutPrecommit(r) after the entry of a correct process into round r.
\* The induction step for this predicate needs the n - f
\* precommits of the guard, RcvdInSent, FaultBound, PrecommitEntered and
\* EntryHistory. The n - f precommits include a correct precommit.
PcDeadlineLower ==
  \A p \in Correct : \A r \in Rounds :
    pc[p][r] # "off" =>
      \E q \in Correct :
        /\ enteredAt[q][r] # OFF
        /\ enteredAt[q][r] + TimeoutPrecommit(r) <= pcDeadline[p][r]

(***************************************************************************)
(* Round entries                                                           *)
(***************************************************************************)

\* A process entered its current round, each entry is at now or earlier,
\* and no entry is above the current round. So TStartRound writes each
\* entry once.
EntryHistory ==
  \A p \in Correct :
    /\ enteredAt[p][round[p]] # OFF
    /\ \A r \in Rounds :
         /\ enteredAt[p][r] # OFF => enteredAt[p][r] <= now
         /\ r > round[p] => enteredAt[p][r] = OFF

\* An entry into round r > 0 is TimeoutPrecommit(r - 1) or more after the
\* entry of a correct process into round r - 1. The induction
\* step for this predicate needs PcDeadlineLower and EntryHistory.
EntryChain ==
  \A p \in Correct : \A r \in Rounds :
    r > 0 /\ enteredAt[p][r] # OFF =>
      \E q \in Correct :
        /\ enteredAt[q][r - 1] # OFF
        /\ enteredAt[q][r - 1] + TimeoutPrecommit(r - 1) <= enteredAt[p][r]

\* A correct precommit of round r means that its sender entered round r.
\* The induction step for this predicate needs
\* EntryHistory.
PrecommitEntered ==
  \A m \in sent :
    m.type = "PRECOMMIT" /\ m.sender \in Correct =>
      enteredAt[m.sender][m.round] # OFF

\* A valid round was entered by a correct process. So before the first
\* entry into round r, each valid round is below r. The induction
\* step for this predicate needs the 2f + 1 precommits of the guard,
\* RcvdInSent, PrecommitEntered and FaultBound.
ValidRoundEntered ==
  \A p \in Correct :
    valid[p].round >= 0 =>
      \E q \in Correct : enteredAt[q][valid[p].round] # OFF

\* A process in the step "precommit" sent its precommit of the current
\* round.
PrecommitStepSent ==
  \A p \in Correct :
    step[p] = "precommit" =>
      \E m \in sent : /\ m.type   = "PRECOMMIT"
                      /\ m.sender = p
                      /\ m.round  = round[p]

\* An expired precommit timer of round r: L47 was FALSE, or the process
\* left round r.
PcDoneLeft ==
  \A p \in Correct : \A r \in Rounds :
    pc[p][r] = "done" => decision[p] # nil \/ round[p] > r

\* A correct precommit of round r follows the proposal of round r, or the
\* expiry of the propose timer of round r. L20 and L28 need the
\* proposal in rcvd. L44 needs the propose timer. The induction step for
\* this predicate needs RcvdInSent, SentTimeBounded and ProposeTimerExact.
PrecommitAfterProposalOrTimeout ==
  \A m \in sent :
    m.type = "PRECOMMIT" /\ m.sender \in Correct =>
      \/ \E mp \in ProposalsFromProposerAmong(sent, m.round) :
           sentTime[mp] <= sentTime[m]
      \/ sentTime[m] >= enteredAt[m.sender][m.round] + TimeoutPropose(m.round)

(***************************************************************************)
(* The conjunction                                                         *)
(***************************************************************************)
TermInv ==
  /\ TLocalTypeOK
  /\ SentSenders
  /\ RcvdInSent
  /\ SentTimeBounded
  /\ DeliveredByDeadline
  /\ OwnSentRcvd
  /\ CorrectProposalRound
  /\ CorrectPrecommitRound
  /\ ProposeStepFresh
  /\ VoteUnique
  /\ ValidRcvdQuorum
  /\ PrecommitHasFresh
  /\ ValidHasFresh
  /\ SentFieldTypes
  /\ ValidValueType
  /\ ScheduledQuorum
  /\ ScheduledQuorumEarly
  /\ DecisionInRcvd
  /\ TTimerNotPassed
  /\ TWaitTimerOwned
  /\ ProposeTimerExact
  /\ WaitTimerExact
  /\ PcDeadlineBound
  /\ PcDeadlineLower
  /\ EntryHistory
  /\ EntryChain
  /\ PrecommitEntered
  /\ ValidRoundEntered
  /\ PrecommitStepSent
  /\ PcDoneLeft
  /\ PrecommitAfterProposalOrTimeout

(***************************************************************************)
(* Clock progress                                                          *)
(*                                                                         *)
(* The proof of clock progress needs the predicates below, together with   *)
(* TermInv. They show that a state has a live timer when no correct        *)
(* process can compute and each message is delivered. They are not in      *)
(* TermInv, so the proof of TermInv does not change.                       *)
(***************************************************************************)

\* L16 and L17: a process that is not the proposer of its round has a
\* propose timer while it is in the step "propose". Only L42 stops this
\* timer, and L45 then sets the step to "precommit".
ProposeStepTimer ==
  \A p \in Correct :
    step[p] = "propose" /\ Proposer[round[p]] # p => proposeTimer[p] # OFF

\* L13 to L15: a correct proposal with vr >= 0 carries the valid pair of its
\* sender. The 2f + 1 precommits of that pair stay in rcvd of the sender.
ProposalBacked ==
  \A m \in sent :
    m.type = "PROPOSAL" /\ m.sender \in Correct /\ m.vr >= 0 =>
      SmallAmong(rcvd[m.sender], m.vr, m.value)

\* L20 and L28: a correct precommit for a value follows a proposal for that
\* value from the proposer of the round. The vr of that proposal is below
\* the round, because L18 needs vr = -1 and L24 needs vr < round_p.
PrecommitHasProposal ==
  \A m \in sent :
    m.type = "PRECOMMIT" /\ m.sender \in Correct /\ m.value # nil =>
      \E mp \in ProposalsFromProposerAmong(sent, m.round) :
        mp.value = m.value /\ mp.vr < m.round

\* L5: a correct process sends one proposal in a round, at most.
ProposalUnique ==
  \A m1, m2 \in sent :
    /\ m1.type = "PROPOSAL" /\ m2.type = "PROPOSAL"
    /\ m1.sender = m2.sender /\ m1.sender \in Correct /\ m1.round = m2.round
    => m1 = m2

\* L48: a process enters a round above 0 only when the precommit timer of
\* the round before expires. That expiry sets the timer to "done".
RoundEnteredByTimer ==
  \A p \in Correct : round[p] > 0 => pc[p][round[p] - 1] # "off"

ClockInv ==
  /\ ProposeStepTimer
  /\ ProposalBacked
  /\ PrecommitHasProposal
  /\ ProposalUnique
  /\ RoundEnteredByTimer

(***************************************************************************)
(* The measures of clock progress                                          *)
(*                                                                         *)
(* Work(...) is the set of the steps that the correct processes can still  *)
(* do at the time c. An item is a process, a tag and a round in 0..c. A    *)
(* correct step at the time c removes one item or more. No step at the     *)
(* time c adds an item. The rounds of the correct processes, the valid     *)
(* rounds and the rounds of the scheduled timers are at c or below, so the *)
(* items of 0..c are sufficient. The intersection with Rounds is for       *)
(* TLC, where Rounds is finite. In the specification, Rounds is Nat.       *)
(*                                                                         *)
(* The tags:                                                               *)
(*   "step" : the step "propose" of round r is not done.                   *)
(*   "prop" : the proposal of p in round r is not sent (L15).              *)
(*   "valid" : valid_p.round is below r (L27, L33, L41, L49).              *)
(*   "off" : the precommit timer of round r is not scheduled (L35).        *)
(*   "on" : the precommit timer of round r did not expire (L46). "timer" : *)
(*   the propose timer is live, and its deadline is at c or                *)
(*             before (L42).                                               *)
(***************************************************************************)
WorkTags == {"step", "prop", "valid", "off", "on", "timer"}

WorkLive(rd, st, vl, pcv, rc, pt, c, p, t, r) ==
  \/ t = "step"  /\ (rd[p] < r \/ (rd[p] = r /\ st[p] = "propose"))
  \/ t = "prop"  /\ (rd[p] < r \/ (rd[p] = r /\ ~ ProposedAmong(rc[p], p, r)))
  \/ t = "valid" /\ vl[p].round < r
  \/ t = "off"   /\ pcv[p][r] = "off"
  \/ t = "on"    /\ pcv[p][r] # "done"
  \/ t = "timer" /\ pt[p] # OFF /\ pt[p] <= c

Work(rd, st, vl, pcv, rc, pt, c) ==
  { w \in Correct \X (WorkTags \X ((0..c) \cap Rounds)) :
      WorkLive(rd, st, vl, pcv, rc, pt, c, w[1], w[2][1], w[2][2]) }

\* The correct processes that did not receive a message that became
\* available before the time c, or a message from a correct sender. At the
\* time c, a faulty step adds no process to this set, because its message
\* becomes available at c.
Undelivered(snt, st, rc, c) ==
  { q \in Correct :
      \E m \in snt : m \notin rc[q] /\ (st[m] < c \/ m.sender \in Correct) }

\* No correct process decided.
NoDecision == \A p \in Correct : decision[p] = nil

=============================================================================
