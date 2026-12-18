------ MODULE FastTendermintPartialSyncTerminationRoundProgress ------
(***************************************************************************)
(* Round progress for the timed specification.                             *)
(*                                                                         *)
(* The main theorems are at the end of this module:                        *)
(*   RoundsUnbounded ==                                                    *)
(*     TSpec => \A r \in Rounds :                                          *)
(*       ([]NoDecision => <>(\E p \in Correct : round[p] >= r))            *)
(*   EachRoundEntered ==                                                   *)
(*     TSpec => \A r \in Rounds :                                          *)
(*       ([]NoDecision => <>(\E p \in Correct : enteredAt[p][r] # OFF))    *)
(*                                                                         *)
(* Rounds is Nat. So RoundsUnbounded has no top round, and the theorem has *)
(* no premise about a top round.                                           *)
(*                                                                         *)
(* THE ARGUMENT. Assume that no correct process decides. Let r be a round, *)
(* and let p be a correct process in round r. These are the steps:         *)
(*                                                                         *)
(* 1. Catch-up. If r > 0, then p entered round r through the timer of      *)
(*    round r - 1 (L48). That timer needs n - f precommits of round r - 1  *)
(*    in rcvd[p] (L34). After their delivery deadline, each correct        *)
(*    process has them. So L34 fires for round r - 1 at each correct       *)
(*    process q with round_q <= r - 1, or the timer of q is already        *)
(*    scheduled. The timer expires TimeoutPrecommit(r - 1) later, and q    *)
(*    enters round r (L46 to L48). CatchUpInv gives this as a time bound.  *)
(*    Algorithm 1 has no rule that skips rounds on f + 1 messages. So the  *)
(*    catch-up uses only the n - f precommits of round r - 1.              *)
(* 2. Precommits in round r. Each correct process is now in round r or     *)
(*    above. If no correct process is above r, then each one is in round   *)
(*    r, the highest round. Such a process leaves the step "propose" by    *)
(*    TimeoutPropose(r) + TimeoutPrecommit(r) after its entry (StepBound). *)
(*    So each correct process sends a precommit of round r (L20, L22,      *)
(*    L28, L30 or L44).                                                    *)
(* 3. The timer of round r. These precommits have |Correct| >= n - f       *)
(*    senders. After their delivery deadline, the catch-up of step 1 for   *)
(*    round r puts each correct process above round r.                     *)
(*                                                                         *)
(* Each step gives a time bound from the current state. The clock passes   *)
(* each bound (ClockReaches). So a correct process is in round r + 1 or    *)
(* above. An induction on r gives RoundsUnbounded.                         *)
(*                                                                         *)
(* EachRoundEntered. A correct process enters a round r' > 0 only after a  *)
(* correct process entered round r' - 1 (EntryChain). So if a correct      *)
(* process is in round r or above, a correct process entered round r.      *)
(*                                                                         *)
(* THE NAMES. tlapm does not match two temporal formulas that differ in    *)
(* the name of a bound variable or of a constant. So each theorem here     *)
(* uses s for the round of a quorum, t for its due time, c for an entry    *)
(* time, and r for the round. A step introduces s with PICK when it needs  *)
(* r - 1 or r in the place of s.                                           *)
(*                                                                         *)
(* NO PROOF HERE UNFOLDS Messages, Proposals OR Precommits.                *)
(***************************************************************************)
EXTENDS FastTendermintPartialSyncTerminationNonZeno,
        FastTendermintPartialSyncTerminationRoundInv

(***************************************************************************)
(* Definitions                                                             *)
(***************************************************************************)

\* The invariants and the hypothesis of the proof.
RCore == TermInv /\ ClockInv /\ RoundInv /\ NoDecision

\* The steps of TSpec under []NoDecision.
RNext == TNext /\ RCore /\ RCore'

\* A correct process is in round r or above.
SomeAtLeast(r) == \E p \in Correct : round[p] >= r

\* Each correct process is in round r or above.
AllAtLeast(r) == \A q \in Correct : round[q] >= r

\* Each correct process is above round s.
AllAbove(s) == \A q \in Correct : round[q] > s

\* n - f precommits of round s are due before the time t.
DueQuorum(s, t) == LargeAnyAmong(DueBefore(sent, sentTime, t), s)

\* Each correct process is above round r, or it entered round r at the
\* time c or before.
EnteredBy(r, c) ==
  \A q \in Correct :
    \/ round[q] > r
    \/ round[q] = r /\ enteredAt[q][r] <= c

\* Each correct process sent a precommit of round r.
AllPrecommitted(r) ==
  \A q \in Correct :
    \E m \in sent : m.type = "PRECOMMIT" /\ m.sender = q /\ m.round = r

\* A correct process entered round r.
SomeEntered(r) == \E p \in Correct : enteredAt[p][r] # OFF

\* The clock reaches x. A proof step instantiates ClockReaches with this
\* operator hidden, because tlapm does not instantiate a bound variable
\* inside a temporal formula.
ClockAt(x) == <>(now >= x)

(***************************************************************************)
(* State facts                                                             *)
(***************************************************************************)

\* At a time X after the delivery deadline of each message in `sent`, each
\* message in `sent` is due.
LEMMA DueAll ==
  ASSUME TermInv, NEW X, X = (IF now >= GST THEN now ELSE GST) + Delta + 1
  PROVE  X \in Nat /\ DueBefore(sent, sentTime, X) = sent
<1>1. /\ now \in Nat /\ sentTime \in [sent -> Nat]
      /\ \A m \in sent : sentTime[m] <= now
  BY TypeFacts DEF TermInv, SentTimeBounded
<1>2. X \in Nat
  BY <1>1, TimeFacts
<1>3. \A m \in sent : (IF sentTime[m] >= GST THEN sentTime[m] ELSE GST) + Delta < X
  BY <1>1, TimeFacts
<1>4. QED
  BY <1>2, <1>3 DEF DueBefore

\* The n - f senders of round s in rcvd[p] are also n - f senders in `sent`.
LEMMA SentQuorum ==
  ASSUME TermInv, NEW p \in Correct, NEW s, LargeAnyAmong(rcvd[p], s)
  PROVE  LargeAnyAmong(sent, s)
<1>1. rcvd[p] \subseteq sent /\ \A m \in sent : m.sender \in Processes
  BY DEF TermInv, RcvdInSent, SentSenders
<1>2. QED
  BY <1>1, AmongMono

\* Step 1 of the argument, at the time bound: each correct process is above
\* round s.
LEMMA CatchUpState ==
  ASSUME RCore, NEW s \in Rounds, NEW t \in Nat, DueQuorum(s, t),
         now >= t + TimeoutPrecommit(s) + 1
  PROVE  AllAbove(s)
<1>1. SUFFICES ASSUME NEW q \in Correct PROVE round[q] > s
  BY DEF AllAbove
<1>2. /\ now \in Nat /\ TimeoutPrecommit(s) \in Nat
      /\ pcDeadline[q][s] \in Nat /\ round[q] \in Nat
  BY TypeFacts, TimeFacts DEF RCore, Rounds
<1>3. t \in 0..now
  BY <1>2
<1>4. \/ round[q] > s
      \/ pc[q][s] = "done"
      \/ pc[q][s] = "on" /\ pcDeadline[q][s] <= t + TimeoutPrecommit(s)
  BY <1>3 DEF RCore, RoundInv, CatchUpInv, DueQuorum
<1>5. CASE pc[q][s] = "on" /\ pcDeadline[q][s] <= t + TimeoutPrecommit(s)
  <2>1. now <= pcDeadline[q][s]
    BY <1>5 DEF RCore, TermInv, TTimerNotPassed
  <2>2. QED
    BY <1>2, <1>5, <2>1
<1>6. CASE pc[q][s] = "done"
  BY <1>6 DEF RCore, TermInv, PcDoneLeft, NoDecision
<1>7. QED
  BY <1>4, <1>5, <1>6

\* Step 1 of the argument, at its start: a process in round r = s + 1 holds
\* n - f precommits of round s.
LEMMA EnterQuorum ==
  ASSUME RCore, NEW r \in Rounds, NEW s \in Rounds, s + 1 = r, SomeAtLeast(r)
  PROVE  SomeAtLeast(r + 1) \/ \E t \in Nat : DueQuorum(s, t)
<1>1. PICK p \in Correct : round[p] >= r
  BY DEF SomeAtLeast
<1>2. round[p] \in Nat
  BY TypeFacts DEF RCore, Rounds
<1>3. CASE round[p] # r
  <2>1. round[p] >= r + 1
    BY <1>1, <1>2, <1>3 DEF Rounds
  <2>2. QED
    BY <2>1 DEF SomeAtLeast
<1>4. CASE round[p] = r
  <2>1. round[p] > 0 /\ round[p] - 1 = s
    BY <1>4 DEF Rounds
  <2>2. pc[p][s] # "off"
    BY <2>1 DEF RCore, ClockInv, RoundEnteredByTimer
  <2>3. LargeAnyAmong(rcvd[p], s)
    BY <2>2 DEF RCore, TermInv, ScheduledQuorum
  <2>4. LargeAnyAmong(sent, s)
    BY <2>3, SentQuorum DEF RCore
  <2>5. PICK X : X = (IF now >= GST THEN now ELSE GST) + Delta + 1
    OBVIOUS
  <2>6. X \in Nat /\ DueBefore(sent, sentTime, X) = sent
    BY <2>5, DueAll DEF RCore
  <2>7. QED
    BY <2>4, <2>6 DEF DueQuorum
<1>5. QED
  BY <1>3, <1>4

\* Step 2 of the argument, at its start.
LEMMA KStart ==
  ASSUME RCore, NEW r \in Rounds, AllAtLeast(r)
  PROVE  \E c \in Nat : EnteredBy(r, c)
<1>1. now \in Nat
  BY TypeFacts DEF RCore
<1>2. EnteredBy(r, now)
  <2>1. SUFFICES ASSUME NEW q \in Correct
                 PROVE  \/ round[q] > r
                        \/ round[q] = r /\ enteredAt[q][r] <= now
    BY DEF EnteredBy
  <2>2. round[q] >= r /\ round[q] \in Nat
    BY TypeFacts DEF RCore, AllAtLeast, Rounds
  <2>3. CASE round[q] = r
    <3>1. enteredAt[q][round[q]] # OFF /\ enteredAt[q][round[q]] <= now
      BY TypeFacts DEF RCore, TermInv, EntryHistory
    <3>2. QED
      BY <2>3, <3>1
  <2>4. QED
    BY <2>2, <2>3 DEF Rounds
<1>3. QED
  BY <1>1, <1>2

\* Step 2 of the argument, at the time bound.
LEMMA KDone ==
  ASSUME RCore, NEW r \in Rounds, NEW c \in Nat, EnteredBy(r, c),
         now >= c + TimeoutPropose(r) + TimeoutPrecommit(r) + 1
  PROVE  SomeAtLeast(r + 1) \/ AllPrecommitted(r)
<1>1. CASE SomeAtLeast(r + 1)
  BY <1>1
<1>2. CASE ~ SomeAtLeast(r + 1)
  <2>0. /\ round \in [Correct -> Rounds] /\ step \in [Correct -> Steps]
        /\ enteredAt \in [Correct -> [Rounds -> Nat \cup {OFF}]]
        /\ now \in Nat /\ OFF = -1
        /\ TimeoutPropose(r) \in Nat /\ TimeoutPrecommit(r) \in Nat
    BY TypeFacts, TimeFacts DEF RCore
  <2>1. \A p \in Correct : round[p] <= r
    BY <1>2, <2>0 DEF SomeAtLeast, Rounds
  <2>2. \A q \in Correct : round[q] = r /\ enteredAt[q][r] <= c
    BY <2>0, <2>1 DEF EnteredBy, Rounds
  <2>3. SUFFICES ASSUME NEW q \in Correct
                 PROVE  \E m \in sent : m.type = "PRECOMMIT" /\ m.sender = q /\ m.round = r
    BY DEF AllPrecommitted
  <2>4. step[q] = "precommit"
    <3>1. SUFFICES ASSUME step[q] = "propose" PROVE FALSE
      BY <2>0 DEF Steps
    <3>2. \A p \in Correct : round[p] <= round[q]
      BY <2>1, <2>2
    <3>3. now <= enteredAt[q][round[q]] + TimeoutPropose(round[q])
                                        + TimeoutPrecommit(round[q])
      BY <3>1, <3>2 DEF RCore, RoundInv, StepBound
    <3>4. QED
      BY <2>0, <2>2, <3>3
  <2>5. QED
    BY <2>2, <2>4 DEF RCore, TermInv, PrecommitStepSent
<1>3. QED
  BY <1>1, <1>2

\* Step 3 of the argument, at its start.
LEMMA PCQuorum ==
  ASSUME RCore, NEW r \in Rounds, AllPrecommitted(r)
  PROVE  \E t \in Nat : DueQuorum(r, t)
<1>1. Correct \subseteq AnySendersAmong(sent, r)
  BY DEF AllPrecommitted, AnySendersAmong
<1>2. LargeAnyAmong(sent, r)
  <2>1. AnySendersAmong(sent, r) \in SUBSET Processes
    BY AmongProcesses DEF RCore, TermInv, SentSenders
  <2>2. /\ IsFiniteSet(AnySendersAmong(sent, r))
        /\ Cardinality(AnySendersAmong(sent, r)) \in Nat
    BY <2>1, SubsetOfProcesses
  <2>3. Cardinality(Correct) <= Cardinality(AnySendersAmong(sent, r))
    BY <1>1, <2>2, FS_Subset
  <2>4. QED
    BY <2>2, <2>3, CorrectNonEmpty, ProcessesFacts DEF LargeAnyAmong
<1>3. PICK X : X = (IF now >= GST THEN now ELSE GST) + Delta + 1
  OBVIOUS
<1>4. X \in Nat /\ DueBefore(sent, sentTime, X) = sent
  BY <1>3, DueAll DEF RCore
<1>5. QED
  BY <1>2, <1>4 DEF DueQuorum

LEMMA AboveSome ==
  ASSUME RCore, NEW r \in Rounds, AllAbove(r)
  PROVE  SomeAtLeast(r + 1)
<1>1. PICK p \in Correct : TRUE
  BY CorrectNonEmpty
<1>2. round[p] \in Nat /\ round[p] > r
  BY TypeFacts DEF RCore, AllAbove, Rounds
<1>3. QED
  BY <1>2 DEF SomeAtLeast, Rounds

(***************************************************************************)
(* Step facts                                                              *)
(***************************************************************************)

LEMMA DueQuorumStable ==
  ASSUME TermInv, TermInv', [TNext]_tvars, NEW s, NEW t, DueQuorum(s, t)
  PROVE  DueQuorum(s, t)'
<1>1. sent \subseteq sent' /\ \A m \in sent : sentTime'[m] = sentTime[m]
  <2>1. CASE Tick
    BY <2>1 DEF Tick
  <2>2. CASE ~ Tick
    BY <2>2, FrameStep DEF RFrame, MsgGrow
  <2>3. QED
    BY <2>1, <2>2
<1>2. DueBefore(sent, sentTime, t) \subseteq DueBefore(sent', sentTime', t)
  BY <1>1 DEF DueBefore
<1>3. \A m \in DueBefore(sent', sentTime', t) : m.sender \in Processes
  BY DEF TermInv, SentSenders, DueBefore
<1>4. QED
  BY <1>2, <1>3, AmongMono DEF DueQuorum

LEMMA EnteredByStable ==
  ASSUME TermInv, TermInv', [TNext]_tvars, NEW r \in Rounds, NEW c, EnteredBy(r, c)
  PROVE  EnteredBy(r, c)'
<1>1. CASE Tick
  BY <1>1 DEF Tick, EnteredBy
<1>2. CASE ~ Tick
  <2>1. RFrame
    BY <1>2, FrameStep
  <2>2. SUFFICES ASSUME NEW q \in Correct
                 PROVE  \/ round'[q] > r
                        \/ round'[q] = r /\ enteredAt'[q][r] <= c
    BY DEF EnteredBy
  <2>3. RFrameQ(q) /\ round[q] \in Nat /\ round'[q] \in Nat
    BY <2>1, TypeFacts, TypeFactsPrime DEF RFrame, Rounds
  <2>4. \/ round[q] > r
        \/ round[q] = r /\ enteredAt[q][r] <= c
    BY DEF EnteredBy
  <2>5. QED
    BY <2>3, <2>4 DEF RFrameQ, Rounds
<1>3. QED
  BY <1>1, <1>2

LEMMA NowMono ==
  ASSUME TermInv, [TNext]_tvars PROVE now' >= now
BY NowStep, TypeFacts

(***************************************************************************)
(* State facts under []                                                    *)
(*                                                                         *)
(* PTL needs each of these facts in the form [](F). Each lemma proves F    *)
(* with no temporal hypothesis, and then PTL adds the [].                  *)
(***************************************************************************)

LEMMA BoxDueStable ==
  ASSUME NEW s, NEW t
  PROVE  [](DueQuorum(s, t) /\ [RNext]_tvars => DueQuorum(s, t)')
<1>1. DueQuorum(s, t) /\ [RNext]_tvars => DueQuorum(s, t)'
  <2>1. SUFFICES ASSUME DueQuorum(s, t), [RNext]_tvars PROVE DueQuorum(s, t)'
    OBVIOUS
  <2>2. CASE RNext
    BY <2>1, <2>2, DueQuorumStable DEF RNext, RCore
  <2>3. CASE UNCHANGED tvars
    BY <2>1, <2>3 DEF tvars, DueQuorum
  <2>4. QED
    BY <2>1, <2>2, <2>3
<1>2. QED
  BY <1>1, PTL

LEMMA BoxEnteredStable ==
  ASSUME NEW r \in Rounds, NEW c
  PROVE  [](EnteredBy(r, c) /\ [RNext]_tvars => EnteredBy(r, c)')
<1>1. EnteredBy(r, c) /\ [RNext]_tvars => EnteredBy(r, c)'
  <2>1. SUFFICES ASSUME EnteredBy(r, c), [RNext]_tvars PROVE EnteredBy(r, c)'
    OBVIOUS
  <2>2. CASE RNext
    BY <2>1, <2>2, EnteredByStable DEF RNext, RCore
  <2>3. CASE UNCHANGED tvars
    BY <2>1, <2>3 DEF tvars, EnteredBy
  <2>4. QED
    BY <2>1, <2>2, <2>3
<1>2. QED
  BY <1>1, PTL

LEMMA BoxNowStable ==
  ASSUME NEW X \in Nat
  PROVE  [](now >= X /\ [RNext]_tvars => (now >= X)')
<1>1. now >= X /\ [RNext]_tvars => (now >= X)'
  <2>1. SUFFICES ASSUME now >= X, [RNext]_tvars PROVE now' >= X
    OBVIOUS
  <2>2. CASE RNext
    <3>1. (now' = now \/ now' = now + 1) /\ now \in Nat
      BY <2>2, TypeFacts, NowStep DEF RNext, RCore
    <3>2. QED
      BY <2>1, <3>1
  <2>3. CASE UNCHANGED tvars
    BY <2>1, <2>3 DEF tvars
  <2>4. QED
    BY <2>1, <2>2, <2>3
<1>2. QED
  BY <1>1, PTL

LEMMA BoxCatchUp ==
  ASSUME NEW s \in Rounds, NEW t \in Nat, NEW X, X = t + TimeoutPrecommit(s) + 1
  PROVE  [](RCore /\ DueQuorum(s, t) /\ now >= X => AllAbove(s))
<1>1. RCore /\ DueQuorum(s, t) /\ now >= X => AllAbove(s)
  BY CatchUpState
<1>2. QED
  BY <1>1, PTL

LEMMA BoxKDone ==
  ASSUME NEW r \in Rounds, NEW c \in Nat, NEW X,
         X = c + TimeoutPropose(r) + TimeoutPrecommit(r) + 1
  PROVE  [](RCore /\ EnteredBy(r, c) /\ now >= X => SomeAtLeast(r + 1) \/ AllPrecommitted(r))
<1>1. RCore /\ EnteredBy(r, c) /\ now >= X => SomeAtLeast(r + 1) \/ AllPrecommitted(r)
  BY KDone
<1>2. QED
  BY <1>1, PTL

LEMMA BoxEnter ==
  ASSUME NEW r \in Rounds, NEW s \in Rounds, s + 1 = r
  PROVE  [](RCore /\ SomeAtLeast(r) => SomeAtLeast(r + 1) \/ \E t \in Nat : DueQuorum(s, t))
<1>1. RCore /\ SomeAtLeast(r) => SomeAtLeast(r + 1) \/ \E t \in Nat : DueQuorum(s, t)
  BY EnterQuorum
<1>2. QED
  BY <1>1, PTL

LEMMA BoxAboveAtLeast ==
  ASSUME NEW r \in Rounds, NEW s \in Rounds, s + 1 = r
  PROVE  [](RCore /\ AllAbove(s) => AllAtLeast(r))
<1>1. RCore /\ AllAbove(s) => AllAtLeast(r)
  BY TypeFacts DEF RCore, AllAbove, AllAtLeast, Rounds
<1>2. QED
  BY <1>1, PTL

LEMMA BoxZero ==
  ASSUME NEW r \in Rounds, r = 0
  PROVE  [](RCore => AllAtLeast(r))
<1>1. RCore => AllAtLeast(r)
  BY TypeFacts DEF RCore, AllAtLeast, Rounds
<1>2. QED
  BY <1>1, PTL

LEMMA BoxKStart ==
  ASSUME NEW r \in Rounds
  PROVE  [](RCore /\ AllAtLeast(r) => \E c \in Nat : RCore /\ EnteredBy(r, c))
<1>1. RCore /\ AllAtLeast(r) => \E c \in Nat : RCore /\ EnteredBy(r, c)
  BY KStart
<1>2. QED
  BY <1>1, PTL

LEMMA BoxPCQuorum ==
  ASSUME NEW r \in Rounds, NEW s \in Rounds, s = r
  PROVE  [](RCore /\ AllPrecommitted(r) => \E t \in Nat : DueQuorum(s, t))
<1>1. RCore /\ AllPrecommitted(r) => \E t \in Nat : DueQuorum(s, t)
  BY PCQuorum
<1>2. QED
  BY <1>1, PTL

LEMMA BoxAboveSome ==
  ASSUME NEW r \in Rounds, NEW s \in Rounds, s = r
  PROVE  [](RCore /\ AllAbove(s) => SomeAtLeast(r + 1))
<1>1. RCore /\ AllAbove(s) => SomeAtLeast(r + 1)
  BY AboveSome
<1>2. QED
  BY <1>1, PTL

LEMMA BoxSomeZero == [](RCore => SomeAtLeast(0))
<1>1. RCore => SomeAtLeast(0)
  <2>1. SUFFICES ASSUME RCore PROVE SomeAtLeast(0)
    OBVIOUS
  <2>2. PICK p \in Correct : TRUE
    BY CorrectNonEmpty
  <2>3. QED
    BY <2>1, <2>2, TypeFacts DEF RCore, SomeAtLeast, Rounds
<1>2. QED
  BY <1>1, PTL

(***************************************************************************)
(* Leads-to from each case of an existential                               *)
(*                                                                         *)
(* The pattern is the pattern of CommuteQuorum in                          *)
(* FastTendermintPartialSyncTerminationNonZeno.                            *)
(***************************************************************************)

LEMMA BoxFODue ==
  ASSUME NEW s \in Rounds
  PROVE  [](  (\A t \in Nat : (DueQuorum(s, t) => <>(AllAbove(s))))
           => ((\E t \in Nat : DueQuorum(s, t)) => <>(AllAbove(s)))  )
<1>1. (\A t \in Nat : (DueQuorum(s, t) => <>(AllAbove(s))))
        => ((\E t \in Nat : DueQuorum(s, t)) => <>(AllAbove(s)))
  OBVIOUS
<1>2. QED
  BY <1>1, PTL

LEMMA CommuteDue ==
  ASSUME NEW s \in Rounds,
         \A t \in Nat : (DueQuorum(s, t) ~> AllAbove(s))
  PROVE  (\E t \in Nat : DueQuorum(s, t)) ~> AllAbove(s)
<1>1. \A t \in Nat : [](DueQuorum(s, t) => <>(AllAbove(s)))
  BY PTL
<1>2. [](\A t \in Nat : (DueQuorum(s, t) => <>(AllAbove(s))))
  BY <1>1
<1>3. [](  (\A t \in Nat : (DueQuorum(s, t) => <>(AllAbove(s))))
         => ((\E t \in Nat : DueQuorum(s, t)) => <>(AllAbove(s)))  )
  BY BoxFODue
<1>4. QED
  BY <1>2, <1>3, PTL

LEMMA BoxFOEntered ==
  ASSUME NEW r \in Rounds
  PROVE  [](  (\A c \in Nat : (RCore /\ EnteredBy(r, c)
                                 => <>(SomeAtLeast(r + 1) \/ AllPrecommitted(r))))
           => ((\E c \in Nat : RCore /\ EnteredBy(r, c))
                 => <>(SomeAtLeast(r + 1) \/ AllPrecommitted(r)))  )
<1>1. (\A c \in Nat : (RCore /\ EnteredBy(r, c)
                         => <>(SomeAtLeast(r + 1) \/ AllPrecommitted(r))))
        => ((\E c \in Nat : RCore /\ EnteredBy(r, c))
              => <>(SomeAtLeast(r + 1) \/ AllPrecommitted(r)))
  OBVIOUS
<1>2. QED
  BY <1>1, PTL

LEMMA CommuteEntered ==
  ASSUME NEW r \in Rounds,
         \A c \in Nat : ((RCore /\ EnteredBy(r, c))
                           ~> (SomeAtLeast(r + 1) \/ AllPrecommitted(r)))
  PROVE  (\E c \in Nat : RCore /\ EnteredBy(r, c))
           ~> (SomeAtLeast(r + 1) \/ AllPrecommitted(r))
<1>1. \A c \in Nat : [](RCore /\ EnteredBy(r, c)
                          => <>(SomeAtLeast(r + 1) \/ AllPrecommitted(r)))
  BY PTL
<1>2. [](\A c \in Nat : (RCore /\ EnteredBy(r, c)
                           => <>(SomeAtLeast(r + 1) \/ AllPrecommitted(r))))
  BY <1>1
<1>3. [](  (\A c \in Nat : (RCore /\ EnteredBy(r, c)
                              => <>(SomeAtLeast(r + 1) \/ AllPrecommitted(r))))
         => ((\E c \in Nat : RCore /\ EnteredBy(r, c))
               => <>(SomeAtLeast(r + 1) \/ AllPrecommitted(r)))  )
  BY BoxFOEntered
<1>4. QED
  BY <1>2, <1>3, PTL

(***************************************************************************)
(* The temporal proof                                                      *)
(***************************************************************************)

THEOREM RBox ==
  ASSUME TSpec, []NoDecision
  PROVE  []RCore /\ [][RNext]_tvars
<1>1. [](TermInv /\ ClockInv /\ RoundInv)
  BY RoundInvThm
<1>2. []RCore
  BY <1>1, PTL DEF RCore
<1>3. [][TNext]_tvars
  BY DEF TSpec
<1>4. QED
  BY <1>2, <1>3, PTL DEF RNext

\* Steps 1 and 3: after the due time t and the timer of round s, each
\* correct process is above round s.
THEOREM CatchUpLeads ==
  ASSUME TSpec, []NoDecision, NEW s \in Rounds, NEW t \in Nat
  PROVE  DueQuorum(s, t) ~> AllAbove(s)
<1>0. []RCore /\ [][RNext]_tvars
  BY RBox
<1>1. PICK X \in Nat : X = t + TimeoutPrecommit(s) + 1
  BY TimeFacts
<1>2. <>(now >= X)
  <2>1. \A T \in Nat : ClockAt(T)
    BY ClockReaches DEF ClockAt
  <2>2. ClockAt(X)
    BY <1>1, <2>1
  <2>3. QED
    BY <2>2 DEF ClockAt
<1>3. [](now >= X /\ [RNext]_tvars => (now >= X)')
  BY BoxNowStable
<1>4. [](DueQuorum(s, t) /\ [RNext]_tvars => DueQuorum(s, t)')
  BY BoxDueStable
<1>5. [](RCore /\ DueQuorum(s, t) /\ now >= X => AllAbove(s))
  BY <1>1, BoxCatchUp
<1>6. QED
  BY <1>0, <1>2, <1>3, <1>4, <1>5, PTL

\* Step 2: after the entry time c and the bound of StepBound, each correct
\* process sent a precommit of round r, or a process is above round r.
THEOREM KLeads ==
  ASSUME TSpec, []NoDecision, NEW r \in Rounds, NEW c \in Nat
  PROVE  (RCore /\ EnteredBy(r, c)) ~> (SomeAtLeast(r + 1) \/ AllPrecommitted(r))
<1>0. []RCore /\ [][RNext]_tvars
  BY RBox
<1>1. PICK X \in Nat : X = c + TimeoutPropose(r) + TimeoutPrecommit(r) + 1
  BY TimeFacts
<1>2. <>(now >= X)
  <2>1. \A T \in Nat : ClockAt(T)
    BY ClockReaches DEF ClockAt
  <2>2. ClockAt(X)
    BY <1>1, <2>1
  <2>3. QED
    BY <2>2 DEF ClockAt
<1>3. [](now >= X /\ [RNext]_tvars => (now >= X)')
  BY BoxNowStable
<1>4. [](EnteredBy(r, c) /\ [RNext]_tvars => EnteredBy(r, c)')
  BY BoxEnteredStable
<1>5. [](RCore /\ EnteredBy(r, c) /\ now >= X => SomeAtLeast(r + 1) \/ AllPrecommitted(r))
  BY <1>1, BoxKDone
<1>6. QED
  BY <1>0, <1>2, <1>3, <1>4, <1>5, PTL

THEOREM CatchUpExists ==
  ASSUME TSpec, []NoDecision, NEW s \in Rounds
  PROVE  (\E t \in Nat : DueQuorum(s, t)) ~> AllAbove(s)
<1>1. \A t \in Nat : (DueQuorum(s, t) ~> AllAbove(s))
  <2>1. SUFFICES ASSUME NEW t \in Nat PROVE DueQuorum(s, t) ~> AllAbove(s)
    OBVIOUS
  <2>2. QED
    BY CatchUpLeads
<1>2. QED
  BY <1>1, CommuteDue

THEOREM KExists ==
  ASSUME TSpec, []NoDecision, NEW r \in Rounds
  PROVE  (\E c \in Nat : RCore /\ EnteredBy(r, c))
           ~> (SomeAtLeast(r + 1) \/ AllPrecommitted(r))
<1>1. \A c \in Nat : ((RCore /\ EnteredBy(r, c))
                        ~> (SomeAtLeast(r + 1) \/ AllPrecommitted(r)))
  <2>1. SUFFICES ASSUME NEW c \in Nat
                 PROVE  (RCore /\ EnteredBy(r, c))
                          ~> (SomeAtLeast(r + 1) \/ AllPrecommitted(r))
    OBVIOUS
  <2>2. QED
    BY KLeads
<1>2. QED
  BY <1>1, CommuteEntered

\* A correct process in round r leads to a correct process in round r + 1.
THEOREM RoundStep ==
  ASSUME TSpec, []NoDecision, NEW r \in Rounds
  PROVE  SomeAtLeast(r) ~> SomeAtLeast(r + 1)
<1>0. []RCore
  BY RBox
<1>1. SomeAtLeast(r) ~> (SomeAtLeast(r + 1) \/ AllAtLeast(r))
  <2>1. CASE r = 0
    <3>1. [](RCore => AllAtLeast(r))
      BY <2>1, BoxZero
    <3>2. QED
      BY <1>0, <3>1, PTL
  <2>2. CASE r # 0
    <3>1. PICK s \in Rounds : s + 1 = r
      BY <2>2 DEF Rounds
    <3>2. (\E t \in Nat : DueQuorum(s, t)) ~> AllAbove(s)
      BY CatchUpExists
    <3>3. [](RCore /\ SomeAtLeast(r) => SomeAtLeast(r + 1) \/ \E t \in Nat : DueQuorum(s, t))
      BY <3>1, BoxEnter
    <3>4. [](RCore /\ AllAbove(s) => AllAtLeast(r))
      BY <3>1, BoxAboveAtLeast
    <3>5. QED
      BY <1>0, <3>2, <3>3, <3>4, PTL
  <2>3. QED
    BY <2>1, <2>2
<1>2. AllAtLeast(r) ~> (SomeAtLeast(r + 1) \/ AllPrecommitted(r))
  <2>1. (\E c \in Nat : RCore /\ EnteredBy(r, c))
          ~> (SomeAtLeast(r + 1) \/ AllPrecommitted(r))
    BY KExists
  <2>2. [](RCore /\ AllAtLeast(r) => \E c \in Nat : RCore /\ EnteredBy(r, c))
    BY BoxKStart
  <2>3. QED
    BY <1>0, <2>1, <2>2, PTL
<1>3. AllPrecommitted(r) ~> SomeAtLeast(r + 1)
  <2>1. PICK s \in Rounds : s = r
    OBVIOUS
  <2>2. (\E t \in Nat : DueQuorum(s, t)) ~> AllAbove(s)
    BY CatchUpExists
  <2>3. [](RCore /\ AllPrecommitted(r) => \E t \in Nat : DueQuorum(s, t))
    BY <2>1, BoxPCQuorum
  <2>4. [](RCore /\ AllAbove(s) => SomeAtLeast(r + 1))
    BY <2>1, BoxAboveSome
  <2>5. QED
    BY <1>0, <2>2, <2>3, <2>4, PTL
<1>4. QED
  BY <1>1, <1>2, <1>3, PTL

\* Under []NoDecision, each round has a correct process at or above it.
THEOREM RoundsReach ==
  ASSUME TSpec, []NoDecision
  PROVE  \A r \in Rounds : <>(SomeAtLeast(r))
<1> DEFINE P(x) == <>(SomeAtLeast(x))
<1>1. P(0)
  BY RBox, BoxSomeZero, PTL DEF P
<1>2. \A r \in Nat : P(r) => P(r + 1)
  <2>1. SUFFICES ASSUME NEW r \in Nat PROVE P(r) => P(r + 1)
    OBVIOUS
  <2>2. r \in Rounds
    BY DEF Rounds
  <2>3. SomeAtLeast(r) ~> SomeAtLeast(r + 1)
    BY <2>2, RoundStep
  <2>4. QED
    BY <2>3, PTL DEF P
<1>3. \A r \in Nat : P(r)
  <2> HIDE DEF P
  <2> QED
    BY <1>1, <1>2, NatInduction, IsaM("blast")
<1>4. QED
  BY <1>3 DEF P, Rounds

(***************************************************************************)
(* No round is skipped by all correct processes                            *)
(***************************************************************************)

\* An entry into round s + k gives an entry into round s (EntryChain).
LEMMA EnteredDown ==
  ASSUME TermInv
  PROVE  \A k \in Nat : \A s \in Rounds :
           (\E q \in Correct : enteredAt[q][s + k] # OFF) => SomeEntered(s)
<1> DEFINE P(x) == \A s \in Rounds :
                     (\E q \in Correct : enteredAt[q][s + x] # OFF) => SomeEntered(s)
<1>1. P(0)
  BY DEF SomeEntered, Rounds
<1>2. \A k \in Nat : P(k) => P(k + 1)
  <2>1. SUFFICES ASSUME NEW k \in Nat, P(k), NEW s \in Rounds,
                        NEW q \in Correct, enteredAt[q][s + (k + 1)] # OFF
                 PROVE  SomeEntered(s)
    OBVIOUS
  <2>2. s + (k + 1) \in Rounds /\ s + (k + 1) > 0 /\ s + (k + 1) - 1 = s + k
    BY DEF Rounds
  <2>3. PICK rr \in Rounds : rr = s + (k + 1)
    BY <2>2
  <2>4. rr > 0 /\ enteredAt[q][rr] # OFF /\ rr - 1 = s + k
    <3>1. enteredAt[q][s + (k + 1)] # OFF
      BY <2>1
    <3>2. rr > 0 /\ rr - 1 = s + k
      BY <2>3 DEF Rounds
    <3>3. QED
      BY <2>3, <3>1, <3>2
  <2>5. \E q2 \in Correct : enteredAt[q2][rr - 1] # OFF
    <3>1. EntryChain
      BY DEF TermInv
    <3>2. QED
      BY <2>4, <3>1 DEF EntryChain
  <2>6. PICK q2 \in Correct : enteredAt[q2][s + k] # OFF
    BY <2>4, <2>5
  <2>7. QED
    BY <2>1, <2>6
<1>3. \A k \in Nat : P(k)
  BY <1>1, <1>2, NatInduction
<1>4. QED
  BY <1>3

LEMMA SomeEnteredState ==
  ASSUME TermInv, NEW r \in Rounds, SomeAtLeast(r)
  PROVE  SomeEntered(r)
<1>1. PICK q \in Correct : round[q] >= r
  BY DEF SomeAtLeast
<1>2. round[q] \in Nat /\ round[q] - r \in Nat /\ r + (round[q] - r) = round[q]
  BY <1>1, TypeFacts DEF Rounds
<1>3. enteredAt[q][round[q]] # OFF
  BY DEF TermInv, EntryHistory
<1>4. QED
  BY <1>2, <1>3, EnteredDown

LEMMA BoxSomeEntered ==
  ASSUME NEW r \in Rounds
  PROVE  [](TermInv /\ SomeAtLeast(r) => SomeEntered(r))
<1>1. TermInv /\ SomeAtLeast(r) => SomeEntered(r)
  BY SomeEnteredState
<1>2. QED
  BY <1>1, PTL

THEOREM EnteredReach ==
  ASSUME TSpec, []NoDecision
  PROVE  \A r \in Rounds : <>(SomeEntered(r))
<1>1. SUFFICES ASSUME NEW r \in Rounds PROVE <>(SomeEntered(r))
  OBVIOUS
<1>2. <>(SomeAtLeast(r))
  BY RoundsReach
<1>3. []TermInv
  BY TermInvThm
<1>4. [](TermInv /\ SomeAtLeast(r) => SomeEntered(r))
  BY BoxSomeEntered
<1>5. QED
  BY <1>2, <1>3, <1>4, PTL

(***************************************************************************)
(* The main theorems                                                       *)
(***************************************************************************)

THEOREM RoundsUnbounded ==
  TSpec => \A r \in Rounds : ([]NoDecision => <>(\E p \in Correct : round[p] >= r))
<1>1. TSpec /\ []NoDecision => \A r \in Rounds : <>(SomeAtLeast(r))
  BY RoundsReach
<1>2. QED
  BY <1>1 DEF SomeAtLeast

THEOREM EachRoundEntered ==
  TSpec => \A r \in Rounds : ([]NoDecision => <>(\E p \in Correct : enteredAt[p][r] # OFF))
<1>1. TSpec /\ []NoDecision => \A r \in Rounds : <>(SomeEntered(r))
  BY EnteredReach
<1>2. QED
  BY <1>1 DEF SomeEntered

=============================================================================
