------------------------- MODULE SimplexPartialSync -------------------------
(***************************************************************************)
(* The PartialSync level of the Simplex model: the Async level with the    *)
(* clock, the send times, the timer expiry and the deadlines of the honest *)
(* messages (design, Section 2.8). This module copies the Lean file        *)
(* PartialSync/Spec.lean.                                                  *)
(*                                                                         *)
(* Each step other than Tick has the guard of the Async step with the same *)
(* name, and it changes the Async variables as that step does. FireTimer   *)
(* also needs the clock at the timer expiry or later. NextIteration also   *)
(* starts the timer of the new iteration, and it records the entry time.   *)
(* Tick changes only the clock.                                            *)
(***************************************************************************)
EXTENDS SimplexAsync

CONSTANTS
  Delta,       \* delta: the bound on the delay of a message after GST
  GST,         \* the global stabilization time
  TimerDelta   \* Delta of the paper: the timer of an iteration is 3 * TimerDelta

\* The timing constants of the Lean structure Timing. There is no lower
\* bound on Delta.
ASSUME TimingAssumption ==
  /\ Delta \in Nat
  /\ GST \in Nat
  /\ TimerDelta \in Nat
  /\ Delta < TimerDelta

VARIABLES
  now,          \* the clock
  sentTime,     \* the send time of each message of the pool
  timerExpiry,  \* the time when the timer of the current iteration fires
  enteredAt     \* ghost: enteredAt[p][h] is the time when p entered h

asyncVars == <<iteration, timerFired, checkedProposal, pending, view, sent>>
timeVars == <<now, sentTime, timerExpiry, enteredAt>>
psVars == <<asyncVars, timeVars>>

\* The initial state. The Async variables are in an initial state of Async,
\* the clock is at 0, and the proposal of L_1 has the send time 0. Each
\* timer of iteration 1 fires at 3 * TimerDelta. Each process entered
\* iteration 1 at time 0, and no other iteration. The domain of
\* enteredAt[p] is the set of the iterations that p entered.
PSInit ==
  /\ Init
  /\ now = 0
  /\ sentTime = [m \in sent |-> 0]
  /\ timerExpiry = [p \in Processes |-> 3 * TimerDelta]
  /\ enteredAt = [p \in Processes |-> [h \in {1} |-> 0]]

(***************************************************************************)
(* Guards                                                                  *)
(***************************************************************************)

\* An honest message sent at time s has the deadline max(GST, s + Delta).
\* The operator is read only for a message of the pool.
Max(a, b) == IF a >= b THEN a ELSE b
Deadline(m) == Max(GST, sentTime[m] + Delta)

\* The honest process p can do a step of Section 2.6 of the design. The
\* guard of Tick reads this operator.
CanStep(p) ==
  \/ \E m \in view[p] : CheckProposalGuard(p, m)
  \/ FireTimerGuard(p) /\ timerExpiry[p] <= now
  \/ \E c, c2 \in NextIterationChains(p) : NextIterationGuard(p, c, c2)

\* The guard of Tick has three parts:
\* 1. a delivery is pending, or the timer of an honest process did not fire;
\* 2. no honest process can do a step of Section 2.6 of the design;
\* 3. now is less than the deadline of each pending delivery of an honest
\*    message to an honest process.
TickGuard ==
  /\ \/ \E q \in Honest : \E m \in sent : m \notin view[q]
     \/ \E p \in Honest : ~timerFired[p]
  /\ \A p \in Honest : ~CanStep(p)
  /\ \A q \in Honest : \A m \in sent : m \notin view[q] => now < Deadline(m)

(***************************************************************************)
(* Steps                                                                   *)
(***************************************************************************)

\* The send times after a step: a message that is new in the pool gets the
\* time now, and each other message keeps its time.
Stamp == [m \in sent' |-> IF m \in sent THEN sentTime[m] ELSE now]

\* A step of Async that does not change the clock, the timers or the entry
\* times.
AsyncStep(A) ==
  /\ A
  /\ sentTime' = Stamp
  /\ UNCHANGED <<now, timerExpiry, enteredAt>>

PSCheckProposal(p, m) == AsyncStep(CheckProposal(p, m))

PSFireTimer(p) ==
  /\ timerExpiry[p] <= now
  /\ AsyncStep(FireTimer(p))

PSNextIteration(p, c, c2) ==
  /\ NextIteration(p, c, c2)
  /\ sentTime' = Stamp
  /\ timerExpiry' = [timerExpiry EXCEPT ![p] = now + 3 * TimerDelta]
  /\ enteredAt' =
       [enteredAt EXCEPT ![p] =
          [h \in DOMAIN @ \cup {iteration[p] + 1} |->
             IF h = iteration[p] + 1 THEN now ELSE @[h]]]
  /\ UNCHANGED now

PSDeliver(p) == AsyncStep(Deliver(p))

PSFaultyStep(p, m, c) == AsyncStep(FaultyStep(p, m, c))

PSInput(p, tx) == AsyncStep(Input(p, tx))

\* Tick adds 1 to the clock.
Tick ==
  /\ TickGuard
  /\ now' = now + 1
  /\ UNCHANGED <<asyncVars, sentTime, timerExpiry, enteredAt>>

(***************************************************************************)
(* Runs                                                                    *)
(***************************************************************************)

PSNext ==
  \/ \E p \in Honest : \E m \in view[p] : PSCheckProposal(p, m)
  \/ \E p \in Honest : PSFireTimer(p)
  \/ \E p \in Honest : \E c, c2 \in NextIterationChains(p) : PSNextIteration(p, c, c2)
  \/ \E p \in Honest : PSDeliver(p)
  \/ \E p \in Faulty, c \in Honest : \E m \in FaultyMessages(p) : PSFaultyStep(p, m, c)
  \/ \E p \in Honest, tx \in Tx : PSInput(p, tx)
  \/ Tick

PSSpec == PSInit /\ [][PSNext]_psVars

(***************************************************************************)
(* Statements (design, Sections 4.1 and 4.2). In each statement, p and q   *)
(* are honest processes.                                                   *)
(*                                                                         *)
(* "p entered h by time t" tells that enteredAt[p][h] <= t. In a           *)
(* conclusion, "C holds by time T" tells that C holds in each state with   *)
(* T < now (design, Section 2.8). A hypothesis about a run is a property   *)
(* of each state of the run. A statement that has one is an implication    *)
(* of temporal formulas, and TLC checks its hypothesis as a state          *)
(* constraint.                                                             *)
(***************************************************************************)

\* Theorem 2 on PartialSync, by refinement.
PartialSyncConsistency == Theorem2Consistency

EnteredBy(p, h, t) == h \in DOMAIN enteredAt[p] /\ enteredAt[p][h] <= t

\* The largest element of a finite, not empty set of numbers.
SetMax(S) == CHOOSE x \in S : \A y \in S : y <= x

\* Each honest process has an output that contains tx.
AllOutput(tx) == \A q \in Honest : \E log \in Outputs(view[q]) : tx \in Range(log)

\* Lemma 4: if p entered h by time t, then q entered h by time
\* max(GST, t + Delta). The strongest instance has t = enteredAt[p][h].
Lemma4SyncIterations ==
  \A p \in Honest : \A h \in DOMAIN enteredAt[p] :
    LET T == Max(GST, enteredAt[p][h] + Delta) IN
    T < now => \A q \in Honest : EnteredBy(q, h, T)

\* Lemma 5a: let L_h be honest. If L_h entered h by time t, and t > GST,
\* then q entered h+1 by time t + 2 Delta. The strongest instance has the
\* smallest such t.
Lemma5aNextIteration ==
  \A h \in Nat \ {0} :
    Leader[h] \in Honest /\ h \in DOMAIN enteredAt[Leader[h]] =>
      LET t == Max(enteredAt[Leader[h]][h], GST + 1)
          T == t + 2 * Delta
      IN T < now => \A q \in Honest : EnteredBy(q, h + 1, T)

\* Lemma 5b: let L_h be honest. If L_h entered h at time t, and t > GST,
\* then by time t + 3 Delta the view of q has a finalized blockchain of
\* height h, whose block at height h is the block that L_h proposed for h.
\* The proposal of L_h for h is <propose, h, chain, S>, and its block b at
\* height h has the parent chain b.parent. The only blockchain with b at
\* height h is b.parent \o << b >>, and this is the chain of the proposal.
Lemma5bFinalized ==
  \A h \in Nat \ {0} :
    Leader[h] \in Honest /\ h \in DOMAIN enteredAt[Leader[h]] =>
      LET t == enteredAt[Leader[h]][h] IN
      (GST < t /\ t + 3 * Delta < now) =>
        \A q \in Honest :
          \E m \in sent :
            /\ m.type = "propose" /\ m.sender = Leader[h] /\ m.h = h
            /\ FinalizedChain(view[q], m.chain)

\* Lemma 6: if each honest process entered h by time t, and t > GST, then q
\* entered h+1 by time t + 3 TimerDelta + Delta. The strongest instance has
\* the smallest such t.
Lemma6FaultyLeader ==
  \A h \in Nat \ {0} :
    (\A p \in Honest : h \in DOMAIN enteredAt[p]) =>
      LET t == Max(SetMax({enteredAt[p][h] : p \in Honest}), GST + 1)
          T == t + 3 * TimerDelta + Delta
      IN T < now => \A q \in Honest : EnteredBy(q, h + 1, T)

\* The hypothesis of Theorems 3 and 4a: the transaction tx is pending at
\* each honest process by time t.
PendingBy(t, tx) == t < now => \A p \in Honest : tx \in Range(pending[p])

\* Theorem 3: let Faulty = {} and t > GST. If tx is pending at each process
\* by time t, then by time t + 5 Delta each process has an output that
\* contains tx.
Theorem3Conclusion(t, tx) == t + 5 * Delta < now => AllOutput(tx)
Theorem3Optimistic(t, tx) ==
  (Faulty = {} /\ GST < t /\ [](PendingBy(t, tx))) => [](Theorem3Conclusion(t, tx))

\* Theorem 4a: let t > GST. Let tx be pending at each honest
\* process by time t. Let h be the highest iteration that an honest process
\* entered by time t. If one of L_{h+1}, ..., L_{h+k} is honest, then by
\* time t + 4 Delta + k (3 TimerDelta + Delta) each honest process has an
\* output that contains tx. The entry times never change, so each state
\* with t < now gives h.
Theorem4aConclusion(t, tx, k) ==
  LET h == SetMax({i \in UNION {DOMAIN enteredAt[p] : p \in Honest} :
                     \E p \in Honest : EnteredBy(p, i, t)})
  IN ((\E i \in (h + 1)..(h + k) : Leader[i] \in Honest)
      /\ t + 4 * Delta + k * (3 * TimerDelta + Delta) < now) => AllOutput(tx)
Theorem4aWorstCase(t, tx, k) ==
  (GST < t /\ [](PendingBy(t, tx))) => [](Theorem4aConclusion(t, tx, k))

\* Theorem 5 for one schedule. Fix an iteration v, and let these hypotheses
\* hold:
\* 1. each honest process has tx pending when it enters v;
\* 2. no honest process enters v before GST;
\* 3. each honest process entered v by time tv;
\* 4. Leader[v], ..., Leader[v + X - 1] are faulty, and Leader[v + X] is
\*    honest. Then by time tv + 3 Delta + X (3 TimerDelta + Delta), each
\*    honest process has an output that contains tx.
Theorem5Pending(v, tx) ==
  \A p \in Honest : iteration[p] >= v => tx \in Range(pending[p])
Theorem5AfterGST(v) ==
  \A p \in Honest : v \in DOMAIN enteredAt[p] => GST <= enteredAt[p][v]
Theorem5Entered(v, tv) == tv < now => \A p \in Honest : EnteredBy(p, v, tv)
Theorem5Schedule(v, X) ==
  (\A i \in v..(v + X - 1) : Leader[i] \in Faulty) /\ Leader[v + X] \in Honest
Theorem5Conclusion(v, X, tv, tx) ==
  tv + 3 * Delta + X * (3 * TimerDelta + Delta) < now => AllOutput(tx)
Theorem5OneSchedule(v, X, tv, tx) ==
  (/\ Theorem5Schedule(v, X)
   /\ [](Theorem5Pending(v, tx) /\ Theorem5AfterGST(v) /\ Theorem5Entered(v, tv)))
  => [](Theorem5Conclusion(v, X, tv, tx))

=============================================================================
