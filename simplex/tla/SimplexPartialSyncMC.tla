------------------------- MODULE SimplexPartialSyncMC -------------------------
(***************************************************************************)
(* The models of the time bounds of SimplexPartialSync for TLC (design,    *)
(* Section 5.4): n = 4, Delta = 1, TimerDelta = 2 and one transaction.     *)
(* The faulty process, if there is one, sends no message.                  *)
(*                                                                         *)
(* To keep the models small, a delivery to p happens only when now is the  *)
(* deadline of a pending message to p, and the inputs happen only at the   *)
(* time InputTime. The hypothesis "tx is pending at each honest process by *)
(* time t" is a state constraint, and each conclusion is an invariant.     *)
(***************************************************************************)
EXTENDS SimplexPartialSync, SimplexMCBase, TLC

CONSTANTS MaxIteration, MaxNow, InputTime

MCNat == 0..30
MCProcesses == {"p1", "p2", "p3", "p4"}
MCTx == {"t1"}

\* The leaders p1, p2, p3, p4 in turn.
MCLeaderRoundRobin == [h \in Nat |-> CASE h % 4 = 1 -> "p1"
                                       [] h % 4 = 2 -> "p2"
                                       [] h % 4 = 3 -> "p3"
                                       [] OTHER -> "p4"]

\* The leaders p1, p4, p2, p3 in turn: with Faulty = {"p4"}, the leader of
\* iteration 2 is faulty.
MCLeaderFaultyTwo == [h \in Nat |-> CASE h % 4 = 1 -> "p1"
                                      [] h % 4 = 2 -> "p4"
                                      [] h % 4 = 3 -> "p2"
                                      [] OTHER -> "p3"]

\* A faulty process sends no message.
MCNoMessages(p) == {}

\* The bounds on the clock and on the iterations.
MCBound ==
  /\ now <= MaxNow
  /\ \A p \in Processes : iteration[p] <= MaxIteration

\* The hypothesis of Theorems 3 and 4a, with t = InputTime.
MCPending == PendingBy(InputTime, "t1")

\* A delivery to p happens only when now is the deadline of a pending
\* message to p. Only a delivery adds to the view of p a message that was in
\* the pool before the step, because the faulty process sends nothing.
MCDeliverAtDeadline ==
  \A p \in Honest :
    (\E m \in sent \ view[p] : m \in view'[p]) =>
      \E m \in sent \ view[p] : Deadline(m) = now

\* The inputs happen only at the time InputTime.
MCInputAtTime == pending' # pending => now = InputTime

\* The conclusions of Theorems 3 and 4a, with t = InputTime and k = 1.
MCTheorem3 == Theorem3Conclusion(InputTime, "t1")
MCTheorem4a == Theorem4aConclusion(InputTime, "t1", 1)

\* Theorem 5 for one schedule, with v = 2 and X = 1. Hypotheses 1 and 2
\* are state constraints. The strongest instance of hypothesis 3 has tv =
\* the last entry time into v.
MCTheorem5Hyp == Theorem5Pending(2, "t1") /\ Theorem5AfterGST(2)
MCEnteredTwo == \A p \in Honest : 2 \in DOMAIN enteredAt[p]
MCLastEntryTwo == SetMax({enteredAt[p][2] : p \in Honest})
MCTheorem5 ==
  MCEnteredTwo => Theorem5Conclusion(2, 1, MCLastEntryTwo, "t1")

\* The second claim of Lemma 5 with the hypothesis of the paper: let L_h be
\* honest. If L_h entered h by time t, and t > GST, then by time t + 3 Delta
\* each honest process sees a finalized block at height h, proposed by L_h.
\* The strongest instance has the smallest such t. This claim is false
\* (design, Section 6.1.1).
Lemma5ClaimTwoPaper ==
  \A h \in Nat \ {0} :
    Leader[h] \in Honest /\ h \in DOMAIN enteredAt[Leader[h]] =>
      LET t == Max(enteredAt[Leader[h]][h], GST + 1) IN
      t + 3 * Delta < now =>
        \A q \in Honest :
          \E m \in sent :
            /\ m.type = "propose" /\ m.sender = Leader[h] /\ m.h = h
            /\ FinalizedChain(view[q], m.chain)

\* The order of the steps at one clock value (design, Section 5.4). First
\* come the due deliveries, then the steps of the honest processes, and
\* Tick comes last. The processes can take their steps in any order. The
\* inputs can come at any point, and MCInputAtTime keeps them at the time
\* InputTime. This next-state relation allows a subset of the steps of
\* PSNext, so each state that TLC finds is reachable in PSSpec.
MCDue == {p \in Honest : \E m \in sent \ view[p] : Deadline(m) = now}
MCReady == {p \in Honest : CanStep(p)}
MCNext ==
  \/ \E p \in Honest, tx \in Tx : PSInput(p, tx)
  \/ IF MCDue # {} THEN \E p \in MCDue : PSDeliver(p)
     ELSE IF MCReady # {}
       THEN \E p \in MCReady :
            \/ \E m \in view[p] : PSCheckProposal(p, m)
            \/ PSFireTimer(p)
            \/ \E c, c2 \in NextIterationChains(p) : PSNextIteration(p, c, c2)
       ELSE Tick

\* The reachability invariants. TLC must report a violation of each: a
\* reachable state is after the deadline of the conclusion.
MCUnreachedTheorem3 == ~(InputTime + 5 * Delta < now)
MCUnreachedTheorem5 ==
  ~(MCEnteredTwo /\ MCLastEntryTwo + 3 * Delta + (3 * TimerDelta + Delta) < now)

=============================================================================
