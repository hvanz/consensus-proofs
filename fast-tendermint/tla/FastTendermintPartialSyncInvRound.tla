-------------- MODULE FastTendermintPartialSyncInvRound --------------
(***************************************************************************)
(* The invariants of round progress. Definitions only.                     *)
(*                                                                         *)
(* TLC checks these definitions in FastTendermintPartialSyncInvMC.         *)
(* The module FastTendermintPartialSyncTerminationRoundInv proves          *)
(* them in TLAPS from TSpec. The rules of                                  *)
(* FastTendermintPartialSyncInv.tla apply here.                            *)
(*                                                                         *)
(* WHY A SEPARATE MODULE. With these definitions inside                    *)
(* FastTendermintPartialSyncInv.tla, one ENABLED obligation of             *)
(* FastTendermintPartialSyncTerminationNonZenoStep                         *)
(* (EnabledTPropose) can fail. The earlier proof modules do not            *)
(* extend this module, so their obligations do not change.                 *)
(***************************************************************************)
EXTENDS FastTendermintPartialSyncInv

(***************************************************************************)
(* Round progress                                                          *)
(*                                                                         *)
(* The proof of round progress needs the two predicates below, together    *)
(* with TermInv and ClockInv. They are not in TermInv, so the proofs of    *)
(* TermInv and ClockInv do not change.                                     *)
(***************************************************************************)

\* The messages in snt whose delivery deadline is before the time t. When
\* the clock is at t, each correct process has them (DeliveredByDeadline).
\* The body is DeliveryDeadline(m) < t, with the send times st as a
\* parameter.
DueBefore(snt, st, t) ==
  { m \in snt : (IF st[m] >= GST THEN st[m] ELSE GST) + Delta < t }

\* L34 and L35: if n - f precommits of round s were due before the time t,
\* then each correct process scheduled the timer of round s by the time t,
\* or it is above round s. The timer of round s then expires by
\* t + TimeoutPrecommit(s), or it already expired. The reason: at the Tick
\* to the time t, each correct process has these precommits. If L34 could
\* fire, Tick would not be enabled (maximal progress).
CatchUpInv ==
  \A q \in Correct : \A s \in Rounds : \A t \in 0..now :
    LargeAnyAmong(DueBefore(sent, sentTime, t), s) =>
      \/ round[q] > s
      \/ pc[q][s] = "done"
      \/ pc[q][s] = "on" /\ pcDeadline[q][s] <= t + TimeoutPrecommit(s)

\* L16 to L31: a correct process in the highest correct round leaves the
\* step "propose" by TimeoutPropose(r) + TimeoutPrecommit(r) after it
\* entered that round r. A process that is not the proposer has the propose
\* timer of L17. The proposer waits at most TimeoutPrecommit(r) (L10), and
\* then it proposes. Its own proposal enables L18 or L24, because its vr is
\* below r. A vr of r or more needs a correct process in a round above r,
\* or a second proposal of the proposer in round r.
StepBound ==
  \A q \in Correct :
    step[q] = "propose" /\ (\A p \in Correct : round[p] <= round[q]) =>
      now <= enteredAt[q][round[q]] + TimeoutPropose(round[q])
                                    + TimeoutPrecommit(round[q])

RoundInv ==
  /\ CatchUpInv
  /\ StepBound

=============================================================================
