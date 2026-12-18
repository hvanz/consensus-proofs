------------------ MODULE FastTendermintAsyncInvMC -------------------
(***************************************************************************)
(* TLC harness for FastTendermintAsyncInv. It has no protocol              *)
(* content, except the control relation below.                             *)
(***************************************************************************)
EXTENDS FastTendermintAsyncInv, FastTendermintAsyncMC

(***************************************************************************)
(* THE CONTROL. OnTimeoutPrecommitAtLiteral is OnTimeoutPrecommitAt        *)
(* without L48 and L49. It is L46 to L48 of v1 of the paper.               *)
(* MCNextAsyncLiteral is MCNextAsync with it in place of                   *)
(* OnTimeoutPrecommitAt. EscapeInv must fail on it, or the invariant does  *)
(* not test the change of v2.                                              *)
(***************************************************************************)
OnTimeoutPrecommitAtLiteral(p, r) ==
  /\ pc[p][r] = "on"                                      \* L46: the timer expires
  /\ pc' = [pc EXCEPT ![p][r] = "done"]
  /\ IF /\ r >= round[p]                                  \* L47: r >= round_p
        /\ decision[p] = nil                              \* L47: decision_p = nil
     THEN /\ round' = [round EXCEPT ![p] = r + 1]         \* L48 into L6
          /\ step'  = [step  EXCEPT ![p] = "propose"]     \* L48 into L7
     ELSE UNCHANGED <<round, step>>
  /\ UNCHANGED <<valid, decision, sent>>

NextAsyncLiteral ==
  \/ \E p \in Correct :
    \/ ProposeAsync(p)
    \/ WaitForValidStep(p)
    \/ \E r \in Rounds : QuorumAny(p, r)
    \/ \E r \in Rounds : OnTimeoutPrecommitAtLiteral(p, r)
    \/ FreshProposal(p) /\ UNCHANGED pc
    \/ ReProposal(p) /\ UNCHANGED pc
    \/ Observation(p) /\ UNCHANGED pc
    \/ OnTimeoutPropose(p) /\ UNCHANGED pc
    \/ \E v \in Values : Decision(p, v) /\ UNCHANGED pc
  \/ \E p \in Faulty : FaultyStep(p) /\ UNCHANGED pc

MCNextAsyncLiteral == NextAsyncLiteral /\ \A p \in Correct : round'[p] \in Rounds
=============================================================================
