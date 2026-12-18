------------------- MODULE FastTendermintAsyncInv --------------------
(***************************************************************************)
(* The inductive invariant for SpecAsync => []Agreement. Definitions only. *)
(*                                                                         *)
(* TLC checks these definitions in FastTendermintAsyncInvMC, and           *)
(* TLAPS proves them in FastTendermintAsyncProofs. Both read this          *)
(* module.                                                                 *)
(*                                                                         *)
(* The invariant is AsyncHelpers /\ EscapeInv. EscapeInv and Helpers are   *)
(* the invariant of Spec, from FastTendermintInv. AsyncHelpers adds        *)
(* one conjunct for the split of L34 from L46, and the type of pc.         *)
(*                                                                         *)
(* ScheduledHasQuorum: for each armed timer, the quorum of L34 is in       *)
(* `sent`. A process that skips a round needs this quorum of the higher    *)
(* round when its timer expires.                                           *)
(*                                                                         *)
(* L48 and L49 run in the step that changes the round, as in Spec. So no   *)
(* conjunct must keep a learned value between L34 and the expiry.          *)
(*                                                                         *)
(* The two rules of FastTendermintInv apply here. An operator reads        *)
(* the fields of a message and never its shape.                            *)
(***************************************************************************)
EXTENDS FastTendermintAsync, FastTendermintInv

\* For each timer that L34 armed, `sent` holds n - f precommits of its round.
ScheduledHasQuorum ==
  \A p \in Correct, r \in Rounds :
    pc[p][r] # "off" => LargeAnyIn(sent, r)

AsyncHelpers ==
  /\ Helpers
  /\ ScheduledHasQuorum
  /\ PcTypeOK
=============================================================================
