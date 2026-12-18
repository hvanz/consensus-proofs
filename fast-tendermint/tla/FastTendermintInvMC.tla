--------------------- MODULE FastTendermintInvMC ---------------------
(***************************************************************************)
(* TLC harness for FastTendermintInv. No protocol content.                 *)
(***************************************************************************)
EXTENDS FastTendermintInv, FastTendermintMC

(***************************************************************************)
(* Coverage guards. Each one MUST be violated, or the branch of            *)
(* EscapeBound that it names was never reached.                            *)
(***************************************************************************)
MCNoEscapee ==
  \A r \in Rounds, v \in Values :
    CanCommit(sent, r, v) => Escaped(round, valid, r) = {}

MCNoOtherAbove ==
  \A r \in Rounds, v \in Values :
    CanCommit(sent, r, v) => OtherAbove(sent, r, v) = {}
=============================================================================
