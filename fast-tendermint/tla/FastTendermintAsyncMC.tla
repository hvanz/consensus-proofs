-------------------- MODULE FastTendermintAsyncMC --------------------
(***************************************************************************)
(* Model-checking harness for FastTendermintAsync.                         *)
(*                                                                         *)
(* The constants, the round bound and the proposer rotation come from      *)
(* FastTendermintMC. This module points the next-state relation at         *)
(* NextAsync and defines the checks for coverage.                          *)
(***************************************************************************)

EXTENDS FastTendermintAsync, FastTendermintMC

\* This keeps the successor round inside the bounded set. See FastTendermintMC.
MCNextAsync == NextAsync /\ \A p \in Correct : round'[p] \in Rounds

(***************************************************************************)
(* COVERAGE. Both checks must FAIL, or a clean Agreement run is empty.     *)
(***************************************************************************)

\* No correct process decides. TLC must find a state that breaks it.
MCNoDecision == \A p \in Correct : decision[p] = nil

\* L49 writes valid. MCNoL49 of FastTendermintMC is the action
\* property. FastTendermintAsyncReachL49.cfg checks that it FAILS.

=============================================================================
