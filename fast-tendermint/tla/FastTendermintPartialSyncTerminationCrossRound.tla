------- MODULE FastTendermintPartialSyncTerminationCrossRound --------
(***************************************************************************)
(* Selection of a good round: some correct process decides.                *)
(*                                                                         *)
(* The main theorem is at the end of this module:                          *)
(*   SomeDecides ==                                                        *)
(*     TSpec => (TerminationConditions =>                                  *)
(*                 <>(\E p \in Correct : decision[p] # nil))               *)
(*                                                                         *)
(* THE ARGUMENT. Correct is not empty, because n > 5f. Let p be a correct  *)
(* process, and let rMin be the maximum of GST + 1 and                     *)
(* 2 * Delta + T0Precommit. EveryCorrectProposesAgain gives a round        *)
(* r > rMin with Proposer[r] = p. Thus Good(r) is TRUE. Assume that no     *)
(* correct process decides. NoGoodRoundUndecided gives FALSE for the       *)
(* round r. It uses EnteredEvAll, from EnteredReach, for the entry into r. *)
(* So a correct process decides. No hypothesis bounds Delta.               *)
(*                                                                         *)
(* NO PROOF HERE UNFOLDS Messages, Proposals OR Precommits.                *)
(***************************************************************************)
EXTENDS FastTendermintPartialSyncTerminationWithinRound

(***************************************************************************)
(* Definitions                                                             *)
(***************************************************************************)

\* The lower bound of the selected round: the maximum of the round bounds
\* of Good.
GoodMin ==
  IF GST + 1 >= 2 * Delta + T0Precommit THEN GST + 1 ELSE 2 * Delta + T0Precommit

(***************************************************************************)
(* Constant facts                                                          *)
(***************************************************************************)

\* Each round above GoodMin with a correct proposer is good.
LEMMA GoodAboveMin ==
  ASSUME NEW r \in Rounds, r > GoodMin, Proposer[r] \in Correct
  PROVE  Good(r)
<1>1. /\ GST \in Nat /\ Delta \in Nat /\ T0Precommit \in Nat
  BY GSTType, DeltaType, T0PrecommitType
<1>2. QED
  BY <1>1 DEF GoodMin, Good, Rounds

\* The conditions give a good round.
LEMMA GoodExists ==
  ASSUME TerminationConditions
  PROVE  \E r \in Rounds : Good(r)
<1>1. PICK p \in Correct : TRUE
  BY CorrectNonEmpty
<1>2. GoodMin \in Rounds
  BY GSTType, DeltaType, T0PrecommitType DEF GoodMin, Rounds
<1>3. PICK r \in Rounds : r > GoodMin /\ Proposer[r] = p
  BY <1>1, <1>2 DEF TerminationConditions, EveryCorrectProposesAgain
<1>4. Good(r)
  BY <1>1, <1>3, GoodAboveMin
<1>5. QED
  BY <1>4

(***************************************************************************)
(* The temporal proof                                                      *)
(***************************************************************************)

\* The main theorem with the hypotheses as an ASSUME.
THEOREM SomeDecidesEv ==
  ASSUME TSpec, TerminationConditions
  PROVE  <>SomeDecided
<1>1. PICK r \in Rounds : Good(r)
  BY GoodExists
<1>2. ~ []NoDecision
  BY <1>1, NoGoodRoundUndecided
<1>3. [](NoDecision <=> ~ SomeDecided)
  BY BoxNoDecision
<1>4. QED
  BY <1>2, <1>3, PTL

THEOREM SomeDecides ==
  TSpec => (TerminationConditions => <>(\E p \in Correct : decision[p] # nil))
<1>1. TSpec => (TerminationConditions => <>SomeDecided)
  BY SomeDecidesEv
<1>2. QED
  BY <1>1 DEF SomeDecided

=============================================================================
