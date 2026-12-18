---------------------- MODULE SimplexPartialSyncRefinement ----------------------
(***************************************************************************)
(* The refinement of PartialSync to Async, and the safety statements on    *)
(* PartialSync (design, Section 5.1, item 7; Lean files                    *)
(* Refinement/PartialSyncToAsync.lean and                                  *)
(* Refinement/PartialSyncConsistency.lean).                                *)
(*                                                                         *)
(* The two levels have the same variables for the Async part. So the       *)
(* refinement mapping is the identity, and no INSTANCE is needed. Each     *)
(* step of PartialSync other than Tick is the step of Async with the same  *)
(* name. The step Tick changes only the clock, so it is a stutter step of  *)
(* Async. The safety statements of Async read the pool, the views and the  *)
(* flags only, so they hold on PartialSync with the same statement.        *)
(***************************************************************************)
EXTENDS SimplexPartialSync, SimplexAsyncSafety

(***************************************************************************)
(* The refinement                                                          *)
(***************************************************************************)

\* An initial state of PartialSync is an initial state of Async.
LEMMA InitRefinement == PSInit => Init
BY DEF PSInit

\* Each step of PartialSync is a step of Async, or it does not change the
\* variables of Async.
LEMMA StepRefinement ==
  ASSUME [PSNext]_psVars
  PROVE  [Next]_vars
<1>1. CASE UNCHANGED psVars
  BY <1>1 DEF psVars, asyncVars, timeVars, vars
<1>2. CASE PSNext
  <2>1. CASE \E p \in Honest : \E m \in view[p] : PSCheckProposal(p, m)
    BY <2>1 DEF PSCheckProposal, AsyncStep, Next
  <2>2. CASE \E p \in Honest : PSFireTimer(p)
    BY <2>2 DEF PSFireTimer, AsyncStep, Next
  <2>3. CASE \E p \in Honest : \E c, c2 \in NextIterationChains(p) : PSNextIteration(p, c, c2)
    BY <2>3 DEF PSNextIteration, Next
  <2>4. CASE \E p \in Honest : PSDeliver(p)
    BY <2>4 DEF PSDeliver, AsyncStep, Next
  <2>5. CASE \E p \in Faulty, c \in Honest : \E m \in FaultyMessages(p) : PSFaultyStep(p, m, c)
    BY <2>5 DEF PSFaultyStep, AsyncStep, Next
  <2>6. CASE \E p \in Honest, tx \in Tx : PSInput(p, tx)
    BY <2>6 DEF PSInput, AsyncStep, Next
  <2>7. CASE Tick
    BY <2>7 DEF Tick, asyncVars, vars
  <2>8. QED
    BY <1>2, <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7 DEF PSNext
<1>3. QED
  BY <1>1, <1>2

\* Each behavior of PSSpec is a behavior of Spec.
THEOREM Refinement == PSSpec => Spec
<1>1. [PSNext]_psVars => [Next]_vars
  BY StepRefinement
<1>2. QED
  BY InitRefinement, <1>1, PTL DEF PSSpec, Spec

(***************************************************************************)
(* The safety statements on PartialSync                                    *)
(***************************************************************************)

THEOREM PartialSyncLemma1Inv == PSSpec => []Lemma1NoForgery
BY Refinement, Lemma1Inv, PTL

THEOREM PartialSyncLemma2Inv == PSSpec => []Lemma2NotarizedUnique
BY Refinement, Lemma2Inv, PTL

THEOREM PartialSyncLemma3Inv == PSSpec => []Lemma3NoDummyNotarization
BY Refinement, Lemma3Inv, PTL

THEOREM PartialSyncConsistencyInv == PSSpec => []PartialSyncConsistency
BY Refinement, Theorem2Inv, PTL DEF PartialSyncConsistency

=============================================================================
\* Modification History
\* Created Dec 18 2026 by hvanz (Hernán Vanzetto)
