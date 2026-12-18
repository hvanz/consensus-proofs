------- MODULE FastTendermintPartialSyncTerminationWithinRound -------
(***************************************************************************)
(* One good round decides: Lemmas 5 and 6 of the paper.                    *)
(*                                                                         *)
(* The main theorem is at the end of this module:                          *)
(*   GoodRoundDecides ==                                                   *)
(*     TSpec => \A r \in Rounds :                                          *)
(*       (TerminationConditions /\ Good(r) =>                              *)
(*          ((\E p \in Correct : enteredAt[p][r] # OFF)                    *)
(*             ~> \E p \in Correct : decision[p] # nil))                   *)
(*                                                                         *)
(* THE ARGUMENT. Assume that no correct process decides. Let r be a good   *)
(* round. Round r is entered (EnteredReach and EnteredEvAll). Let F be the *)
(* first entry time. F does not change after the first entry. The          *)
(* invariants of WithinRoundInv give that the clock stays at or below      *)
(* F + DecisionBound(r). But the clock passes each bound (ClockReaches).   *)
(* That is a contradiction. So a correct process decides, and no step      *)
(* sets a decision back to nil.                                            *)
(*                                                                         *)
(* NO PROOF HERE UNFOLDS Messages, Proposals OR Precommits.                *)
(***************************************************************************)
EXTENDS FastTendermintPartialSyncTerminationWithinRoundInv

(***************************************************************************)
(* Definitions                                                             *)
(***************************************************************************)

\* A correct process decided.
SomeDecided == \E p \in Correct : decision[p] # nil

\* Round r is entered, and its first entry is at the time c.
FirstAt(r, c) == EnteredIn(enteredAt, r) /\ First(enteredAt, r) = c

\* Round r is entered eventually. A proof step instantiates EnteredReach
\* with this operator hidden, because tlapm does not instantiate a bound
\* variable inside a temporal formula.
EnteredEv(r) == <>(SomeEntered(r))

(***************************************************************************)
(* State facts                                                             *)
(***************************************************************************)

\* Lemmas 5 and 6. With no decision, the clock is at or below
\* F + DecisionBound(r) in a good round r.
LEMMA DecisionBoundState ==
  ASSUME RCore, WithinRoundInv, NEW r \in Rounds, GoodRound(r), EnteredIn(enteredAt, r)
  PROVE  now <= First(enteredAt, r) + DecisionBound(r)
<1>0. TermInv
  BY DEF RCore
<1>1. /\ Delta \in Nat /\ Delta >= 1
      /\ TimeoutPrecommit(r) \in Nat /\ TimeoutPrecommit(r) >= 2 * Delta + 2
  BY GoodRoundFacts
<1>2. /\ First(enteredAt, r) \in Nat /\ now \in Nat
  BY <1>0, FirstFacts, TypeFacts
<1>3. CASE ProposalsFromProposerAmong(sent, r) = {}
  <2>1. now <= First(enteredAt, r) + Delta + 1 + TimeoutPrecommit(r)
    BY <1>3 DEF WithinRoundInv, ProposeBy
  <2>2. QED
    BY <1>1, <1>2, <2>1 DEF DecisionBound
<1>4. CASE ProposalsFromProposerAmong(sent, r) # {}
  <2>1. PICK mp \in ProposalsFromProposerAmong(sent, r) : TRUE
    BY <1>4
  <2>2. now <= PrecommitDue(First(enteredAt, r), sentTime[mp]) + Delta
    BY <2>1 DEF WithinRoundInv, DecideBy
  <2>3. /\ First(enteredAt, r) <= sentTime[mp]
        /\ sentTime[mp] <= First(enteredAt, r) + Delta + 1 + TimeoutPrecommit(r)
    BY <2>1 DEF WithinRoundInv, ProposalFacts
  <2>4. sentTime[mp] \in Nat
    BY <1>0, <2>1, TypeFacts DEF ProposalsFromProposerAmong
  <2>5. PrecommitDue(First(enteredAt, r), sentTime[mp]) + Delta
          <= First(enteredAt, r) + DecisionBound(r)
    BY <1>2, <2>3, <2>4, DueArith
  <2>6. /\ PrecommitDue(First(enteredAt, r), sentTime[mp]) \in Nat
    BY <1>2, <2>3, <2>4, DueArith
  <2>7. QED
    BY <1>1, <1>2, <2>2, <2>5, <2>6 DEF DecisionBound
<1>5. QED
  BY <1>3, <1>4

\* No step sets a decision back to nil.
LEMMA DecidedStable ==
  ASSUME TermInv, [TNext]_tvars, SomeDecided
  PROVE  SomeDecided'
<1>1. PICK q \in Correct : decision[q] # nil
  BY DEF SomeDecided
<1>2. decision \in [Correct -> Values \cup {nil}]
  BY TypeFacts
<1>3. decision'[q] # nil
  <2>1. CASE UNCHANGED tvars
    BY <1>1, <2>1 DEF tvars
  <2>2. CASE Tick
    BY <1>1, <2>2 DEF Tick
  <2>3. CASE NetStep
    BY <1>1, <2>3, NetFrame
  <2>4. ASSUME NEW p \in Correct, TCorrectStep(p) PROVE decision'[q] # nil
    <3>1. CASE \E v \in Values : TDecision(p, v)
      <4>1. PICK v \in Values : TDecision(p, v)
        BY <3>1
      <4>2. decision' = [decision EXCEPT ![p] = v]
        BY <4>1 DEF TDecision
      <4>3. QED
        BY <1>1, <1>2, <4>2, NilNotAValue
    <3>2. CASE ~ \E v \in Values : TDecision(p, v)
      <4>1. decision' = decision
        BY <2>4, <3>2
        DEF TCorrectStep, TPropose, TWaitForValidStep, TFreshProposal, TReProposal,
            TObservation, TQuorumAny, TOnTimeoutPropose, TOnTimeoutPrecommit
      <4>2. QED
        BY <1>1, <4>1
    <3>3. QED
      BY <3>1, <3>2
  <2>5. QED
    BY <2>1, <2>2, <2>3, <2>4 DEF TNext, NetStep
<1>4. QED
  BY <1>3 DEF SomeDecided

(***************************************************************************)
(* State facts under []                                                    *)
(***************************************************************************)

LEMMA BoxFirstStable ==
  ASSUME NEW r \in Rounds, NEW c
  PROVE  [](FirstAt(r, c) /\ [RNext]_tvars => FirstAt(r, c)')
<1>1. FirstAt(r, c) /\ [RNext]_tvars => FirstAt(r, c)'
  <2>1. SUFFICES ASSUME FirstAt(r, c), [RNext]_tvars PROVE FirstAt(r, c)'
    OBVIOUS
  <2>2. CASE RNext
    BY <2>1, <2>2, FirstStable DEF RNext, RCore, FirstAt
  <2>3. CASE UNCHANGED tvars
    BY <2>1, <2>3 DEF tvars, FirstAt
  <2>4. QED
    BY <2>1, <2>2, <2>3
<1>2. QED
  BY <1>1, PTL

LEMMA BoxDecisionBound ==
  ASSUME NEW r \in Rounds, GoodRound(r), NEW c, NEW X, X = c + DecisionBound(r) + 1
  PROVE  [](RCore /\ WithinRoundInv /\ FirstAt(r, c) /\ now >= X => FALSE)
<1>1. RCore /\ WithinRoundInv /\ FirstAt(r, c) /\ now >= X => FALSE
  <2>1. SUFFICES ASSUME RCore, WithinRoundInv, FirstAt(r, c), now >= X PROVE FALSE
    OBVIOUS
  <2>2. now <= First(enteredAt, r) + DecisionBound(r)
    BY <2>1, DecisionBoundState DEF FirstAt
  <2>3. /\ First(enteredAt, r) \in Nat /\ now \in Nat
        /\ DecisionBound(r) \in Nat
    <3>1. TimeoutPrecommit(r) \in Nat /\ Delta \in Nat
      BY GoodRoundFacts
    <3>2. QED
      BY <2>1, <3>1, FirstFacts, TypeFacts DEF RCore, FirstAt, DecisionBound
  <2>4. QED
    BY <2>1, <2>2, <2>3 DEF FirstAt
<1>2. QED
  BY <1>1, PTL

LEMMA BoxFirstExists ==
  ASSUME NEW r \in Rounds
  PROVE  [](RCore /\ SomeEntered(r) => \E c \in Nat : FirstAt(r, c))
<1>1. RCore /\ SomeEntered(r) => \E c \in Nat : FirstAt(r, c)
  BY FirstFacts DEF RCore, SomeEntered, EnteredIn, FirstAt
<1>2. QED
  BY <1>1, PTL

LEMMA BoxNoDecision == [](NoDecision <=> ~ SomeDecided)
<1>1. NoDecision <=> ~ SomeDecided
  BY DEF NoDecision, SomeDecided
<1>2. QED
  BY <1>1, PTL

LEMMA BoxDecidedStable == [](TermInv /\ SomeDecided /\ [TNext]_tvars => SomeDecided')
<1>1. TermInv /\ SomeDecided /\ [TNext]_tvars => SomeDecided'
  BY DecidedStable
<1>2. QED
  BY <1>1, PTL

LEMMA BoxFONoFirst ==
  ASSUME NEW r \in Rounds
  PROVE  [](  (\A c \in Nat : ~ FirstAt(r, c)) => ~ \E c \in Nat : FirstAt(r, c)  )
<1>1. (\A c \in Nat : ~ FirstAt(r, c)) => ~ \E c \in Nat : FirstAt(r, c)
  OBVIOUS
<1>2. QED
  BY <1>1, PTL

(***************************************************************************)
(* The temporal proof                                                      *)
(***************************************************************************)

THEOREM EnteredEvAll ==
  ASSUME TSpec, []NoDecision
  PROVE  \A r \in Rounds : EnteredEv(r)
BY EnteredReach DEF EnteredEv

\* With no decision, the first entry into a good round cannot be at any
\* time c: the clock passes c + DecisionBound(r).
THEOREM NoFirstAt ==
  ASSUME TSpec, []NoDecision, NEW r \in Rounds, GoodRound(r), NEW c \in Nat
  PROVE  [](~ FirstAt(r, c))
<1>1. []RCore /\ [][RNext]_tvars
  BY RBox
<1>2. [](RCore /\ WithinRoundInv)
  BY WithinRoundBox
<1>3. PICK X \in Nat : X = c + DecisionBound(r) + 1
  BY GoodRoundFacts DEF DecisionBound
<1>4. <>(now >= X)
  <2>1. \A T \in Nat : ClockAt(T)
    BY ClockReaches DEF ClockAt
  <2>2. ClockAt(X)
    BY <1>3, <2>1
  <2>3. QED
    BY <2>2 DEF ClockAt
<1>5. [](now >= X /\ [RNext]_tvars => (now >= X)')
  BY <1>3, BoxNowStable
<1>6. [](FirstAt(r, c) /\ [RNext]_tvars => FirstAt(r, c)')
  BY BoxFirstStable
<1>7. [](RCore /\ WithinRoundInv /\ FirstAt(r, c) /\ now >= X => FALSE)
  BY <1>3, BoxDecisionBound
<1>8. QED
  BY <1>1, <1>2, <1>4, <1>5, <1>6, <1>7, PTL

\* With no decision, a good round leads to a contradiction.
THEOREM NoGoodRoundUndecided ==
  ASSUME TSpec, []NoDecision, TerminationConditions, NEW r \in Rounds, Good(r)
  PROVE  FALSE
<1>1. GoodRound(r)
  BY GoodRoundFromGood
<1>2. []RCore
  BY RBox
<1>3. <>(SomeEntered(r))
  <2>1. EnteredEv(r)
    BY EnteredEvAll
  <2>2. QED
    BY <2>1 DEF EnteredEv
<1>4. \A c \in Nat : [](~ FirstAt(r, c))
  <2>1. SUFFICES ASSUME NEW c \in Nat PROVE [](~ FirstAt(r, c))
    OBVIOUS
  <2>2. QED
    BY <1>1, NoFirstAt
<1>5. [](\A c \in Nat : ~ FirstAt(r, c))
  BY <1>4
<1>6. [](RCore /\ SomeEntered(r) => \E c \in Nat : FirstAt(r, c))
  BY BoxFirstExists
<1>7. [](  (\A c \in Nat : ~ FirstAt(r, c)) => ~ \E c \in Nat : FirstAt(r, c)  )
  BY BoxFONoFirst
<1>8. QED
  BY <1>2, <1>3, <1>5, <1>6, <1>7, PTL

THEOREM GoodRoundLeads ==
  ASSUME TSpec, TerminationConditions, NEW r \in Rounds, Good(r)
  PROVE  SomeEntered(r) ~> SomeDecided
<1>1. ~ []NoDecision
  BY NoGoodRoundUndecided
<1>2. [](NoDecision <=> ~ SomeDecided)
  BY BoxNoDecision
<1>3. []TermInv
  BY TermInvThm
<1>4. [][TNext]_tvars
  BY DEF TSpec
<1>5. [](TermInv /\ SomeDecided /\ [TNext]_tvars => SomeDecided')
  BY BoxDecidedStable
<1>6. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, PTL

THEOREM GoodRoundDecides ==
  TSpec => \A r \in Rounds :
    (TerminationConditions /\ Good(r) =>
       ((\E p \in Correct : enteredAt[p][r] # OFF) ~> \E p \in Correct : decision[p] # nil))
<1>1. TSpec => \A r \in Rounds :
                 (TerminationConditions /\ Good(r) => (SomeEntered(r) ~> SomeDecided))
  BY GoodRoundLeads
<1>2. QED
  BY <1>1 DEF SomeEntered, SomeDecided

=============================================================================
