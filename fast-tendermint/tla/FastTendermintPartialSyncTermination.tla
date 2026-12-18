------------ MODULE FastTendermintPartialSyncTermination -------------
(***************************************************************************)
(* Decision propagation and Termination.                                   *)
(*                                                                         *)
(* The main theorems are at the end of this module:                        *)
(*   DecisionPropagates ==                                                 *)
(*     TSpec => \A p, q \in Correct :                                      *)
(*                (decision[p] # nil ~> decision[q] # nil)                 *)
(*   TerminationThm == TSpec => Termination                                *)
(*                                                                         *)
(* THE ARGUMENT. Let p be a correct process that decided v. DecisionInRcvd *)
(* gives a fresh proposal for v and n - f precommits for v in rcvd[p].     *)
(* RcvdInSent puts these messages in `sent`, and `sent` only grows. Let q  *)
(* be a correct process.                                                   *)
(*                                                                         *)
(* 1. While rcvd[q] does not hold these messages, Deliver(q) is enabled.   *)
(*    SentTimeBounded gives sentTime[m] <= now for each m in `sent`. Thus  *)
(*    Deliver(q) needs no Tick. Weak fairness of Deliver(q) gives a step   *)
(*    that sets rcvd[q] to `sent`.                                         *)
(* 2. While decision[q] = nil, TDecision(q, v) is enabled. Its guard reads *)
(*    rcvd[q] only, and rcvd[q] only grows. Weak fairness of               *)
(*    TDecision(q, v) gives the decision of q.                             *)
(* 3. No step sets decision[q] back to nil.                                *)
(*                                                                         *)
(* The proof does not use the clock, and it does not use Agreement.        *)
(* SomeDecides gives a first decision. Thus each correct process           *)
(* decides.                                                                *)
(*                                                                         *)
(* NO PROOF HERE UNFOLDS Messages, Proposals OR Precommits.                *)
(***************************************************************************)
EXTENDS FastTendermintPartialSyncTerminationCrossRound

(***************************************************************************)
(* Definitions                                                             *)
(***************************************************************************)

\* The set E holds the messages that L36 needs for the value v.
DecIn(E, v) == FreshProposalIn(E, v) /\ \E r \in Rounds : LargeAmong(E, r, v)

\* `sent` holds the messages of L36 for v.
SentDec(v) == DecIn(sent, v)

\* rcvd[q] holds the messages of L36 for v.
RcvdDec(q, v) == DecIn(rcvd[q], v)

\* `sent` holds the messages of L36 for some value.
SentDecAny == \E v \in Values : SentDec(v)

\* The process q decided.
Dec(q) == decision[q] # nil

\* The process q decides eventually. The proof of TerminationThm renames
\* the bound variable with this operator hidden.
EvDec(q) == <>(Dec(q))

(***************************************************************************)
(* State and action facts                                                  *)
(***************************************************************************)

\* A decision puts the messages of L36 in `sent`.
LEMMA DecSent ==
  ASSUME TermInv, NEW p \in Correct, decision[p] # nil
  PROVE  SentDecAny
<1>1. decision[p] \in Values
  BY TypeFacts
<1>2. /\ FreshProposalIn(rcvd[p], decision[p])
      /\ \E r \in Rounds : LargeAmong(rcvd[p], r, decision[p])
  BY DEF TermInv, DecisionInRcvd
<1>3. rcvd[p] \subseteq sent /\ \A m \in sent : m.sender \in Processes
  BY DEF TermInv, RcvdInSent, SentSenders
<1>4. FreshProposalIn(sent, decision[p])
  BY <1>2, <1>3, FreshMono
<1>5. \E r \in Rounds : LargeAmong(sent, r, decision[p])
  BY <1>2, <1>3, AmongMono
<1>6. QED
  BY <1>1, <1>4, <1>5 DEF SentDecAny, SentDec, DecIn

\* `sent` grows, so SentDec(v) stays TRUE.
LEMMA SentDecStable ==
  ASSUME TermInv, [TNext]_tvars, NEW v, SentDec(v)
  PROVE  SentDec(v)'
<1>1. sent \subseteq sent'
  BY SentGrows
<1>2. TermInv'
  BY TermInvStep
<1>3. \A m \in sent' : m.sender \in Processes
  BY <1>2 DEF TermInv, SentSenders
<1>4. FreshProposalIn(sent', v)
  BY <1>1, FreshMono DEF SentDec, DecIn
<1>5. \E r \in Rounds : LargeAmong(sent', r, v)
  BY <1>1, <1>3, AmongMono DEF SentDec, DecIn
<1>6. QED
  BY <1>4, <1>5 DEF SentDec, DecIn

\* rcvd[q] grows, so RcvdDec(q, v) stays TRUE.
LEMMA RcvdDecStable ==
  ASSUME TermInv, [TNext]_tvars, NEW q \in Correct, NEW v, RcvdDec(q, v)
  PROVE  RcvdDec(q, v)'
<1>1. rcvd[q] \subseteq rcvd'[q]
  <2>1. CASE Tick
    BY <2>1 DEF Tick
  <2>2. CASE ~ Tick
    BY <2>2, NextFrameStep DEF NextFrame
  <2>3. QED
    BY <2>1, <2>2
<1>2. TermInv'
  BY TermInvStep
<1>3. \A m \in rcvd'[q] : m.sender \in Processes
  BY <1>2 DEF TermInv, SentSenders, RcvdInSent
<1>4. FreshProposalIn(rcvd'[q], v)
  BY <1>1, FreshMono DEF RcvdDec, DecIn
<1>5. \E r \in Rounds : LargeAmong(rcvd'[q], r, v)
  BY <1>1, <1>3, AmongMono DEF RcvdDec, DecIn
<1>6. QED
  BY <1>4, <1>5 DEF RcvdDec, DecIn

\* No step sets a decision back to nil.
LEMMA DecStable ==
  ASSUME TermInv, [TNext]_tvars, NEW q \in Correct, Dec(q)
  PROVE  Dec(q)'
<1>1. decision[q] # nil
  BY DEF Dec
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
  BY <1>3 DEF Dec

\* Deliver(q) gives to q each message in `sent`.
LEMMA DeliverAll ==
  ASSUME TermInv, NEW q \in Correct, Deliver(q)
  PROVE  rcvd'[q] = sent /\ sent' = sent
<1>1. rcvd \in [Correct -> SUBSET sent] /\ sentTime \in [sent -> Nat] /\ now \in Nat
  BY TypeFacts
<1>2. \A m \in sent : now >= sentTime[m]
  BY DEF TermInv, SentTimeBounded
<1>3. rcvd[q] \cup Available(q) = sent
  BY <1>1, <1>2 DEF Available
<1>4. QED
  BY <1>1, <1>3 DEF Deliver

\* If `sent` holds the messages of L36 and rcvd[q] does not, then
\* Deliver(q) is enabled. The step needs no Tick.
LEMMA DeliverOn ==
  ASSUME TermInv, NEW q \in Correct, NEW v, SentDec(v), ~ RcvdDec(q, v)
  PROVE  ENABLED <<Deliver(q)>>_tvars
<1>1. rcvd[q] \subseteq sent /\ sentTime \in [sent -> Nat]
  BY TypeFacts
<1>2. rcvd[q] # sent
  BY DEF SentDec, RcvdDec
<1>3. PICK m \in sent : m \notin rcvd[q]
  BY <1>1, <1>2
<1>4. q \in UndelNow(sentTime[m] + 1)
  BY <1>1, <1>3 DEF UndelNow, Undelivered
<1>5. QED
  BY <1>4, DeliverEnabled

\* If rcvd[q] holds the messages of L36 and q did not decide, then
\* TDecision(q, v) is enabled.
LEMMA DecideOn ==
  ASSUME TermInv, NEW q \in Correct, NEW v \in Values, RcvdDec(q, v), ~ Dec(q)
  PROVE  ENABLED <<TDecision(q, v)>>_tvars
<1>1. decision[q] # v
  BY NilNotAValue DEF Dec
<1>2. GDecision(q, v)
  BY <1>1 DEF GDecision, RcvdDec, DecIn, FreshProposalIn
<1>3. decision \in [Correct -> Values \cup {nil}]
  BY TypeFacts
<1>4. [decision EXCEPT ![q] = v] # decision
  BY <1>1, <1>3
<1>5. QED
  BY <1>2, <1>4, ExpandENABLED DEF TDecision, GDecision, tvars

\* The step TDecision(q, v) decides.
LEMMA DecideAct ==
  ASSUME TermInv, NEW q \in Correct, NEW v \in Values, TDecision(q, v)
  PROVE  Dec(q)'
<1>1. decision \in [Correct -> Values \cup {nil}]
  BY TypeFacts
<1>2. decision' = [decision EXCEPT ![q] = v]
  BY DEF TDecision
<1>3. QED
  BY <1>1, <1>2, NilNotAValue DEF Dec

(***************************************************************************)
(* State facts under []                                                    *)
(***************************************************************************)

LEMMA BoxDecSent ==
  ASSUME NEW p \in Correct
  PROVE  [](TermInv /\ Dec(p) => SentDecAny)
<1>1. TermInv /\ Dec(p) => SentDecAny
  BY DecSent DEF Dec
<1>2. QED
  BY <1>1, PTL

LEMMA BoxSomeSent == [](TermInv /\ SomeDecided => SentDecAny)
<1>1. TermInv /\ SomeDecided => SentDecAny
  BY DecSent DEF SomeDecided
<1>2. QED
  BY <1>1, PTL

LEMMA BoxFOValue ==
  ASSUME NEW q \in Correct
  PROVE  [](  (\A v \in Values : (SentDec(v) => <>(Dec(q))))
           => (SentDecAny => <>(Dec(q)))  )
<1>1. (\A v \in Values : (SentDec(v) => <>(Dec(q))))
        => (SentDecAny => <>(Dec(q)))
  BY DEF SentDecAny
<1>2. QED
  BY <1>1, PTL

LEMMA CommuteValue ==
  ASSUME NEW q \in Correct,
         \A v \in Values : (SentDec(v) ~> Dec(q))
  PROVE  SentDecAny ~> Dec(q)
<1>1. \A v \in Values : [](SentDec(v) => <>(Dec(q)))
  BY PTL
<1>2. [](\A v \in Values : (SentDec(v) => <>(Dec(q))))
  BY <1>1
<1>3. [](  (\A v \in Values : (SentDec(v) => <>(Dec(q))))
         => (SentDecAny => <>(Dec(q)))  )
  BY BoxFOValue
<1>4. QED
  BY <1>2, <1>3, PTL

(***************************************************************************)
(* The temporal proof                                                      *)
(***************************************************************************)

\* Step 1 of the argument: weak fairness of Deliver(q).
THEOREM DeliverLeads ==
  ASSUME NEW q \in Correct, NEW v \in Values,
         []TermInv, [][TNext]_tvars, WF_tvars(Deliver(q))
  PROVE  SentDec(v) ~> RcvdDec(q, v)
<1> DEFINE A == TermInv /\ SentDec(v) /\ ~ RcvdDec(q, v)
           B == RcvdDec(q, v)
<1>1. [](A /\ [TNext]_tvars => A' \/ B')
  <2>1. A /\ [TNext]_tvars => A' \/ B'
    <3>1. SUFFICES ASSUME A, [TNext]_tvars PROVE A' \/ B'
      OBVIOUS
    <3>2. TermInv' /\ SentDec(v)'
      BY <3>1, TermInvStep, SentDecStable
    <3>3. QED
      BY <3>2
  <2>2. QED
    BY <2>1, PTL
<1>2. [](A /\ <<Deliver(q)>>_tvars => B')
  <2>1. A /\ <<Deliver(q)>>_tvars => B'
    <3>1. SUFFICES ASSUME A, Deliver(q) PROVE B'
      OBVIOUS
    <3>2. rcvd'[q] = sent /\ sent' = sent
      BY <3>1, DeliverAll
    <3>3. QED
      BY <3>1, <3>2 DEF SentDec, RcvdDec
  <2>2. QED
    BY <2>1, PTL
<1>3. [](A => ENABLED <<Deliver(q)>>_tvars)
  <2>1. A => ENABLED <<Deliver(q)>>_tvars
    BY DeliverOn
  <2>2. QED
    BY <2>1, PTL
<1>4. A ~> B
  BY <1>1, <1>2, <1>3, PTL
<1>5. QED
  BY <1>4, PTL

\* Step 2 of the argument: weak fairness of TDecision(q, v).
THEOREM DecideLeads ==
  ASSUME NEW q \in Correct, NEW v \in Values,
         []TermInv, [][TNext]_tvars, WF_tvars(TDecision(q, v))
  PROVE  RcvdDec(q, v) ~> Dec(q)
<1> DEFINE A == TermInv /\ RcvdDec(q, v) /\ ~ Dec(q)
           B == Dec(q)
<1>1. [](A /\ [TNext]_tvars => A' \/ B')
  <2>1. A /\ [TNext]_tvars => A' \/ B'
    <3>1. SUFFICES ASSUME A, [TNext]_tvars PROVE A' \/ B'
      OBVIOUS
    <3>2. TermInv' /\ RcvdDec(q, v)'
      BY <3>1, TermInvStep, RcvdDecStable
    <3>3. QED
      BY <3>2
  <2>2. QED
    BY <2>1, PTL
<1>2. [](A /\ <<TDecision(q, v)>>_tvars => B')
  <2>1. A /\ <<TDecision(q, v)>>_tvars => B'
    BY DecideAct
  <2>2. QED
    BY <2>1, PTL
<1>3. [](A => ENABLED <<TDecision(q, v)>>_tvars)
  <2>1. A => ENABLED <<TDecision(q, v)>>_tvars
    BY DecideOn
  <2>2. QED
    BY <2>1, PTL
<1>4. A ~> B
  BY <1>1, <1>2, <1>3, PTL
<1>5. QED
  BY <1>4, PTL

THEOREM ValueLeads ==
  ASSUME TSpec, NEW q \in Correct, NEW v \in Values
  PROVE  SentDec(v) ~> Dec(q)
<1>1. []TermInv
  BY TermInvThm
<1>2. [][TNext]_tvars
  BY DEF TSpec
<1>3. WF_tvars(Deliver(q)) /\ WF_tvars(TDecision(q, v))
  BY DEF TSpec, Fairness
<1>4. SentDec(v) ~> RcvdDec(q, v)
  BY <1>1, <1>2, <1>3, DeliverLeads
<1>5. RcvdDec(q, v) ~> Dec(q)
  BY <1>1, <1>2, <1>3, DecideLeads
<1>6. QED
  BY <1>4, <1>5, PTL

THEOREM AnyLeads ==
  ASSUME TSpec, NEW q \in Correct
  PROVE  SentDecAny ~> Dec(q)
<1>1. \A v \in Values : (SentDec(v) ~> Dec(q))
  <2>1. SUFFICES ASSUME NEW v \in Values PROVE SentDec(v) ~> Dec(q)
    OBVIOUS
  <2>2. QED
    BY ValueLeads
<1>2. QED
  BY <1>1, CommuteValue

\* DecisionPropagates with the hypotheses as an ASSUME.
THEOREM Propagates ==
  ASSUME TSpec, NEW p \in Correct, NEW q \in Correct
  PROVE  Dec(p) ~> Dec(q)
<1>1. []TermInv
  BY TermInvThm
<1>2. [](TermInv /\ Dec(p) => SentDecAny)
  BY BoxDecSent
<1>3. SentDecAny ~> Dec(q)
  BY AnyLeads
<1>4. QED
  BY <1>1, <1>2, <1>3, PTL

THEOREM DecisionPropagates ==
  TSpec => \A p, q \in Correct : (decision[p] # nil ~> decision[q] # nil)
<1>1. TSpec => \A p, q \in Correct : (Dec(p) ~> Dec(q))
  BY Propagates
<1>2. QED
  BY <1>1 DEF Dec

\* Termination with the hypotheses as an ASSUME.
THEOREM EachDecides ==
  ASSUME TSpec, TerminationConditions, NEW q \in Correct
  PROVE  <>(Dec(q))
<1>1. []TermInv
  BY TermInvThm
<1>2. <>SomeDecided
  BY SomeDecidesEv
<1>3. [](TermInv /\ SomeDecided => SentDecAny)
  BY BoxSomeSent
<1>4. SentDecAny ~> Dec(q)
  BY AnyLeads
<1>5. QED
  BY <1>1, <1>2, <1>3, <1>4, PTL

THEOREM TerminationThm == TSpec => Termination
<1>1. TSpec => (TerminationConditions => \A q \in Correct : EvDec(q))
  BY EachDecides DEF EvDec
<1>2. (\A q \in Correct : EvDec(q)) => \A p \in Correct : EvDec(p)
  OBVIOUS
<1>3. QED
  BY <1>1, <1>2 DEF Termination, EvDec, Dec

=============================================================================
