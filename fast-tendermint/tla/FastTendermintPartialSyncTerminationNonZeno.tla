--------- MODULE FastTendermintPartialSyncTerminationNonZeno ---------
(***************************************************************************)
(* Clock progress for the timed specification.                             *)
(*                                                                         *)
(* The main theorem is ClockProgress, at the end of this module:           *)
(*   TSpec => \A T \in Nat : ([]NoDecision => <>(now >= T))                *)
(*                                                                         *)
(* THE ARGUMENT. Assume that no correct process decides, and fix a value   *)
(* T of the clock. The proof shows (now = T) ~> (now # T).                 *)
(*                                                                         *)
(* 1. At the time T, each correct step removes an item of Work(T), and no  *)
(*    step adds one. So WorkM(T) decreases at each correct step.           *)
(* 2. If a correct process can compute, the guard of one fair action is    *)
(*    TRUE. Deliver and TFaultyStep keep it TRUE. So a correct step or a   *)
(*    Tick occurs (weak fairness of that action).                          *)
(* 3. Deliver(q) gives q each old message and each correct message (weak   *)
(*    fairness of Deliver). A faulty step adds no process to               *)
(*    Undelivered(T), because its message becomes available at T.          *)
(* 4. When Undelivered(T) is empty and no correct process can compute, a   *)
(*    timer is live (QuiescentUseful), and Tick is enabled. Weak fairness  *)
(*    of Tick gives a Tick, or a correct process can compute again.        *)
(*                                                                         *)
(* The proof does not assume that the faulty processes stop.               *)
(*                                                                         *)
(* THE NAME T. tlapm does not match two temporal formulas that differ in   *)
(* the name of a bound variable or of a constant. So each theorem here     *)
(* uses the name T for the value of the clock, and k and j for the bounds. *)
(*                                                                         *)
(* TWO MORE TLAPM FACTS. A DEFINE whose parameter has the name of a        *)
(* constant in scope (for example DEFINE P(T) with NEW T) breaks the       *)
(* citation of a theorem. So no DEFINE here does this. A step that is      *)
(* ASSUME TSpec, ... PROVE loses its temporal hypotheses in the            *)
(* obligation. So the proofs use other forms.                              *)
(*                                                                         *)
(* NO PROOF HERE UNFOLDS Messages, Proposals OR Precommits.                *)
(***************************************************************************)
EXTENDS FastTendermintPartialSyncTerminationNonZenoStep

(***************************************************************************)
(* Definitions                                                             *)
(***************************************************************************)

\* The steps of TSpec under []NoDecision.
CNext == TNext /\ Core /\ Core'

\* The two measures at the time T.
WorkM(T)  == Cardinality(WorkNow(T))
UndelM(T) == Cardinality(UndelNow(T))

\* The clock is at T, and the measure Work is k.
NZX(T, k) == Core /\ now = T /\ WorkM(T) = k

\* The clock moved, or the measure Work is below k.
NZB(T, k) == now # T \/ WorkM(T) < k

(***************************************************************************)
(* Step facts                                                              *)
(***************************************************************************)

LEMMA CoreStutter ==
  ASSUME Core, UNCHANGED tvars PROVE Core'
<1>1. TermInv'
  BY StepStutter DEF Core
<1>2. ClockInv'
  BY ClockInvFrame DEF Core, tvars
<1>3. NoDecision'
  BY DEF Core, NoDecision, tvars
<1>4. QED
  BY <1>1, <1>2, <1>3 DEF Core

LEMMA CorrectNow ==
  ASSUME NEW p, TCorrectStep(p) PROVE now' = now
BY DEF TCorrectStep, TPropose, TWaitForValidStep, TFreshProposal, TReProposal, TObservation,
       TQuorumAny, TDecision, TOnTimeoutPropose, TOnTimeoutPrecommit

LEMMA NowStep ==
  ASSUME TermInv, [TNext]_tvars PROVE now' = now \/ now' = now + 1
<1>1. CASE Tick
  BY <1>1 DEF Tick
<1>2. CASE \E p \in Correct : TCorrectStep(p)
  BY <1>2, CorrectNow
<1>3. CASE NetStep
  BY <1>3, NetFrame
<1>4. CASE UNCHANGED tvars
  BY <1>4 DEF tvars
<1>5. QED
  BY <1>1, <1>2, <1>3, <1>4 DEF TNext, NetStep

LEMMA WorkNat ==
  ASSUME NEW T \in Nat
  PROVE  /\ IsFiniteSet(WorkNow(T)) /\ WorkM(T) \in Nat
         /\ IsFiniteSet(WorkNow(T)') /\ WorkM(T)' \in Nat
         /\ IsFiniteSet(UndelNow(T)) /\ UndelM(T) \in Nat
         /\ IsFiniteSet(UndelNow(T)') /\ UndelM(T)' \in Nat
<1>1. IsFiniteSet(WorkNow(T)) /\ WorkM(T) \in Nat
  BY WorkFinite DEF WorkNow, WorkM
<1>2. IsFiniteSet(WorkNow(T)') /\ WorkM(T)' \in Nat
  <2>1. /\ IsFiniteSet(Work(round', step', valid', pc', rcvd', proposeTimer', T))
        /\ Cardinality(Work(round', step', valid', pc', rcvd', proposeTimer', T)) \in Nat
    BY WorkFinite
  <2>2. QED
    BY <2>1 DEF WorkNow, WorkM
<1>3. IsFiniteSet(UndelNow(T)) /\ UndelM(T) \in Nat
  BY UndelFinite DEF UndelNow, UndelM
<1>4. IsFiniteSet(UndelNow(T)') /\ UndelM(T)' \in Nat
  <2>1. /\ IsFiniteSet(Undelivered(sent', sentTime', rcvd', T))
        /\ Cardinality(Undelivered(sent', sentTime', rcvd', T)) \in Nat
    BY UndelFinite
  <2>2. QED
    BY <2>1 DEF UndelNow, UndelM
<1>5. QED
  BY <1>1, <1>2, <1>3, <1>4

\* A subset of a finite set has a smaller or equal size. A strict subset has
\* a smaller size.
LEMMA CardSub ==
  ASSUME NEW S, NEW T, IsFiniteSet(S), T \subseteq S
  PROVE  /\ Cardinality(T) <= Cardinality(S)
         /\ T # S => Cardinality(T) < Cardinality(S)
         /\ Cardinality(T) \in Nat /\ Cardinality(S) \in Nat
<1>1. /\ IsFiniteSet(T) /\ Cardinality(T) <= Cardinality(S)
      /\ Cardinality(S) = Cardinality(T) => S = T
  BY FS_Subset
<1>2. Cardinality(T) \in Nat /\ Cardinality(S) \in Nat
  BY <1>1, FS_CardinalityType
<1>3. QED
  BY <1>1, <1>2

\* A correct step at the time T makes WorkM(T) smaller.
LEMMA CorrectStepDrops ==
  ASSUME NEW T \in Nat, NEW k \in Nat, NZX(T, k), CNext, NEW p \in Correct, TCorrectStep(p)
  PROVE  NZB(T, k)'
<1>1. /\ WorkNow(T)' \subseteq WorkNow(T)
      /\ WorkNow(T)' # WorkNow(T)
  BY WorkCorrectStep DEF NZX, CNext, Core
<1>2. WorkM(T)' < WorkM(T)
  BY <1>1, WorkNat, CardSub DEF WorkM
<1>3. QED
  BY <1>2 DEF NZX, NZB

\* Each step at the time T moves the clock, makes WorkM(T) smaller, or is a
\* step that keeps NZX(T, k) and is not a correct step and not Tick.
LEMMA StepClass ==
  ASSUME NEW T \in Nat, NEW k \in Nat, NZX(T, k), [CNext]_tvars
  PROVE  \/ NZB(T, k)'
         \/ NZX(T, k)' /\ (NetStep \/ UNCHANGED tvars)
<1>1. CASE UNCHANGED tvars
  <2>1. Core'
    BY <1>1, CoreStutter DEF NZX
  <2>2. now' = now /\ WorkNow(T)' = WorkNow(T)
    BY <1>1 DEF tvars, WorkNow
  <2>3. QED
    BY <1>1, <2>1, <2>2 DEF NZX, WorkM
<1>2. CASE CNext
  <2>1. Core'
    BY <1>2 DEF CNext
  <2>2. CASE Tick
    <3>1. now' = now + 1 /\ now \in Nat
      BY <2>2, TypeFacts DEF Tick, NZX, Core
    <3>2. QED
      BY <3>1 DEF NZB, NZX
  <2>3. CASE \E p \in Correct : TCorrectStep(p)
    BY <1>2, <2>3, CorrectStepDrops
  <2>4. CASE NetStep
    <3>1. now' = now
      BY <2>4, NetFrame DEF NZX, Core
    <3>2. WorkNow(T)' \subseteq WorkNow(T)
      BY <2>1, <2>4, WorkNetStep DEF NZX, Core
    <3>3. WorkM(T)' <= WorkM(T) /\ WorkM(T)' \in Nat /\ WorkM(T) \in Nat
      BY <3>2, WorkNat, CardSub DEF WorkM
    <3>4. QED
      BY <2>1, <2>4, <3>1, <3>3 DEF NZX, NZB
  <2>5. QED
    BY <1>2, <2>2, <2>3, <2>4 DEF CNext, TNext, NetStep
<1>3. QED
  BY <1>1, <1>2

(***************************************************************************)
(* WF1 for each guard of CanCompute                                        *)
(*                                                                         *)
(* Each theorem has three legs. The step leg: Deliver and TFaultyStep keep *)
(* the guard TRUE, and each other step gives NZB. The action leg: the fair *)
(* action is a correct step, so it gives NZB. The enabled leg: the guard   *)
(* enables the fair action.                                                *)
(***************************************************************************)

THEOREM ProgressPropose ==
  ASSUME NEW T \in Nat, NEW k \in Nat, NEW p \in Correct,
         [][CNext]_tvars, WF_tvars(TPropose(p))
  PROVE  (NZX(T, k) /\ GPropose(p)) ~> NZB(T, k)
<1>1. [](NZX(T, k) /\ GPropose(p) /\ [CNext]_tvars => (NZX(T, k) /\ GPropose(p))' \/ NZB(T, k)')
  <2>1. NZX(T, k) /\ GPropose(p) /\ [CNext]_tvars => (NZX(T, k) /\ GPropose(p))' \/ NZB(T, k)'
    <3>1. SUFFICES ASSUME NZX(T, k), GPropose(p), [CNext]_tvars
                   PROVE  (NZX(T, k) /\ GPropose(p))' \/ NZB(T, k)'
      OBVIOUS
    <3>2. \/ NZB(T, k)'
          \/ NZX(T, k)' /\ (NetStep \/ UNCHANGED tvars)
      BY <3>1, StepClass
    <3>3. TermInv
      BY <3>1 DEF NZX, Core
    <3>4. QED
      BY <3>1, <3>2, <3>3, StableGPropose
  <2>2. QED
    BY <2>1, PTL
<1>2. [](NZX(T, k) /\ GPropose(p) /\ <<CNext /\ TPropose(p)>>_tvars => NZB(T, k)')
  <2>1. NZX(T, k) /\ GPropose(p) /\ <<CNext /\ TPropose(p)>>_tvars => NZB(T, k)'
    BY CorrectStepDrops DEF TCorrectStep
  <2>2. QED
    BY <2>1, PTL
<1>3. [](NZX(T, k) /\ GPropose(p) => ENABLED <<TPropose(p)>>_tvars)
  <2>1. NZX(T, k) /\ GPropose(p) => ENABLED <<TPropose(p)>>_tvars
    BY EnabledTPropose DEF NZX, Core
  <2>2. QED
    BY <2>1, PTL
<1>4. QED
  BY <1>1, <1>2, <1>3, PTL

THEOREM ProgressWait ==
  ASSUME NEW T \in Nat, NEW k \in Nat, NEW p \in Correct,
         [][CNext]_tvars, WF_tvars(TWaitForValidStep(p))
  PROVE  (NZX(T, k) /\ GWait(p)) ~> NZB(T, k)
<1>1. [](NZX(T, k) /\ GWait(p) /\ [CNext]_tvars => (NZX(T, k) /\ GWait(p))' \/ NZB(T, k)')
  <2>1. NZX(T, k) /\ GWait(p) /\ [CNext]_tvars => (NZX(T, k) /\ GWait(p))' \/ NZB(T, k)'
    <3>1. SUFFICES ASSUME NZX(T, k), GWait(p), [CNext]_tvars
                   PROVE  (NZX(T, k) /\ GWait(p))' \/ NZB(T, k)'
      OBVIOUS
    <3>2. \/ NZB(T, k)'
          \/ NZX(T, k)' /\ (NetStep \/ UNCHANGED tvars)
      BY <3>1, StepClass
    <3>3. TermInv
      BY <3>1 DEF NZX, Core
    <3>4. QED
      BY <3>1, <3>2, <3>3, StableGWait
  <2>2. QED
    BY <2>1, PTL
<1>2. [](NZX(T, k) /\ GWait(p) /\ <<CNext /\ TWaitForValidStep(p)>>_tvars => NZB(T, k)')
  <2>1. NZX(T, k) /\ GWait(p) /\ <<CNext /\ TWaitForValidStep(p)>>_tvars => NZB(T, k)'
    BY CorrectStepDrops DEF TCorrectStep
  <2>2. QED
    BY <2>1, PTL
<1>3. [](NZX(T, k) /\ GWait(p) => ENABLED <<TWaitForValidStep(p)>>_tvars)
  <2>1. NZX(T, k) /\ GWait(p) => ENABLED <<TWaitForValidStep(p)>>_tvars
    BY EnabledTWaitForValidStep DEF NZX, Core
  <2>2. QED
    BY <2>1, PTL
<1>4. QED
  BY <1>1, <1>2, <1>3, PTL

THEOREM ProgressFresh ==
  ASSUME NEW T \in Nat, NEW k \in Nat, NEW p \in Correct,
         [][CNext]_tvars, WF_tvars(TFreshProposal(p))
  PROVE  (NZX(T, k) /\ GFresh(p)) ~> NZB(T, k)
<1>1. [](NZX(T, k) /\ GFresh(p) /\ [CNext]_tvars => (NZX(T, k) /\ GFresh(p))' \/ NZB(T, k)')
  <2>1. NZX(T, k) /\ GFresh(p) /\ [CNext]_tvars => (NZX(T, k) /\ GFresh(p))' \/ NZB(T, k)'
    <3>1. SUFFICES ASSUME NZX(T, k), GFresh(p), [CNext]_tvars
                   PROVE  (NZX(T, k) /\ GFresh(p))' \/ NZB(T, k)'
      OBVIOUS
    <3>2. \/ NZB(T, k)'
          \/ NZX(T, k)' /\ (NetStep \/ UNCHANGED tvars)
      BY <3>1, StepClass
    <3>3. TermInv
      BY <3>1 DEF NZX, Core
    <3>4. QED
      BY <3>1, <3>2, <3>3, StableGFresh
  <2>2. QED
    BY <2>1, PTL
<1>2. [](NZX(T, k) /\ GFresh(p) /\ <<CNext /\ TFreshProposal(p)>>_tvars => NZB(T, k)')
  <2>1. NZX(T, k) /\ GFresh(p) /\ <<CNext /\ TFreshProposal(p)>>_tvars => NZB(T, k)'
    BY CorrectStepDrops DEF TCorrectStep
  <2>2. QED
    BY <2>1, PTL
<1>3. [](NZX(T, k) /\ GFresh(p) => ENABLED <<TFreshProposal(p)>>_tvars)
  <2>1. NZX(T, k) /\ GFresh(p) => ENABLED <<TFreshProposal(p)>>_tvars
    BY EnabledTFreshProposal DEF NZX, Core
  <2>2. QED
    BY <2>1, PTL
<1>4. QED
  BY <1>1, <1>2, <1>3, PTL

THEOREM ProgressRe ==
  ASSUME NEW T \in Nat, NEW k \in Nat, NEW p \in Correct,
         [][CNext]_tvars, WF_tvars(TReProposal(p))
  PROVE  (NZX(T, k) /\ GRe(p)) ~> NZB(T, k)
<1>1. [](NZX(T, k) /\ GRe(p) /\ [CNext]_tvars => (NZX(T, k) /\ GRe(p))' \/ NZB(T, k)')
  <2>1. NZX(T, k) /\ GRe(p) /\ [CNext]_tvars => (NZX(T, k) /\ GRe(p))' \/ NZB(T, k)'
    <3>1. SUFFICES ASSUME NZX(T, k), GRe(p), [CNext]_tvars
                   PROVE  (NZX(T, k) /\ GRe(p))' \/ NZB(T, k)'
      OBVIOUS
    <3>2. \/ NZB(T, k)'
          \/ NZX(T, k)' /\ (NetStep \/ UNCHANGED tvars)
      BY <3>1, StepClass
    <3>3. TermInv
      BY <3>1 DEF NZX, Core
    <3>4. QED
      BY <3>1, <3>2, <3>3, StableGRe
  <2>2. QED
    BY <2>1, PTL
<1>2. [](NZX(T, k) /\ GRe(p) /\ <<CNext /\ TReProposal(p)>>_tvars => NZB(T, k)')
  <2>1. NZX(T, k) /\ GRe(p) /\ <<CNext /\ TReProposal(p)>>_tvars => NZB(T, k)'
    BY CorrectStepDrops DEF TCorrectStep
  <2>2. QED
    BY <2>1, PTL
<1>3. [](NZX(T, k) /\ GRe(p) => ENABLED <<TReProposal(p)>>_tvars)
  <2>1. NZX(T, k) /\ GRe(p) => ENABLED <<TReProposal(p)>>_tvars
    BY EnabledTReProposal DEF NZX, Core
  <2>2. QED
    BY <2>1, PTL
<1>4. QED
  BY <1>1, <1>2, <1>3, PTL

THEOREM ProgressObs ==
  ASSUME NEW T \in Nat, NEW k \in Nat, NEW p \in Correct,
         [][CNext]_tvars, WF_tvars(TObservation(p))
  PROVE  (NZX(T, k) /\ GObs(p)) ~> NZB(T, k)
<1>1. [](NZX(T, k) /\ GObs(p) /\ [CNext]_tvars => (NZX(T, k) /\ GObs(p))' \/ NZB(T, k)')
  <2>1. NZX(T, k) /\ GObs(p) /\ [CNext]_tvars => (NZX(T, k) /\ GObs(p))' \/ NZB(T, k)'
    <3>1. SUFFICES ASSUME NZX(T, k), GObs(p), [CNext]_tvars
                   PROVE  (NZX(T, k) /\ GObs(p))' \/ NZB(T, k)'
      OBVIOUS
    <3>2. \/ NZB(T, k)'
          \/ NZX(T, k)' /\ (NetStep \/ UNCHANGED tvars)
      BY <3>1, StepClass
    <3>3. TermInv
      BY <3>1 DEF NZX, Core
    <3>4. QED
      BY <3>1, <3>2, <3>3, StableGObs
  <2>2. QED
    BY <2>1, PTL
<1>2. [](NZX(T, k) /\ GObs(p) /\ <<CNext /\ TObservation(p)>>_tvars => NZB(T, k)')
  <2>1. NZX(T, k) /\ GObs(p) /\ <<CNext /\ TObservation(p)>>_tvars => NZB(T, k)'
    BY CorrectStepDrops DEF TCorrectStep
  <2>2. QED
    BY <2>1, PTL
<1>3. [](NZX(T, k) /\ GObs(p) => ENABLED <<TObservation(p)>>_tvars)
  <2>1. NZX(T, k) /\ GObs(p) => ENABLED <<TObservation(p)>>_tvars
    BY EnabledTObservation DEF NZX, Core
  <2>2. QED
    BY <2>1, PTL
<1>4. QED
  BY <1>1, <1>2, <1>3, PTL

THEOREM ProgressQuorum ==
  ASSUME NEW T \in Nat, NEW k \in Nat, NEW p \in Correct, NEW r \in Rounds,
         [][CNext]_tvars, WF_tvars(TQuorumAny(p, r))
  PROVE  (NZX(T, k) /\ GQuorum(p, r)) ~> NZB(T, k)
<1>1. [](NZX(T, k) /\ GQuorum(p, r) /\ [CNext]_tvars => (NZX(T, k) /\ GQuorum(p, r))' \/ NZB(T, k)')
  <2>1. NZX(T, k) /\ GQuorum(p, r) /\ [CNext]_tvars => (NZX(T, k) /\ GQuorum(p, r))' \/ NZB(T, k)'
    <3>1. SUFFICES ASSUME NZX(T, k), GQuorum(p, r), [CNext]_tvars
                   PROVE  (NZX(T, k) /\ GQuorum(p, r))' \/ NZB(T, k)'
      OBVIOUS
    <3>2. \/ NZB(T, k)'
          \/ NZX(T, k)' /\ (NetStep \/ UNCHANGED tvars)
      BY <3>1, StepClass
    <3>3. TermInv
      BY <3>1 DEF NZX, Core
    <3>4. QED
      BY <3>1, <3>2, <3>3, StableGQuorum
  <2>2. QED
    BY <2>1, PTL
<1>2. [](NZX(T, k) /\ GQuorum(p, r) /\ <<CNext /\ TQuorumAny(p, r)>>_tvars => NZB(T, k)')
  <2>1. NZX(T, k) /\ GQuorum(p, r) /\ <<CNext /\ TQuorumAny(p, r)>>_tvars => NZB(T, k)'
    BY CorrectStepDrops DEF TCorrectStep
  <2>2. QED
    BY <2>1, PTL
<1>3. [](NZX(T, k) /\ GQuorum(p, r) => ENABLED <<TQuorumAny(p, r)>>_tvars)
  <2>1. NZX(T, k) /\ GQuorum(p, r) => ENABLED <<TQuorumAny(p, r)>>_tvars
    BY EnabledTQuorumAny DEF NZX, Core
  <2>2. QED
    BY <2>1, PTL
<1>4. QED
  BY <1>1, <1>2, <1>3, PTL

THEOREM ProgressDecision ==
  ASSUME NEW T \in Nat, NEW k \in Nat, NEW p \in Correct, NEW v \in Values,
         [][CNext]_tvars, WF_tvars(TDecision(p, v))
  PROVE  (NZX(T, k) /\ GDecision(p, v)) ~> NZB(T, k)
<1>1. [](NZX(T, k) /\ GDecision(p, v) /\ [CNext]_tvars => (NZX(T, k) /\ GDecision(p, v))' \/ NZB(T, k)')
  <2>1. NZX(T, k) /\ GDecision(p, v) /\ [CNext]_tvars => (NZX(T, k) /\ GDecision(p, v))' \/ NZB(T, k)'
    <3>1. SUFFICES ASSUME NZX(T, k), GDecision(p, v), [CNext]_tvars
                   PROVE  (NZX(T, k) /\ GDecision(p, v))' \/ NZB(T, k)'
      OBVIOUS
    <3>2. \/ NZB(T, k)'
          \/ NZX(T, k)' /\ (NetStep \/ UNCHANGED tvars)
      BY <3>1, StepClass
    <3>3. TermInv
      BY <3>1 DEF NZX, Core
    <3>4. QED
      BY <3>1, <3>2, <3>3, StableGDecision
  <2>2. QED
    BY <2>1, PTL
<1>2. [](NZX(T, k) /\ GDecision(p, v) /\ <<CNext /\ TDecision(p, v)>>_tvars => NZB(T, k)')
  <2>1. NZX(T, k) /\ GDecision(p, v) /\ <<CNext /\ TDecision(p, v)>>_tvars => NZB(T, k)'
    BY CorrectStepDrops DEF TCorrectStep
  <2>2. QED
    BY <2>1, PTL
<1>3. [](NZX(T, k) /\ GDecision(p, v) => ENABLED <<TDecision(p, v)>>_tvars)
  <2>1. NZX(T, k) /\ GDecision(p, v) => ENABLED <<TDecision(p, v)>>_tvars
    BY EnabledTDecision DEF NZX, Core
  <2>2. QED
    BY <2>1, PTL
<1>4. QED
  BY <1>1, <1>2, <1>3, PTL

THEOREM ProgressTimeoutPropose ==
  ASSUME NEW T \in Nat, NEW k \in Nat, NEW p \in Correct,
         [][CNext]_tvars, WF_tvars(TOnTimeoutPropose(p))
  PROVE  (NZX(T, k) /\ GTimeoutPropose(p)) ~> NZB(T, k)
<1>1. [](NZX(T, k) /\ GTimeoutPropose(p) /\ [CNext]_tvars => (NZX(T, k) /\ GTimeoutPropose(p))' \/ NZB(T, k)')
  <2>1. NZX(T, k) /\ GTimeoutPropose(p) /\ [CNext]_tvars => (NZX(T, k) /\ GTimeoutPropose(p))' \/ NZB(T, k)'
    <3>1. SUFFICES ASSUME NZX(T, k), GTimeoutPropose(p), [CNext]_tvars
                   PROVE  (NZX(T, k) /\ GTimeoutPropose(p))' \/ NZB(T, k)'
      OBVIOUS
    <3>2. \/ NZB(T, k)'
          \/ NZX(T, k)' /\ (NetStep \/ UNCHANGED tvars)
      BY <3>1, StepClass
    <3>3. TermInv
      BY <3>1 DEF NZX, Core
    <3>4. QED
      BY <3>1, <3>2, <3>3, StableGTimeoutPropose
  <2>2. QED
    BY <2>1, PTL
<1>2. [](NZX(T, k) /\ GTimeoutPropose(p) /\ <<CNext /\ TOnTimeoutPropose(p)>>_tvars => NZB(T, k)')
  <2>1. NZX(T, k) /\ GTimeoutPropose(p) /\ <<CNext /\ TOnTimeoutPropose(p)>>_tvars => NZB(T, k)'
    BY CorrectStepDrops DEF TCorrectStep
  <2>2. QED
    BY <2>1, PTL
<1>3. [](NZX(T, k) /\ GTimeoutPropose(p) => ENABLED <<TOnTimeoutPropose(p)>>_tvars)
  <2>1. NZX(T, k) /\ GTimeoutPropose(p) => ENABLED <<TOnTimeoutPropose(p)>>_tvars
    BY EnabledTOnTimeoutPropose DEF NZX, Core
  <2>2. QED
    BY <2>1, PTL
<1>4. QED
  BY <1>1, <1>2, <1>3, PTL

THEOREM ProgressTimeoutPrecommit ==
  ASSUME NEW T \in Nat, NEW k \in Nat, NEW p \in Correct, NEW r \in Rounds,
         [][CNext]_tvars, WF_tvars(TOnTimeoutPrecommit(p, r))
  PROVE  (NZX(T, k) /\ GTimeoutPrecommit(p, r)) ~> NZB(T, k)
<1>1. [](NZX(T, k) /\ GTimeoutPrecommit(p, r) /\ [CNext]_tvars => (NZX(T, k) /\ GTimeoutPrecommit(p, r))' \/ NZB(T, k)')
  <2>1. NZX(T, k) /\ GTimeoutPrecommit(p, r) /\ [CNext]_tvars => (NZX(T, k) /\ GTimeoutPrecommit(p, r))' \/ NZB(T, k)'
    <3>1. SUFFICES ASSUME NZX(T, k), GTimeoutPrecommit(p, r), [CNext]_tvars
                   PROVE  (NZX(T, k) /\ GTimeoutPrecommit(p, r))' \/ NZB(T, k)'
      OBVIOUS
    <3>2. \/ NZB(T, k)'
          \/ NZX(T, k)' /\ (NetStep \/ UNCHANGED tvars)
      BY <3>1, StepClass
    <3>3. TermInv
      BY <3>1 DEF NZX, Core
    <3>4. QED
      BY <3>1, <3>2, <3>3, StableGTimeoutPrecommit
  <2>2. QED
    BY <2>1, PTL
<1>2. [](NZX(T, k) /\ GTimeoutPrecommit(p, r) /\ <<CNext /\ TOnTimeoutPrecommit(p, r)>>_tvars => NZB(T, k)')
  <2>1. NZX(T, k) /\ GTimeoutPrecommit(p, r) /\ <<CNext /\ TOnTimeoutPrecommit(p, r)>>_tvars => NZB(T, k)'
    BY CorrectStepDrops DEF TCorrectStep
  <2>2. QED
    BY <2>1, PTL
<1>3. [](NZX(T, k) /\ GTimeoutPrecommit(p, r) => ENABLED <<TOnTimeoutPrecommit(p, r)>>_tvars)
  <2>1. NZX(T, k) /\ GTimeoutPrecommit(p, r) => ENABLED <<TOnTimeoutPrecommit(p, r)>>_tvars
    BY EnabledTOnTimeoutPrecommit DEF NZX, Core
  <2>2. QED
    BY <2>1, PTL
<1>4. QED
  BY <1>1, <1>2, <1>3, PTL

(***************************************************************************)
(* WF1 for Deliver and for Tick                                            *)
(***************************************************************************)

\* The size of Undelivered after a step that adds no process.
LEMMA UndelSame ==
  ASSUME NEW T \in Nat, UndelNow(T)' \subseteq UndelNow(T)
  PROVE  /\ UndelM(T)' <= UndelM(T)
         /\ UndelM(T)' = UndelM(T) => UndelNow(T)' = UndelNow(T)
         /\ UndelM(T)' \in Nat /\ UndelM(T) \in Nat
BY WorkNat, CardSub DEF UndelM

THEOREM ProgressDeliver ==
  ASSUME NEW T \in Nat, NEW k \in Nat, NEW j \in Nat, NEW q \in Correct,
         [][CNext]_tvars, WF_tvars(Deliver(q))
  PROVE  (NZX(T, k) /\ UndelM(T) = j + 1 /\ q \in UndelNow(T))
           ~> (NZB(T, k) \/ (NZX(T, k) /\ UndelM(T) <= j))
<1> DEFINE A == NZX(T, k) /\ UndelM(T) = j + 1 /\ q \in UndelNow(T)
           D == NZB(T, k) \/ (NZX(T, k) /\ UndelM(T) <= j)
<1>1. [](A /\ [CNext]_tvars => A' \/ D')
  <2>1. A /\ [CNext]_tvars => A' \/ D'
    <3>1. SUFFICES ASSUME A, [CNext]_tvars PROVE A' \/ D'
      OBVIOUS
    <3>2. \/ NZB(T, k)'
          \/ NZX(T, k)' /\ (NetStep \/ UNCHANGED tvars)
      BY <3>1, StepClass
    <3>3. CASE NZX(T, k)' /\ (NetStep \/ UNCHANGED tvars)
      <4>1. UndelNow(T)' \subseteq UndelNow(T)
        BY <3>1, <3>3, UndelNetStep DEF NZX, Core
      <4>2. /\ UndelM(T)' <= UndelM(T)
            /\ UndelM(T)' = UndelM(T) => UndelNow(T)' = UndelNow(T)
            /\ UndelM(T)' \in Nat
        BY <4>1, UndelSame
      <4>3. CASE UndelM(T)' = j + 1
        BY <3>1, <3>3, <4>2, <4>3
      <4>4. CASE UndelM(T)' # j + 1
        BY <3>1, <3>3, <4>2, <4>4
      <4>5. QED
        BY <4>3, <4>4
    <3>4. QED
      BY <3>2, <3>3
  <2>2. QED
    BY <2>1, PTL
<1>2. [](A /\ <<CNext /\ Deliver(q)>>_tvars => D')
  <2>1. A /\ <<CNext /\ Deliver(q)>>_tvars => D'
    <3>1. SUFFICES ASSUME A, CNext, Deliver(q) PROVE D'
      OBVIOUS
    <3>2. \/ NZB(T, k)'
          \/ NZX(T, k)' /\ (NetStep \/ UNCHANGED tvars)
      BY <3>1, StepClass
    <3>3. CASE NZX(T, k)'
      <4>1. UndelNow(T)' \subseteq UndelNow(T) /\ q \notin UndelNow(T)'
        BY <3>1, UndelDeliver DEF NZX, Core
      <4>2. UndelNow(T)' # UndelNow(T)
        BY <3>1, <4>1
      <4>3. UndelM(T)' < UndelM(T) /\ UndelM(T)' \in Nat
        <5>1. /\ UndelM(T)' <= UndelM(T)
              /\ UndelM(T)' = UndelM(T) => UndelNow(T)' = UndelNow(T)
              /\ UndelM(T)' \in Nat /\ UndelM(T) \in Nat
          BY <4>1, UndelSame
        <5>2. QED
          BY <4>2, <5>1
      <4>4. QED
        BY <3>1, <3>3, <4>3
    <3>4. QED
      BY <3>2, <3>3
  <2>2. QED
    BY <2>1, PTL
<1>3. [](A => ENABLED <<Deliver(q)>>_tvars)
  <2>1. A => ENABLED <<Deliver(q)>>_tvars
    BY DeliverEnabled DEF NZX, Core
  <2>2. QED
    BY <2>1, PTL
<1>4. QED
  BY <1>1, <1>2, <1>3, PTL

\* If UndelM(T) is 0, Undelivered(T) is empty.
LEMMA UndelZero ==
  ASSUME NEW T \in Nat, UndelM(T) = 0 PROVE UndelNow(T) = {}
BY WorkNat, FS_EmptySet DEF UndelM

THEOREM ProgressTick ==
  ASSUME NEW T \in Nat, NEW k \in Nat, [][CNext]_tvars, WF_tvars(Tick)
  PROVE  (NZX(T, k) /\ UndelM(T) = 0 /\ \A p \in Correct : ~ CanCompute(p))
           ~> (NZB(T, k) \/ (NZX(T, k) /\ \E p \in Correct : CanCompute(p)))
<1> DEFINE A == NZX(T, k) /\ UndelM(T) = 0 /\ \A p \in Correct : ~ CanCompute(p)
           D == NZB(T, k) \/ (NZX(T, k) /\ \E p \in Correct : CanCompute(p))
<1>1. [](A /\ [CNext]_tvars => A' \/ D')
  <2>1. A /\ [CNext]_tvars => A' \/ D'
    <3>1. SUFFICES ASSUME A, [CNext]_tvars PROVE A' \/ D'
      OBVIOUS
    <3>2. \/ NZB(T, k)'
          \/ NZX(T, k)' /\ (NetStep \/ UNCHANGED tvars)
      BY <3>1, StepClass
    <3>3. CASE NZX(T, k)' /\ (NetStep \/ UNCHANGED tvars)
      <4>1. UndelNow(T)' \subseteq UndelNow(T)
        BY <3>1, <3>3, UndelNetStep DEF NZX, Core
      <4>2. UndelM(T)' = 0
        <5>1. UndelM(T)' <= UndelM(T) /\ UndelM(T)' \in Nat
          BY <4>1, UndelSame
        <5>2. QED
          BY <3>1, <5>1
      <4>3. QED
        BY <3>3, <4>2
    <3>4. QED
      BY <3>2, <3>3
  <2>2. QED
    BY <2>1, PTL
<1>2. [](A /\ <<CNext /\ Tick>>_tvars => D')
  <2>1. A /\ <<CNext /\ Tick>>_tvars => D'
    <3>1. SUFFICES ASSUME A, Tick PROVE D'
      OBVIOUS
    <3>2. now' = now + 1 /\ now = T /\ T \in Nat
      BY <3>1 DEF Tick, NZX
    <3>3. QED
      BY <3>2 DEF NZB
  <2>2. QED
    BY <2>1, PTL
<1>3. [](A => ENABLED <<Tick>>_tvars)
  <2>1. A => ENABLED <<Tick>>_tvars
    <3>1. SUFFICES ASSUME A PROVE ENABLED <<Tick>>_tvars
      OBVIOUS
    <3>2. UndelNow(T) = {}
      BY <3>1, UndelZero
    <3>3. QED
      BY <3>1, <3>2, TickEnabled DEF NZX, Core
  <2>2. QED
    BY <2>1, PTL
<1>4. QED
  BY <1>1, <1>2, <1>3, PTL

(***************************************************************************)
(* Leads-to from each case of an existential                               *)
(*                                                                         *)
(* Each pair of lemmas gives (\E x \in S : P(x)) ~> Q from                 *)
(* \A x \in S : (P(x) ~> Q). The pattern is the pattern of                 *)
(* HonestProgressCommute in the reference proof.                           *)
(***************************************************************************)

\* L34 for some round r.
LEMMA BoxFOQuorum ==
  ASSUME NEW T \in Nat, NEW k \in Nat, NEW p \in Correct
  PROVE  [](  (\A r \in Rounds : (NZX(T, k) /\ GQuorum(p, r) => <>(NZB(T, k))))
           => ((\E r \in Rounds : NZX(T, k) /\ GQuorum(p, r)) => <>(NZB(T, k)))  )
<1>1. (\A r \in Rounds : (NZX(T, k) /\ GQuorum(p, r) => <>(NZB(T, k))))
        => ((\E r \in Rounds : NZX(T, k) /\ GQuorum(p, r)) => <>(NZB(T, k)))
  OBVIOUS
<1>2. QED
  BY <1>1, PTL

LEMMA CommuteQuorum ==
  ASSUME NEW T \in Nat, NEW k \in Nat, NEW p \in Correct,
         \A r \in Rounds : ((NZX(T, k) /\ GQuorum(p, r)) ~> (NZB(T, k)))
  PROVE  (\E r \in Rounds : NZX(T, k) /\ GQuorum(p, r)) ~> (NZB(T, k))
<1>1. \A r \in Rounds : [](NZX(T, k) /\ GQuorum(p, r) => <>(NZB(T, k)))
  BY PTL
<1>2. [](\A r \in Rounds : (NZX(T, k) /\ GQuorum(p, r) => <>(NZB(T, k))))
  BY <1>1
<1>3. [](  (\A r \in Rounds : (NZX(T, k) /\ GQuorum(p, r) => <>(NZB(T, k))))
         => ((\E r \in Rounds : NZX(T, k) /\ GQuorum(p, r)) => <>(NZB(T, k)))  )
  BY BoxFOQuorum
<1>4. QED
  BY <1>2, <1>3, PTL

\* L36 for some value v.
LEMMA BoxFODecision ==
  ASSUME NEW T \in Nat, NEW k \in Nat, NEW p \in Correct
  PROVE  [](  (\A v \in Values : (NZX(T, k) /\ GDecision(p, v) => <>(NZB(T, k))))
           => ((\E v \in Values : NZX(T, k) /\ GDecision(p, v)) => <>(NZB(T, k)))  )
<1>1. (\A v \in Values : (NZX(T, k) /\ GDecision(p, v) => <>(NZB(T, k))))
        => ((\E v \in Values : NZX(T, k) /\ GDecision(p, v)) => <>(NZB(T, k)))
  OBVIOUS
<1>2. QED
  BY <1>1, PTL

LEMMA CommuteDecision ==
  ASSUME NEW T \in Nat, NEW k \in Nat, NEW p \in Correct,
         \A v \in Values : ((NZX(T, k) /\ GDecision(p, v)) ~> (NZB(T, k)))
  PROVE  (\E v \in Values : NZX(T, k) /\ GDecision(p, v)) ~> (NZB(T, k))
<1>1. \A v \in Values : [](NZX(T, k) /\ GDecision(p, v) => <>(NZB(T, k)))
  BY PTL
<1>2. [](\A v \in Values : (NZX(T, k) /\ GDecision(p, v) => <>(NZB(T, k))))
  BY <1>1
<1>3. [](  (\A v \in Values : (NZX(T, k) /\ GDecision(p, v) => <>(NZB(T, k))))
         => ((\E v \in Values : NZX(T, k) /\ GDecision(p, v)) => <>(NZB(T, k)))  )
  BY BoxFODecision
<1>4. QED
  BY <1>2, <1>3, PTL

\* L46 for some round r.
LEMMA BoxFOTimeoutPrecommit ==
  ASSUME NEW T \in Nat, NEW k \in Nat, NEW p \in Correct
  PROVE  [](  (\A r \in Rounds : (NZX(T, k) /\ GTimeoutPrecommit(p, r) => <>(NZB(T, k))))
           => ((\E r \in Rounds : NZX(T, k) /\ GTimeoutPrecommit(p, r)) => <>(NZB(T, k)))  )
<1>1. (\A r \in Rounds : (NZX(T, k) /\ GTimeoutPrecommit(p, r) => <>(NZB(T, k))))
        => ((\E r \in Rounds : NZX(T, k) /\ GTimeoutPrecommit(p, r)) => <>(NZB(T, k)))
  OBVIOUS
<1>2. QED
  BY <1>1, PTL

LEMMA CommuteTimeoutPrecommit ==
  ASSUME NEW T \in Nat, NEW k \in Nat, NEW p \in Correct,
         \A r \in Rounds : ((NZX(T, k) /\ GTimeoutPrecommit(p, r)) ~> (NZB(T, k)))
  PROVE  (\E r \in Rounds : NZX(T, k) /\ GTimeoutPrecommit(p, r)) ~> (NZB(T, k))
<1>1. \A r \in Rounds : [](NZX(T, k) /\ GTimeoutPrecommit(p, r) => <>(NZB(T, k)))
  BY PTL
<1>2. [](\A r \in Rounds : (NZX(T, k) /\ GTimeoutPrecommit(p, r) => <>(NZB(T, k))))
  BY <1>1
<1>3. [](  (\A r \in Rounds : (NZX(T, k) /\ GTimeoutPrecommit(p, r) => <>(NZB(T, k))))
         => ((\E r \in Rounds : NZX(T, k) /\ GTimeoutPrecommit(p, r)) => <>(NZB(T, k)))  )
  BY BoxFOTimeoutPrecommit
<1>4. QED
  BY <1>2, <1>3, PTL

\* Some correct process can compute.
LEMMA BoxFOCC ==
  ASSUME NEW T \in Nat, NEW k \in Nat
  PROVE  [](  (\A p \in Correct : (NZX(T, k) /\ CanCompute(p) => <>(NZB(T, k))))
           => ((\E p \in Correct : NZX(T, k) /\ CanCompute(p)) => <>(NZB(T, k)))  )
<1>1. (\A p \in Correct : (NZX(T, k) /\ CanCompute(p) => <>(NZB(T, k))))
        => ((\E p \in Correct : NZX(T, k) /\ CanCompute(p)) => <>(NZB(T, k)))
  OBVIOUS
<1>2. QED
  BY <1>1, PTL

LEMMA CommuteCC ==
  ASSUME NEW T \in Nat, NEW k \in Nat,
         \A p \in Correct : ((NZX(T, k) /\ CanCompute(p)) ~> (NZB(T, k)))
  PROVE  (\E p \in Correct : NZX(T, k) /\ CanCompute(p)) ~> (NZB(T, k))
<1>1. \A p \in Correct : [](NZX(T, k) /\ CanCompute(p) => <>(NZB(T, k)))
  BY PTL
<1>2. [](\A p \in Correct : (NZX(T, k) /\ CanCompute(p) => <>(NZB(T, k))))
  BY <1>1
<1>3. [](  (\A p \in Correct : (NZX(T, k) /\ CanCompute(p) => <>(NZB(T, k))))
         => ((\E p \in Correct : NZX(T, k) /\ CanCompute(p)) => <>(NZB(T, k)))  )
  BY BoxFOCC
<1>4. QED
  BY <1>2, <1>3, PTL

\* Some correct process is in Undelivered.
LEMMA BoxFODeliver ==
  ASSUME NEW T \in Nat, NEW k \in Nat, NEW j \in Nat
  PROVE  [](  (\A q \in Correct :
                 (NZX(T, k) /\ UndelM(T) = j + 1 /\ q \in UndelNow(T)
                    => <>(NZB(T, k) \/ (NZX(T, k) /\ UndelM(T) <= j))))
           => ((\E q \in Correct : NZX(T, k) /\ UndelM(T) = j + 1 /\ q \in UndelNow(T))
                 => <>(NZB(T, k) \/ (NZX(T, k) /\ UndelM(T) <= j)))  )
<1>1. (\A q \in Correct :
         (NZX(T, k) /\ UndelM(T) = j + 1 /\ q \in UndelNow(T)
            => <>(NZB(T, k) \/ (NZX(T, k) /\ UndelM(T) <= j))))
        => ((\E q \in Correct : NZX(T, k) /\ UndelM(T) = j + 1 /\ q \in UndelNow(T))
              => <>(NZB(T, k) \/ (NZX(T, k) /\ UndelM(T) <= j)))
  OBVIOUS
<1>2. QED
  BY <1>1, PTL

LEMMA CommuteDeliver ==
  ASSUME NEW T \in Nat, NEW k \in Nat, NEW j \in Nat,
         \A q \in Correct :
           ((NZX(T, k) /\ UndelM(T) = j + 1 /\ q \in UndelNow(T))
              ~> (NZB(T, k) \/ (NZX(T, k) /\ UndelM(T) <= j)))
  PROVE  (\E q \in Correct : NZX(T, k) /\ UndelM(T) = j + 1 /\ q \in UndelNow(T))
           ~> (NZB(T, k) \/ (NZX(T, k) /\ UndelM(T) <= j))
<1>1. \A q \in Correct :
        [](NZX(T, k) /\ UndelM(T) = j + 1 /\ q \in UndelNow(T)
             => <>(NZB(T, k) \/ (NZX(T, k) /\ UndelM(T) <= j)))
  BY PTL
<1>2. [](\A q \in Correct :
           (NZX(T, k) /\ UndelM(T) = j + 1 /\ q \in UndelNow(T)
              => <>(NZB(T, k) \/ (NZX(T, k) /\ UndelM(T) <= j))))
  BY <1>1
<1>3. [](  (\A q \in Correct :
              (NZX(T, k) /\ UndelM(T) = j + 1 /\ q \in UndelNow(T)
                 => <>(NZB(T, k) \/ (NZX(T, k) /\ UndelM(T) <= j))))
         => ((\E q \in Correct : NZX(T, k) /\ UndelM(T) = j + 1 /\ q \in UndelNow(T))
               => <>(NZB(T, k) \/ (NZX(T, k) /\ UndelM(T) <= j)))  )
  BY BoxFODeliver
<1>4. QED
  BY <1>2, <1>3, PTL

\* UndelM(T) is at or below some bound j.
LEMMA BoxFOUndelBound ==
  ASSUME NEW T \in Nat, NEW k \in Nat
  PROVE  [](  (\A j \in Nat : (NZX(T, k) /\ UndelM(T) <= j => <>(NZB(T, k))))
           => ((\E j \in Nat : NZX(T, k) /\ UndelM(T) <= j) => <>(NZB(T, k)))  )
<1>1. (\A j \in Nat : (NZX(T, k) /\ UndelM(T) <= j => <>(NZB(T, k))))
        => ((\E j \in Nat : NZX(T, k) /\ UndelM(T) <= j) => <>(NZB(T, k)))
  OBVIOUS
<1>2. QED
  BY <1>1, PTL

LEMMA CommuteUndelBound ==
  ASSUME NEW T \in Nat, NEW k \in Nat,
         \A j \in Nat : ((NZX(T, k) /\ UndelM(T) <= j) ~> (NZB(T, k)))
  PROVE  (\E j \in Nat : NZX(T, k) /\ UndelM(T) <= j) ~> (NZB(T, k))
<1>1. \A j \in Nat : [](NZX(T, k) /\ UndelM(T) <= j => <>(NZB(T, k)))
  BY PTL
<1>2. [](\A j \in Nat : (NZX(T, k) /\ UndelM(T) <= j => <>(NZB(T, k))))
  BY <1>1
<1>3. [](  (\A j \in Nat : (NZX(T, k) /\ UndelM(T) <= j => <>(NZB(T, k))))
         => ((\E j \in Nat : NZX(T, k) /\ UndelM(T) <= j) => <>(NZB(T, k)))  )
  BY BoxFOUndelBound
<1>4. QED
  BY <1>2, <1>3, PTL

\* WorkM(T) is below some bound k.
LEMMA BoxFOWorkBound ==
  ASSUME NEW T \in Nat
  PROVE  [](  (\A k \in Nat : (Core /\ now = T /\ WorkM(T) < k => <>(now # T)))
           => ((\E k \in Nat : Core /\ now = T /\ WorkM(T) < k) => <>(now # T))  )
<1>1. (\A k \in Nat : (Core /\ now = T /\ WorkM(T) < k => <>(now # T)))
        => ((\E k \in Nat : Core /\ now = T /\ WorkM(T) < k) => <>(now # T))
  OBVIOUS
<1>2. QED
  BY <1>1, PTL

LEMMA CommuteWorkBound ==
  ASSUME NEW T \in Nat,
         \A k \in Nat : ((Core /\ now = T /\ WorkM(T) < k) ~> (now # T))
  PROVE  (\E k \in Nat : Core /\ now = T /\ WorkM(T) < k) ~> (now # T)
<1>1. \A k \in Nat : [](Core /\ now = T /\ WorkM(T) < k => <>(now # T))
  BY PTL
<1>2. [](\A k \in Nat : (Core /\ now = T /\ WorkM(T) < k => <>(now # T)))
  BY <1>1
<1>3. [](  (\A k \in Nat : (Core /\ now = T /\ WorkM(T) < k => <>(now # T)))
         => ((\E k \in Nat : Core /\ now = T /\ WorkM(T) < k) => <>(now # T))  )
  BY BoxFOWorkBound
<1>4. QED
  BY <1>2, <1>3, PTL

(***************************************************************************)
(* State facts under []                                                    *)
(*                                                                         *)
(* PTL needs each of these facts in the form [](F). Each lemma proves F    *)
(* with no temporal hypothesis, and then PTL adds the [].                  *)
(***************************************************************************)

LEMMA BoxCCSplit ==
  ASSUME NEW T \in Nat, NEW k \in Nat, NEW p \in Correct
  PROVE  [](NZX(T, k) /\ CanCompute(p) =>
              \/ NZX(T, k) /\ GPropose(p)
              \/ NZX(T, k) /\ GWait(p)
              \/ NZX(T, k) /\ GFresh(p)
              \/ NZX(T, k) /\ GRe(p)
              \/ NZX(T, k) /\ GObs(p)
              \/ \E r \in Rounds : NZX(T, k) /\ GQuorum(p, r)
              \/ \E v \in Values : NZX(T, k) /\ GDecision(p, v)
              \/ NZX(T, k) /\ GTimeoutPropose(p)
              \/ \E r \in Rounds : NZX(T, k) /\ GTimeoutPrecommit(p, r))
<1>1. NZX(T, k) /\ CanCompute(p) =>
        \/ NZX(T, k) /\ GPropose(p)
        \/ NZX(T, k) /\ GWait(p)
        \/ NZX(T, k) /\ GFresh(p)
        \/ NZX(T, k) /\ GRe(p)
        \/ NZX(T, k) /\ GObs(p)
        \/ \E r \in Rounds : NZX(T, k) /\ GQuorum(p, r)
        \/ \E v \in Values : NZX(T, k) /\ GDecision(p, v)
        \/ NZX(T, k) /\ GTimeoutPropose(p)
        \/ \E r \in Rounds : NZX(T, k) /\ GTimeoutPrecommit(p, r)
  BY CanComputeSplit
<1>2. QED
  BY <1>1, PTL

LEMMA BoxCCExists ==
  ASSUME NEW T \in Nat, NEW k \in Nat
  PROVE  [](NZX(T, k) /\ (\E p \in Correct : CanCompute(p)) =>
              \E p \in Correct : NZX(T, k) /\ CanCompute(p))
<1>1. NZX(T, k) /\ (\E p \in Correct : CanCompute(p)) =>
        \E p \in Correct : NZX(T, k) /\ CanCompute(p)
  OBVIOUS
<1>2. QED
  BY <1>1, PTL

LEMMA BoxQuietSplit ==
  ASSUME NEW T \in Nat, NEW k \in Nat
  PROVE  [](NZX(T, k) /\ UndelM(T) = 0 =>
              \/ NZX(T, k) /\ \E p \in Correct : CanCompute(p)
              \/ NZX(T, k) /\ UndelM(T) = 0 /\ \A p \in Correct : ~ CanCompute(p))
<1>1. NZX(T, k) /\ UndelM(T) = 0 =>
        \/ NZX(T, k) /\ \E p \in Correct : CanCompute(p)
        \/ NZX(T, k) /\ UndelM(T) = 0 /\ \A p \in Correct : ~ CanCompute(p)
  OBVIOUS
<1>2. QED
  BY <1>1, PTL

LEMMA BoxUndelWitness ==
  ASSUME NEW T \in Nat, NEW k \in Nat, NEW j \in Nat
  PROVE  [](NZX(T, k) /\ UndelM(T) = j + 1 =>
              \E q \in Correct : NZX(T, k) /\ UndelM(T) = j + 1 /\ q \in UndelNow(T))
<1>1. ASSUME NZX(T, k), UndelM(T) = j + 1
      PROVE  \E q \in Correct : NZX(T, k) /\ UndelM(T) = j + 1 /\ q \in UndelNow(T)
  <2>1. IsFiniteSet(UndelNow(T))
    BY WorkNat
  <2>2. UndelNow(T) # {}
    BY <1>1, <2>1, FS_EmptySet DEF UndelM
  <2>3. UndelNow(T) \subseteq Correct
    BY DEF UndelNow, Undelivered
  <2>4. QED
    BY <1>1, <2>2, <2>3
<1>2. QED
  BY <1>1, PTL

LEMMA BoxUndelZero ==
  ASSUME NEW T \in Nat, NEW k \in Nat
  PROVE  [](NZX(T, k) /\ UndelM(T) <= 0 => NZX(T, k) /\ UndelM(T) = 0)
<1>1. NZX(T, k) /\ UndelM(T) <= 0 => NZX(T, k) /\ UndelM(T) = 0
  BY WorkNat
<1>2. QED
  BY <1>1, PTL

LEMMA BoxUndelSplit ==
  ASSUME NEW T \in Nat, NEW k \in Nat, NEW j \in Nat
  PROVE  [](NZX(T, k) /\ UndelM(T) <= j + 1 =>
              \/ NZX(T, k) /\ UndelM(T) <= j
              \/ NZX(T, k) /\ UndelM(T) = j + 1)
<1>1. NZX(T, k) /\ UndelM(T) <= j + 1 =>
        \/ NZX(T, k) /\ UndelM(T) <= j
        \/ NZX(T, k) /\ UndelM(T) = j + 1
  BY WorkNat
<1>2. QED
  BY <1>1, PTL

LEMMA BoxUndelExists ==
  ASSUME NEW T \in Nat, NEW k \in Nat
  PROVE  [](NZX(T, k) => \E j \in Nat : NZX(T, k) /\ UndelM(T) <= j)
<1>1. NZX(T, k) => \E j \in Nat : NZX(T, k) /\ UndelM(T) <= j
  BY WorkNat
<1>2. QED
  BY <1>1, PTL

LEMMA BoxWorkZero ==
  ASSUME NEW T \in Nat
  PROVE  [](Core /\ now = T /\ WorkM(T) < 0 => FALSE)
<1>1. Core /\ now = T /\ WorkM(T) < 0 => FALSE
  BY WorkNat
<1>2. QED
  BY <1>1, PTL

LEMMA BoxWorkSplit ==
  ASSUME NEW T \in Nat, NEW k \in Nat
  PROVE  /\ [](Core /\ now = T /\ WorkM(T) < k + 1 =>
                 (Core /\ now = T /\ WorkM(T) < k) \/ NZX(T, k))
         /\ [](Core /\ NZB(T, k) =>
                 now # T \/ (Core /\ now = T /\ WorkM(T) < k))
<1>1. Core /\ now = T /\ WorkM(T) < k + 1 =>
        (Core /\ now = T /\ WorkM(T) < k) \/ NZX(T, k)
  BY WorkNat DEF NZX
<1>2. Core /\ NZB(T, k) => now # T \/ (Core /\ now = T /\ WorkM(T) < k)
  BY WorkNat DEF NZB
<1>3. QED
  BY <1>1, <1>2, PTL

LEMMA BoxWorkExists ==
  ASSUME NEW T \in Nat
  PROVE  [](Core /\ now = T => \E k \in Nat : Core /\ now = T /\ WorkM(T) < k)
<1>1. ASSUME Core, now = T PROVE \E k \in Nat : Core /\ now = T /\ WorkM(T) < k
  <2>1. WorkM(T) + 1 \in Nat /\ WorkM(T) < WorkM(T) + 1
    BY WorkNat
  <2>2. QED
    BY <1>1, <2>1
<1>2. QED
  BY <1>1, PTL

LEMMA BoxNowZero == [](TermInv => now >= 0)
<1>1. TermInv => now >= 0
  BY TypeFacts
<1>2. QED
  BY <1>1, PTL

\* The clock does not decrease. The conclusion of a cited leads-to theorem
\* has no arithmetic: tlapm then matches it. So ClockStep gives now > T,
\* and this lemma gives now >= T + 1.
LEMMA BoxNow ==
  ASSUME NEW T \in Nat
  PROVE  /\ [](TermInv /\ now >= T /\ [TNext]_tvars => (TermInv /\ now >= T)')
         /\ [](TermInv /\ now >= T /\ now # T => now > T)
         /\ [](TermInv /\ now = T => TermInv /\ now >= T)
         /\ [](TermInv /\ now >= T => now > T \/ now = T)
         /\ [](TermInv /\ now > T => now >= T + 1)
<1>1. TermInv /\ now >= T /\ [TNext]_tvars => (TermInv /\ now >= T)'
  <2>1. SUFFICES ASSUME TermInv, now >= T, [TNext]_tvars PROVE (TermInv /\ now >= T)'
    OBVIOUS
  <2>2. TermInv'
    BY <2>1, TermInvStep
  <2>3. now' = now \/ now' = now + 1
    BY <2>1, NowStep
  <2>4. QED
    BY <2>1, <2>2, <2>3, TypeFacts
<1>2. TermInv /\ now >= T /\ now # T => now > T
  BY TypeFacts
<1>3. TermInv /\ now = T => TermInv /\ now >= T
  BY TypeFacts
<1>4. TermInv /\ now >= T => now > T \/ now = T
  BY TypeFacts
<1>5. TermInv /\ now > T => now >= T + 1
  BY TypeFacts
<1>6. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, PTL

(***************************************************************************)
(* The combination                                                         *)
(***************************************************************************)

THEOREM CNextBox ==
  ASSUME TSpec, []NoDecision
  PROVE  []Core /\ [][CNext]_tvars
<1>1. [](TermInv /\ ClockInv)
  BY ClockInvThm
<1>2. []Core
  BY <1>1, PTL DEF Core
<1>3. [][TNext]_tvars
  BY DEF TSpec
<1>4. QED
  BY <1>2, <1>3, PTL DEF CNext

\* A correct process that can compute does a step, or the clock moves.
THEOREM ProgressCCp ==
  ASSUME TSpec, []NoDecision, NEW T \in Nat, NEW k \in Nat, NEW p \in Correct
  PROVE  (NZX(T, k) /\ CanCompute(p)) ~> NZB(T, k)
<1>n. [][CNext]_tvars
  BY CNextBox
<1>f. /\ WF_tvars(TPropose(p))
      /\ WF_tvars(TWaitForValidStep(p))
      /\ WF_tvars(TFreshProposal(p))
      /\ WF_tvars(TReProposal(p))
      /\ WF_tvars(TObservation(p))
      /\ \A r \in Rounds : WF_tvars(TQuorumAny(p, r))
      /\ \A v \in Values : WF_tvars(TDecision(p, v))
      /\ WF_tvars(TOnTimeoutPropose(p))
      /\ \A r \in Rounds : WF_tvars(TOnTimeoutPrecommit(p, r))
  BY DEF TSpec, Fairness
<1>1. (NZX(T, k) /\ GPropose(p)) ~> NZB(T, k)
  <2>1. WF_tvars(TPropose(p))
    BY <1>f
  <2>2. QED
    BY <1>n, <2>1, ProgressPropose
<1>2. (NZX(T, k) /\ GWait(p)) ~> NZB(T, k)
  <2>1. WF_tvars(TWaitForValidStep(p))
    BY <1>f
  <2>2. QED
    BY <1>n, <2>1, ProgressWait
<1>3. (NZX(T, k) /\ GFresh(p)) ~> NZB(T, k)
  <2>1. WF_tvars(TFreshProposal(p))
    BY <1>f
  <2>2. QED
    BY <1>n, <2>1, ProgressFresh
<1>4. (NZX(T, k) /\ GRe(p)) ~> NZB(T, k)
  <2>1. WF_tvars(TReProposal(p))
    BY <1>f
  <2>2. QED
    BY <1>n, <2>1, ProgressRe
<1>5. (NZX(T, k) /\ GObs(p)) ~> NZB(T, k)
  <2>1. WF_tvars(TObservation(p))
    BY <1>f
  <2>2. QED
    BY <1>n, <2>1, ProgressObs
<1>6. (\E r \in Rounds : NZX(T, k) /\ GQuorum(p, r)) ~> NZB(T, k)
  <2>1. \A r \in Rounds : ((NZX(T, k) /\ GQuorum(p, r)) ~> NZB(T, k))
    <3>1. SUFFICES ASSUME NEW r \in Rounds
                   PROVE  (NZX(T, k) /\ GQuorum(p, r)) ~> NZB(T, k)
      OBVIOUS
    <3>2. WF_tvars(TQuorumAny(p, r))
      BY <1>f
    <3>3. QED
      BY <1>n, <3>2, ProgressQuorum
  <2>2. QED
    BY <2>1, CommuteQuorum
<1>7. (\E v \in Values : NZX(T, k) /\ GDecision(p, v)) ~> NZB(T, k)
  <2>1. \A v \in Values : ((NZX(T, k) /\ GDecision(p, v)) ~> NZB(T, k))
    <3>1. SUFFICES ASSUME NEW v \in Values
                   PROVE  (NZX(T, k) /\ GDecision(p, v)) ~> NZB(T, k)
      OBVIOUS
    <3>2. WF_tvars(TDecision(p, v))
      BY <1>f
    <3>3. QED
      BY <1>n, <3>2, ProgressDecision
  <2>2. QED
    BY <2>1, CommuteDecision
<1>8. (NZX(T, k) /\ GTimeoutPropose(p)) ~> NZB(T, k)
  <2>1. WF_tvars(TOnTimeoutPropose(p))
    BY <1>f
  <2>2. QED
    BY <1>n, <2>1, ProgressTimeoutPropose
<1>9. (\E r \in Rounds : NZX(T, k) /\ GTimeoutPrecommit(p, r)) ~> NZB(T, k)
  <2>1. \A r \in Rounds : ((NZX(T, k) /\ GTimeoutPrecommit(p, r)) ~> NZB(T, k))
    <3>1. SUFFICES ASSUME NEW r \in Rounds
                   PROVE  (NZX(T, k) /\ GTimeoutPrecommit(p, r)) ~> NZB(T, k)
      OBVIOUS
    <3>2. WF_tvars(TOnTimeoutPrecommit(p, r))
      BY <1>f
    <3>3. QED
      BY <1>n, <3>2, ProgressTimeoutPrecommit
  <2>2. QED
    BY <2>1, CommuteTimeoutPrecommit
<1>10. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, BoxCCSplit, PTL

THEOREM ProgressCC ==
  ASSUME TSpec, []NoDecision, NEW T \in Nat, NEW k \in Nat
  PROVE  (NZX(T, k) /\ \E p \in Correct : CanCompute(p)) ~> NZB(T, k)
<1>1. \A p \in Correct : ((NZX(T, k) /\ CanCompute(p)) ~> NZB(T, k))
  <2>1. SUFFICES ASSUME NEW p \in Correct
                 PROVE  (NZX(T, k) /\ CanCompute(p)) ~> NZB(T, k)
    OBVIOUS
  <2>2. QED
    BY ProgressCCp
<1>2. (\E p \in Correct : NZX(T, k) /\ CanCompute(p)) ~> NZB(T, k)
  BY <1>1, CommuteCC
<1>3. QED
  BY <1>2, BoxCCExists, PTL

\* No correct process can compute, and each old message and each correct
\* message is delivered.
THEOREM ProgressQuiet ==
  ASSUME TSpec, []NoDecision, NEW T \in Nat, NEW k \in Nat
  PROVE  (NZX(T, k) /\ UndelM(T) = 0) ~> NZB(T, k)
<1>n. [][CNext]_tvars
  BY CNextBox
<1>f. WF_tvars(Tick)
  BY DEF TSpec, Fairness
<1>1. (NZX(T, k) /\ UndelM(T) = 0 /\ \A p \in Correct : ~ CanCompute(p))
        ~> (NZB(T, k) \/ (NZX(T, k) /\ \E p \in Correct : CanCompute(p)))
  BY <1>n, <1>f, ProgressTick
<1>2. (NZX(T, k) /\ \E p \in Correct : CanCompute(p)) ~> NZB(T, k)
  BY ProgressCC
<1>3. QED
  BY <1>1, <1>2, BoxQuietSplit, PTL

THEOREM ProgressUndel ==
  ASSUME TSpec, []NoDecision, NEW T \in Nat, NEW k \in Nat, NEW j \in Nat
  PROVE  (NZX(T, k) /\ UndelM(T) = j + 1) ~> (NZB(T, k) \/ (NZX(T, k) /\ UndelM(T) <= j))
<1>n. [][CNext]_tvars
  BY CNextBox
<1>1. \A q \in Correct :
        ((NZX(T, k) /\ UndelM(T) = j + 1 /\ q \in UndelNow(T))
           ~> (NZB(T, k) \/ (NZX(T, k) /\ UndelM(T) <= j)))
  <2>1. SUFFICES ASSUME NEW q \in Correct
                 PROVE  (NZX(T, k) /\ UndelM(T) = j + 1 /\ q \in UndelNow(T))
                          ~> (NZB(T, k) \/ (NZX(T, k) /\ UndelM(T) <= j))
    OBVIOUS
  <2>2. WF_tvars(Deliver(q))
    BY DEF TSpec, Fairness
  <2>3. QED
    BY <1>n, <2>2, ProgressDeliver
<1>2. (\E q \in Correct : NZX(T, k) /\ UndelM(T) = j + 1 /\ q \in UndelNow(T))
        ~> (NZB(T, k) \/ (NZX(T, k) /\ UndelM(T) <= j))
  BY <1>1, CommuteDeliver
<1>3. QED
  BY <1>2, BoxUndelWitness, PTL

\* At the time T, with the measure Work at k, the clock moves or the
\* measure Work becomes smaller. The proof is an induction on UndelM(T).
THEOREM LevelProgress ==
  ASSUME TSpec, []NoDecision, NEW T \in Nat, NEW k \in Nat
  PROVE  NZX(T, k) ~> NZB(T, k)
<1> DEFINE R(j) == (NZX(T, k) /\ UndelM(T) <= j) ~> NZB(T, k)
<1>1. R(0)
  <2>1. (NZX(T, k) /\ UndelM(T) = 0) ~> NZB(T, k)
    BY ProgressQuiet
  <2>2. QED
    BY <2>1, BoxUndelZero, PTL DEF R
<1>2. \A j \in Nat : R(j) => R(j + 1)
  <2>1. SUFFICES ASSUME NEW j \in Nat, R(j) PROVE R(j + 1)
    OBVIOUS
  <2>2. (NZX(T, k) /\ UndelM(T) = j + 1) ~> (NZB(T, k) \/ (NZX(T, k) /\ UndelM(T) <= j))
    BY ProgressUndel
  <2>3. QED
    BY <2>1, <2>2, BoxUndelSplit, PTL DEF R
<1>3. \A j \in Nat : R(j)
  <2> HIDE DEF R
  <2> QED
    BY <1>1, <1>2, NatInduction, IsaM("blast")
<1>4. (\E j \in Nat : NZX(T, k) /\ UndelM(T) <= j) ~> NZB(T, k)
  BY <1>3, CommuteUndelBound DEF R
<1>5. QED
  BY <1>4, BoxUndelExists, PTL

\* At the time T, the clock moves. The proof is an induction on a bound of
\* WorkM(T).
THEOREM ClockMoves ==
  ASSUME TSpec, []NoDecision, NEW T \in Nat
  PROVE  (now = T) ~> (now # T)
<1>0. []Core
  BY CNextBox
<1> DEFINE R(k) == (Core /\ now = T /\ WorkM(T) < k) ~> (now # T)
<1>1. R(0)
  BY BoxWorkZero, PTL DEF R
<1>2. \A k \in Nat : R(k) => R(k + 1)
  <2>1. SUFFICES ASSUME NEW k \in Nat, R(k) PROVE R(k + 1)
    OBVIOUS
  <2>2. NZX(T, k) ~> NZB(T, k)
    BY LevelProgress
  <2>3. QED
    BY <1>0, <2>1, <2>2, BoxWorkSplit, PTL DEF R
<1>3. \A k \in Nat : R(k)
  <2> HIDE DEF R
  <2> QED
    BY <1>1, <1>2, NatInduction, IsaM("blast")
<1>4. (\E k \in Nat : Core /\ now = T /\ WorkM(T) < k) ~> (now # T)
  BY <1>3, CommuteWorkBound DEF R
<1>5. QED
  BY <1>0, <1>4, BoxWorkExists, PTL

\* The clock passes each value T.
THEOREM ClockStep ==
  ASSUME TSpec, []NoDecision, NEW T \in Nat
  PROVE  (now = T) ~> (now > T)
<1>1. (now = T) ~> (now # T)
  BY ClockMoves
<1>2. []TermInv
  BY TermInvThm
<1>3. [][TNext]_tvars
  BY DEF TSpec
<1>4. QED
  BY <1>1, <1>2, <1>3, BoxNow, PTL

\* If the clock reaches T, it reaches T + 1.
THEOREM ClockNext ==
  ASSUME TSpec, []NoDecision, NEW T \in Nat
  PROVE  <>(now >= T) => <>(now >= T + 1)
<1>1. (now = T) ~> (now > T)
  BY ClockStep
<1>2. []TermInv
  BY TermInvThm
<1>3. QED
  BY <1>1, <1>2, BoxNow, PTL

\* Under []NoDecision, the clock reaches each value T. The bound variable
\* is T in each step: tlapm does not identify two temporal formulas that
\* differ in the name of a bound variable.
THEOREM ClockReaches ==
  ASSUME TSpec, []NoDecision
  PROVE  \A T \in Nat : <>(now >= T)
<1> DEFINE P(x) == <>(now >= x)
<1>1. []TermInv
  BY TermInvThm
<1>2. P(0)
  BY <1>1, BoxNowZero, PTL DEF P
<1>3. \A T \in Nat : P(T) => P(T + 1)
  BY ClockNext DEF P
<1>4. \A T \in Nat : P(T)
  <2> HIDE DEF P
  <2> QED
    BY <1>2, <1>3, NatInduction, IsaM("blast")
<1>5. QED
  BY <1>4 DEF P

THEOREM ClockProgress ==
  TSpec => \A T \in Nat : ([]NoDecision => <>(now >= T))
<1>1. TSpec /\ []NoDecision => \A T \in Nat : <>(now >= T)
  BY ClockReaches
<1>2. QED
  BY <1>1
=============================================================================
