---------------------- MODULE SimplexPartialSyncLivenessBase ----------------------
(***************************************************************************)
(* The facts that the proofs of the time bounds share (design, Section     *)
(* 5.2). The invariants of the time bounds have the form "if T < now, then *)
(* C holds". Each one is proved by induction on the run, in the same way.  *)
(* Let a step end in a state with T < now'. If T < now, the invariant      *)
(* holds before the step, and C does not stop to hold. If not, T = now,    *)
(* the step is Tick, and the guard of Tick gives C. A Tick step changes    *)
(* only the clock, so the facts of the state before the step hold in the   *)
(* state after the step.                                                   *)
(*                                                                         *)
(* This module has the facts about the operator Max, about one step, about *)
(* a state where Tick is enabled, and about notarized chains in a view.    *)
(***************************************************************************)
EXTENDS SimplexPartialSyncLivenessInv

(***************************************************************************)
(* The operator Max                                                        *)
(***************************************************************************)

LEMMA MaxFacts ==
  ASSUME NEW a \in Nat, NEW b \in Nat
  PROVE  /\ Max(a, b) \in Nat
         /\ a <= Max(a, b)
         /\ b <= Max(a, b)
         /\ \/ Max(a, b) = a
            \/ Max(a, b) = b
BY DEF Max

LEMMA MaxMono ==
  ASSUME NEW a \in Nat, NEW b \in Nat, NEW c \in Nat, NEW d \in Nat, a <= c, b <= d
  PROVE  Max(a, b) <= Max(c, d)
BY DEF Max

\* The maximum is the second argument if the first argument is not larger.
LEMMA MaxRight ==
  ASSUME NEW a \in Nat, NEW b \in Nat, a <= b
  PROVE  Max(a, b) = b
BY DEF Max

(***************************************************************************)
(* Entry times and steps                                                   *)
(***************************************************************************)

\* Each process entered iteration 1 at time 0.
EntryOne == \A p \in Processes : 1 \in DOMAIN enteredAt[p] /\ enteredAt[p][1] = 0

THEOREM EntryOneInv == PSSpec => []EntryOne
<1>1. PSInit => EntryOne
  BY DEF PSInit, EntryOne
<1>2. ASSUME LiveInv, EntryOne, [PSNext]_psVars PROVE EntryOne'
  <2>1. TypeOK /\ TimeInv
    BY <1>2 DEF LiveInv, LiveAsyncInv
  <2>2. QED
    BY <1>2, <2>1, PSStepFacts DEF EntryOne
<1>3. QED
  BY <1>1, <1>2, LiveInvariant, PTL DEF PSSpec

\* All invariants that the proofs of the time bounds use.
CoreInv == LiveInv /\ EntryOne

THEOREM CoreInvariant == PSSpec => []CoreInv
BY LiveInvariant, EntryOneInv, PTL DEF CoreInv

\* The facts about the numbers of TimeInv, in the form that the proofs of
\* arithmetic need: each term is a number. The entry times of p are defined
\* for the iterations 1, ..., iteration[p].
LEMMA EntryFacts ==
  ASSUME TypeOK, TimeInv, NEW p \in Processes
  PROVE  /\ now \in Nat
         /\ iteration[p] \in Nat
         /\ DOMAIN enteredAt[p] = 1..iteration[p]
         /\ \A h \in DOMAIN enteredAt[p] : enteredAt[p][h] \in Nat /\ enteredAt[p][h] <= now
         /\ \A h, h2 \in DOMAIN enteredAt[p] : h <= h2 => enteredAt[p][h] <= enteredAt[p][h2]
         /\ timerExpiry[p] \in Nat
         /\ timerExpiry[p] = enteredAt[p][iteration[p]] + 3 * TimerDelta
         /\ timerFired[p] => timerExpiry[p] <= now
         /\ \A m \in sent : sentTime[m] \in Nat /\ sentTime[m] <= now
<1>1. enteredAt[p] \in [1..iteration[p] -> Nat]
  BY DEF TimeInv
<1>2. QED
  BY <1>1 DEF TypeOK, TimeInv

\* The two shapes of a step: the clock does not change, or the step is Tick.
\* In the second case, only the clock changes.
LEMMA StepOrTick ==
  ASSUME TypeOK, TimeInv, [PSNext]_psVars
  PROVE  \/ now' = now
         \/ /\ now' = now + 1
            /\ TickGuard
            /\ iteration' = iteration
            /\ timerFired' = timerFired
            /\ checkedProposal' = checkedProposal
            /\ pending' = pending
            /\ view' = view
            /\ sent' = sent
            /\ sentTime' = sentTime
            /\ timerExpiry' = timerExpiry
            /\ enteredAt' = enteredAt
BY PSStepFacts DEF asyncVars

\* An entry time of the state before the step is an entry time of the state
\* after the step.
LEMMA EnteredPersists ==
  ASSUME TypeOK, TimeInv, [PSNext]_psVars,
         NEW p \in Processes, NEW h, NEW t, EnteredBy(p, h, t)
  PROVE  EnteredBy(p, h, t)'
BY PSStepFacts DEF EnteredBy

\* A new entry time is the clock before the step.
LEMMA EnteredNew ==
  ASSUME TypeOK, TimeInv, [PSNext]_psVars,
         NEW p \in Processes, NEW h, NEW t, EnteredBy(p, h, t)'
  PROVE  EnteredBy(p, h, t) \/ now <= t
<1>1. CASE h \in DOMAIN enteredAt[p]
  BY <1>1, PSStepFacts DEF EnteredBy
<1>2. CASE h \notin DOMAIN enteredAt[p]
  BY <1>2, PSStepFacts DEF EnteredBy
<1>3. QED
  BY <1>1, <1>2

(***************************************************************************)
(* A state where Tick is enabled                                           *)
(***************************************************************************)

\* If the guard of Tick holds, a message of the pool that was sent by the
\* time s is in the view of each honest process, when max(GST, s + Delta) <= now.
LEMMA DeliveredBy ==
  ASSUME TimeInv, TickGuard, NEW m \in sent, NEW q \in Honest, NEW s \in Nat,
         sentTime[m] <= s, Max(GST, s + Delta) <= now
  PROVE  m \in view[q]
<1>1. sentTime[m] \in Nat /\ now \in Nat
  BY DEF TimeInv
<1>2. m \notin view[q] => now < Max(GST, sentTime[m] + Delta)
  BY DEF TickGuard, Deadline
<1>3. ~(now < Max(GST, sentTime[m] + Delta))
  BY <1>1, TimingAssumption DEF Max
<1>4. QED
  BY <1>2, <1>3

\* If the guard of Tick holds, no honest process can do a step of Section 2.6
\* of the design. So a notarized chain in the view of an honest process is not
\* longer than its iteration.
LEMMA NoStepIteration ==
  ASSUME TypeOK, \A p \in Honest : ~CanStep(p),
         NEW q \in Honest, NEW c \in Seq(Block), NotarizedChain(view[q], c)
  PROVE  Len(c) <= iteration[q]
<1>1. iteration[q] \in Nat /\ Len(c) \in Nat
  BY LenProperties DEF TypeOK, Honest
<1>2. SUFFICES ASSUME iteration[q] < Len(c) PROVE FALSE
  BY <1>1
<1>3. /\ Take(c, iteration[q] + 1) \in Seq(Block)
      /\ Len(Take(c, iteration[q] + 1)) = iteration[q] + 1
      /\ NotarizedChain(view[q], Take(c, iteration[q] + 1))
  BY <1>1, <1>2, NotarizedChainTake
<1>4. NextIterationGuard(q, Take(c, iteration[q] + 1), Take(c, iteration[q] + 1))
  BY <1>3 DEF NextIterationGuard
<1>5. CanStep(q)
  BY <1>3, <1>4 DEF CanStep, NextIterationChains, Chain
<1>6. QED
  BY <1>5

(***************************************************************************)
(* Notarizations and notarized chains in a view                            *)
(***************************************************************************)

\* A vote of each honest process is a notarization.
LEMMA HonestVotesNotarize ==
  ASSUME NEW M, NEW h, NEW b, \A r \in Honest : VoteMsg(MkVote(r, h, b)) \in M
  PROVE  HasNotarization(M, h, b)
<1>1. Honest \in SUBSET Processes
  BY DEF Honest
<1>2. QED
  BY <1>1, HonestIsQuorum DEF HasNotarization

\* A forwarded chain of the pool that a view holds is a notarized chain in
\* the view.
LEMMA ForwardedChain ==
  ASSUME NotarizedSent, ViewClosed, NEW q \in Processes, NEW m \in sent,
         m.type = "notarized", m \in view[q]
  PROVE  /\ m.chain \in Seq(Block)
         /\ NotarizedChain(view[q], m.chain)
<1>1. m.chain \in Seq(Block) /\ IsBlockchain(m.chain)
  BY DEF NotarizedSent
<1>2. \A i \in 1..(Len(m.chain) - 1) : HasNotarizationIn(m.votes, i, At(m.chain, i))
  BY DEF NotarizedSent
<1>3. \A v \in m.votes : VoteMsg(v) \in view[q]
  BY DEF ViewClosed, Inner
<1>4. QED
  BY <1>1, <1>2, <1>3, NotarizedChainOfVotes

\* A proposal of the pool that a view holds, with a notarization in the view
\* for its last block, gives a notarized chain in the view.
LEMMA ProposalChain ==
  ASSUME ProposalInv, ViewClosed, NEW q \in Processes, NEW m \in sent,
         m.type = "propose", m \in view[q],
         HasNotarization(view[q], m.h, LastD(m.chain))
  PROVE  /\ m.chain \in Seq(Block)
         /\ NotarizedChain(view[q], m.chain)
<1>1. /\ m.h \in Nat
      /\ m.chain \in Seq(Block)
      /\ ProposalPasses(m.h, m.chain, m.votes)
  BY DEF ProposalInv
<1>2. \A v \in m.votes : VoteMsg(v) \in view[q]
  BY DEF ViewClosed, Inner
<1>3. QED
  BY <1>1, <1>2, NotarizedChainOfProposal

=============================================================================
\* Modification History
\* Created Dec 18 2026 by hvanz (Hernán Vanzetto)
