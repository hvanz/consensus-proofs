------------------ MODULE FastTendermintAsyncProofs ------------------
(***************************************************************************)
(* SpecAsync => []Agreement.                                               *)
(*                                                                         *)
(* The inductive invariant is AsyncHelpers /\ EscapeInv, from              *)
(* FastTendermintAsyncInv. The proof has the structure of                  *)
(* FastTendermintProofs, and it uses the lemmas of that module.            *)
(*                                                                         *)
(* A step of NextAsync is one of two kinds:                                *)
(*                                                                         *)
(* 1. A step of Next that does not change pc. The step lemmas of           *)
(*    FastTendermintProofs, HelpersStep and EscapeStep, prove it.          *)
(*                                                                         *)
(* 2. A step of one of the four new actions: ProposeAsync,                 *)
(*    WaitForValidStep, QuorumAny and OnTimeoutPrecommitAt. This module    *)
(*    proves each one.                                                     *)
(*                                                                         *)
(* NO PROOF HERE UNFOLDS Messages, Proposals OR Precommits. tlapm build    *)
(* fd3988f cannot encode a set-builder with more than one bound variable.  *)
(***************************************************************************)
EXTENDS FastTendermintAsyncInv, FastTendermintProofs, FiniteSetTheorems, TLAPS

LEMMA AmongEq ==
  ASSUME NEW E, NEW r, NEW x
  PROVE  /\ SendersAmong(E, r, x) = SendersIn(E, r, x)
         /\ AnySendersAmong(E, r) = AnySendersIn(E, r)
         /\ SmallAmong(E, r, x) <=> SmallIn(E, r, x)
         /\ LargeAnyAmong(E, r) <=> LargeAnyIn(E, r)
  BY DEF SendersAmong, SendersIn, AnySendersAmong, AnySendersIn, SmallAmong, SmallIn,
         LargeAnyAmong, LargeAnyIn

LEMMA AnySendersMono ==
  ASSUME NEW S, NEW T, S \subseteq T, \A m \in T : m.sender \in Processes, NEW r
  PROVE  /\ AnySendersIn(S, r) \subseteq AnySendersIn(T, r)
         /\ LargeAnyIn(S, r) => LargeAnyIn(T, r)
<1>1. AnySendersIn(S, r) \subseteq AnySendersIn(T, r)
  BY DEF AnySendersIn
<1>2. /\ AnySendersIn(T, r) \in SUBSET Processes
      /\ AnySendersIn(S, r) \in SUBSET Processes
  BY <1>1, SendersInProcesses
<1>3. /\ Cardinality(AnySendersIn(S, r)) <= Cardinality(AnySendersIn(T, r))
      /\ Cardinality(AnySendersIn(S, r)) \in Nat
      /\ Cardinality(AnySendersIn(T, r)) \in Nat
  BY <1>1, <1>2, SubsetOfProcesses, FS_Subset
<1>4. QED
  BY <1>1, <1>3, ProcessesFacts DEF LargeAnyIn

LEMMA CanCommitInSubset ==
  ASSUME NEW S, NEW E, E \subseteq S, \A m \in S : m.sender \in Processes,
         NEW r, NEW v, CanCommit(S, r, v), LargeAnyIn(E, r)
  PROVE  SmallIn(E, r, v)
<1> DEFINE All == AnySendersIn(E, r)
           Yes == SendersIn(E, r, v)
           No  == { m.sender : m \in { mm \in E : /\ mm.type  = "PRECOMMIT"
                                                  /\ mm.round = r
                                                  /\ mm.value # v } }
<1>0. \A m \in E : m.sender \in Processes
  OBVIOUS
<1>1. All \in SUBSET Processes /\ Yes \in SUBSET Processes /\ No \in SUBSET Processes
  BY <1>0, SendersInProcesses
<1>2. All \subseteq Yes \cup No
  BY DEF AnySendersIn, SendersIn
<1>3. No \cap Correct \subseteq OtherVoters(S, r, v)
  BY DEF OtherVoters
<1>4. Cardinality(No \cap Correct) <= f
  <2>1. OtherVoters(S, r, v) \in SUBSET Correct
    BY DEF OtherVoters
  <2>2. Cardinality(No \cap Correct) <= Cardinality(OtherVoters(S, r, v))
    BY <1>3, <2>1, ProcessesFacts, FS_Subset
  <2>3. Cardinality(No \cap Correct) \in Nat /\ Cardinality(OtherVoters(S, r, v)) \in Nat
    BY <1>1, <2>1, SubsetOfProcesses DEF Correct
  <2>4. QED
    BY <2>2, <2>3, ProcessesFacts DEF CanCommit
<1>5. QED
  BY <1>1, <1>2, <1>4, SplitCount DEF LargeAnyIn, SmallIn

LEMMA NextAsyncCases ==
  ASSUME [NextAsync]_asyncVars
  PROVE  \/ [Next]_vars /\ pc' = pc
         \/ \E p \in Correct : ProposeAsync(p)
         \/ \E p \in Correct : WaitForValidStep(p)
         \/ \E p \in Correct, r \in Rounds : QuorumAny(p, r)
         \/ \E p \in Correct, r \in Rounds : OnTimeoutPrecommitAt(p, r)
<1>1. CASE UNCHANGED asyncVars
  BY <1>1 DEF asyncVars, vars
<1>2. CASE NextAsync
  BY <1>2 DEF NextAsync, Next
<1>3. QED
  BY <1>1, <1>2

LEMMA AsyncStepFacts ==
  ASSUME LocalTypeOK, SentSenders, CorrectPrecommitRound, [NextAsync]_asyncVars
  PROVE  StepGrows
<1>0. /\ round \in [Correct -> Nat]
      /\ valid \in [Correct -> [round : Rounds \cup {-1}, value : ValueUniverse(sent)]]
      /\ \A q \in Correct : valid[q].round \in Int
  BY DEF LocalTypeOK, Rounds
<1>1. CASE [Next]_vars /\ pc' = pc
  BY <1>1, StepFacts
<1>2. ASSUME NEW p \in Correct, ProposeAsync(p) PROVE StepGrows
  <2>1. sent \subseteq sent' /\ round' = round /\ valid' = valid
    BY <1>2 DEF ProposeAsync
  <2>2. QED
    BY <1>0, <2>1 DEF StepGrows, Rounds
<1>3. ASSUME NEW p \in Correct, WaitForValidStep(p) PROVE StepGrows
  <2>1. PICK r \in Rounds, v \in Values :
          /\ r > valid[p].round
          /\ valid' = [valid EXCEPT ![p] = [round |-> r, value |-> v]]
    BY <1>3 DEF WaitForValidStep
  <2>2. sent' = sent /\ round' = round
    BY <1>3 DEF WaitForValidStep
  <2>3. \A q \in Correct : valid'[q].round >= valid[q].round
    BY <1>0, <2>1 DEF Rounds
  <2>4. QED
    BY <1>0, <2>2, <2>3 DEF StepGrows, Rounds
<1>4. ASSUME NEW p \in Correct, NEW r \in Rounds, QuorumAny(p, r) PROVE StepGrows
  <2>1. sent' = sent /\ round' = round /\ valid' = valid
    BY <1>4 DEF QuorumAny
  <2>2. QED
    BY <1>0, <2>1 DEF StepGrows, Rounds
<1>5. ASSUME NEW p \in Correct, NEW r \in Rounds, OnTimeoutPrecommitAt(p, r) PROVE StepGrows
  <2>1. \/ round' = round
        \/ r >= round[p] /\ round' = [round EXCEPT ![p] = r + 1]
    BY <1>5 DEF OnTimeoutPrecommitAt
  <2>2. \/ valid' = valid
        \/ /\ r > valid[p].round
           /\ \E v \in Values : valid' = [valid EXCEPT ![p] = [round |-> r, value |-> v]]
    BY <1>5 DEF OnTimeoutPrecommitAt
  <2>3. sent' = sent
    BY <1>5 DEF OnTimeoutPrecommitAt
  <2>4. \A q \in Correct : round'[q] \in Rounds /\ round'[q] >= round[q]
    BY <1>0, <2>1 DEF Rounds
  <2>5. \A q \in Correct : valid'[q].round >= valid[q].round
    BY <1>0, <2>2 DEF Rounds
  <2>6. QED
    BY <1>0, <2>3, <2>4, <2>5 DEF StepGrows, Rounds
<1>6. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, NextAsyncCases

\* No proof uses this lemma now. It stays as a statement of a true fact.
LEMMA ValidMonotone ==
  ASSUME Helpers, [NextAsync]_asyncVars
  PROVE  \A q \in Correct : valid'[q].round >= valid[q].round
  BY AsyncStepFacts DEF Helpers, StepGrows

LEMMA PcStep ==
  ASSUME PcTypeOK, [NextAsync]_asyncVars
  PROVE  /\ PcTypeOK'
         /\ \A q \in Correct, r \in Rounds :
              pc'[q][r] # "off" => \/ pc[q][r] # "off"
                                   \/ pc[q][r] = "off" /\ QuorumAny(q, r)
<1>0. pc \in [Correct -> [Rounds -> PcStates]]
  BY DEF PcTypeOK
<1>1. CASE pc' = pc
  BY <1>0, <1>1 DEF PcTypeOK
<1>2. ASSUME NEW p \in Correct, NEW r0 \in Rounds, QuorumAny(p, r0)
      PROVE  /\ PcTypeOK'
             /\ \A q \in Correct, r \in Rounds :
                  pc'[q][r] # "off" => \/ pc[q][r] # "off"
                                       \/ pc[q][r] = "off" /\ QuorumAny(q, r)
  <2>1. pc[p][r0] = "off" /\ pc' = [pc EXCEPT ![p][r0] = "on"]
    BY <1>2 DEF QuorumAny
  <2>2. PcTypeOK'
    BY <1>0, <2>1 DEF PcTypeOK, PcStates
  <2>3. \A q \in Correct, r \in Rounds : ~(q = p /\ r = r0) => pc'[q][r] = pc[q][r]
    BY <1>0, <2>1
  <2>4. QED
    BY <1>2, <2>1, <2>2, <2>3
<1>3. ASSUME NEW p \in Correct, NEW r0 \in Rounds, OnTimeoutPrecommitAt(p, r0)
      PROVE  /\ PcTypeOK'
             /\ \A q \in Correct, r \in Rounds : pc'[q][r] # "off" => pc[q][r] # "off"
  <2>1. pc[p][r0] = "on" /\ pc' = [pc EXCEPT ![p][r0] = "done"]
    BY <1>3 DEF OnTimeoutPrecommitAt
  <2>2. PcTypeOK'
    BY <1>0, <2>1 DEF PcTypeOK, PcStates
  <2>3. \A q \in Correct, r \in Rounds : ~(q = p /\ r = r0) => pc'[q][r] = pc[q][r]
    BY <1>0, <2>1
  <2>4. QED
    BY <2>1, <2>2, <2>3
<1>4. \/ pc' = pc
      \/ \E p \in Correct, r0 \in Rounds : QuorumAny(p, r0)
      \/ \E p \in Correct, r0 \in Rounds : OnTimeoutPrecommitAt(p, r0)
  BY NextAsyncCases DEF ProposeAsync, WaitForValidStep
<1>5. QED
  BY <1>1, <1>2, <1>3, <1>4

\* The facts of one QuorumAny step. It only arms a timer.
LEMMA QuorumAnyFacts ==
  ASSUME SentSenders, NEW p \in Correct, NEW r \in Rounds, QuorumAny(p, r)
  PROVE  /\ round' = round /\ step' = step /\ decision' = decision /\ sent' = sent
         /\ valid' = valid
         /\ LargeAnyIn(sent, r)
<1>1. PICK E \in SUBSET { m \in sent : /\ m.type  = "PRECOMMIT"
                                       /\ m.round = r } :
        LargeAnyAmong(E, r)
  BY DEF QuorumAny
<1>2. E \subseteq sent /\ \A m \in sent : m.sender \in Processes
  BY DEF SentSenders
<1>3. LargeAnyIn(E, r)
  BY <1>1, AmongEq
<1>4. QED
  BY <1>2, <1>3, AnySendersMono DEF QuorumAny

\* The facts of one OnTimeoutPrecommitAt step that passes the test of L47.
\* The last conjunct is the counting fact of the proof: E holds
\* 2f + 1 precommits for each value that can commit in round r, so L49
\* fires or valid[p].round is already r or more.
LEMMA TimeoutAtFacts ==
  ASSUME LocalTypeOK, SentSenders, NEW p \in Correct, NEW r \in Rounds,
         OnTimeoutPrecommitAt(p, r), r >= round[p], decision[p] = nil
  PROVE  /\ round' = [round EXCEPT ![p] = r + 1]
         /\ step' = [step EXCEPT ![p] = "propose"]
         /\ decision' = decision /\ sent' = sent
         /\ \/ valid' = valid
            \/ \E w \in Values : /\ SmallIn(sent, r, w)
                                 /\ valid' = [valid EXCEPT ![p] = [round |-> r, value |-> w]]
         /\ \A v \in Values : CanCommit(sent, r, v) => valid'[p].round >= r
<1>1. PICK E \in SUBSET { m \in sent : /\ m.type  = "PRECOMMIT"
                                       /\ m.round = r } :
        /\ LargeAnyAmong(E, r)
        /\ IF /\ r > valid[p].round
              /\ \E v \in Values : SmallAmong(E, r, v)
           THEN \E v \in Values :
                  /\ SmallAmong(E, r, v)
                  /\ valid' = [valid EXCEPT ![p] = [round |-> r, value |-> v]]
           ELSE UNCHANGED valid
  BY DEF OnTimeoutPrecommitAt
<1>2. E \subseteq sent /\ \A m \in sent : m.sender \in Processes
  BY DEF SentSenders
<1>3. /\ round' = [round EXCEPT ![p] = r + 1]
      /\ step' = [step EXCEPT ![p] = "propose"]
      /\ decision' = decision /\ sent' = sent
  BY DEF OnTimeoutPrecommitAt
<1>4. LargeAnyIn(E, r)
  BY <1>1, AmongEq
<1>5. \A w : SmallAmong(E, r, w) => SmallIn(sent, r, w)
  BY <1>2, AmongEq, SendersMono
<1>6. \/ valid' = valid
      \/ \E w \in Values : /\ SmallIn(sent, r, w)
                           /\ valid' = [valid EXCEPT ![p] = [round |-> r, value |-> w]]
  BY <1>1, <1>5
<1>7. ASSUME NEW v \in Values, CanCommit(sent, r, v) PROVE valid'[p].round >= r
  <2>1. SmallAmong(E, r, v)
    BY <1>2, <1>4, <1>7, CanCommitInSubset, AmongEq
  <2>2. valid[p].round \in Int
    BY DEF LocalTypeOK, Rounds
  <2>3. CASE r > valid[p].round
    <3>1. PICK w \in Values : valid' = [valid EXCEPT ![p] = [round |-> r, value |-> w]]
      BY <1>1, <2>1, <2>3
    <3>2. QED
      BY <3>1 DEF LocalTypeOK, Rounds
  <2>4. CASE ~(r > valid[p].round)
    BY <1>1, <2>2, <2>4 DEF Rounds
  <2>5. QED
    BY <2>3, <2>4
<1>8. QED
  BY <1>3, <1>6, <1>7

LEMMA InitAsyncInv ==
  ASSUME InitAsync
  PROVE  AsyncHelpers /\ EscapeInv
<1>1. Helpers /\ EscapeInv
  BY InitHelpers, InitEscape DEF InitAsync
<1>2. PcTypeOK /\ ScheduledHasQuorum
  BY DEF InitAsync, PcTypeOK, PcStates, ScheduledHasQuorum
<1>3. QED
  BY <1>1, <1>2 DEF AsyncHelpers

\* ProposeAsync only adds a proposal to sent.
LEMMA ProposeAsyncHelpers ==
  ASSUME Helpers, NEW p \in Correct, ProposeAsync(p)
  PROVE  Helpers'
<1>0. /\ round \in [Correct -> Nat]
      /\ valid \in [Correct -> [round : Rounds \cup {-1}, value : ValueUniverse(sent)]]
  BY DEF Helpers, LocalTypeOK, Rounds
<1>1. PICK x : sent' = sent \cup {Proposal(p, round[p], x, valid[p].round)}
  BY DEF ProposeAsync
<1>2. round' = round /\ step' = step /\ valid' = valid /\ decision' = decision
  BY DEF ProposeAsync
<1>3. \A m \in sent' : m.type = "PRECOMMIT" => m \in sent
  BY <1>1, NewProposalFields
<1>4. SentSenders'
  BY <1>1, NewProposalFields DEF Helpers, SentSenders, Correct
<1>5. \A r, y :
        /\ SmallIn(sent, r, y) => SmallIn(sent', r, y)
        /\ LargeIn(sent, r, y) => LargeIn(sent', r, y)
  <2>1. sent \subseteq sent' /\ \A m \in sent' : m.sender \in Processes
    BY <1>1, <1>4 DEF SentSenders
  <2>2. QED
    BY <2>1, SendersMono
<1>6. LocalTypeOK'
  <2>1. ValueUniverse(sent) \subseteq ValueUniverse(sent')
    BY <1>1 DEF ValueUniverse
  <2>2. QED
    BY <1>0, <1>2, <2>1 DEF Helpers, LocalTypeOK
<1>7. CorrectPrecommitRound' /\ ProposeStepFresh' /\ VoteUnique'
  BY <1>2, <1>3 DEF Helpers, CorrectPrecommitRound, ProposeStepFresh, VoteUnique
<1>8. ValidHasQuorum' /\ DecisionHasQuorum'
  BY <1>2, <1>5 DEF Helpers, ValidHasQuorum, DecisionHasQuorum
<1>9. QED
  BY <1>4, <1>6, <1>7, <1>8 DEF Helpers

\* WaitForValidStep only sets valid[p] to a pair with a small quorum.
LEMMA ValidOnlyHelpers ==
  ASSUME Helpers, NEW p \in Correct, NEW r \in Rounds, NEW w \in Values, SmallIn(sent, r, w),
         valid' = [valid EXCEPT ![p] = [round |-> r, value |-> w]],
         round' = round, step' = step, decision' = decision, sent' = sent
  PROVE  Helpers'
<1>0. /\ valid \in [Correct -> [round : Rounds \cup {-1}, value : ValueUniverse(sent)]]
      /\ w \in ValueUniverse(sent)
  BY DEF Helpers, LocalTypeOK, ValueUniverse, PValues
<1>1. LocalTypeOK'
  BY <1>0 DEF Helpers, LocalTypeOK
<1>2. SentSenders' /\ CorrectPrecommitRound' /\ ProposeStepFresh' /\ VoteUnique'
  BY DEF Helpers, SentSenders, CorrectPrecommitRound, ProposeStepFresh, VoteUnique
<1>3. ValidHasQuorum'
  BY <1>0 DEF Helpers, ValidHasQuorum
<1>4. DecisionHasQuorum'
  BY DEF Helpers, DecisionHasQuorum
<1>5. QED
  BY <1>1, <1>2, <1>3, <1>4 DEF Helpers

\* The branch of OnTimeoutPrecommitAt that passes L47 moves p from round[p]
\* to r + 1. L49 may also set valid[p] to a pair with a small quorum.
LEMMA TimeoutAtHelpers ==
  ASSUME Helpers, NEW p \in Correct, NEW r \in Rounds, r >= round[p],
         round' = [round EXCEPT ![p] = r + 1], step' = [step EXCEPT ![p] = "propose"],
         \/ valid' = valid
         \/ \E w \in Values : /\ SmallIn(sent, r, w)
                              /\ valid' = [valid EXCEPT ![p] = [round |-> r, value |-> w]],
         decision' = decision, sent' = sent
  PROVE  Helpers'
<1>0. /\ round \in [Correct -> Nat]
      /\ step \in [Correct -> Steps]
      /\ valid \in [Correct -> [round : Rounds \cup {-1}, value : ValueUniverse(sent)]]
  BY DEF Helpers, LocalTypeOK, Rounds
<1>v. /\ valid' \in [Correct -> [round : Rounds \cup {-1}, value : ValueUniverse(sent)]]
      /\ \A q \in Correct : valid'[q].round # -1 => SmallIn(sent, valid'[q].round, valid'[q].value)
  <2>1. CASE valid' = valid
    BY <1>0, <2>1 DEF Helpers, ValidHasQuorum
  <2>2. CASE \E w \in Values : /\ SmallIn(sent, r, w)
                              /\ valid' = [valid EXCEPT ![p] = [round |-> r, value |-> w]]
    <3>1. PICK w \in Values : /\ SmallIn(sent, r, w)
                              /\ valid' = [valid EXCEPT ![p] = [round |-> r, value |-> w]]
      BY <2>2
    <3>2. w \in ValueUniverse(sent)
      BY DEF ValueUniverse, PValues
    <3>3. QED
      BY <1>0, <3>1, <3>2 DEF Helpers, ValidHasQuorum
  <2>3. QED
    BY <2>1, <2>2
<1>1. LocalTypeOK'
  BY <1>0, <1>v DEF Helpers, LocalTypeOK, Rounds, Steps
<1>2. SentSenders' /\ VoteUnique' /\ ValidHasQuorum' /\ DecisionHasQuorum'
  BY <1>v DEF Helpers, SentSenders, VoteUnique, ValidHasQuorum, DecisionHasQuorum
<1>3. CorrectPrecommitRound'
  <2>1. \A q \in Correct : round'[q] >= round[q]
    BY <1>0 DEF Rounds
  <2>2. QED
    BY <1>0, <2>1 DEF Helpers, CorrectPrecommitRound, Rounds
<1>4. ProposeStepFresh'
  <2>1. SUFFICES ASSUME NEW q \in Correct, step'[q] = "propose", NEW m \in sent',
                        m.type = "PRECOMMIT", m.sender = q, m.round = round'[q]
                 PROVE  FALSE
    BY DEF ProposeStepFresh
  <2>2. m \in sent
    OBVIOUS
  <2>3. CASE q = p
    <3>1. m.round <= round[p] /\ round'[p] = r + 1
      BY <2>1, <2>2, <2>3, <1>0 DEF Helpers, CorrectPrecommitRound
    <3>2. QED
      BY <2>1, <2>3, <3>1, <1>0 DEF Rounds
  <2>4. CASE q # p
    BY <2>1, <2>2, <2>4, <1>0 DEF Helpers, ProposeStepFresh
  <2>5. QED
    BY <2>3, <2>4
<1>5. QED
  BY <1>1, <1>2, <1>3, <1>4 DEF Helpers

LEMMA AsyncHelpersStep ==
  ASSUME AsyncHelpers, [NextAsync]_asyncVars
  PROVE  AsyncHelpers'
<1>0. /\ Helpers /\ ScheduledHasQuorum /\ PcTypeOK
      /\ LocalTypeOK /\ SentSenders /\ CorrectPrecommitRound
  BY DEF AsyncHelpers, Helpers
<1>1. StepGrows
  BY <1>0, AsyncStepFacts
<1>2. Helpers'
  <2>1. CASE [Next]_vars /\ pc' = pc
    BY <1>0, <2>1, HelpersStep
  <2>2. ASSUME NEW p \in Correct, ProposeAsync(p) PROVE Helpers'
    BY <1>0, <2>2, ProposeAsyncHelpers
  <2>3. ASSUME NEW p \in Correct, WaitForValidStep(p) PROVE Helpers'
    <3>1. PICK r \in Rounds, w \in Values :
            /\ SmallQuorum(r, w)
            /\ valid' = [valid EXCEPT ![p] = [round |-> r, value |-> w]]
      BY <2>3 DEF WaitForValidStep
    <3>2. round' = round /\ step' = step /\ decision' = decision /\ sent' = sent
      BY <2>3 DEF WaitForValidStep
    <3>3. QED
      BY <1>0, <3>1, <3>2, QuorumEq, ValidOnlyHelpers
  <2>4. ASSUME NEW p \in Correct, NEW r \in Rounds, QuorumAny(p, r) PROVE Helpers'
    <3>1. /\ round' = round /\ step' = step /\ decision' = decision /\ sent' = sent
          /\ valid' = valid
      BY <1>0, <2>4, QuorumAnyFacts
    <3>2. QED
      BY <1>0, <3>1 DEF Helpers, LocalTypeOK, SentSenders, CorrectPrecommitRound,
                         ProposeStepFresh, VoteUnique, ValidHasQuorum, DecisionHasQuorum
  <2>5. ASSUME NEW p \in Correct, NEW r \in Rounds, OnTimeoutPrecommitAt(p, r) PROVE Helpers'
    <3>1. CASE r >= round[p] /\ decision[p] = nil
      <4>1. /\ round' = [round EXCEPT ![p] = r + 1]
            /\ step' = [step EXCEPT ![p] = "propose"]
            /\ decision' = decision /\ sent' = sent
            /\ \/ valid' = valid
               \/ \E w \in Values : /\ SmallIn(sent, r, w)
                                    /\ valid' = [valid EXCEPT ![p] = [round |-> r, value |-> w]]
        BY <1>0, <2>5, <3>1, TimeoutAtFacts
      <4>2. QED
        BY <1>0, <3>1, <4>1, TimeoutAtHelpers
    <3>2. CASE ~(r >= round[p] /\ decision[p] = nil)
      <4>1. round' = round /\ step' = step /\ valid' = valid /\ decision' = decision /\ sent' = sent
        BY <2>5, <3>2 DEF OnTimeoutPrecommitAt
      <4>2. QED
        BY <1>0, <4>1 DEF Helpers, LocalTypeOK, SentSenders, CorrectPrecommitRound,
                           ProposeStepFresh, VoteUnique, ValidHasQuorum, DecisionHasQuorum
    <3>3. QED
      BY <3>1, <3>2
  <2>6. QED
    BY <2>1, <2>2, <2>3, <2>4, <2>5, NextAsyncCases
<1>3. PcTypeOK' /\ \A q \in Correct, r \in Rounds :
        pc'[q][r] # "off" => \/ pc[q][r] # "off"
                             \/ pc[q][r] = "off" /\ QuorumAny(q, r)
  BY <1>0, PcStep
<1>4. \A m \in sent' : m.sender \in Processes
  BY <1>2 DEF Helpers, SentSenders
<1>5. ScheduledHasQuorum'
  <2>1. SUFFICES ASSUME NEW q \in Correct, NEW r \in Rounds, pc'[q][r] # "off"
                 PROVE  LargeAnyIn(sent', r)
    BY DEF ScheduledHasQuorum
  <2>2. CASE pc[q][r] # "off"
    <3>1. LargeAnyIn(sent, r)
      BY <1>0, <2>1, <2>2 DEF ScheduledHasQuorum
    <3>2. QED
      BY <1>1, <1>4, <3>1, AnySendersMono DEF StepGrows
  <2>3. CASE QuorumAny(q, r)
    BY <1>0, <2>3, QuorumAnyFacts
  <2>4. QED
    BY <1>3, <2>1, <2>2, <2>3
<1>6. QED
  BY <1>2, <1>3, <1>5 DEF AsyncHelpers

\* The four new actions. The frame is the frame of EscapeStep. Only
\* OnTimeoutPrecommitAt changes a round. It uses TimeoutAtFacts where
\* EscapeStep uses L48 of Spec, and ScheduledHasQuorum where EscapeStep
\* uses the quorum of the same step.
LEMMA AsyncEscapeNew ==
  ASSUME AsyncHelpers, AsyncHelpers', EscapeInv, [NextAsync]_asyncVars,
         \/ \E p \in Correct : ProposeAsync(p)
         \/ \E p \in Correct : WaitForValidStep(p)
         \/ \E p \in Correct, r0 \in Rounds : QuorumAny(p, r0)
         \/ \E p \in Correct, r0 \in Rounds : OnTimeoutPrecommitAt(p, r0)
  PROVE  EscapeInv'
<1> SUFFICES ASSUME NEW r \in Rounds, NEW v \in Values, CanCommit(sent', r, v)
             PROVE  \/ Tainted(sent', round', valid', r, v) = {}
                    \/ Cardinality(Tainted(sent', round', valid', r, v) \cup Below(round', r)) <= f
  BY DEF EscapeInv, EscapeBound
<1> DEFINE T  == Tainted(sent, round, valid, r, v)
           B  == Below(round, r)
           T2 == Tainted(sent', round', valid', r, v)
           B2 == Below(round', r)
<1>0. /\ r \in Nat
      /\ round \in [Correct -> Nat]
      /\ round' \in [Correct -> Nat]
      /\ valid \in [Correct -> [round : Rounds \cup {-1}, value : ValueUniverse(sent)]]
      /\ \A q \in Correct : valid[q].round \in Int /\ valid'[q].round \in Int
      /\ Helpers /\ Helpers' /\ ScheduledHasQuorum
  BY DEF AsyncHelpers, Helpers, LocalTypeOK, Rounds
<1>g. StepGrows
  BY <1>0, AsyncStepFacts DEF Helpers
<1>1. CanCommit(sent, r, v)
  <2>1. sent \subseteq sent' /\ \A m \in sent' : m.sender \in Processes
    BY <1>0, <1>g DEF Helpers, SentSenders, StepGrows
  <2>2. QED
    BY <2>1, SendersMono
<1>2. T = {} \/ Cardinality(T \cup B) <= f
  BY <1>1 DEF EscapeInv, EscapeBound
<1>3. B2 \subseteq B
  BY <1>0, <1>g DEF Below, StepGrows
<1>4. /\ T \in SUBSET Correct /\ B \in SUBSET Correct
      /\ T2 \in SUBSET Correct /\ B2 \in SUBSET Correct
  BY DEF Tainted, Escaped, OtherAbove, Below
\* A process that keeps its round cannot enter Escaped, because its valid
\* round does not decrease.
<1>5. \A q \in Correct : round'[q] = round[q] /\ q \in Escaped(round', valid', r) =>
        q \in Escaped(round, valid, r)
  BY <1>0, <1>g DEF StepGrows, Escaped
<1>6. \/ T2 \subseteq T
      \/ \E p \in Correct : T2 \subseteq T \cup {p} /\ p \in B /\ Cardinality(B) <= f
  <2>1. ASSUME NEW p \in Correct, ProposeAsync(p) PROVE T2 \subseteq T
    <3>1. PICK x : sent' = sent \cup {Proposal(p, round[p], x, valid[p].round)}
      BY <2>1 DEF ProposeAsync
    <3>2. round' = round
      BY <2>1 DEF ProposeAsync
    <3>3. OtherAbove(sent', r, v) \subseteq OtherAbove(sent, r, v)
      BY <3>1, NewProposalFields DEF OtherAbove
    <3>4. Escaped(round', valid', r) \subseteq Escaped(round, valid, r)
      BY <3>2, <1>5 DEF Escaped
    <3>5. QED
      BY <3>3, <3>4 DEF Tainted
  <2>2. ASSUME NEW p \in Correct, WaitForValidStep(p) PROVE T2 \subseteq T
    <3>1. round' = round /\ sent' = sent
      BY <2>2 DEF WaitForValidStep
    <3>2. Escaped(round', valid', r) \subseteq Escaped(round, valid, r)
      BY <3>1, <1>5 DEF Escaped
    <3>3. QED
      BY <3>1, <3>2 DEF Tainted
  <2>3. ASSUME NEW p \in Correct, NEW r0 \in Rounds, QuorumAny(p, r0) PROVE T2 \subseteq T
    <3>1. round' = round /\ sent' = sent
      BY <2>3 DEF QuorumAny
    <3>2. Escaped(round', valid', r) \subseteq Escaped(round, valid, r)
      BY <3>1, <1>5 DEF Escaped
    <3>3. QED
      BY <3>1, <3>2 DEF Tainted
  <2>4. ASSUME NEW p \in Correct, NEW r0 \in Rounds, OnTimeoutPrecommitAt(p, r0)
        PROVE  \/ T2 \subseteq T
               \/ T2 \subseteq T \cup {p} /\ p \in B /\ Cardinality(B) <= f
    <3>1. pc[p][r0] = "on" /\ sent' = sent
      BY <2>4 DEF OnTimeoutPrecommitAt
    <3>2. OtherAbove(sent', r, v) = OtherAbove(sent, r, v)
      BY <3>1
    <3>3. CASE ~(r0 >= round[p] /\ decision[p] = nil)
      <4>1. round' = round /\ valid' = valid
        BY <2>4, <3>3 DEF OnTimeoutPrecommitAt
      <4>2. QED
        BY <3>1, <4>1 DEF Tainted
    <3>4. CASE r0 >= round[p] /\ decision[p] = nil
      <4>0. \A w \in Values : CanCommit(sent, r0, w) => valid'[p].round >= r0
        BY <1>0, <2>4, <3>4, TimeoutAtFacts DEF Helpers
      <4>1. r0 >= round[p] /\ round' = [round EXCEPT ![p] = r0 + 1]
        BY <1>0, <2>4, <3>4, TimeoutAtFacts DEF Helpers
      <4>2. /\ round'[p] = r0 + 1
            /\ \A q \in Correct \ {p} : round'[q] = round[q]
        BY <4>1, <1>0
      <4>3. \A q \in Correct \ {p} :
              q \in Escaped(round', valid', r) => q \in Escaped(round, valid, r)
        BY <4>2, <1>5
      <4>4. CASE round[p] > r \/ r0 + 1 <= r
        <5>1. p \in Escaped(round', valid', r) => p \in Escaped(round, valid, r)
          <6>1. CASE round[p] > r
            BY <6>1, <1>0, <1>g DEF StepGrows, Escaped
          <6>2. CASE r0 + 1 <= r
            BY <6>2, <4>2, <1>0 DEF Escaped, Rounds
          <6>3. QED
            BY <4>4, <6>1, <6>2
        <5>2. QED
          BY <3>2, <4>3, <5>1 DEF Tainted, Escaped
      \* p stood in round r and leaves it through its timer of round r. L49
      \* gives it a valid round of r or more, by TimeoutAtFacts.
      <4>5. CASE round[p] <= r /\ r0 = r
        <5>1. valid'[p].round >= r
          BY <1>1, <4>0, <4>5
        <5>2. p \notin Escaped(round', valid', r)
          BY <5>1, <1>0 DEF Escaped
        <5>3. QED
          BY <3>2, <4>3, <5>2 DEF Tainted, Escaped
      \* p skips round r. The quorum of round r0, which ScheduledHasQuorum
      \* keeps, leaves at most f correct processes at or below r.
      <4>6. CASE round[p] <= r /\ r0 > r
        <5>1. LargeAnyIn(sent, r0)
          BY <1>0, <3>1 DEF ScheduledHasQuorum
        <5>2. Cardinality(B) <= f
          BY <1>0, <5>1, <4>6, SkipBelowBound DEF Helpers
        <5>3. p \in B
          BY <4>6 DEF Below
        <5>4. T2 \subseteq T \cup {p}
          BY <3>2, <4>3 DEF Tainted, Escaped
        <5>5. QED
          BY <5>2, <5>3, <5>4
      <4>7. QED
        BY <4>1, <4>4, <4>5, <4>6, <1>0 DEF Rounds
    <3>5. QED
      BY <3>3, <3>4
  <2>5. QED
    BY <2>1, <2>2, <2>3, <2>4
<1>7. CASE T2 \subseteq T
  BY <1>2, <1>3, <1>4, <1>7, FrameMono
<1>8. CASE \E p \in Correct : T2 \subseteq T \cup {p} /\ p \in B /\ Cardinality(B) <= f
  <2>1. PICK p \in Correct : T2 \subseteq T \cup {p} /\ p \in B /\ Cardinality(B) <= f
    BY <1>8
  <2>2. QED
    BY <1>2, <1>3, <1>4, <2>1, FrameSkip
<1>9. QED
  BY <1>6, <1>7, <1>8

LEMMA AsyncEscapeStep ==
  ASSUME AsyncHelpers, AsyncHelpers', EscapeInv, [NextAsync]_asyncVars
  PROVE  EscapeInv'
<1>1. CASE [Next]_vars /\ pc' = pc
  BY <1>1, EscapeStep DEF AsyncHelpers
<1>2. QED
  BY <1>1, AsyncEscapeNew, NextAsyncCases

THEOREM AsyncInvThm == SpecAsync => [](AsyncHelpers /\ EscapeInv)
<1>1. InitAsync => AsyncHelpers /\ EscapeInv
  BY InitAsyncInv
<1>2. AsyncHelpers /\ EscapeInv /\ [NextAsync]_asyncVars => (AsyncHelpers /\ EscapeInv)'
  BY AsyncHelpersStep, AsyncEscapeStep
<1>3. QED
  BY <1>1, <1>2, PTL DEF SpecAsync

THEOREM AsyncAgreementThm == SpecAsync => []Agreement
<1>1. AsyncHelpers /\ EscapeInv => Agreement
  BY AgreementFromInv DEF AsyncHelpers
<1>2. QED
  BY <1>1, AsyncInvThm, PTL
=============================================================================
