--------------------- MODULE FastTendermintProofs ---------------------
(***************************************************************************)
(* Spec => []Agreement, for Algorithm 1 in FastTendermint.                 *)
(*                                                                         *)
(* The inductive invariant is Helpers /\ EscapeInv, from                   *)
(* FastTendermintInv. README.md gives the outline of the proof.            *)
(*                                                                         *)
(* NO PROOF HERE UNFOLDS Messages, Proposals OR Precommits. tlapm build    *)
(* fd3988f cannot encode a set-builder with more than one bound variable.  *)
(***************************************************************************)
EXTENDS FastTendermintInv, FastTendermintCounting, FiniteSetTheorems, TLAPS

\* The quorum predicates of the specification are the ...In forms over sent.
LEMMA QuorumEq ==
  ASSUME NEW r, NEW x
  PROVE  /\ PrecommitSenders(r, x) = SendersIn(sent, r, x)
         /\ AnyPrecommitSenders(r) = AnySendersIn(sent, r)
         /\ SmallQuorum(r, x) <=> SmallIn(sent, r, x)
         /\ LargeQuorum(r, x) <=> LargeIn(sent, r, x)
         /\ LargeAnyQuorum(r) <=> LargeAnyIn(sent, r)
  BY DEF PrecommitSenders, AnyPrecommitSenders, SendersIn, AnySendersIn,
         SmallQuorum, LargeQuorum, LargeAnyQuorum, SmallIn, LargeIn, LargeAnyIn

\* Every sender set over S is a set of processes when S has only process senders.
LEMMA SendersInProcesses ==
  ASSUME NEW S, \A m \in S : m.sender \in Processes, NEW r, NEW x
  PROVE  /\ SendersIn(S, r, x) \in SUBSET Processes
         /\ AnySendersIn(S, r) \in SUBSET Processes
  BY DEF SendersIn, AnySendersIn

LEMMA SendersMono ==
  ASSUME NEW S, NEW T, S \subseteq T, \A m \in T : m.sender \in Processes,
         NEW r, NEW x
  PROVE  /\ SendersIn(S, r, x) \subseteq SendersIn(T, r, x)
         /\ SmallIn(S, r, x) => SmallIn(T, r, x)
         /\ LargeIn(S, r, x) => LargeIn(T, r, x)
         /\ OtherVoters(S, r, x) \subseteq OtherVoters(T, r, x)
         /\ CanCommit(T, r, x) => CanCommit(S, r, x)
         /\ OtherAbove(S, r, x) \subseteq OtherAbove(T, r, x)
<1>1. SendersIn(S, r, x) \subseteq SendersIn(T, r, x)
  BY DEF SendersIn
<1>2. /\ SendersIn(T, r, x) \in SUBSET Processes
      /\ SendersIn(S, r, x) \in SUBSET Processes
  BY <1>1, SendersInProcesses
<1>3. Cardinality(SendersIn(S, r, x)) <= Cardinality(SendersIn(T, r, x))
  BY <1>1, <1>2, SubsetOfProcesses, FS_Subset
<1>4. OtherVoters(S, r, x) \subseteq OtherVoters(T, r, x)
  BY DEF OtherVoters
<1>5. Cardinality(OtherVoters(S, r, x)) <= Cardinality(OtherVoters(T, r, x))
  <2>1. OtherVoters(T, r, x) \in SUBSET Correct
    BY DEF OtherVoters
  <2>2. QED
    BY <1>4, <2>1, ProcessesFacts, FS_Subset
<1>6. OtherAbove(S, r, x) \subseteq OtherAbove(T, r, x)
  BY DEF OtherAbove
<1>7. /\ Cardinality(SendersIn(S, r, x)) \in Nat
      /\ Cardinality(SendersIn(T, r, x)) \in Nat
      /\ Cardinality(OtherVoters(S, r, x)) \in Nat
      /\ Cardinality(OtherVoters(T, r, x)) \in Nat
  <2>1. /\ OtherVoters(S, r, x) \in SUBSET Processes
        /\ OtherVoters(T, r, x) \in SUBSET Processes
    BY DEF OtherVoters, Correct
  <2>2. QED
    BY <1>2, <2>1, SubsetOfProcesses
<1>8. QED
  BY <1>1, <1>3, <1>4, <1>5, <1>6, <1>7, ProcessesFacts DEF SmallIn, LargeIn, CanCommit

LEMMA NewPrecommitFields ==
  ASSUME NEW p, NEW r, NEW x
  PROVE  /\ Precommit(p, r, x).type = "PRECOMMIT"
         /\ Precommit(p, r, x).sender = p
         /\ Precommit(p, r, x).round = r
         /\ Precommit(p, r, x).value = x
  BY DEF Precommit

LEMMA NewProposalFields ==
  ASSUME NEW p, NEW r, NEW x, NEW vr
  PROVE  /\ Proposal(p, r, x, vr).type = "PROPOSAL"
         /\ Proposal(p, r, x, vr).sender = p
  BY DEF Proposal

\* A small quorum in round r has a correct sender, and a correct precommit
\* has a round in Rounds. So r is in Rounds. ReProposal needs this for the
\* vr of a proposal that a faulty process sent, whose type is not known.
LEMMA SmallQuorumRound ==
  ASSUME SentSenders, CorrectPrecommitRound, NEW r, NEW x, SmallIn(sent, r, x)
  PROVE  r \in Rounds
<1>1. SendersIn(sent, r, x) \in SUBSET Processes
  BY SendersInProcesses DEF SentSenders
<1>2. Cardinality(SendersIn(sent, r, x) \cap Correct) >= f + 1
  BY <1>1, SmallHasCorrect DEF SmallIn
<1>3. SendersIn(sent, r, x) \cap Correct # {}
  <2>1. IsFiniteSet(SendersIn(sent, r, x) \cap Correct)
    BY <1>1, SubsetOfProcesses
  <2>2. QED
    BY <1>2, <2>1, ProcessesFacts, FS_EmptySet
<1>4. PICK q \in SendersIn(sent, r, x) \cap Correct : TRUE
  BY <1>3
<1>5. PICK m \in sent : /\ m.type = "PRECOMMIT" /\ m.round = r
                        /\ m.value = x /\ m.sender = q
  BY <1>4 DEF SendersIn
<1>6. QED
  BY <1>4, <1>5 DEF CorrectPrecommitRound

\* What every step of Next only increases.
StepGrows ==
  /\ sent \subseteq sent'
  /\ \A q \in Correct : round'[q] \in Rounds /\ round'[q] >= round[q]
  /\ \A q \in Correct : valid'[q].round >= valid[q].round

LEMMA StepFacts ==
  ASSUME LocalTypeOK, SentSenders, CorrectPrecommitRound, [Next]_vars
  PROVE  StepGrows
<1>0. /\ round \in [Correct -> Nat]
      /\ valid \in [Correct -> [round : Rounds \cup {-1}, value : ValueUniverse(sent)]]
      /\ \A q \in Correct : valid[q].round \in Int
  BY DEF LocalTypeOK, Rounds
<1>1. CASE UNCHANGED vars
  BY <1>0, <1>1 DEF vars, StepGrows, Rounds
<1>2. ASSUME NEW p \in Correct, Propose(p) PROVE StepGrows
  <2>1. PICK vp \in ValidType :
          /\ vp = valid[p] \/ vp.round > valid[p].round
          /\ \E v : sent' = sent \cup {Proposal(p, round[p], v, vp.round)}
          /\ valid' = [valid EXCEPT ![p] = vp]
    BY <1>2 DEF Propose, WaitForValidResult
  <2>2. round' = round
    BY <1>2 DEF Propose
  <2>3. vp.round \in Int
    BY <2>1 DEF ValidType, Rounds
  <2>4. \A q \in Correct : valid'[q].round >= valid[q].round
    BY <1>0, <2>1, <2>3
  <2>5. QED
    BY <1>0, <2>1, <2>2, <2>4 DEF StepGrows, Rounds
<1>3. ASSUME NEW p \in Correct, FreshProposal(p) PROVE StepGrows
  <2>1. sent \subseteq sent' /\ round' = round /\ valid' = valid
    BY <1>3 DEF FreshProposal
  <2>2. QED
    BY <1>0, <2>1 DEF StepGrows, Rounds
<1>4. ASSUME NEW p \in Correct, ReProposal(p) PROVE StepGrows
  <2>1. PICK m \in sent :
          /\ SmallQuorum(m.vr, m.value)
          /\ \/ valid' = valid
             \/ /\ valid[p].round <= m.vr
                /\ valid' = [valid EXCEPT ![p] = [round |-> m.vr, value |-> m.value]]
          /\ \/ sent' = sent \cup {Precommit(p, round[p], m.value)}
             \/ sent' = sent \cup {Precommit(p, round[p], nil)}
    BY <1>4 DEF ReProposal, ProposalsFromProposerAt
  <2>2. round' = round
    BY <1>4 DEF ReProposal
  <2>3. m.vr \in Rounds
    BY <2>1, QuorumEq, SmallQuorumRound
  <2>4. \A q \in Correct : valid'[q].round >= valid[q].round
    BY <1>0, <2>1, <2>3 DEF Rounds
  <2>5. QED
    BY <1>0, <2>1, <2>2, <2>4 DEF StepGrows, Rounds
<1>5. ASSUME NEW p \in Correct, Observation(p) PROVE StepGrows
  <2>1. PICK v \in Values : valid' = [valid EXCEPT ![p] = [round |-> round[p], value |-> v]]
    BY <1>5 DEF Observation
  <2>2. round[p] > valid[p].round /\ round' = round /\ sent' = sent
    BY <1>5 DEF Observation
  <2>3. \A q \in Correct : valid'[q].round >= valid[q].round
    BY <1>0, <2>1, <2>2
  <2>4. QED
    BY <1>0, <2>2, <2>3 DEF StepGrows, Rounds
<1>6. ASSUME NEW p \in Correct, OnTimeoutPropose(p) PROVE StepGrows
  <2>1. sent \subseteq sent' /\ round' = round /\ valid' = valid
    BY <1>6 DEF OnTimeoutPropose
  <2>2. QED
    BY <1>0, <2>1 DEF StepGrows, Rounds
<1>7. ASSUME NEW p \in Correct, OnTimeoutPrecommit(p) PROVE StepGrows
  <2>1. PICK r0 \in Rounds :
          /\ r0 >= round[p]
          /\ \/ valid' = valid
             \/ /\ r0 > valid[p].round
                /\ \E v \in Values : valid' = [valid EXCEPT ![p] = [round |-> r0, value |-> v]]
          /\ round' = [round EXCEPT ![p] = r0 + 1]
    BY <1>7 DEF OnTimeoutPrecommit, LearnsAt
  <2>2. sent' = sent
    BY <1>7 DEF OnTimeoutPrecommit
  <2>3. \A q \in Correct : round'[q] \in Rounds /\ round'[q] >= round[q]
    BY <1>0, <2>1 DEF Rounds
  <2>4. \A q \in Correct : valid'[q].round >= valid[q].round
    BY <1>0, <2>1 DEF Rounds
  <2>5. QED
    BY <2>2, <2>3, <2>4 DEF StepGrows
<1>8. ASSUME NEW p \in Correct, NEW x \in Values, Decision(p, x) PROVE StepGrows
  <2>1. sent' = sent /\ round' = round /\ valid' = valid
    BY <1>8 DEF Decision
  <2>2. QED
    BY <1>0, <2>1 DEF StepGrows, Rounds
<1>9. ASSUME NEW p \in Faulty, FaultyStep(p) PROVE StepGrows
  <2>1. sent \subseteq sent' /\ round' = round /\ valid' = valid
    BY <1>9 DEF FaultyStep
  <2>2. QED
    BY <1>0, <2>1 DEF StepGrows, Rounds
<1>10. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9 DEF Next

LEMMA InitHelpers ==
  ASSUME Init
  PROVE  Helpers
  BY DEF Init, Helpers, LocalTypeOK, ValueUniverse, PValues, SentSenders,
         CorrectPrecommitRound, ProposeStepFresh, VoteUnique, ValidHasQuorum,
         DecisionHasQuorum, Rounds, Steps

\* The three precommit actions share one shape: p is in the propose step,
\* sends one precommit for its round, and moves to the precommit step.
LEMMA PrecommitStep ==
  ASSUME Helpers, NEW p \in Correct, NEW x,
         step[p] = "propose",
         sent' = sent \cup {Precommit(p, round[p], x)},
         step' = [step EXCEPT ![p] = "precommit"],
         round' = round
  PROVE  /\ CorrectPrecommitRound'
         /\ ProposeStepFresh'
         /\ VoteUnique'
<1> DEFINE M == Precommit(p, round[p], x)
<1>1. M.type = "PRECOMMIT" /\ M.sender = p /\ M.round = round[p] /\ M.value = x
  BY NewPrecommitFields
<1>2. \A m \in sent' : m \in sent \/ m = M
  OBVIOUS
<1>3. round \in [Correct -> Nat] /\ step \in [Correct -> Steps]
  BY DEF Helpers, LocalTypeOK, Rounds
<1>4. CorrectPrecommitRound'
  <2>1. SUFFICES ASSUME NEW m \in sent', m.type = "PRECOMMIT", m.sender \in Correct
                 PROVE  m.round \in Rounds /\ m.round <= round'[m.sender]
    BY DEF CorrectPrecommitRound
  <2>2. CASE m \in sent
    BY <2>1, <2>2 DEF Helpers, CorrectPrecommitRound
  <2>3. CASE m = M
    BY <2>1, <2>3, <1>1, <1>3 DEF Rounds
  <2>4. QED
    BY <1>2, <2>2, <2>3
<1>5. ProposeStepFresh'
  <2>1. SUFFICES ASSUME NEW q \in Correct, step'[q] = "propose", NEW m \in sent',
                        m.type = "PRECOMMIT", m.sender = q, m.round = round'[q]
                 PROVE  FALSE
    BY DEF ProposeStepFresh
  <2>2. q # p
    BY <2>1, <1>3
  <2>3. step[q] = "propose"
    BY <2>1, <2>2, <1>3
  <2>4. m \in sent
    BY <1>1, <1>2, <2>1, <2>2
  <2>5. QED
    BY <2>1, <2>3, <2>4 DEF Helpers, ProposeStepFresh
<1>6. VoteUnique'
  <2>1. SUFFICES ASSUME NEW m1 \in sent', NEW m2 \in sent',
                        m1.type = "PRECOMMIT", m2.type = "PRECOMMIT",
                        m1.sender = m2.sender, m1.sender \in Correct, m1.round = m2.round
                 PROVE  m1.value = m2.value
    BY DEF VoteUnique
  <2>2. CASE m1 \in sent /\ m2 \in sent
    BY <2>1, <2>2 DEF Helpers, VoteUnique
  <2>3. CASE m1 = M /\ m2 = M
    BY <2>3
  <2>4. CASE m1 = M /\ m2 \in sent
    BY <2>1, <2>4, <1>1 DEF Helpers, ProposeStepFresh
  <2>5. CASE m1 \in sent /\ m2 = M
    BY <2>1, <2>5, <1>1 DEF Helpers, ProposeStepFresh
  <2>6. QED
    BY <1>2, <2>2, <2>3, <2>4, <2>5
<1>7. QED
  BY <1>4, <1>5, <1>6

LEMMA HelpersStep ==
  ASSUME Helpers, [Next]_vars
  PROVE  Helpers'
<1> DEFINE Rest == /\ LocalTypeOK
                   /\ CorrectPrecommitRound
                   /\ ProposeStepFresh
                   /\ VoteUnique
                   /\ ValidHasQuorum
                   /\ DecisionHasQuorum
<1>0. /\ round \in [Correct -> Nat]
      /\ step \in [Correct -> Steps]
      /\ valid \in [Correct -> [round : Rounds \cup {-1}, value : ValueUniverse(sent)]]
      /\ decision \in [Correct -> Values \cup {nil}]
      /\ \A q \in Correct : valid[q].round \in Int
  BY DEF Helpers, LocalTypeOK, Rounds
<1>1. StepGrows
  BY StepFacts DEF Helpers
<1>2. SentSenders'
  <2>1. CASE UNCHANGED vars
    BY <2>1 DEF vars, Helpers, SentSenders
  <2>2. ASSUME NEW p \in Correct, Propose(p) PROVE SentSenders'
    <3>1. PICK vp, v : sent' = sent \cup {Proposal(p, round[p], v, vp)}
      BY <2>2 DEF Propose
    <3>2. QED
      BY <3>1, NewProposalFields DEF Helpers, SentSenders, Correct
  <2>3. ASSUME NEW p \in Correct, FreshProposal(p) PROVE SentSenders'
    <3>1. PICK x : sent' = sent \cup {Precommit(p, round[p], x)}
      BY <2>3 DEF FreshProposal
    <3>2. QED
      BY <3>1, NewPrecommitFields DEF Helpers, SentSenders, Correct
  <2>4. ASSUME NEW p \in Correct, ReProposal(p) PROVE SentSenders'
    <3>1. PICK x : sent' = sent \cup {Precommit(p, round[p], x)}
      BY <2>4 DEF ReProposal
    <3>2. QED
      BY <3>1, NewPrecommitFields DEF Helpers, SentSenders, Correct
  <2>5. ASSUME NEW p \in Correct, Observation(p) PROVE SentSenders'
    BY <2>5 DEF Observation, Helpers, SentSenders
  <2>6. ASSUME NEW p \in Correct, OnTimeoutPropose(p) PROVE SentSenders'
    <3>1. sent' = sent \cup {Precommit(p, round[p], nil)}
      BY <2>6 DEF OnTimeoutPropose
    <3>2. QED
      BY <3>1, NewPrecommitFields DEF Helpers, SentSenders, Correct
  <2>7. ASSUME NEW p \in Correct, OnTimeoutPrecommit(p) PROVE SentSenders'
    BY <2>7 DEF OnTimeoutPrecommit, Helpers, SentSenders
  <2>8. ASSUME NEW p \in Correct, NEW x \in Values, Decision(p, x) PROVE SentSenders'
    BY <2>8 DEF Decision, Helpers, SentSenders
  <2>9. ASSUME NEW p \in Faulty, FaultyStep(p) PROVE SentSenders'
    <3>1. PICK m : m.sender = p /\ sent' = sent \cup {m}
      BY <2>9 DEF FaultyStep
    <3>2. QED
      BY <3>1, FaultyType DEF Helpers, SentSenders
  <2>10. QED
    BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9 DEF Next
<1>3. \A r, x :
        /\ SmallIn(sent, r, x) => SmallIn(sent', r, x)
        /\ LargeIn(sent, r, x) => LargeIn(sent', r, x)
  BY <1>1, <1>2, SendersMono DEF StepGrows, SentSenders
<1>4. valid \in [Correct -> [round : Rounds \cup {-1}, value : ValueUniverse(sent')]]
  <2>1. ValueUniverse(sent) \subseteq ValueUniverse(sent')
    BY <1>1 DEF StepGrows, ValueUniverse
  <2>2. QED
    BY <1>0, <2>1
<1>5. PValues \subseteq ValueUniverse(sent') /\ Values \subseteq ValueUniverse(sent')
  BY DEF ValueUniverse, PValues
<1>6. \A q \in Correct : valid[q].round # -1 => SmallIn(sent', valid[q].round, valid[q].value)
  BY <1>3 DEF Helpers, ValidHasQuorum
<1>7. \A q \in Correct : decision[q] # nil => \E r \in Rounds : LargeIn(sent', r, decision[q])
  BY <1>3 DEF Helpers, DecisionHasQuorum
<1>8. \A m \in sent : m.type = "PRECOMMIT" /\ m.sender \in Correct =>
        m.round \in Rounds /\ m.round <= round'[m.sender]
  BY <1>0, <1>1 DEF Helpers, CorrectPrecommitRound, StepGrows, Rounds
<1>9. Rest'
  <2>1. CASE UNCHANGED vars
    BY <2>1 DEF vars, Rest, Helpers, LocalTypeOK, CorrectPrecommitRound, ProposeStepFresh,
                VoteUnique, ValidHasQuorum, DecisionHasQuorum
  <2>2. ASSUME NEW p \in Correct, Propose(p) PROVE Rest'
    <3>1. PICK vp \in ValidType :
            /\ \/ vp = valid[p]
               \/ \E r \in Rounds, w \in Values : SmallQuorum(r, w) /\ vp = [round |-> r, value |-> w]
            /\ \E v : sent' = sent \cup {Proposal(p, round[p], v, vp.round)}
            /\ valid' = [valid EXCEPT ![p] = vp]
      BY <2>2 DEF Propose, WaitForValidResult
    <3>2. PICK v : sent' = sent \cup {Proposal(p, round[p], v, vp.round)}
      BY <3>1
    <3>3. round' = round /\ step' = step /\ decision' = decision
      BY <2>2 DEF Propose
    <3>4. \A m \in sent' : m.type = "PRECOMMIT" => m \in sent
      BY <3>2, NewProposalFields
    <3>5. vp.round # -1 => SmallIn(sent', vp.round, vp.value)
      <4>1. CASE vp = valid[p]
        BY <4>1, <1>6
      <4>2. CASE \E r \in Rounds, w \in Values : SmallQuorum(r, w) /\ vp = [round |-> r, value |-> w]
        <5>1. PICK r \in Rounds, w \in Values : SmallQuorum(r, w) /\ vp = [round |-> r, value |-> w]
          BY <4>2
        <5>2. SmallIn(sent, r, w)
          BY <5>1, QuorumEq
        <5>3. QED
          BY <5>1, <5>2, <1>3
      <4>3. QED
        BY <3>1, <4>1, <4>2
    <3>6. vp \in [round : Rounds \cup {-1}, value : ValueUniverse(sent')]
      BY <1>5 DEF ValidType, PValues
    <3>7. LocalTypeOK'
      BY <1>0, <1>4, <3>1, <3>3, <3>6 DEF LocalTypeOK, Rounds
    <3>8. CorrectPrecommitRound'
      BY <3>4, <1>8 DEF CorrectPrecommitRound
    <3>9. ProposeStepFresh'
      BY <3>3, <3>4 DEF Helpers, ProposeStepFresh
    <3>10. VoteUnique'
      BY <3>4 DEF Helpers, VoteUnique
    <3>11. ValidHasQuorum'
      BY <1>0, <1>6, <3>1, <3>5 DEF ValidHasQuorum
    <3>12. DecisionHasQuorum'
      BY <3>3, <1>7 DEF DecisionHasQuorum
    <3>13. QED
      BY <3>7, <3>8, <3>9, <3>10, <3>11, <3>12 DEF Rest
  <2>3. ASSUME NEW p \in Correct, FreshProposal(p) PROVE Rest'
    <3>1. /\ step[p] = "propose"
          /\ step' = [step EXCEPT ![p] = "precommit"]
          /\ round' = round /\ valid' = valid /\ decision' = decision
      BY <2>3 DEF FreshProposal
    <3>2. PICK x : sent' = sent \cup {Precommit(p, round[p], x)}
      BY <2>3 DEF FreshProposal
    <3>3. CorrectPrecommitRound' /\ ProposeStepFresh' /\ VoteUnique'
      BY <3>1, <3>2, PrecommitStep
    <3>4. LocalTypeOK'
      BY <1>0, <1>4, <3>1 DEF LocalTypeOK, Steps, Rounds
    <3>5. ValidHasQuorum'
      BY <3>1, <1>6 DEF ValidHasQuorum
    <3>6. DecisionHasQuorum'
      BY <3>1, <1>7 DEF DecisionHasQuorum
    <3>7. QED
      BY <3>3, <3>4, <3>5, <3>6 DEF Rest
  <2>4. ASSUME NEW p \in Correct, ReProposal(p) PROVE Rest'
    <3>1. /\ step[p] = "propose"
          /\ step' = [step EXCEPT ![p] = "precommit"]
          /\ round' = round /\ decision' = decision
      BY <2>4 DEF ReProposal
    <3>2. PICK m \in sent :
            /\ SmallQuorum(m.vr, m.value)
            /\ \/ valid' = valid
               \/ valid' = [valid EXCEPT ![p] = [round |-> m.vr, value |-> m.value]]
            /\ \E x : sent' = sent \cup {Precommit(p, round[p], x)}
      BY <2>4 DEF ReProposal, ProposalsFromProposerAt
    <3>3. PICK x : sent' = sent \cup {Precommit(p, round[p], x)}
      BY <3>2
    <3>4. SmallIn(sent, m.vr, m.value)
      BY <3>2, QuorumEq
    <3>5. m.vr \in Rounds
      BY <3>4, SmallQuorumRound DEF Helpers
    <3>6. SmallIn(sent', m.vr, m.value)
      BY <3>4, <1>3
    <3>7. m.value \in ValueUniverse(sent')
      BY <1>1 DEF StepGrows, ValueUniverse
    <3>8. CorrectPrecommitRound' /\ ProposeStepFresh' /\ VoteUnique'
      BY <3>1, <3>3, PrecommitStep
    <3>9. LocalTypeOK'
      BY <1>0, <1>4, <3>1, <3>2, <3>5, <3>7 DEF LocalTypeOK, Steps, Rounds
    <3>10. ValidHasQuorum'
      BY <1>0, <1>6, <3>2, <3>6 DEF ValidHasQuorum
    <3>11. DecisionHasQuorum'
      BY <3>1, <1>7 DEF DecisionHasQuorum
    <3>12. QED
      BY <3>8, <3>9, <3>10, <3>11 DEF Rest
  <2>5. ASSUME NEW p \in Correct, Observation(p) PROVE Rest'
    <3>1. PICK v \in Values :
            /\ SmallQuorum(round[p], v)
            /\ valid' = [valid EXCEPT ![p] = [round |-> round[p], value |-> v]]
      BY <2>5 DEF Observation
    <3>2. round' = round /\ step' = step /\ decision' = decision /\ sent' = sent
      BY <2>5 DEF Observation
    <3>3. SmallIn(sent', round[p], v)
      BY <3>1, <3>2, QuorumEq
    <3>4. LocalTypeOK'
      BY <1>0, <1>4, <1>5, <3>1, <3>2 DEF LocalTypeOK, Rounds
    <3>5. CorrectPrecommitRound' /\ ProposeStepFresh' /\ VoteUnique'
      BY <3>2 DEF Helpers, CorrectPrecommitRound, ProposeStepFresh, VoteUnique
    <3>6. ValidHasQuorum'
      BY <1>0, <1>6, <3>1, <3>3 DEF ValidHasQuorum
    <3>7. DecisionHasQuorum'
      BY <3>2, <1>7 DEF DecisionHasQuorum
    <3>8. QED
      BY <3>4, <3>5, <3>6, <3>7 DEF Rest
  <2>6. ASSUME NEW p \in Correct, OnTimeoutPropose(p) PROVE Rest'
    <3>1. /\ step[p] = "propose"
          /\ step' = [step EXCEPT ![p] = "precommit"]
          /\ round' = round /\ valid' = valid /\ decision' = decision
          /\ sent' = sent \cup {Precommit(p, round[p], nil)}
      BY <2>6 DEF OnTimeoutPropose
    <3>2. CorrectPrecommitRound' /\ ProposeStepFresh' /\ VoteUnique'
      BY <3>1, PrecommitStep
    <3>3. LocalTypeOK'
      BY <1>0, <1>4, <3>1 DEF LocalTypeOK, Steps, Rounds
    <3>4. ValidHasQuorum'
      BY <3>1, <1>6 DEF ValidHasQuorum
    <3>5. DecisionHasQuorum'
      BY <3>1, <1>7 DEF DecisionHasQuorum
    <3>6. QED
      BY <3>2, <3>3, <3>4, <3>5 DEF Rest
  <2>7. ASSUME NEW p \in Correct, OnTimeoutPrecommit(p) PROVE Rest'
    <3>1. PICK r0 \in Rounds :
            /\ r0 >= round[p]
            /\ \/ valid' = valid
               \/ \E w \in Values : /\ SmallQuorum(r0, w)
                                    /\ valid' = [valid EXCEPT ![p] = [round |-> r0, value |-> w]]
            /\ round' = [round EXCEPT ![p] = r0 + 1]
      BY <2>7 DEF OnTimeoutPrecommit
    <3>2. step' = [step EXCEPT ![p] = "propose"] /\ decision' = decision /\ sent' = sent
      BY <2>7 DEF OnTimeoutPrecommit
    <3>3. LocalTypeOK'
      <4>1. round' \in [Correct -> Rounds]
        BY <1>0, <3>1 DEF Rounds
      <4>2. step' \in [Correct -> Steps]
        BY <1>0, <3>2 DEF Steps
      <4>3. valid' \in [Correct -> [round : Rounds \cup {-1}, value : ValueUniverse(sent')]]
        BY <1>4, <1>5, <3>1
      <4>4. QED
        BY <1>0, <3>2, <4>1, <4>2, <4>3 DEF LocalTypeOK
    <3>4. CorrectPrecommitRound'
      BY <3>2, <1>8 DEF CorrectPrecommitRound
    <3>5. ProposeStepFresh'
      <4>1. SUFFICES ASSUME NEW q \in Correct, step'[q] = "propose", NEW m \in sent',
                            m.type = "PRECOMMIT", m.sender = q, m.round = round'[q]
                     PROVE  FALSE
        BY DEF ProposeStepFresh
      <4>2. m \in sent
        BY <3>2
      <4>3. CASE q = p
        <5>1. m.round <= round[p] /\ round'[p] = r0 + 1
          BY <4>1, <4>2, <4>3, <1>0, <3>1 DEF Helpers, CorrectPrecommitRound
        <5>2. QED
          BY <4>1, <4>3, <5>1, <1>0, <3>1 DEF Rounds
      <4>4. CASE q # p
        BY <4>1, <4>2, <4>4, <1>0, <3>1, <3>2 DEF Helpers, ProposeStepFresh
      <4>5. QED
        BY <4>3, <4>4
    <3>6. VoteUnique'
      BY <3>2 DEF Helpers, VoteUnique
    <3>7. ValidHasQuorum'
      <4>1. \A w \in Values : SmallQuorum(r0, w) => SmallIn(sent', r0, w)
        BY <3>2, QuorumEq
      <4>2. QED
        BY <1>0, <1>6, <3>1, <4>1 DEF ValidHasQuorum
    <3>8. DecisionHasQuorum'
      BY <3>2, <1>7 DEF DecisionHasQuorum
    <3>9. QED
      BY <3>3, <3>4, <3>5, <3>6, <3>7, <3>8 DEF Rest
  <2>8. ASSUME NEW p \in Correct, NEW x \in Values, Decision(p, x) PROVE Rest'
    <3>1. PICK rp \in Rounds : LargeQuorum(rp, x)
      BY <2>8 DEF Decision
    <3>2. /\ decision' = [decision EXCEPT ![p] = x]
          /\ round' = round /\ step' = step /\ valid' = valid /\ sent' = sent
      BY <2>8 DEF Decision
    <3>3. LargeIn(sent', rp, x)
      BY <3>1, <3>2, QuorumEq
    <3>4. LocalTypeOK'
      BY <1>0, <1>4, <3>2 DEF LocalTypeOK, Rounds
    <3>5. CorrectPrecommitRound' /\ ProposeStepFresh' /\ VoteUnique' /\ ValidHasQuorum'
      BY <3>2 DEF Helpers, CorrectPrecommitRound, ProposeStepFresh, VoteUnique, ValidHasQuorum
    <3>6. DecisionHasQuorum'
      BY <1>0, <1>7, <3>2, <3>3 DEF DecisionHasQuorum
    <3>7. QED
      BY <3>4, <3>5, <3>6 DEF Rest
  <2>9. ASSUME NEW p \in Faulty, FaultyStep(p) PROVE Rest'
    <3>1. PICK m : m.sender = p /\ sent' = sent \cup {m}
      BY <2>9 DEF FaultyStep
    <3>2. round' = round /\ step' = step /\ valid' = valid /\ decision' = decision
      BY <2>9 DEF FaultyStep
    <3>3. p \notin Correct
      BY DEF Correct
    <3>4. \A mm \in sent' : mm.sender \in Correct => mm \in sent
      BY <3>1, <3>3
    <3>5. LocalTypeOK'
      BY <1>0, <1>4, <3>2 DEF LocalTypeOK, Rounds
    <3>6. CorrectPrecommitRound'
      BY <3>4, <1>8 DEF CorrectPrecommitRound
    <3>7. ProposeStepFresh'
      BY <3>2, <3>4 DEF Helpers, ProposeStepFresh
    <3>8. VoteUnique'
      BY <3>4 DEF Helpers, VoteUnique
    <3>9. ValidHasQuorum' /\ DecisionHasQuorum'
      BY <3>2, <1>6, <1>7 DEF ValidHasQuorum, DecisionHasQuorum
    <3>10. QED
      BY <3>5, <3>6, <3>7, <3>8, <3>9 DEF Rest
  <2>10. QED
    BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9 DEF Next
<1>10. QED
  BY <1>2, <1>9 DEF Helpers, Rest

THEOREM HelpersInv == Spec => []Helpers
<1>1. Init => Helpers
  BY InitHelpers
<1>2. Helpers /\ [Next]_vars => Helpers'
  BY HelpersStep
<1>3. QED
  BY <1>1, <1>2, PTL DEF Spec

\* L48 is never vacuous in a round where a value can still commit.
LEMMA CanCommitLearns ==
  ASSUME SentSenders, NEW r \in Rounds, NEW v \in Values,
         CanCommit(sent, r, v), LargeAnyIn(sent, r)
  PROVE  SmallIn(sent, r, v)
<1> DEFINE All == AnySendersIn(sent, r)
           Yes == SendersIn(sent, r, v)
           No  == { m.sender : m \in { mm \in sent : /\ mm.type  = "PRECOMMIT"
                                                     /\ mm.round = r
                                                     /\ mm.value # v } }
<1>1. All \in SUBSET Processes /\ Yes \in SUBSET Processes /\ No \in SUBSET Processes
  BY SendersInProcesses DEF SentSenders
<1>2. All \subseteq Yes \cup No
  BY DEF AnySendersIn, SendersIn
<1>3. No \cap Correct \subseteq OtherVoters(sent, r, v)
  BY DEF OtherVoters
<1>4. Cardinality(No \cap Correct) <= f
  <2>1. OtherVoters(sent, r, v) \in SUBSET Correct
    BY DEF OtherVoters
  <2>2. Cardinality(No \cap Correct) <= Cardinality(OtherVoters(sent, r, v))
    BY <1>3, <2>1, ProcessesFacts, FS_Subset
  <2>3. Cardinality(No \cap Correct) \in Nat /\ Cardinality(OtherVoters(sent, r, v)) \in Nat
    BY <1>1, <2>1, SubsetOfProcesses DEF Correct
  <2>4. QED
    BY <2>2, <2>3, ProcessesFacts DEF CanCommit
<1>5. QED
  BY <1>1, <1>2, <1>4, SplitCount DEF LargeAnyIn, SmallIn

\* A skip over round r leaves at most f correct processes at or below r.
LEMMA SkipBelowBound ==
  ASSUME LocalTypeOK, SentSenders, CorrectPrecommitRound,
         NEW r \in Rounds, NEW r0 \in Rounds, r0 > r, LargeAnyIn(sent, r0)
  PROVE  Cardinality(Below(round, r)) <= f
<1> DEFINE A == Below(round, r)
           B == AnySendersIn(sent, r0) \cap Correct
<1>1. A \in SUBSET Correct /\ B \in SUBSET Correct
  BY DEF Below
<1>2. A \cap B = {}
  <2>1. SUFFICES ASSUME NEW q \in A \cap B PROVE FALSE
    OBVIOUS
  <2>2. PICK m \in sent : /\ m.type = "PRECOMMIT" /\ m.round = r0 /\ m.sender = q
    BY <2>1 DEF AnySendersIn
  <2>3. r0 <= round[q] /\ round[q] <= r
    BY <2>1, <2>2 DEF CorrectPrecommitRound, Below
  <2>4. QED
    BY <2>3, <2>1 DEF LocalTypeOK, Rounds, Below
<1>3. Cardinality(B) >= n - f - Cardinality(Faulty)
  <2>1. AnySendersIn(sent, r0) \in SUBSET Processes
    BY SendersInProcesses DEF SentSenders
  <2>2. QED
    BY <2>1, LargeHasCorrect DEF LargeAnyIn
<1>4. QED
  BY <1>1, <1>2, <1>3, FewLeft

\* n - f precommits for v leave at most f correct processes that voted otherwise.
LEMMA LargeImpliesCanCommit ==
  ASSUME SentSenders, VoteUnique, NEW r \in Rounds, NEW v \in Values, LargeIn(sent, r, v)
  PROVE  CanCommit(sent, r, v)
<1> DEFINE A == OtherVoters(sent, r, v)
           B == SendersIn(sent, r, v) \cap Correct
<1>1. A \in SUBSET Correct /\ B \in SUBSET Correct
  BY DEF OtherVoters
<1>2. A \cap B = {}
  <2>1. SUFFICES ASSUME NEW q \in A \cap B PROVE FALSE
    OBVIOUS
  <2>2. PICK m1 \in sent : /\ m1.type = "PRECOMMIT" /\ m1.sender = q
                           /\ m1.round = r /\ m1.value # v
    BY <2>1 DEF OtherVoters
  <2>3. PICK m2 \in sent : /\ m2.type = "PRECOMMIT" /\ m2.round = r
                           /\ m2.value = v /\ m2.sender = q
    BY <2>1 DEF SendersIn
  <2>4. QED
    BY <2>1, <2>2, <2>3 DEF VoteUnique
<1>3. Cardinality(B) >= n - f - Cardinality(Faulty)
  <2>1. SendersIn(sent, r, v) \in SUBSET Processes
    BY SendersInProcesses DEF SentSenders
  <2>2. QED
    BY <2>1, LargeHasCorrect DEF LargeIn
<1>4. QED
  BY <1>1, <1>2, <1>3, FewLeft DEF CanCommit

\* The statement that the proof of Lemma 2 of the paper establishes, with
\* CanCommit in place of n - f precommits.
LEMMA NoConflictFromEscape ==
  ASSUME EscapeInv, NEW r \in Rounds, NEW v \in Values, CanCommit(sent, r, v),
         NEW r2 \in Rounds, r2 >= r, NEW w \in Values, w # v
  PROVE  Cardinality(SendersIn(sent, r2, w) \cap Correct) <= f
<1> DEFINE C == SendersIn(sent, r2, w) \cap Correct
<1>1. C \in SUBSET Correct
  OBVIOUS
<1>2. CASE r2 = r
  <2>1. C \subseteq OtherVoters(sent, r, v)
    BY <1>2 DEF SendersIn, OtherVoters
  <2>2. OtherVoters(sent, r, v) \in SUBSET Correct
    BY DEF OtherVoters
  <2>3. /\ Cardinality(C) <= Cardinality(OtherVoters(sent, r, v))
        /\ Cardinality(C) \in Nat /\ Cardinality(OtherVoters(sent, r, v)) \in Nat
    BY <1>1, <2>1, <2>2, ProcessesFacts, FS_Subset, FS_CardinalityType
  <2>4. QED
    BY <2>3, ProcessesFacts DEF CanCommit
<1>3. CASE r2 > r
  <2>1. C \subseteq Tainted(sent, round, valid, r, v)
    BY <1>3 DEF SendersIn, OtherAbove, Tainted
  <2>2. EscapeBound(sent, round, valid, r, v)
    BY DEF EscapeInv
  <2>3. Tainted(sent, round, valid, r, v) \in SUBSET Correct
       /\ Below(round, r) \in SUBSET Correct
    BY DEF Tainted, Escaped, OtherAbove, Below
  <2>4. CASE Tainted(sent, round, valid, r, v) = {}
    <3>1. C = {}
      BY <2>1, <2>4
    <3>2. QED
      BY <3>1, FS_EmptySet, ProcessesFacts
  <2>5. CASE Tainted(sent, round, valid, r, v) # {}
    <3>1. Cardinality(Tainted(sent, round, valid, r, v) \cup Below(round, r)) <= f
      BY <2>2, <2>5 DEF EscapeBound
    <3>2. /\ Cardinality(C) <= Cardinality(Tainted(sent, round, valid, r, v) \cup Below(round, r))
          /\ Cardinality(C) \in Nat
          /\ Cardinality(Tainted(sent, round, valid, r, v) \cup Below(round, r)) \in Nat
      BY <1>1, <2>1, <2>3, ProcessesFacts, FS_Subset, FS_CardinalityType
    <3>3. QED
      BY <3>1, <3>2, ProcessesFacts
  <2>6. QED
    BY <2>4, <2>5
<1>4. QED
  BY <1>2, <1>3 DEF Rounds

\* No other value holds 2f + 1 precommits at or above a round where v can commit.
LEMMA NoSmallConflict ==
  ASSUME SentSenders, EscapeInv, NEW r \in Rounds, NEW v \in Values, CanCommit(sent, r, v),
         NEW r2 \in Rounds, r2 >= r, NEW w \in Values, w # v
  PROVE  ~ SmallIn(sent, r2, w)
<1>1. SUFFICES ASSUME SmallIn(sent, r2, w) PROVE FALSE
  OBVIOUS
<1>2. SendersIn(sent, r2, w) \in SUBSET Processes
  BY SendersInProcesses DEF SentSenders
<1>3. Cardinality(SendersIn(sent, r2, w) \cap Correct) >= f + 1
  BY <1>1, <1>2, SmallHasCorrect DEF SmallIn
<1>4. Cardinality(SendersIn(sent, r2, w) \cap Correct) <= f
  BY NoConflictFromEscape
<1>5. QED
  BY <1>3, <1>4, ProcessesFacts, <1>2, SubsetOfProcesses

\* Theorem 3 of the paper, as a state lemma.
LEMMA AgreementFromInv ==
  ASSUME Helpers, EscapeInv
  PROVE  Agreement
<1> SUFFICES ASSUME NEW p \in Correct, NEW q \in Correct,
                    decision[p] # nil, decision[q] # nil
             PROVE  decision[p] = decision[q]
  BY DEF Agreement
<1> DEFINE dp == decision[p]
           dq == decision[q]
<1>1. dp \in Values /\ dq \in Values
  BY DEF Helpers, LocalTypeOK
<1>2. PICK rp \in Rounds : LargeIn(sent, rp, dp)
  BY DEF Helpers, DecisionHasQuorum
<1>3. PICK rq \in Rounds : LargeIn(sent, rq, dq)
  BY DEF Helpers, DecisionHasQuorum
<1>4. /\ SendersIn(sent, rp, dp) \in SUBSET Processes
      /\ SendersIn(sent, rq, dq) \in SUBSET Processes
  BY SendersInProcesses DEF Helpers, SentSenders
<1>5. SmallIn(sent, rp, dp) /\ SmallIn(sent, rq, dq)
  BY <1>2, <1>3, <1>4, LargeIsSmall, ProcessesFacts, SubsetOfProcesses DEF LargeIn, SmallIn
<1>6. CanCommit(sent, rp, dp) /\ CanCommit(sent, rq, dq)
  BY <1>1, <1>2, <1>3, LargeImpliesCanCommit DEF Helpers
<1>7. CASE rp <= rq
  <2>1. SUFFICES ASSUME dq # dp PROVE FALSE
    OBVIOUS
  <2>2. ~ SmallIn(sent, rq, dq)
    BY <1>1, <1>6, <1>7, <2>1, NoSmallConflict DEF Helpers
  <2>3. QED
    BY <1>5, <2>2
<1>8. CASE rq < rp
  <2>1. SUFFICES ASSUME dp # dq PROVE FALSE
    OBVIOUS
  <2>2. ~ SmallIn(sent, rp, dp)
    BY <1>1, <1>6, <1>8, <2>1, NoSmallConflict DEF Helpers, Rounds
  <2>3. QED
    BY <1>5, <2>2
<1>9. QED
  BY <1>7, <1>8 DEF Rounds

LEMMA InitEscape ==
  ASSUME Init
  PROVE  EscapeInv
  BY DEF Init, EscapeInv, EscapeBound, Tainted, Escaped, OtherAbove, Rounds

LEMMA EscapeStep ==
  ASSUME Helpers, Helpers', EscapeInv, [Next]_vars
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
  BY DEF Helpers, LocalTypeOK, Rounds
<1>1. CanCommit(sent, r, v)
  BY StepFacts, SendersMono DEF Helpers, SentSenders, StepGrows
<1>2. T = {} \/ Cardinality(T \cup B) <= f
  BY <1>1 DEF EscapeInv, EscapeBound
<1>3. B2 \subseteq B
  BY <1>0, StepFacts DEF Helpers, Below, StepGrows
<1>4. /\ T \in SUBSET Correct /\ B \in SUBSET Correct
      /\ T2 \in SUBSET Correct /\ B2 \in SUBSET Correct
  BY DEF Tainted, Escaped, OtherAbove, Below
\* A process that keeps its round cannot enter Escaped, because its valid
\* round does not decrease.
<1>5. \A q \in Correct : round'[q] = round[q] /\ q \in Escaped(round', valid', r) =>
        q \in Escaped(round, valid, r)
  BY <1>0, StepFacts DEF Helpers, StepGrows, Escaped
<1>6. \/ T2 \subseteq T
      \/ \E p \in Correct : T2 \subseteq T \cup {p} /\ p \in B /\ Cardinality(B) <= f
  <2>1. CASE UNCHANGED vars
    BY <2>1 DEF vars
  <2>2. ASSUME NEW p \in Correct, Propose(p) PROVE T2 \subseteq T
    <3>1. PICK vp, x : sent' = sent \cup {Proposal(p, round[p], x, vp)}
      BY <2>2 DEF Propose
    <3>2. round' = round
      BY <2>2 DEF Propose
    <3>3. OtherAbove(sent', r, v) \subseteq OtherAbove(sent, r, v)
      BY <3>1, NewProposalFields DEF OtherAbove
    <3>4. Escaped(round', valid', r) \subseteq Escaped(round, valid, r)
      BY <3>2, <1>5 DEF Escaped
    <3>5. QED
      BY <3>3, <3>4 DEF Tainted
  <2>3. ASSUME NEW p \in Correct, FreshProposal(p) PROVE T2 \subseteq T
    <3>1. round' = round /\ valid' = valid
      BY <2>3 DEF FreshProposal
    <3>2. PICK m \in sent :
            \/ sent' = sent \cup {Precommit(p, round[p], nil)}
            \/ /\ valid[p].round = -1 \/ valid[p].value = m.value
               /\ sent' = sent \cup {Precommit(p, round[p], m.value)}
      BY <2>3 DEF FreshProposal, ProposalsFromProposerAt
    <3>3. Escaped(round', valid', r) = Escaped(round, valid, r)
      BY <3>1
    \* The witness message is old, or it is the new precommit of p. For the
    \* new one, L19 and NoSmallConflict give valid[p].round < r.
    <3>4. ASSUME NEW q \in OtherAbove(sent', r, v) PROVE q \in T
      <4>1. PICK mm \in sent' : /\ mm.type = "PRECOMMIT" /\ mm.sender = q
                                /\ mm.round > r /\ mm.value \in Values /\ mm.value # v
        BY <3>4 DEF OtherAbove
      <4>2. q \in Correct
        BY <3>4 DEF OtherAbove
      <4>3. CASE mm \in sent
        BY <4>1, <4>2, <4>3 DEF Tainted, OtherAbove
      <4>4. CASE mm \notin sent
        <5>1. /\ mm = Precommit(p, round[p], m.value)
              /\ valid[p].round = -1 \/ valid[p].value = m.value
          BY <3>2, <4>1, <4>4, NewPrecommitFields, NilNotAValue
        <5>2. q = p /\ round[p] > r /\ m.value \in Values /\ m.value # v
          BY <4>1, <5>1, NewPrecommitFields
        <5>3. valid[p].round < r
          <6>1. SUFFICES ASSUME valid[p].round >= r PROVE FALSE
            BY <1>0
          <6>2. valid[p].round # -1 /\ valid[p].value = m.value
            BY <5>1, <6>1, <1>0
          <6>3. valid[p].round \in Rounds
            BY <6>2, <1>0
          <6>4. SmallIn(sent, valid[p].round, m.value)
            BY <6>2 DEF Helpers, ValidHasQuorum
          <6>5. QED
            BY <1>1, <5>2, <6>1, <6>3, <6>4, NoSmallConflict DEF Helpers
        <5>4. QED
          BY <5>2, <5>3 DEF Tainted, Escaped
      <4>5. QED
        BY <4>3, <4>4
    <3>5. QED
      BY <3>3, <3>4 DEF Tainted
  <2>4. ASSUME NEW p \in Correct, ReProposal(p) PROVE T2 \subseteq T
    <3>1. round' = round
      BY <2>4 DEF ReProposal
    <3>2. PICK m \in sent :
            /\ SmallQuorum(m.vr, m.value)
            /\ \/ sent' = sent \cup {Precommit(p, round[p], nil)}
               \/ /\ valid[p].round <= m.vr \/ valid[p].value = m.value
                  /\ sent' = sent \cup {Precommit(p, round[p], m.value)}
      BY <2>4 DEF ReProposal, ProposalsFromProposerAt
    <3>3. Escaped(round', valid', r) \subseteq Escaped(round, valid, r)
      BY <3>1, <1>5 DEF Escaped
    \* As for FreshProposal. In addition, m.vr >= r is excluded by L24 and
    \* NoSmallConflict, so valid[p].round <= m.vr gives valid[p].round < r.
    <3>4. ASSUME NEW q \in OtherAbove(sent', r, v) PROVE q \in T
      <4>1. PICK mm \in sent' : /\ mm.type = "PRECOMMIT" /\ mm.sender = q
                                /\ mm.round > r /\ mm.value \in Values /\ mm.value # v
        BY <3>4 DEF OtherAbove
      <4>2. q \in Correct
        BY <3>4 DEF OtherAbove
      <4>3. CASE mm \in sent
        BY <4>1, <4>2, <4>3 DEF Tainted, OtherAbove
      <4>4. CASE mm \notin sent
        <5>1. /\ mm = Precommit(p, round[p], m.value)
              /\ valid[p].round <= m.vr \/ valid[p].value = m.value
          BY <3>2, <4>1, <4>4, NewPrecommitFields, NilNotAValue
        <5>2. q = p /\ round[p] > r /\ m.value \in Values /\ m.value # v
          BY <4>1, <5>1, NewPrecommitFields
        <5>3. SmallIn(sent, m.vr, m.value)
          BY <3>2, QuorumEq
        <5>4. m.vr \in Rounds
          BY <5>3, SmallQuorumRound DEF Helpers
        <5>5. m.vr < r
          <6>1. SUFFICES ASSUME m.vr >= r PROVE FALSE
            BY <5>4, <1>0 DEF Rounds
          <6>2. QED
            BY <1>1, <5>2, <5>3, <5>4, <6>1, NoSmallConflict DEF Helpers
        <5>6. valid[p].round < r
          <6>1. CASE valid[p].round <= m.vr
            BY <6>1, <5>4, <5>5, <1>0 DEF Rounds
          <6>2. CASE valid[p].value = m.value
            <7>1. SUFFICES ASSUME valid[p].round >= r PROVE FALSE
              BY <1>0
            <7>2. valid[p].round # -1 /\ valid[p].round \in Rounds
              BY <7>1, <1>0
            <7>3. SmallIn(sent, valid[p].round, m.value)
              BY <6>2, <7>2 DEF Helpers, ValidHasQuorum
            <7>4. QED
              BY <1>1, <5>2, <7>1, <7>2, <7>3, NoSmallConflict DEF Helpers
          <6>3. QED
            BY <5>1, <6>1, <6>2
        <5>7. QED
          BY <5>2, <5>6 DEF Tainted, Escaped
      <4>5. QED
        BY <4>3, <4>4
    <3>5. QED
      BY <3>3, <3>4 DEF Tainted
  <2>5. ASSUME NEW p \in Correct, Observation(p) PROVE T2 \subseteq T
    <3>1. round' = round /\ sent' = sent
      BY <2>5 DEF Observation
    <3>2. Escaped(round', valid', r) \subseteq Escaped(round, valid, r)
      BY <3>1, <1>5 DEF Escaped
    <3>3. QED
      BY <3>1, <3>2 DEF Tainted
  <2>6. ASSUME NEW p \in Correct, OnTimeoutPropose(p) PROVE T2 \subseteq T
    <3>1. round' = round /\ valid' = valid /\ sent' = sent \cup {Precommit(p, round[p], nil)}
      BY <2>6 DEF OnTimeoutPropose
    <3>2. OtherAbove(sent', r, v) \subseteq OtherAbove(sent, r, v)
      BY <3>1, NewPrecommitFields, NilNotAValue DEF OtherAbove
    <3>3. QED
      BY <3>1, <3>2 DEF Tainted
  <2>7. ASSUME NEW p \in Correct, OnTimeoutPrecommit(p)
        PROVE  \/ T2 \subseteq T
               \/ T2 \subseteq T \cup {p} /\ p \in B /\ Cardinality(B) <= f
    <3>1. PICK r0 \in Rounds :
            /\ LargeAnyQuorum(r0)
            /\ r0 >= round[p]
            /\ IF LearnsAt(p, r0)
               THEN \E w \in Values : /\ SmallQuorum(r0, w)
                                      /\ valid' = [valid EXCEPT ![p] = [round |-> r0, value |-> w]]
               ELSE valid' = valid
            /\ round' = [round EXCEPT ![p] = r0 + 1]
      BY <2>7 DEF OnTimeoutPrecommit, LearnsAt
    <3>2. sent' = sent
      BY <2>7 DEF OnTimeoutPrecommit
    <3>3. OtherAbove(sent', r, v) = OtherAbove(sent, r, v)
      BY <3>2
    <3>4. /\ round'[p] = r0 + 1
          /\ \A q \in Correct \ {p} : round'[q] = round[q]
      BY <3>1, <1>0
    <3>5. \A q \in Correct \ {p} :
            q \in Escaped(round', valid', r) => q \in Escaped(round, valid, r)
      BY <3>4, <1>5
    <3>6. CASE round[p] > r \/ r0 + 1 <= r
      <4>1. p \in Escaped(round', valid', r) => p \in Escaped(round, valid, r)
        <5>1. CASE round[p] > r
          BY <5>1, <1>0, StepFacts DEF Helpers, StepGrows, Escaped
        <5>2. CASE r0 + 1 <= r
          BY <5>2, <3>4, <1>0 DEF Escaped, Rounds
        <5>3. QED
          BY <3>6, <5>1, <5>2
      <4>2. T2 \subseteq T
        BY <3>3, <3>5, <4>1 DEF Tainted, Escaped
      <4>3. QED
        BY <4>2
    \* p stood in round r and leaves it through its quorum. L49 makes it
    \* learn, because CanCommitLearns gives a small quorum for v in round r.
    <3>7. CASE round[p] <= r /\ r0 = r
      <4>1. LargeAnyIn(sent, r)
        BY <3>1, <3>7, QuorumEq
      <4>2. SmallIn(sent, r, v)
        BY <1>1, <4>1, CanCommitLearns DEF Helpers
      <4>3. valid'[p].round >= r
        <5>1. CASE valid[p].round < r
          <6>1. LearnsAt(p, r0)
            BY <3>7, <4>2, <5>1, QuorumEq DEF LearnsAt
          <6>2. PICK w \in Values : valid' = [valid EXCEPT ![p] = [round |-> r0, value |-> w]]
            BY <3>1, <6>1
          <6>3. QED
            BY <6>2, <3>7, <1>0
        <5>2. CASE valid[p].round >= r
          BY <5>2, <1>0, StepFacts DEF Helpers, StepGrows
        <5>3. QED
          BY <5>1, <5>2, <1>0
      <4>4. p \notin Escaped(round', valid', r)
        BY <4>3, <1>0 DEF Escaped
      <4>5. T2 \subseteq T
        BY <3>3, <3>5, <4>4 DEF Tainted, Escaped
      <4>6. QED
        BY <4>5
    \* p skips round r. The quorum of round r0 leaves at most f correct
    \* processes at or below r.
    <3>8. CASE round[p] <= r /\ r0 > r
      <4>1. LargeAnyIn(sent, r0)
        BY <3>1, QuorumEq
      <4>2. Cardinality(B) <= f
        BY <4>1, <3>8, SkipBelowBound DEF Helpers
      <4>3. p \in B
        BY <3>8 DEF Below
      <4>4. T2 \subseteq T \cup {p}
        BY <3>3, <3>5 DEF Tainted, Escaped
      <4>5. QED
        BY <4>2, <4>3, <4>4
    <3>9. QED
      BY <3>1, <3>6, <3>7, <3>8, <1>0 DEF Rounds
  <2>8. ASSUME NEW p \in Correct, NEW x \in Values, Decision(p, x) PROVE T2 \subseteq T
    BY <2>8 DEF Decision
  <2>9. ASSUME NEW p \in Faulty, FaultyStep(p) PROVE T2 \subseteq T
    <3>1. PICK m : m.sender = p /\ sent' = sent \cup {m}
      BY <2>9 DEF FaultyStep
    <3>2. round' = round /\ valid' = valid
      BY <2>9 DEF FaultyStep
    <3>3. p \notin Correct
      BY DEF Correct
    <3>4. OtherAbove(sent', r, v) \subseteq OtherAbove(sent, r, v)
      BY <3>1, <3>3 DEF OtherAbove
    <3>5. QED
      BY <3>2, <3>4 DEF Tainted
  <2>10. QED
    BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9 DEF Next
<1>7. CASE T2 \subseteq T
  BY <1>2, <1>3, <1>4, <1>7, FrameMono
<1>8. CASE \E p \in Correct : T2 \subseteq T \cup {p} /\ p \in B /\ Cardinality(B) <= f
  <2>1. PICK p \in Correct : T2 \subseteq T \cup {p} /\ p \in B /\ Cardinality(B) <= f
    BY <1>8
  <2>2. QED
    BY <1>2, <1>3, <1>4, <2>1, FrameSkip
<1>9. QED
  BY <1>6, <1>7, <1>8

THEOREM EscapeInvThm == Spec => []EscapeInv
<1>1. Init => EscapeInv
  BY InitEscape
<1>2. Helpers /\ Helpers' /\ EscapeInv /\ [Next]_vars => EscapeInv'
  BY EscapeStep
<1>3. QED
  BY <1>1, <1>2, HelpersInv, PTL DEF Spec

THEOREM AgreementThm == Spec => []Agreement
<1>1. Helpers /\ EscapeInv => Agreement
  BY AgreementFromInv
<1>2. QED
  BY <1>1, HelpersInv, EscapeInvThm, PTL

\* NoConflictingPolka as a state lemma. n - f precommits for v in round r1
\* leave no 2f + 1 precommits for another value in a round r2 >= r1.
LEMMA NoConflictingPolkaFromInv ==
  ASSUME Helpers, EscapeInv
  PROVE  NoConflictingPolka
<1> SUFFICES ASSUME NEW r1 \in Rounds, NEW r2 \in Rounds, NEW v \in Values, NEW w \in Values,
                    r2 >= r1, LargeIn(sent, r1, v), SmallIn(sent, r2, w)
             PROVE  v = w
  BY DEF NoConflictingPolka
<1>1. CanCommit(sent, r1, v)
  BY LargeImpliesCanCommit DEF Helpers
<1>2. QED
  BY <1>1, NoSmallConflict DEF Helpers

\* The statement that the proof of Lemma 2 of the paper establishes.
THEOREM NoConflictingPolkaThm == Spec => []NoConflictingPolka
<1>1. Helpers /\ EscapeInv => NoConflictingPolka
  BY NoConflictingPolkaFromInv
<1>2. QED
  BY <1>1, HelpersInv, EscapeInvThm, PTL
=============================================================================
