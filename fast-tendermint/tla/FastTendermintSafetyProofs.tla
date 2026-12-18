------------------ MODULE FastTendermintSafetyProofs ------------------
(***************************************************************************)
(* Two more safety theorems for Algorithm 1.                               *)
(*                                                                         *)
(*   Spec => []Validity       Theorem 4 of the paper                       *)
(*   Spec => []ValidBounded   valid_p.round <= round_p                     *)
(*                                                                         *)
(* Both use Helpers from FastTendermintProofs as a supporting              *)
(* invariant. NO PROOF HERE UNFOLDS Messages, for the reason given in that *)
(* module.                                                                 *)
(***************************************************************************)
EXTENDS FastTendermintProofs, FiniteSetTheorems, TLAPS

(***************************************************************************)
(* Validity                                                                *)
(***************************************************************************)

\* A small quorum in round r for x has a correct sender.
LEMMA SmallHasCorrectPrecommit ==
  ASSUME SentSenders, NEW r, NEW x, SmallIn(sent, r, x)
  PROVE  \E m \in sent : /\ m.type = "PRECOMMIT"
                         /\ m.sender \in Correct
                         /\ m.round = r
                         /\ m.value = x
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
  BY <1>4, <1>5

\* A large quorum is a small quorum.
LEMMA LargeInIsSmallIn ==
  ASSUME SentSenders, NEW r, NEW x, LargeIn(sent, r, x)
  PROVE  SmallIn(sent, r, x)
<1>1. Cardinality(SendersIn(sent, r, x)) \in Nat
  BY SendersInProcesses, SubsetOfProcesses DEF SentSenders
<1>2. QED
  BY <1>1, LargeIsSmall, ProcessesFacts DEF LargeIn, SmallIn

\* A step that adds no precommit of a correct process and leaves decision
\* unchanged keeps ValidityInv.
LEMMA ValidityFrame ==
  ASSUME PrecommitValid, Validity, NEW M,
         sent' \subseteq sent \cup M,
         \A m \in M : m.type = "PRECOMMIT" /\ m.sender \in Correct => m.value \notin Values,
         decision' = decision
  PROVE  PrecommitValid' /\ Validity'
  BY DEF PrecommitValid, Validity

LEMMA ValidityStep ==
  ASSUME Helpers, PrecommitValid, Validity, [Next]_vars
  PROVE  PrecommitValid' /\ Validity'
<1>0. /\ decision \in [Correct -> Values \cup {nil}]
      /\ SentSenders
  BY DEF Helpers, LocalTypeOK
<1>1. CASE UNCHANGED vars
  BY <1>1 DEF vars, PrecommitValid, Validity
<1>2. ASSUME NEW p \in Correct, Propose(p) PROVE PrecommitValid' /\ Validity'
  <2>1. PICK vp, v : sent' = sent \cup {Proposal(p, round[p], v, vp)}
    BY <1>2 DEF Propose
  <2>2. Proposal(p, round[p], v, vp).type = "PROPOSAL"
    BY NewProposalFields
  <2>3. QED
    BY <1>2, <2>1, <2>2, ValidityFrame DEF Propose
<1>3. ASSUME NEW p \in Correct, FreshProposal(p) PROVE PrecommitValid' /\ Validity'
  <2>1. PICK m \in ProposalsFromProposerAt(round[p]) :
          \/ Validate(m.value) /\ sent' = sent \cup {Precommit(p, round[p], m.value)}
          \/ sent' = sent \cup {Precommit(p, round[p], nil)}
    BY <1>3 DEF FreshProposal
  <2>2. decision' = decision
    BY <1>3 DEF FreshProposal
  <2>3. CASE Validate(m.value) /\ sent' = sent \cup {Precommit(p, round[p], m.value)}
    BY <2>2, <2>3, NewPrecommitFields DEF PrecommitValid, Validity
  <2>4. CASE sent' = sent \cup {Precommit(p, round[p], nil)}
    BY <2>2, <2>4, NewPrecommitFields, NilNotAValue, ValidityFrame
  <2>5. QED
    BY <2>1, <2>3, <2>4
<1>4. ASSUME NEW p \in Correct, ReProposal(p) PROVE PrecommitValid' /\ Validity'
  <2>1. PICK m \in ProposalsFromProposerAt(round[p]) :
          /\ SmallQuorum(m.vr, m.value)
          /\ \/ sent' = sent \cup {Precommit(p, round[p], m.value)}
             \/ sent' = sent \cup {Precommit(p, round[p], nil)}
    BY <1>4 DEF ReProposal
  <2>2. decision' = decision
    BY <1>4 DEF ReProposal
  <2>3. m.value \in Values => Validate(m.value)
    <3>1. PICK mm \in sent : /\ mm.type = "PRECOMMIT"
                             /\ mm.sender \in Correct
                             /\ mm.round = m.vr
                             /\ mm.value = m.value
      BY <1>0, <2>1, QuorumEq, SmallHasCorrectPrecommit
    <3>2. QED
      BY <3>1 DEF PrecommitValid
  <2>4. CASE sent' = sent \cup {Precommit(p, round[p], m.value)}
    BY <2>2, <2>3, <2>4, NewPrecommitFields DEF PrecommitValid, Validity
  <2>5. CASE sent' = sent \cup {Precommit(p, round[p], nil)}
    BY <2>2, <2>5, NewPrecommitFields, NilNotAValue, ValidityFrame
  <2>6. QED
    BY <2>1, <2>4, <2>5
<1>5. ASSUME NEW p \in Correct, Observation(p) PROVE PrecommitValid' /\ Validity'
  BY <1>5 DEF Observation, PrecommitValid, Validity
<1>6. ASSUME NEW p \in Correct, OnTimeoutPropose(p) PROVE PrecommitValid' /\ Validity'
  <2>1. /\ sent' = sent \cup {Precommit(p, round[p], nil)}
        /\ decision' = decision
    BY <1>6 DEF OnTimeoutPropose
  <2>2. QED
    BY <2>1, NewPrecommitFields, NilNotAValue, ValidityFrame
<1>7. ASSUME NEW p \in Correct, OnTimeoutPrecommit(p) PROVE PrecommitValid' /\ Validity'
  BY <1>7 DEF OnTimeoutPrecommit, PrecommitValid, Validity
<1>8. ASSUME NEW p \in Correct, NEW x \in Values, Decision(p, x)
      PROVE  PrecommitValid' /\ Validity'
  <2>1. /\ sent' = sent
        /\ decision' = [decision EXCEPT ![p] = x]
        /\ \E rp \in Rounds : LargeQuorum(rp, x)
    BY <1>8 DEF Decision
  <2>2. Validate(x)
    <3>1. PICK rp \in Rounds : SmallIn(sent, rp, x)
      BY <1>0, <2>1, QuorumEq, LargeInIsSmallIn
    <3>2. PICK mm \in sent : /\ mm.type = "PRECOMMIT"
                             /\ mm.sender \in Correct
                             /\ mm.value = x
      BY <1>0, <3>1, SmallHasCorrectPrecommit
    <3>3. QED
      BY <3>2 DEF PrecommitValid
  <2>3. PrecommitValid'
    BY <2>1 DEF PrecommitValid
  <2>4. Validity'
    <3>1. SUFFICES ASSUME NEW q \in Correct, decision'[q] # nil
                   PROVE  Validate(decision'[q])
      BY DEF Validity
    <3>2. CASE q = p
      BY <1>0, <2>1, <2>2, <3>2
    <3>3. CASE q # p
      BY <1>0, <2>1, <3>1, <3>3 DEF Validity
    <3>4. QED
      BY <3>2, <3>3
  <2>5. QED
    BY <2>3, <2>4
<1>9. ASSUME NEW p \in Faulty, FaultyStep(p) PROVE PrecommitValid' /\ Validity'
  <2>1. PICK m : /\ m.sender = p
                 /\ sent' = sent \cup {m}
                 /\ decision' = decision
    BY <1>9 DEF FaultyStep
  <2>2. m.sender \notin Correct
    BY <2>1 DEF Correct
  <2>3. QED
    BY <2>1, <2>2, ValidityFrame
<1>10. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9 DEF Next

LEMMA InitValidity ==
  ASSUME Init
  PROVE  ValidityInv
  BY DEF Init, ValidityInv, PrecommitValid, Validity

THEOREM ValidityInvThm == Spec => []ValidityInv
<1>1. Init => ValidityInv
  BY InitValidity
<1>2. Helpers /\ ValidityInv /\ [Next]_vars => ValidityInv'
  BY ValidityStep DEF ValidityInv
<1>3. QED
  BY <1>1, <1>2, HelpersInv, PTL DEF Spec

\* Theorem 4 of the paper.
THEOREM ValidityThm == Spec => []Validity
<1>1. ValidityInv => Validity
  BY DEF ValidityInv
<1>2. QED
  BY <1>1, ValidityInvThm, PTL

(***************************************************************************)
(* valid_p.round <= round_p                                                *)
(*                                                                         *)
(* L27 writes vr < round_p, L33 writes round_p, L41 writes r < round_p     *)
(* (the bound of L40), and L49 writes the timeout round r in the step that *)
(* sets round_p to r + 1.                                                  *)
(***************************************************************************)
LEMMA ValidBoundedStep ==
  ASSUME Helpers, ValidBounded, [Next]_vars
  PROVE  ValidBounded'
<1>0. /\ round \in [Correct -> Nat]
      /\ valid \in [Correct -> [round : Rounds \cup {-1}, value : ValueUniverse(sent)]]
      /\ \A q \in Correct : valid[q].round \in Int /\ valid[q].round <= round[q]
  BY DEF Helpers, LocalTypeOK, Rounds, ValidBounded
<1>1. CASE UNCHANGED vars
  BY <1>1 DEF vars, ValidBounded
<1>2. ASSUME NEW p \in Correct, Propose(p) PROVE ValidBounded'
  <2>1. PICK vp \in ValidType :
          /\ vp = valid[p] \/ vp.round < round[p]
          /\ valid' = [valid EXCEPT ![p] = vp]
          /\ round' = round
    BY <1>2 DEF Propose, WaitForValidResult
  <2>2. valid'[p].round <= round[p]
    BY <1>0, <2>1
  <2>3. \A q \in Correct : valid'[q].round <= round'[q]
    <3>1. SUFFICES ASSUME NEW q \in Correct PROVE valid'[q].round <= round'[q]
      OBVIOUS
    <3>2. CASE q = p
      BY <2>1, <2>2, <3>2
    <3>3. CASE q # p
      BY <1>0, <2>1, <3>3
    <3>4. QED
      BY <3>2, <3>3
  <2>4. QED
    BY <2>3 DEF ValidBounded
<1>3. ASSUME NEW p \in Correct, FreshProposal(p) PROVE ValidBounded'
  BY <1>3 DEF FreshProposal, ValidBounded
<1>4. ASSUME NEW p \in Correct, ReProposal(p) PROVE ValidBounded'
  <2>1. PICK m \in sent :
          /\ SmallQuorum(m.vr, m.value)
          /\ 0 <= m.vr /\ m.vr < round[p]
          /\ \/ valid' = valid
             \/ valid' = [valid EXCEPT ![p] = [round |-> m.vr, value |-> m.value]]
    BY <1>4 DEF ReProposal, ProposalsFromProposerAt
  <2>2. m.vr \in Rounds
    BY <2>1, QuorumEq, SmallQuorumRound DEF Helpers
  <2>3. round' = round
    BY <1>4 DEF ReProposal
  <2>4. \A q \in Correct : valid'[q].round <= round'[q]
    <3>1. SUFFICES ASSUME NEW q \in Correct PROVE valid'[q].round <= round'[q]
      OBVIOUS
    <3>2. CASE valid' = valid
      BY <1>0, <2>3, <3>2
    <3>3. CASE q = p /\ valid' = [valid EXCEPT ![p] = [round |-> m.vr, value |-> m.value]]
      BY <1>0, <2>1, <2>2, <2>3, <3>3 DEF Rounds
    <3>4. CASE q # p /\ valid' = [valid EXCEPT ![p] = [round |-> m.vr, value |-> m.value]]
      BY <1>0, <2>3, <3>4
    <3>5. QED
      BY <2>1, <3>2, <3>3, <3>4
  <2>5. QED
    BY <2>4 DEF ValidBounded
<1>5. ASSUME NEW p \in Correct, Observation(p) PROVE ValidBounded'
  <2>1. PICK v \in Values : valid' = [valid EXCEPT ![p] = [round |-> round[p], value |-> v]]
    BY <1>5 DEF Observation
  <2>2. round' = round
    BY <1>5 DEF Observation
  <2>3. \A q \in Correct : valid'[q].round <= round'[q]
    <3>1. SUFFICES ASSUME NEW q \in Correct PROVE valid'[q].round <= round'[q]
      OBVIOUS
    <3>2. CASE q = p
      BY <1>0, <2>1, <2>2, <3>2
    <3>3. CASE q # p
      BY <1>0, <2>1, <2>2, <3>3
    <3>4. QED
      BY <3>2, <3>3
  <2>4. QED
    BY <2>3 DEF ValidBounded
<1>6. ASSUME NEW p \in Correct, OnTimeoutPropose(p) PROVE ValidBounded'
  BY <1>6 DEF OnTimeoutPropose, ValidBounded
<1>7. ASSUME NEW p \in Correct, OnTimeoutPrecommit(p) PROVE ValidBounded'
  <2>1. PICK r0 \in Rounds :
          /\ r0 >= round[p]
          /\ \/ valid' = valid
             \/ \E v \in Values : valid' = [valid EXCEPT ![p] = [round |-> r0, value |-> v]]
          /\ round' = [round EXCEPT ![p] = r0 + 1]
    BY <1>7 DEF OnTimeoutPrecommit
  <2>2. \A q \in Correct : valid'[q].round <= round'[q]
    <3>1. SUFFICES ASSUME NEW q \in Correct PROVE valid'[q].round <= round'[q]
      OBVIOUS
    <3>2. CASE q = p
      <4>1. round'[p] = r0 + 1
        BY <1>0, <2>1
      <4>2. valid'[p].round <= r0
        BY <1>0, <2>1 DEF Rounds
      <4>3. QED
        BY <1>0, <2>1, <4>1, <4>2, <3>2 DEF Rounds
    <3>3. CASE q # p
      BY <1>0, <2>1, <3>3
    <3>4. QED
      BY <3>2, <3>3
  <2>3. QED
    BY <2>2 DEF ValidBounded
<1>8. ASSUME NEW p \in Correct, NEW x \in Values, Decision(p, x) PROVE ValidBounded'
  BY <1>8 DEF Decision, ValidBounded
<1>9. ASSUME NEW p \in Faulty, FaultyStep(p) PROVE ValidBounded'
  BY <1>9 DEF FaultyStep, ValidBounded
<1>10. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9 DEF Next

LEMMA InitValidBounded ==
  ASSUME Init
  PROVE  ValidBounded
  BY DEF Init, ValidBounded, Rounds

THEOREM ValidBoundedThm == Spec => []ValidBounded
<1>1. Init => ValidBounded
  BY InitValidBounded
<1>2. Helpers /\ ValidBounded /\ [Next]_vars => ValidBounded'
  BY ValidBoundedStep
<1>3. QED
  BY <1>1, <1>2, HelpersInv, PTL DEF Spec
=============================================================================
