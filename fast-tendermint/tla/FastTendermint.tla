----------------------- MODULE FastTendermint -----------------------
(***************************************************************************)
(* Fast Tendermint, one height.                                            *)
(*                                                                         *)
(* Source: "Fast Tendermint: Speeding Up a Foundational Consensus          *)
(* Protocol", Preston Vander Vos and Daniel Cason, arXiv:2608.13434v2.     *)
(* A transcription is in ../paper/fast-tendermint-v2.md.                   *)
(*                                                                         *)
(* Every conjunct below carries a comment that names the Algorithm 1 line  *)
(* it comes from. "L18" means line 18 of Algorithm 1 of v2. "Sec 2"        *)
(* means section 2 of the paper. A conjunct with no line reference is one  *)
(* that the pseudo-code does not state, and each of those says why it is   *)
(* there.                                                                  *)
(*                                                                         *)
(* CHANGES FROM THE FIRST VERSION OF THE PAPER                             *)
(*                                                                         *)
(* Algorithm 1 of v2 has two changes from v1. Lines 1 to 47 keep their     *)
(* numbers.                                                                *)
(*                                                                         *)
(*   1. L40 has an upper bound: "with round_p > r > valid_p.round".        *)
(*      See WaitForValidResult.                                            *)
(*                                                                         *)
(*   2. OnTimeoutPrecommit has two new lines, L48 and L49, before the call *)
(*      of StartRound, which is now L50:                                   *)
(*                                                                         *)
(*      48: if 2f + 1 <PRECOMMIT, round, id(v)> with round > valid_p.round *)
(*      49:     valid_p <- (round, id(v))                                  *)
(*      50: StartRound(round + 1)                                          *)
(*                                                                         *)
(*      See OnTimeoutPrecommit.                                            *)
(*                                                                         *)
(* SCOPE                                                                   *)
(*                                                                         *)
(* This is a safety specification. It has no clock, no GST, no message     *)
(* delay bound, and no fairness. Stuttering is always permitted. Agreement *)
(* and Validity are stated. Termination is NOT statable here, and a timed  *)
(* layer must be a separate module.                                        *)
(*                                                                         *)
(* WHAT IS NOT MODELLED                                                    *)
(*                                                                         *)
(* The TIMEOUT of L39. This makes the update of WaitForValid OPTIONAL. See *)
(* Propose.                                                                *)
(*                                                                         *)
(* L35. "schedule OnTimeoutPrecommit(r) after timeoutPrecommit(r)" has no  *)
(* untimed content, so lines 34 and 35 become the first two conjuncts of   *)
(* OnTimeoutPrecommit. See that action for why this is sound. A timed      *)
(* layer must split them again.                                            *)
(*                                                                         *)
(* L17. "schedule OnTimeoutPropose(round_p) after timeoutPropose(round_p)" *)
(* needs no record. See OnTimeoutPropose.                                  *)
(*                                                                         *)
(* STEP GRANULARITY                                                        *)
(*                                                                         *)
(* Each `upon` rule and each function of Algorithm 1 is one TLA+ action,   *)
(* and the actions interleave freely. No rule has priority over another.   *)
(* v2 deletes footnote 2 of v1, which gave the observation rule priority.  *)
(* Thus no priority is modelled.                                           *)
(*                                                                         *)
(* The proof of Agreement is in FastTendermintProofs.                      *)
(***************************************************************************)

EXTENDS Integers, FiniteSets

(***************************************************************************)
(* Constants                                                               *)
(***************************************************************************)
CONSTANTS
  Processes,    \* Sec 2: "a system of n processes"
  Faulty,       \* Sec 2: "At most f processes may be Byzantine"
  f,            \* Sec 2: the fault bound
  Values,       \* the values one height may decide
  Validate(_),  \* Sec 2, L19: the predicate validate()
  Proposer,     \* Sec 3: proposer(r), the designated leader of round r
  nil           \* L4, L22: the absent value, written nil in Algorithm 1

\* Sec 2: "correct processes follow the protocol".
Correct == Processes \ Faulty

\* Sec 2: "a system of n processes".
n == Cardinality(Processes)

\* Sec 3: "A height consists of one or more rounds, always starting from
\* round 0." A model bounds this set, because TLC cannot enumerate Nat.
Rounds == Nat

(***************************************************************************)
(* Assumptions on the constants                                            *)
(***************************************************************************)
ASSUME ProcessesFinite   == IsFiniteSet(Processes)
ASSUME ProcessesNonEmpty == Processes # {}

\* Sec 2: "At most f processes may be Byzantine and behave arbitrarily."
ASSUME FaultyType        == Faulty \subseteq Processes
ASSUME FaultBound        == f \in Nat /\ Cardinality(Faulty) <= f

\* Sec 2: "Fast Tendermint requires n > 5f".
ASSUME Resilience        == n > 5 * f

ASSUME ValuesNonEmpty    == Values # {}
ASSUME ValidIsBoolean    == \A v \in Values : Validate(v) \in BOOLEAN
ASSUME ValidNonEmpty     == \E v \in Values : Validate(v)

\* L4 initialises valid_p to (-1, nil) and L22 precommits nil, so nil is
\* distinct from every value.
ASSUME NilNotAValue      == nil \notin Values

\* Sec 3: "Each round is led by a designated process, the proposer."
\* Safety needs no rotation property. Termination does, and Theorem 7 uses
\* it: "the proposer role rotates among all processes".
ASSUME ProposerType      == Proposer \in [Rounds -> Processes]

(***************************************************************************)
(* Messages                                                                *)
(*                                                                         *)
(* Sec 3: "A round in Fast Tendermint consists of two steps: propose and   *)
(* precommit. Each step has an associated message: PROPOSAL and            *)
(* PRECOMMIT."                                                             *)
(*                                                                         *)
(* Both records carry a `sender` field. Sec 2 assumes a PKI, so the sender *)
(* of a message is known, and L18, L24 and L36 all read it. Every quorum   *)
(* in the protocol counts distinct senders.                                *)
(*                                                                         *)
(* Sec 4 assumes id is collision-resistant, so id(v) = id(w) implies       *)
(* v = w. An injection is isomorphic to the identity for every protocol    *)
(* purpose, so id is dropped and every message carries v itself. The       *)
(* remark in Sec 3 that a re-proposal carries id(v) rather than v is a     *)
(* bandwidth optimization with no effect on which steps a process can      *)
(* take, so it is not modelled either.                                     *)
(***************************************************************************)

\* L15: broadcast <PROPOSAL, round_p, proposal, valid_p.round>
Proposal(sender, r, v, vr) ==
  [type |-> "PROPOSAL", sender |-> sender, round |-> r, value |-> v, vr |-> vr]

\* L20, L22, L28, L30, L44: broadcast <PRECOMMIT, round_p, id(v)>
Precommit(sender, r, v) ==
  [type |-> "PRECOMMIT", sender |-> sender, round |-> r, value |-> v]

Proposals ==
  { Proposal(s, r, v, vr) : s \in Processes, r \in Rounds,
                            v \in Values,    vr \in Rounds \cup {-1} }

Precommits ==
  { Precommit(s, r, v) : s \in Processes, r \in Rounds,
                         v \in Values \cup {nil} }

Messages == Proposals \cup Precommits

(***************************************************************************)
(* State                                                                   *)
(*                                                                         *)
(* Faulty processes have no local state, because Sec 2 lets them behave    *)
(* arbitrarily. So the four local variables are functions on Correct.      *)
(*                                                                         *)
(* `sent` is one global monotone set. L15, L20, L22, L28, L30 and L44 all  *)
(* say "broadcast", and Sec 3 notes that "a broadcast also delivers the    *)
(* message to the sender". There are no per-process inboxes and no         *)
(* delivery action. Asynchrony comes from the free interleaving of the     *)
(* actions.                                                                *)
(***************************************************************************)
VARIABLES
  round,        \* L1: round_p
  step,         \* L2: step_p
  valid,        \* L4: valid_p, a (round, value) pair
  decision,     \* L3: decision_p
  sent          \* the broadcast medium

vars == <<round, step, valid, decision, sent>>

\* L2: step_p \in {propose, precommit}
Steps == {"propose", "precommit"}

\* L12: 'proposal <- getValue()'.
getValue == {v \in Values : Validate(v)}

\* L4: valid_p := (-1, nil), commented "(round, id(value))"
ValidType == [round : Rounds \cup {-1}, value : Values \cup {nil}]

TypeOK ==
  /\ round    \in [Correct -> Rounds]
  /\ step     \in [Correct -> Steps]
  /\ valid    \in [Correct -> ValidType]
  /\ decision \in [Correct -> Values \cup {nil}]
  /\ sent     \subseteq Messages

(***************************************************************************)
(* Quorums                                                                 *)
(*                                                                         *)
(* Algorithm 1 states its thresholds as counts of received messages, so    *)
(* they are counts of distinct senders here. There is no quorum constant   *)
(* and no certificate variable. The sender set is computed from `sent`.    *)
(*                                                                         *)
(* Lemma 1 is the intersection fact these two sizes give, and it is a      *)
(* consequence of ASSUME Resilience rather than an assumption of its own.  *)
(* It belongs in the proofs module, not here.                              *)
(***************************************************************************)

\* The senders of a PRECOMMIT for v in round r.
PrecommitSenders(r, v) ==
  { m.sender : m \in { mm \in sent : /\ mm.type  = "PRECOMMIT"
                                     /\ mm.round = r
                                     /\ mm.value = v } }

\* The senders of any PRECOMMIT in round r. This is L34's "*", which
\* includes a precommit for nil.
AnyPrecommitSenders(r) ==
  { m.sender : m \in { mm \in sent : /\ mm.type  = "PRECOMMIT"
                                     /\ mm.round = r } }

\* L24, L32: "2f + 1 <PRECOMMIT, r, id(v)>"
SmallQuorum(r, v) == Cardinality(PrecommitSenders(r, v)) >= 2 * f + 1

\* L36: "n - f <PRECOMMIT, r', id(v)>"
LargeQuorum(r, v) == Cardinality(PrecommitSenders(r, v)) >= n - f

\* L34: "n - f <PRECOMMIT, r, *>"
LargeAnyQuorum(r) == Cardinality(AnyPrecommitSenders(r)) >= n - f

(***************************************************************************)
(* Initial state                                                           *)
(*                                                                         *)
(* L1 to L4 are the declarations. StartRound(0) then runs, and its L7 sets *)
(* step_p to propose. Its proposer branch is left to the Propose action,   *)
(* which is enabled from the initial state.                                *)
(***************************************************************************)
Init ==
  /\ round    = [p \in Correct |-> 0]                     \* L1
  /\ step     = [p \in Correct |-> "propose"]             \* L2 with L7
  /\ decision = [p \in Correct |-> nil]                   \* L3
  /\ valid    = [p \in Correct |-> [round |-> -1, value |-> nil]] \* L4
  /\ sent     = {}

(***************************************************************************)
(* Actions                                                                 *)
(***************************************************************************)

\* TRUE when p has already broadcast a proposal for round r. StartRound
\* runs once per round, so the proposer of r broadcasts at most once there.
\* This needs no variable, because `sent` is monotone.
Proposed(p, r) ==
  \E m \in sent : /\ m.type  = "PROPOSAL"
                  /\ m.sender = p
                  /\ m.round = r

ProposalsFromProposerAt(r) == 
  { m \in sent :  m.type = "PROPOSAL" /\ m.round = r /\ m.sender = Proposer[r] }

(***************************************************************************)
(* WaitForValid: L38 to L41, which L10 calls.                              *)
(*                                                                         *)
(* `valid_p` is the value that valid[p] holds when L11 reads it.           *)
(*                                                                         *)
(* THIS IS INSIDE Propose, and not an action of its own. L38 declares a    *)
(* function, not an `upon` rule, and L10 calls it in the middle of the     *)
(* sequential block that runs from L8 to L15.                              *)
(*                                                                         *)
(* THE LOOP BECOMES ONE UPDATE. L39 loops and L41 assigns a whole pair, so *)
(* only the last assignment is readable at L11. Every pair the loop can    *)
(* end on is a pair (r, id(v)) that holds a small quorum in round r and    *)
(* satisfies L40 against the ORIGINAL valid_p.round, because L40 only ever *)
(* raises that round. One update therefore reaches every result the loop   *)
(* can reach.                                                              *)
(*                                                                         *)
(* r HAS AN UPPER BOUND. L40 of v2 writes "with round_p > r >              *)
(* valid_p.round". L40 of v1 had no upper bound.                           *)
(***************************************************************************)
WaitForValidResult(p, valid_p) ==
  /\ valid[p].round < round[p] - 1                        \* L39: while
  /\ \E r \in Rounds : \E v \in Values :
       /\ r < round[p]                                    \* L40: round_p > r
       /\ r > valid[p].round                              \* L40: r > valid_p.round
       /\ SmallQuorum(r, v)                               \* L40: 2f+1 <PRECOMMIT, r, id(v)>
       /\ valid_p = [round |-> r, value |-> v]            \* L41

(***************************************************************************)
(* Propose: L8 to L15, the proposer branch of StartRound.                  *)
(*                                                                         *)
(* L6 and L7 are in OnTimeoutPrecommit, which is where L50 calls           *)
(* StartRound.                                                             *)
(*                                                                         *)
(* THE WaitForValid UPDATE IS OPTIONAL, and that is the whole of L39's     *)
(* timeout in an untimed module. `! timeout.elapsed()` is unconstrained    *)
(* here, so the loop may run zero times, and `valid_p = valid[p]` is       *)
(* offered beside it. The same disjunct covers the two other ways the loop *)
(* ends without an update: the while condition is already false, or no     *)
(* round holds a small quorum.                                             *)
(*                                                                         *)
(* So this action only ADDS behaviours. It keeps every behaviour of a      *)
(* Propose action with no update of valid.                                 *)
(*                                                                         *)
(* This is a separate action rather than a part of OnTimeoutPrecommit.     *)
(* That only adds behaviours, because it lets the proposer take L32        *)
(* between entering the round and proposing, so it is sound for safety. It *)
(* also removes a special case at round 0, where no StartRound call exists *)
(* to attach it to.                                                        *)
(*                                                                         *)
(* L11 and L12 call getValue(). The paper places no condition on it, so    *)
(* this is a RESTRICTION: getValue returns only a value that Validate      *)
(* accepts. It removes behaviours, and it is safe to do here because       *)
(* Theorem 4 gets validity from L19 at the receivers, not from the         *)
(* proposer. A faulty proposer is still unconstrained.                     *)
(*                                                                         *)
(* L15 needs no case split on the proposal payload. Every update to valid  *)
(* sets both fields together, and none sets the value to nil, so           *)
(* valid_p.value = nil holds exactly when valid_p.round = -1. A fresh      *)
(* proposal therefore carries vr = -1 on its own.                          *)
(***************************************************************************)
Propose(p) ==
  /\ ~ Proposed(p, round[p])                              \* L5 runs once
  /\ Proposer[round[p]] = p                               \* L8
  /\ \E valid_p \in ValidType :
    /\ IF round[p] > 0                                    \* L9
       THEN \/ WaitForValidResult(p, valid_p)             \* L10
            \/ valid_p = valid[p]                         \* L39: the timeout
       ELSE valid_p = valid[p]
    /\ \E v \in IF valid_p.value = nil                    \* L11
                THEN getValue                             \* L12
                ELSE {valid_p.value} :                    \* L13, LL14
         sent' = sent \cup
          {Proposal(p, round[p], v, valid_p.round)}       \* L15
    /\ valid' = [valid EXCEPT ![p] = valid_p]             \* L41
  /\ UNCHANGED <<round, step, decision>>

(***************************************************************************)
(* FreshProposal: L18 to L23, called the fresh-proposal rule in Sec 3.     *)
(***************************************************************************)
FreshProposal(p) ==
  /\ step[p]  = "propose"                                 \* L18: while
  /\ \E m \in ProposalsFromProposerAt(round[p]) :         \* L18: upon
    /\ m.vr = -1
    /\ IF /\ Validate(m.value)                            \* L19
          /\ \/ valid[p].round = -1                       \* L19
             \/ valid[p].value = m.value                  \* L19
        THEN sent' = sent \cup
                {Precommit(p, round[p], m.value)}         \* L20
        ELSE sent' = sent \cup
                {Precommit(p, round[p], nil)}             \* L22
  /\ step' = [step EXCEPT ![p] = "precommit"]             \* L23
  /\ UNCHANGED <<round, valid, decision>>

(***************************************************************************)
(* ReProposal: L24 to L31, called the re-proposal rule in Sec 3.           *)
(***************************************************************************)
ReProposal(p) ==
  /\ step[p] = "propose"                                  \* L24: while
  /\ \E m \in ProposalsFromProposerAt(round[p]) :         \* L24: upon
    /\ 0 <= m.vr /\ m.vr < round[p]                       \* L24: with
    /\ SmallQuorum(m.vr, m.value)                         \* L24: 2f+1 <PRECOMMIT, vr, id(v)>
    /\ IF \/ valid[p].round <= m.vr                       \* L25
          \/ valid[p].value = m.value                     \* L25
       THEN /\ IF valid[p].round <= m.vr                  \* L26
               THEN valid' = [valid EXCEPT ![p] =         \* L27
                      [round |-> m.vr, value |-> m.value]]
               ELSE UNCHANGED valid
            /\ sent' = sent \cup
                {Precommit(p, round[p], m.value)}         \* L28
       ELSE /\ UNCHANGED valid
            /\ sent' = sent \cup
                {Precommit(p, round[p], nil)}             \* L30
  /\ step' = [step EXCEPT ![p] = "precommit"]             \* L31
  /\ UNCHANGED <<round, decision>>

(***************************************************************************)
(* Observation: L32 and L33, called the observation rule in Sec 3.         *)
(*                                                                         *)
(* Two different values can each hold 2f + 1 precommits in one round: two  *)
(* such sender sets need only (2f+1) + (2f+1) - f = 3f + 2 distinct        *)
(* senders, and 3f + 2 <= 5f+1 whenever f >= 1.                            *)
(***************************************************************************)
Observation(p) ==
  /\ round[p] > valid[p].round                            \* L32: with
  /\ \E v \in Values: 
    /\ SmallQuorum(round[p], v)                           \* L32: upon 2f+1 <PRECOMMIT, round_p, id(v)>
    /\ valid' = [valid EXCEPT ![p] =                      \* L33
                  [round |-> round[p], value |-> v]]
  /\ UNCHANGED <<round, step, decision, sent>>

(***************************************************************************)
(* OnTimeoutPropose: L42 to L45.                                           *)
(*                                                                         *)
(* No state records that the timeout was armed, and none is needed.        *)
(*                                                                         *)
(* L17 arms it inside StartRound's else branch, so only a process that is  *)
(* not the proposer of the round has one. That is the first conjunct.      *)
(*                                                                         *)
(* L43 tests round = round_p. The timeout of an older round can never      *)
(* satisfy it, because round_p only increases, so only the current round's *)
(* timeout can fire and the test holds by construction.                    *)
(*                                                                         *)
(* L43 also tests step_p = propose, and L45 sets step_p to precommit. So   *)
(* the action can fire at most once in a round without any record.         *)
(***************************************************************************)
OnTimeoutPropose(p) ==
  /\ Proposer[round[p]] # p                               \* L16, L17: else branch
  /\ step[p] = "propose"                                  \* L43: step_p = propose
  /\ sent' = sent \cup
       {Precommit(p, round[p], nil)}                      \* L44
  /\ step' = [step EXCEPT ![p] = "precommit"]             \* L45
  /\ UNCHANGED <<round, valid, decision>>

(***************************************************************************)
(* OnTimeoutPrecommit: L46 to L50, with L34 and L35 merged into the guard. *)
(* Sec 3 calls L34 the quorum any rule.                                    *)
(*                                                                         *)
(* WHY THE MERGE IS SOUND. L35 arms a timer, and this module has no clock, *)
(* so L35 has no untimed content beyond recording that L34's quorum was    *)
(* seen while r >= round_p held. That record is derivable, in both         *)
(* directions.                                                             *)
(*                                                                         *)
(* A process that holds the record can fire here: `sent` is monotone, so a *)
(* quorum seen when the timer was armed still exists now.                  *)
(*                                                                         *)
(* A process that can fire here could have held the record: the quorum     *)
(* exists now and r >= round_p holds now, so L34 was enabled in this same  *)
(* state, and the process could have armed the timer one step earlier.     *)
(*                                                                         *)
(* L34's "for the first time" needs no record either. L50 sets round_p to  *)
(* r + 1, so r >= round_p fails afterwards and round_p never decreases.    *)
(* The action disarms itself.                                              *)
(*                                                                         *)
(* L48 AND L49 READ THE MESSAGES THAT EXIST WHEN THE TIMEOUT FIRES. That   *)
(* is this step, and the merge does not change them.                       *)
(*                                                                         *)
(* The value of L49 is chosen, not derived. Two values can each have       *)
(* 2f + 1 precommits in one round, so L48 does not identify one value. It  *)
(* identifies one value in the case that Agreement needs: if a value has   *)
(* n - f precommits in round r, then a second value has at most            *)
(* n - (n - f) + f = 2f senders there, which is less than 2f + 1.          *)
(*                                                                         *)
(* Sec 3, "Round skipping", notes that this rule is the only path to a     *)
(* higher round: "the quorum any rule, with an n - f quorum, is the only   *)
(* allowed path to skip rounds." r > round_p is permitted, so a process    *)
(* may skip over rounds it never stood in. L48 tests round r, which is the *)
(* round of the quorum, and not round_p.                                   *)
(***************************************************************************)
OnTimeoutPrecommit(p) ==
  /\ decision[p] = nil                                    \* L47: decision_p = nil
  /\ \E r \in Rounds:
    /\ LargeAnyQuorum(r)                                  \* L34: n-f <PRECOMMIT, r, *>
    /\ r >= round[p]                                      \* L34 and L47: r >= round_p
    /\ IF /\ r > valid[p].round                           \* L48: with round > valid_p.round
          /\ \E v \in Values : SmallQuorum(r, v)          \* L48: 2f+1 <PRECOMMIT, round, id(v)>
       THEN \E v \in Values :
              /\ SmallQuorum(r, v)                        \* L48: 2f+1 <PRECOMMIT, round, id(v)>
              /\ valid' = [valid EXCEPT ![p] =            \* L49
                            [round |-> r, value |-> v]]
       ELSE valid' = valid
    /\ round' = [round EXCEPT ![p] = r + 1]               \* L50 into L6
  /\ step'  = [step  EXCEPT ![p] = "propose"]             \* L50 into L7
  /\ UNCHANGED <<decision, sent>>

(***************************************************************************)
(* Decision: L36 and L37, called the decision rule in Sec 3.               *)
(*                                                                         *)
(* r and rp are INDEPENDENT, and L36 writes them as r and r'. They must    *)
(* be. A value decided after a re-proposal has its n - f precommits in the *)
(* re-proposal round, while the only fresh proposal that carries v is in   *)
(* an earlier round. If the rule required one round, no value could be     *)
(* decided after a re-proposal.                                            *)
(*                                                                         *)
(* Theorem 7 states that the rule is unrestricted by the current round:    *)
(* "Note that this rule is not restricted by the process's current round." *)
(* So there is no condition on round[p] and none on step[p].               *)
(*                                                                         *)
(* L36 has NO decision_p = nil guard, and none is added here. A process    *)
(* may therefore decide twice. Agreement compares the last decision of     *)
(* each process, and the proof shows that every decision has the same      *)
(* value.                                                                  *)
(***************************************************************************)
Decision(p, v) ==
  /\ \E r \in Rounds: 
       \E m \in ProposalsFromProposerAt(r):               \* L36: <PROPOSAL, r, v, -1> from proposer(r)
         m.value = v /\ m.vr = -1
  /\ \E rp \in Rounds: 
       LargeQuorum(rp, v)                                 \* L36: n-f <PRECOMMIT, r', id(v)>
  /\ decision' = [decision EXCEPT ![p] = v]               \* L37
  /\ UNCHANGED <<round, step, valid, sent>>

(***************************************************************************)
(* FaultyStep: Sec 2, and no line of Algorithm 1.                          *)
(*                                                                         *)
(* Sec 2: "At most f processes may be Byzantine and behave arbitrarily."   *)
(*                                                                         *)
(* Sec 2 also assumes a PKI: "protocol messages are signed, public keys    *)
(* are known to all processes, and correct processes only consider         *)
(* messages with valid signatures." That is modelled by pinning m.sender   *)
(* to p, so a faulty process cannot forge another process's message, and   *)
(* by drawing m from Messages, so it cannot produce a malformed one.       *)
(*                                                                         *)
(* Everything else is permitted: any round, any value, any number of       *)
(* messages over time, and any equivocation.                               *)
(***************************************************************************)
FaultyStep(p) ==
  /\ \E m \in Messages :
       /\ m.sender = p
       /\ sent' = sent \cup {m}
  /\ UNCHANGED <<round, step, valid, decision>>

(***************************************************************************)
(* Next-state relation and specification                                   *)
(***************************************************************************)
Next ==
  \/ \E p \in Correct :
    \/ Propose(p)
    \/ FreshProposal(p)
    \/ ReProposal(p)
    \/ Observation(p)
    \/ OnTimeoutPropose(p)
    \/ OnTimeoutPrecommit(p)
    \/ \E v \in Values : Decision(p, v)
  \/ \E p \in Faulty : FaultyStep(p)

Spec == Init /\ [][Next]_vars

(***************************************************************************)
(* Properties                                                              *)
(*                                                                         *)
(* Sec 2 states three. Termination is not statable in an untimed module.   *)
(***************************************************************************)

\* Sec 2: "Agreement (safety): No two correct processes decide on
\* different values."
Agreement ==
  \A p, q \in Correct :
    decision[p] # nil /\ decision[q] # nil => decision[p] = decision[q]

\* Sec 2: "Validity (safety): Decided values satisfy the
\* application-specific predicate validate()."
Validity ==
  \A p \in Correct : decision[p] # nil => Validate(decision[p])

=============================================================================
