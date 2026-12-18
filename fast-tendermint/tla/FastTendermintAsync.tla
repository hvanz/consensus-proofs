--------------------- MODULE FastTendermintAsync ---------------------
(***************************************************************************)
(* The asynchronous layer of Algorithm 1, with L34 split from L46.         *)
(*                                                                         *)
(* This module extends FastTendermint. The timed module                    *)
(* FastTendermintPartialSync extends it in turn and adds clocks.           *)
(* Every action here matches Algorithm 1, one to one. Each                 *)
(* action that FastTendermint.tla defines and this module does not         *)
(* change is used as it is.                                                *)
(*                                                                         *)
(* FOUR CHANGES FROM Spec                                                  *)
(*                                                                         *)
(* 1. OnTimeoutPrecommit becomes two actions. QuorumAny does L34 and L35.  *)
(*    OnTimeoutPrecommitAt does L46 to L50. Spec merges them, and a timed  *)
(*    module must split them.                                              *)
(*                                                                         *)
(* 2. A new variable pc records, for each correct process and each round,  *)
(*    whether L35 armed the timer of that round and whether it expired.    *)
(*    "off" means that L34 did not fire. "on" means that the timer is      *)
(*    armed. "done" means that it expired.                                 *)
(*                                                                         *)
(* 3. L34 and L48 read a set E of precommits of round r that the step      *)
(*    chooses. E models the precommits that the process received. L48      *)
(*    counts in E, and not in all of `sent`.                               *)
(*                                                                         *)
(* 4. WaitForValid is an action of its own, WaitForValidStep, and Propose  *)
(*    does not update valid. The new Propose is ProposeAsync.              *)
(*                                                                         *)
(* WHY CHANGE 4                                                            *)
(*                                                                         *)
(* In Propose, the proposer updates valid and sends in one step. L39 to    *)
(* L41 is a loop that other rules can interrupt. A timed module must let   *)
(* other rules run during the wait, so the update must be a separate step. *)
(* ProposeAsync reads valid[p] at L11, as it is when the loop ends.        *)
(*                                                                         *)
(* NO OPERATOR HERE READS THE SHAPE OF A MESSAGE. An operator reads        *)
(* fields only. The proofs need this, as in FastTendermintInv.tla.         *)
(***************************************************************************)

EXTENDS FastTendermint

VARIABLE pc

\* The state of the timer of one round. See change 2 above.
PcStates == {"off", "on", "done"}

asyncVars == <<round, step, valid, decision, sent, pc>>

PcTypeOK == pc \in [Correct -> [Rounds -> PcStates]]

(***************************************************************************)
(* Quorums over a message set E                                            *)
(*                                                                         *)
(* The bodies are the bodies of SendersIn and the other operators of       *)
(* FastTendermintInv, with E in place of the set. The timed module         *)
(* uses them over the messages that a process received.                    *)
(***************************************************************************)
SendersAmong(E, r, v) ==
  { m.sender : m \in { mm \in E : /\ mm.type  = "PRECOMMIT"
                                  /\ mm.round = r
                                  /\ mm.value = v } }

AnySendersAmong(E, r) ==
  { m.sender : m \in { mm \in E : /\ mm.type  = "PRECOMMIT"
                                  /\ mm.round = r } }

SmallAmong(E, r, v)  == Cardinality(SendersAmong(E, r, v)) >= 2 * f + 1
LargeAmong(E, r, v)  == Cardinality(SendersAmong(E, r, v)) >= n - f
LargeAnyAmong(E, r)  == Cardinality(AnySendersAmong(E, r)) >= n - f

(***************************************************************************)
(* ProposeAsync: L8 and L11 to L15, the proposer branch of StartRound.     *)
(*                                                                         *)
(* L9 and L10 are in WaitForValidStep. This action reads valid[p] as it is *)
(* at L11, and it does not write valid.                                    *)
(*                                                                         *)
(* L11 and L12 call getValue, as in Propose. This is the same restriction  *)
(* to values that Validate accepts, and the same reason.                   *)
(*                                                                         *)
(* L15 needs no case split on the proposal payload. valid[p].value is nil  *)
(* exactly when valid[p].round is -1, so the proposal carries vr = -1 for  *)
(* a fresh value on its own.                                               *)
(***************************************************************************)
ProposeAsync(p) ==
  /\ ~ Proposed(p, round[p])                              \* L5 runs once
  /\ Proposer[round[p]] = p                               \* L8
  /\ \E v \in IF valid[p].value = nil                     \* L11
              THEN getValue                               \* L12
              ELSE {valid[p].value} :                     \* L13, L14
       sent' = sent \cup
        {Proposal(p, round[p], v, valid[p].round)}        \* L15
  /\ UNCHANGED <<round, step, valid, decision, pc>>

(***************************************************************************)
(* WaitForValidStep: L39 to L41, which L10 calls.                          *)
(*                                                                         *)
(* One step can reach the final value of the loop. L39 loops and L41       *)
(* assigns a whole pair, so only the last assignment counts. See           *)
(* WaitForValidResult in FastTendermint.tla.                               *)
(*                                                                         *)
(* This is an action of its own, and the proposer may take other steps     *)
(* before and after it. This action and ProposeAsync both read round[p]. A *)
(* round change gives them the new round, so they then act for the new     *)
(* round. The step may also never run, which models the timeout of L39.    *)
(*                                                                         *)
(* r HAS AN UPPER BOUND. L40 states round_p > r.                           *)
(***************************************************************************)
WaitForValidStep(p) ==
  /\ Proposer[round[p]] = p                               \* L8
  /\ round[p] > 0                                         \* L9
  /\ ~ Proposed(p, round[p])                              \* L5 runs once
  /\ valid[p].round < round[p] - 1                        \* L39: while
  /\ \E r \in Rounds : \E v \in Values :
       /\ r < round[p]                                    \* L40: round_p > r
       /\ r > valid[p].round                              \* L40: r > valid_p.round
       /\ SmallQuorum(r, v)                               \* L40: 2f+1 <PRECOMMIT, r, id(v)>
       /\ valid' = [valid EXCEPT ![p] =                   \* L41
                     [round |-> r, value |-> v]]
  /\ UNCHANGED <<round, step, decision, sent, pc>>

(***************************************************************************)
(* QuorumAny: L34 and L35, the quorum any rule.                            *)
(*                                                                         *)
(* The guard pc[p][r] = "off" is "for the first time" of L34. L35 sets     *)
(* pc[p][r] to "on", which arms the timer.                                 *)
(*                                                                         *)
(* E is the set of precommits that p received. It holds only precommits of *)
(* round r. The step draws it from the subsets of `sent` that have this    *)
(* shape. TLC can enumerate it.                                            *)
(*                                                                         *)
(* L34 has no condition on decision[p], and none is added.                 *)
(***************************************************************************)
QuorumAny(p, r) ==
  /\ pc[p][r] = "off"                                     \* L34: for the first time
  /\ r >= round[p]                                        \* L34: with
  /\ \E E \in SUBSET { m \in sent : /\ m.type  = "PRECOMMIT"
                                    /\ m.round = r } :
       LargeAnyAmong(E, r)                                \* L34: n-f <PRECOMMIT, r, *>
  /\ pc' = [pc EXCEPT ![p][r] = "on"]                     \* L35
  /\ UNCHANGED <<round, step, valid, decision, sent>>

(***************************************************************************)
(* OnTimeoutPrecommitAt: L46 to L50, for the timer of round r.             *)
(*                                                                         *)
(* The expiry of the timer always happens, and it sets pc[p][r] to "done". *)
(* The test of L47 then decides whether the body runs. If the test fails,  *)
(* the expiry changes nothing else.                                        *)
(*                                                                         *)
(* L48 READS THE PRECOMMITS THAT p HAS WHEN THE TIMER EXPIRES. E is that   *)
(* set. It holds the n - f precommits of round r that L34 saw, because a   *)
(* process does not lose a message. So E has LargeAnyAmong(E, r).          *)
(*                                                                         *)
(* L49 uses the same value as Spec: if some value has 2f + 1 precommits in *)
(* E, the step chooses one. Two values can each have 2f + 1 precommits, so *)
(* the choice is free.                                                     *)
(***************************************************************************)
OnTimeoutPrecommitAt(p, r) ==
  /\ pc[p][r] = "on"                                      \* L46: the timer expires
  /\ pc' = [pc EXCEPT ![p][r] = "done"]
  /\ IF /\ r >= round[p]                                  \* L47: r >= round_p
        /\ decision[p] = nil                              \* L47: decision_p = nil
     THEN /\ \E E \in SUBSET { m \in sent : /\ m.type  = "PRECOMMIT"
                                          /\ m.round = r } :
               /\ LargeAnyAmong(E, r)                     \* the precommits of L34
               /\ IF /\ r > valid[p].round                \* L48: with round > valid_p.round
                     /\ \E v \in Values : SmallAmong(E, r, v) \* L48: 2f+1 <PRECOMMIT, round, id(v)>
                  THEN \E v \in Values :
                         /\ SmallAmong(E, r, v)           \* L48
                         /\ valid' = [valid EXCEPT ![p] = \* L49
                                       [round |-> r, value |-> v]]
                  ELSE UNCHANGED valid
          /\ round' = [round EXCEPT ![p] = r + 1]         \* L50 into L6
          /\ step'  = [step  EXCEPT ![p] = "propose"]     \* L50 into L7
     ELSE UNCHANGED <<round, step, valid>>
  /\ UNCHANGED <<decision, sent>>

(***************************************************************************)
(* Initial state, next-state relation and specification                    *)
(*                                                                         *)
(* The actions of FastTendermint.tla do not mention pc, so each one here   *)
(* leaves it unchanged.                                                    *)
(***************************************************************************)
InitAsync ==
  /\ Init
  /\ pc = [p \in Correct |-> [r \in Rounds |-> "off"]]

NextAsync ==
  \/ \E p \in Correct :
    \/ ProposeAsync(p)
    \/ WaitForValidStep(p)
    \/ \E r \in Rounds : QuorumAny(p, r)
    \/ \E r \in Rounds : OnTimeoutPrecommitAt(p, r)
    \/ FreshProposal(p) /\ UNCHANGED pc
    \/ ReProposal(p) /\ UNCHANGED pc
    \/ Observation(p) /\ UNCHANGED pc
    \/ OnTimeoutPropose(p) /\ UNCHANGED pc
    \/ \E v \in Values : Decision(p, v) /\ UNCHANGED pc
  \/ \E p \in Faulty : FaultyStep(p) /\ UNCHANGED pc

SpecAsync == InitAsync /\ [][NextAsync]_asyncVars

=============================================================================
