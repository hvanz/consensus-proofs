----------------------- MODULE FastTendermintMC -----------------------
(***************************************************************************)
(* Model-checking harness for FastTendermint.                              *)
(*                                                                         *)
(* Nothing here is part of the protocol.                                   *)
(*                                                                         *)
(* WHY Rounds NEEDS BOTH AN OVERRIDE AND A CONJUNCT                        *)
(*                                                                         *)
(* The specification defines Rounds as Nat, so Messages is infinite. A     *)
(* configuration overrides Rounds to MCRounds, which makes Messages finite *)
(* and bounds every `\E r \in Rounds`. OnTimeoutPrecommit sets round' to   *)
(* r + 1, and r can be MaxRound. Thus the next round can be outside the    *)
(* bounded set. MCNext adds the bound to the next state.                   *)
(*                                                                         *)
(* WHY THERE IS NO SYMMETRY SET                                            *)
(*                                                                         *)
(* SYMMETRY needs constants that a permutation of the processes does not   *)
(* change. MCProposer gives each round to one named process, so a          *)
(* permutation changes the proposer of round 0. A symmetry set is thus     *)
(* not sound here.                                                         *)
(***************************************************************************)

EXTENDS FastTendermint

CONSTANTS
  MaxRound,                      \* the highest round a model may enter
  p1, p2, p3, p4, p5, p6,        \* the six processes, named here so
                                 \* MCProposer can rotate over them
  v1, v2                         \* the two values, named here so
                                 \* CeMessages can refer to them

MCRounds == 0..MaxRound

\* A rotation of the proposer over the six processes.
MCProposer ==
  [r \in MCRounds |->
     CASE r % 6 = 0 -> p1
       [] r % 6 = 1 -> p2
       [] r % 6 = 2 -> p3
       [] r % 6 = 3 -> p4
       [] r % 6 = 4 -> p5
       [] OTHER     -> p6]

\* L19: validate(). Every value is valid in these models.
MCValidate(v) == TRUE

\* L19: validate() that rejects v2. Only a faulty proposer can propose v2,
\* because getValue returns only a valid value.
MCValidateV1(v) == v = v1

\* COVERAGE GUARD for MCValidateV1. A proposal for an invalid value exists.
MCNoInvalidProposal ==
  \A m \in sent : m.type = "PROPOSAL" => Validate(m.value)

\* Keeps the successor round inside the bounded set.
MCNext == Next /\ \A p \in Correct : round'[p] \in Rounds

(***************************************************************************)
(* The counterexample probe.                                               *)
(*                                                                         *)
(* On Algorithm 1 of v1 of the paper, this message set gives an Agreement  *)
(* violation. MCNextCounterexample is MCNext with one more conjunct, so a  *)
(* violation that it reports is real. A clean run says that v2 removes     *)
(* that trace. It says nothing about absence.                              *)
(*                                                                         *)
(* It has no `valid' = valid` conjunct, because L49 writes valid in the    *)
(* same step as the round change.                                          *)
(***************************************************************************)
CeMessages ==
     { Proposal(MCProposer[0], 0, v1, -1) }
  \cup { Proposal(MCProposer[1], 1, v2, -1) }
  \cup { Precommit(s, 0, v1) : s \in Processes }
  \cup { Precommit(s, 1, v2) : s \in Processes }

MCNextCounterexample ==
  /\ MCNext
  /\ sent' \subseteq CeMessages

(***************************************************************************)
(* Coverage guards. Each one MUST be violated, or the run did not reach    *)
(* the behaviour that the guard names.                                     *)
(***************************************************************************)

\* A faulty process sent a message.
MCNoFaultyMessage == \A m \in sent : m.sender \notin Faulty

\* L49 wrote valid. Only OnTimeoutPrecommit changes round and valid in one
\* step, so a step that changes both is a step of L49. A state predicate
\* cannot tell L49 from L33 followed by L50, so this is an action property.
MCNoL49 ==
  [][\A p \in Correct : round'[p] # round[p] => valid'[p] = valid[p]]_vars

\* L41 wrote valid. Only Propose changes valid and sent in one step.
MCNoL41 ==
  [][\A p \in Correct : valid'[p] # valid[p] => sent' = sent]_vars

(***************************************************************************)
(* The bound that v2 gives: valid_p.round <= round_p. On Algorithm 1 of    *)
(* v1, L41 can break it. L40 of v2 has the bound r < round_p, so it must   *)
(* hold here. ValidAboveMessages is the message set of the probe that      *)
(* breaks it on v1.                                                        *)
(***************************************************************************)
MCValidRoundBounded == \A p \in Correct : valid[p].round <= round[p]

ValidAboveMessages ==
     { Precommit(s, 0, nil) : s \in Processes }
  \cup { Precommit(s, 1, nil) : s \in Processes }
  \cup { Proposal(MCProposer[2], 2, v1, -1) }
  \cup { Precommit(s, 2, v1) : s \in Processes }
  \cup { Proposal(MCProposer[1], 1, v1, 2) }

MCNextValidAbove == MCNext /\ sent' \subseteq ValidAboveMessages

(***************************************************************************)
(* Scripted probes for the coverage guards that need a fault. With f = 0,  *)
(* n - f = n, so every process stands in the round of every quorum, and no *)
(* process can skip a round or miss a quorum. Each probe is MCNext with    *)
(* one more conjunct, so a violation that it reports is real.              *)
(*                                                                         *)
(* THE L41 PROBE. n = 6, f = 1, rounds 0 and 1. p2 leaves round 0 when     *)
(* round 0 has n - f precommits and fewer than 2f + 1 of them are for v1,  *)
(* so L48 is false. The last precommit for v1 comes later. p2 is the       *)
(* proposer of round 1, so its WaitForValid can adopt (0, v1).             *)
(*                                                                         *)
(* THE SKIP PROBE. n = 6 and Faulty = {p3}, so the faulty process is the   *)
(* proposer of round 2. Round 1 holds only nil precommits and no proposal. *)
(* A process that leaves round 0 through the round 1 quorum learns         *)
(* nothing, because L48 tests round 1. The faulty proposer then offers a   *)
(* fresh v2 in round 2.                                                    *)
(***************************************************************************)
L41Messages ==
       { Proposal(MCProposer[0], 0, v1, -1) }
  \cup { Precommit(s, 0, x) : s \in Processes, x \in {v1, nil} }
  \cup { Proposal(MCProposer[1], 1, x, vr) : x \in Values, vr \in {-1, 0} }

MCNextL41 == MCNext /\ sent' \subseteq L41Messages

SkipMessages ==
       { Proposal(p1, 0, v1, -1) }
  \cup { Precommit(s, 0, v1) : s \in Processes }
  \cup { Precommit(s, 1, nil) : s \in Processes \ {p2} }
  \cup { Proposal(p3, 2, v2, -1) }
  \cup { Precommit(s, 2, x) : s \in Processes, x \in {v2, nil} }

MCNextSkip == MCNext /\ sent' \subseteq SkipMessages

=============================================================================
