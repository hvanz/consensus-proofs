---------------------- MODULE FastTendermintInv ----------------------
(***************************************************************************)
(* The inductive invariant for Spec => []Agreement, where Spec is the      *)
(* specification of FastTendermint. Definitions only.                      *)
(*                                                                         *)
(* TLC checks these definitions in FastTendermintInvMC, and TLAPS          *)
(* proves them in FastTendermintProofs. Both read this module, so          *)
(* the two tools check the same text.                                      *)
(*                                                                         *)
(* TWO RULES FOR EVERY OPERATOR HERE.                                      *)
(*                                                                         *)
(* 1. An operator that takes a round or a value also takes the state as    *)
(*    parameters. The primed form of EscapeBound(sent, round, valid, r, v) *)
(*    is then EscapeBound(sent', round', valid', r, v), and no primed      *)
(*    set-builder occurs in a proof.                                       *)
(*                                                                         *)
(* 2. An operator reads the FIELDS of a message and never its shape. So no *)
(*    proof unfolds Messages, which is a set-builder over several bound    *)
(*    variables. The tlapm build fd3988f cannot encode that construct.     *)
(***************************************************************************)
EXTENDS FastTendermint

\* The condition of L48: "if 2f + 1 <PRECOMMIT, round, id(v)> with round >
\* valid_p.round". OnTimeoutPrecommit states it inline, and DEF LearnsAt
\* gives the same formula.
LearnsAt(p, r) ==
  /\ r > valid[p].round
  /\ \E v \in Values : SmallQuorum(r, v)

\* The payload of a precommit. L22, L30 and L44 precommit nil.
PValues == Values \cup {nil}

(***************************************************************************)
(* Sender sets over a message set S. The bodies are the bodies of          *)
(* PrecommitSenders and AnyPrecommitSenders with sent replaced by S, so    *)
(* PrecommitSenders(r, x) = SendersIn(sent, r, x) holds by definition.     *)
(***************************************************************************)
SendersIn(S, r, x) ==
  { m.sender : m \in { mm \in S : /\ mm.type  = "PRECOMMIT"
                                  /\ mm.round = r
                                  /\ mm.value = x } }

AnySendersIn(S, r) ==
  { m.sender : m \in { mm \in S : /\ mm.type  = "PRECOMMIT"
                                  /\ mm.round = r } }

SmallIn(S, r, x) == Cardinality(SendersIn(S, r, x)) >= 2 * f + 1
LargeIn(S, r, x) == Cardinality(SendersIn(S, r, x)) >= n - f
LargeAnyIn(S, r) == Cardinality(AnySendersIn(S, r)) >= n - f

(***************************************************************************)
(* The escape bound                                                        *)
(***************************************************************************)

\* The correct processes that precommitted a payload other than v in
\* round r. A correct process precommits once per round, so none of them
\* can precommit v there.
OtherVoters(S, r, v) ==
  { q \in Correct : \E m \in S : /\ m.type   = "PRECOMMIT"
                                 /\ m.sender = q
                                 /\ m.round  = r
                                 /\ m.value # v }

\* TRUE while v can still reach n - f precommits in round r. Once FALSE,
\* it stays FALSE, because S only grows.
CanCommit(S, r, v) == Cardinality(OtherVoters(S, r, v)) <= f

\* The correct processes that have not passed round r.
Below(rnd, r) == { q \in Correct : rnd[q] <= r }

\* The correct processes that passed round r with a valid round below r.
\* Only a process that left through the quorum of a HIGHER round can be
\* one while v can commit in round r. Through the quorum of round r, L48
\* gives the process a valid round of r or more.
Escaped(rnd, vld, r) == { q \in Correct : rnd[q] > r /\ vld[q].round < r }

\* The correct processes that precommitted a value other than v in a round
\* above r. A nil precommit does not count.
OtherAbove(S, r, v) ==
  { q \in Correct : \E m \in S : /\ m.type   = "PRECOMMIT"
                                 /\ m.sender = q
                                 /\ m.round  > r
                                 /\ m.value \in Values
                                 /\ m.value # v }

Tainted(S, rnd, vld, r, v) == Escaped(rnd, vld, r) \cup OtherAbove(S, r, v)

\* THE INVARIANT. While v can commit in round r, one of two things is true.
\* No correct process is tainted, or the tainted processes and the correct
\* processes at or below round r are f or fewer together. The first process
\* that skips round r sees n - f precommits of a higher round. So from then
\* on, at most f correct processes are at or below round r.
EscapeBound(S, rnd, vld, r, v) ==
  CanCommit(S, r, v) =>
    \/ Tainted(S, rnd, vld, r, v) = {}
    \/ Cardinality(Tainted(S, rnd, vld, r, v) \cup Below(rnd, r)) <= f

EscapeInv == \A r \in Rounds, v \in Values : EscapeBound(sent, round, valid, r, v)

(***************************************************************************)
(* Helper invariants                                                       *)
(***************************************************************************)

\* Every value that a message carries, and every payload. A re-proposal
\* from a faulty process can copy any of them into valid.
ValueUniverse(S) == PValues \cup { m.value : m \in S }

\* Typing that needs no fact about Messages. TypeOK implies it.
LocalTypeOK ==
  /\ round    \in [Correct -> Rounds]
  /\ step     \in [Correct -> Steps]
  /\ valid    \in [Correct -> [round : Rounds \cup {-1}, value : ValueUniverse(sent)]]
  /\ decision \in [Correct -> Values \cup {nil}]

SentSenders == \A m \in sent : m.sender \in Processes

CorrectPrecommitRound ==
  \A m \in sent :
    m.type = "PRECOMMIT" /\ m.sender \in Correct =>
      m.round \in Rounds /\ m.round <= round[m.sender]

ProposeStepFresh ==
  \A q \in Correct : step[q] = "propose" =>
    \A m \in sent : ~ (m.type = "PRECOMMIT" /\ m.sender = q /\ m.round = round[q])

VoteUnique ==
  \A m1, m2 \in sent :
    /\ m1.type = "PRECOMMIT" /\ m2.type = "PRECOMMIT"
    /\ m1.sender = m2.sender /\ m1.sender \in Correct /\ m1.round = m2.round
    => m1.value = m2.value

ValidHasQuorum ==
  \A q \in Correct :
    valid[q].round # -1 => SmallIn(sent, valid[q].round, valid[q].value)

DecisionHasQuorum ==
  \A q \in Correct :
    decision[q] # nil => \E r \in Rounds : LargeIn(sent, r, decision[q])

Helpers ==
  /\ LocalTypeOK
  /\ SentSenders
  /\ CorrectPrecommitRound
  /\ ProposeStepFresh
  /\ VoteUnique
  /\ ValidHasQuorum
  /\ DecisionHasQuorum

(***************************************************************************)
(* Consequences, stated here so that TLC can check them too                *)
(***************************************************************************)

\* The statement that the proof of Lemma 2 of the paper establishes, with
\* CanCommit in place of n - f precommits.
NoConflict ==
  \A r \in Rounds, v \in Values :
    CanCommit(sent, r, v) =>
      \A r2 \in Rounds, w \in Values :
        r2 >= r /\ w # v => Cardinality(SendersIn(sent, r2, w) \cap Correct) <= f

\* The statement that the proof of Lemma 2 of the paper establishes.
NoConflictingPolka ==
  \A r1, r2 \in Rounds, v, w \in Values :
    r2 >= r1 /\ LargeIn(sent, r1, v) /\ SmallIn(sent, r2, w) => v = w

(***************************************************************************)
(* Two more safety properties, proved in FastTendermintSafetyProofs        *)
(***************************************************************************)

\* valid_p.round <= round_p. L40 has the bound r < round_p, and
\* L49 writes the round of the timeout, below the next round.
ValidBounded == \A p \in Correct : valid[p].round <= round[p]

\* Theorem 4 of the paper: a correct process precommits a value only if
\* validate() accepts it. L20 checks validate(). L28 needs 2f + 1 earlier
\* precommits, so a correct process precommitted the value before.
PrecommitValid ==
  \A m \in sent :
    m.type = "PRECOMMIT" /\ m.sender \in Correct /\ m.value \in Values =>
      Validate(m.value)

ValidityInv == PrecommitValid /\ Validity
=============================================================================
