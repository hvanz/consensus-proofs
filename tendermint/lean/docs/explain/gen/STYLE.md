# Writing rules of this project

The general rules are in RULES.md of the skill formal-proof-for-humans.
This file has the rules of the domain of this project.
When the two files do not agree, this file wins.
Read both files before you change a source file in `src/`.

## Reader

The reader knows consensus protocols: Byzantine faults, quorums and their intersection, and partial synchrony with GST.
The reader does not know Lean, and does not know the details of Tendermint.
Explain only the mechanisms of the protocol, for example the locks, the valid values, the round skips, and the timeouts.

The formulas use these letters:

* b, r, and s are rounds. t and e are times.
* c, d, p, and q are processes. CP and FP are the sets of correct and faulty processes, and Π is the set of all processes.
* v, u, and w are values. V is the set of values, and it excludes nil.
* Q is a set of processes. power(Q) is the voting power of Q, and n = power(Π) is the total voting power.
* m is a message. σ is an execution, and i and j are positions in an execution.

## Rules

Each rule has a name, the rule, and a reason.
The reason says what the reader must decode without the rule.
Write "(project lint)" after the name when a lint of `project.py` finds some cases of the rule.

* **Words of the paper** (project lint). Write "process", "correct", and "voting power", as the paper does.
  Do not write "validator", "honest", or "weight", which are the words of the Lean files.
  When "correct" describes a lock, a round, an entry, or a step, write "of a correct process".
  An example is "the lock round of a correct process".
  Reason: the reader can then compare the text with the paper word for word, and "a correct lock" can mean "a lock that is right".
* **Quorum names** (project lint). Write "prevote quorum" and "precommit quorum" for a set of votes for one value in one round.
  The senders of these votes have more than two thirds of the voting power.
  Give the names "polka" and "commit" of Tendermint in one note.
  Reason: the words say what the set holds, and the reader does not know the names of Tendermint.
* **Quorums by voting power.** Write "2f + 1" and "f + 1" only in the pseudo-code, as the paper does.
  In the prose and in the formulas, write "more than two thirds of the voting power" and "more than one third of the voting power".
  Reason: the model has no constant f. Its quorums are the sets with more than two thirds of the total voting power n.
  For n = 3f + 1, these are the sets with a voting power of at least 2f + 1.
* **Non-nil values** (project lint). When a formula has `v ∈ V`, its words say "a non-nil value v", not "a value v".
  Reason: V excludes nil, but "value" can also mean nil, because a vote can be for nil.
  A quorum for nil and a quorum for a value can exist in one round.
* **The notation of the paper for "no round".** Write −1 for a round that a variable or a proposal does not have.
  Write nil for a value that it does not have.
  Say one time, in a note about the formal files, that the Lean files write `none` for both.
  Reason: the reader can then read the pseudo-code and the claims as the paper writes them.
* **Rounds and times stay apart** (project lint). Compare a round only with a round, and a time only with a time.
  Use `start(r)`, the time when the first correct process enters round r.
  If the Lean claim compares a round with a time, add a note that names the Lean condition.
  Reason: a round is a count and a time is a value of the clock, so a comparison of the two reads as an error.
* **The model of each claim.** Name the model of a claim when its section does not make it clear.
  State a fact of one model as a fact of another model only when a refinement of the Lean files transfers it.
  Reason: a refinement transfers only the invariants of the model without a clock to the model with a clock. A fact about time or a liveness fact of the model with a clock is not a fact of the model without a clock.
* **Colors.** Give the messages cool colors: the proposal magenta, and the two votes one pink in two shades.
  Give the variables of a process earth colors: round, step, and decision one olive, the two lock variables one rust, and the two valid variables one ochre.
  Give the variables of the model one brown: now, sent, rcvd, entry, sendTime, and timer.
  Color only the name of a message, for example PROPOSAL.
  Reason: the reader can tell a message from a variable before the kind, and the near colors show which items are related.
  The variables of the model are not in the pseudo-code, so their color is near the earth colors, but different.
* **Step names.** Write each step name as math, also in the prose, for example "the <m>propose</m> step".
  The step names are propose, prevote, precommit, and decided.
  Reason: the words "prevote" and "precommit" name a step, a message, and a rule, and the style shows which one is the step.
* **Transition rules.** Call a condition with an effect, such as an "upon" clause of the pseudo-code, a transition rule, or a rule for short.
  Name a rule by the lines of the paper in the pseudo-code, for example "the rule at lines 36 to 43".
  The voting model of the agreement document names its six rules in one word, for example PrevoteValue.
  Reason: "action" in the Lean files also covers the delivery and the clock, and "step" is one change of state.
* **Reachable states.** A safety claim has the form □ P. Its note about the formal files says that the Lean theorem has the premise that the state is reachable, in place of □.
  Reason: the reader then knows why the Lean statement has no □.
* **Executions.** Call a sequence of states an execution, as the documents of the TLA+ proofs do, not a behavior.
  Reason: "behavior" is a word of the Lean files and of TLA+, and "execution" is the word of the consensus literature.
