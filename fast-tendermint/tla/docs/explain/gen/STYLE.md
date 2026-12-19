# Writing rules of this project

The general rules are in RULES.md of the skill formal-proof-for-humans.
This file has the rules of the domain of this project.
When the two files do not agree, this file wins.
Read both files before you change a source file in `src/`.

## Reader

The reader knows consensus protocols: Byzantine faults, quorums and their intersection, and partial synchrony with GST.
The reader does not know TLA+ or TLAPS, and does not know the details of Fast Tendermint.
Explain only the mechanisms of the protocol, for example the valid pair, the re-proposals, the round changes, and the timeouts.

The formulas use these letters:

* b, r, and s are rounds. t and e are times.
* c, d, p, and q are processes. CP and FP are the sets of correct and faulty processes, and Π is the set of all processes.
* n is the number of processes, and f is the bound on the number of faulty processes.
* v, u, and w are values. V is the set of values, and it excludes nil. x is a payload of a precommit, which is a value or nil.
* m is a message. S and E are sets of messages.
* σ is an execution. In a proof by induction over the steps, σ and σ′ are the states
  before and after one step, and the proof names them in an assumption.

## Rules

Each rule has a name, the rule, and a reason.
The reason says what the reader must decode without the rule.
Write "(project lint)" after the name when a lint of `project.py` finds some cases of the rule.

* **Words of the paper** (project lint). Write "process" and "correct", as the paper does.
  Do not write "validator" or "honest".
  When "correct" describes a round, an entry, or a step, write "of a correct process".
  Reason: the reader can then compare the text with the paper word for word, and "a correct round" can mean "a round that is right".
* **Counts of precommits** (project lint). Give the count of each set of precommits, for example "2f + 1 precommits for v in round r".
  The count is of distinct senders.
  Do not write the names of the TLA+ files, "small quorum" and "large quorum".
  Reason: the count says what the set holds, and the paper uses the same counts.
* **Non-nil values** (project lint). When a formula has `v ∈ V`, its words say "a non-nil value v", not "a value v".
  Reason: V excludes nil, but "value" can also mean nil, because a precommit can be for nil.
* **The notation of the paper for "no round".** Write −1 for a valid round that a process does not have. Write nil for a value that it does not have.
  The TLA+ files write `OFF`, which is −1, for a timer that is not set and for a round that a process did not enter.
  Say this one time, in a note about the formal files.
  Reason: the reader can then read the pseudo-code and the claims as the paper writes them.
* **Rule names.** Name each rule of a correct process with its name from the table of rules of the model document.
  The names of the paper are the fresh-proposal rule, the re-proposal rule, the observation rule, the quorum-any rule, and the decision rule.
  The other names are the proposal rule, the wait rule, the propose-timeout rule, and the precommit-timeout rule.
  Do not write "the expiry of a precommit timer" or "the wait of the proposer" for a rule.
  Reason: with a name, the reader can find each rule in the table and in the pseudo-code. A phrase can mean the rule or the event.
* **Two meanings of "step".** Write "the propose step" or "the precommit step" only for a value of step_p.
  Write "a step" alone only for one use of a rule.
  Reason: the paper calls the two parts of a round steps, but RULES.md calls one use of a rule a step.
* **Three models** (project lint). Call the three TLA+ specifications "the untimed model", "the asynchronous model", and "the timed model".
  Do not write their TLA+ names `Spec`, `SpecAsync`, and `TSpec` outside a note about the TLA+ files.
  Name the model of a claim when its section does not make it clear.
  State a fact of one model as a fact of another model only when a claim of the documents transfers it.
  Reason: the agreement proof has three parts, one for each model. A fact about time or a liveness fact of the timed model is not a fact of the other two models.
* **Rounds and times stay apart** (project lint). Compare a round only with a round, and a time only with a time.
  Use `first(r)`, the time when the first correct process enters round r.
  If the TLA+ claim compares a round with a time, add a note that names the TLA+ condition.
  Reason: a round is a count and a time is a value of the clock, so a comparison of the two reads as an error.
* **Colors.** Give the messages cool colors: the proposal magenta, and the precommit pink.
  Give the variables of a process earth colors: round, step, and decision olive, and the valid pair ochre.
  Give the variables of the model one brown: now, sent, rcvd, entry, sendTime, and pc.
  Color only the name of a message, for example PROPOSAL.
  Reason: the reader can tell a message from a variable before the kind.
  The variables of the model are not in the pseudo-code, so their color is near the earth colors, but different.
