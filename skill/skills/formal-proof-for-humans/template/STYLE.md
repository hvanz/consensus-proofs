# Writing rules of this project

The general rules are in RULES.md of the skill formal-proof-for-humans.
This file has the rules of the domain of this project.
When the two files do not agree, this file wins.
Read both files before you change a source file in `src/`.

## Reader

The reader of the example documents knows state machines and proofs by induction.
The reader does not know Lean.
In the formulas, k is the number of a message, σ and τ are states, and P is a property of states.

Replace these lines with the answers of the interview: who the reader is, and what the reader knows and does not know.
Also give the letters of each kind of variable.

## Rules

Each rule has a name, the rule, and a reason.
The reason says what the reader must decode without the rule.
Write "(check)" after the name when a lint of `project.py` finds the cases of the rule.

* **Counters, not sets.** Call sent, rcvd, and acked counters, and give the number of messages in words.
  Reason: the model has no set of messages, so "the set of sent messages" names a thing that the model does not have.
