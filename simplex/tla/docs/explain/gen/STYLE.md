# Writing rules of this project

The general rules are in RULES.md of the skill formal-proof-for-humans.
This file has the rules of the domain of this project.
When the two files do not agree, this file wins.
Read both files before you change a source file in `src/`.

## Reader

The reader knows consensus protocols: Byzantine faults, quorums and their intersection, and partial synchrony with GST.
The reader knows Tendermint: its heights, rounds, votes, locks and timeouts.
The reader does not know Simplex, and does not know TLA+.
Thus the model document explains the protocol, and the other documents explain only the proofs.

The formulas use these letters:

* h, i, j, and k are iterations. The height of a block is also an iteration, as in the paper.
* p and q are processes. Lₕ is the leader of iteration h.
  Π is the set of all processes, HP is the set of honest processes, and FP is the set of faulty processes.
  n is the number of processes, and f is the number of faulty processes.
* b is a block. b₀ is the genesis block, and ⊥ₕ is the dummy block of height h.
  c and d are blockchains. tx is a transaction. v is a vote.
* l and l′ are outputs, which are lists of transactions.
* ρ is an execution, and ρᵢ and ρⱼ are its states with the indexes i and j. τ is also a time.
* In the liveness document, v is the first iteration of Theorem 5, as in the TLA+ files. In P5, late(h) and prop(h, tx) are hypotheses on an iteration, and T is a time.
* Q is a set of processes. S is a set of votes, and M is a set of messages.
* t, e, and T are times. δ, Δ, and GST are the constants of time.
* s and s′ are states.

## Rules

Each rule has a name, the rule, and a reason.
The reason says what the reader must decode without the rule.
Write "(project lint)" after the name when a lint of `project.py` finds some cases of the rule.

* **Words of the paper** (project lint). Write "process", "honest", "faulty", "iteration", "leader", "notarization", "finalization", and "view", as the paper does.
  Write "execution" for a sequence of states, as the paper does. Do not write "run" or "behavior".
  When "honest" describes a vote, a block, or an entry, write "of an honest process".
  Reason: the reader can then compare the text with the paper word for word.
* **Tendermint in notes.** Compare a mechanism of Simplex with Tendermint only in a `<note title="In Tendermint">`.
  Give the comparison only when it helps the reader, for example for the iterations, the votes, and the timers.
  Reason: the reader knows Tendermint, so a comparison is a short way to explain a mechanism. In the main text, it hides the facts of Simplex.
* **Messages as in the paper.** Write a message as the paper does, for example <m>⟨vote, h, b⟩</m>, with the kind in lowercase.
  The fourth kind is <m>⟨notarized, c, S⟩</m>, the notarized blockchain that a process forwards.
  Reason: the reader can then find each message in the paper.
* **Items of the paper.** Section 2.1 of the paper gives the protocol as a list of five steps. Call them items, for example "item 3 of the protocol".
  Reason: a step is one use of a rule of the model, so "step 3" would have two meanings.
* **Rule names.** The rules of the model are CheckProposal, FireTimer, NextIteration, Deliver, FaultyStep, Input, and Tick.
  Name a rule by this name, and give the steps of the paper in the pseudo-code.
  Reason: the TLA+ names, such as `PSNextIteration`, are not English, and the steps of the paper do not map one to one to the rules.
* **The two models.** Call the two levels "the asynchronous model" and "the partially synchronous model".
  Name the model of a claim when its section does not make it clear.
  State a fact of one model as a fact of the other model only when the refinement transfers it.
  Reason: the TLA+ modules `SimplexAsync` and `SimplexPartialSync` are names of the proof language. The refinement transfers only the invariants of the asynchronous model.
* **Specifications.** A safety claim has the form □ P. Its note about the formal files says that the TLA+ theorem has the form Spec ⇒ □P, where Spec is the formula of the model.
  Reason: the reader then knows what the TLA+ theorem states about each execution.
* **Quorums by count.** Write a quorum as a set Q of processes with 3|Q| ≥ 2n, as the TLA+ files do.
  The paper writes "≥ 2n/3 unique processes". Say this one time, in the model document.
  Reason: Simplex counts processes, and Tendermint counts voting power. The reader must not look for voting power.
* **Colors.** Give the messages cool colors: propose magenta, vote and finalize one pink in two shades, and notarized indigo.
  Give the variables of a process earth colors: iteration and the two flags olive, the view rust, and the pending transactions ochre.
  Give the variables of the model one brown: sent, now, sentTime, timerExpiry, and enteredAt.
  Reason: the reader can tell a message from a variable before the kind. Vote and finalize are both votes, so they have near colors.
