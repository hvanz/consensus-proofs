# Design of the Simplex specifications and proofs

This document gives the design of a Lean specification and a TLA+ specification of Simplex, and of their proofs.
Simplex is the consensus protocol of Chan and Pass in "Simplex Consensus: A Simple and Fast Consensus Protocol", TCC 2023, LNCS 14372, pages 452 to 479 ([DOI](https://doi.org/10.1007/978-3-031-48624-1_17)).

- The work follows the NSF copy of the paper.
  The numbers of the lemmas and theorems are those of this copy.
- The specifications and proofs follow the conventions of [`tendermint/lean/`](../tendermint/lean/) and [`tendermint/tla/`](../tendermint/tla/).

Notation: Lₕ is the leader of iteration h, ⊥ₕ is the dummy block of height h, and b₀ is the genesis block.
Code font shows a term or a name of the specifications, for example `Leader (v+X)`, or a file name.

## 1. Scope

The work covers Lemma 1 to Lemma 6 and Theorem 2 to Theorem 5 of the paper.

| Result | Subject | Level of the proof |
|---|---|---|
| Lemma 1 | No forgery of signatures | `Async` |
| Lemma 2 | At most one notarized block other than ⊥ₕ at each height | `Async` |
| Lemma 3 | A finalization for h excludes a notarization for ⊥ₕ | `Async` |
| Theorem 2 | Consistency | `Async`, then `PartialSync` by refinement |
| Lemma 4 | Synchronized iterations | `PartialSync` |
| Lemma 5 | The effect of honest leaders, as Lemma 5a and Lemma 5b | `PartialSync` |
| Lemma 6 | The effect of faulty leaders | `PartialSync` |
| Theorem 3 | Optimistic confirmation time of 5δ | `PartialSync` |
| Theorem 4 | Worst-case confirmation time, as Theorem 4a and Theorem 4b | `PartialSync`, and a count of schedules |
| Theorem 5 | Expected view-based liveness of 3.5δ+1.5Δ | `PartialSync`, and a sum over schedules |

These parts of the paper are out of scope:

- Theorem 1.
  It is the summary of the other results.
  It also names the cryptographic assumptions and the multicast complexity.
- Lemma 7 and Section 3.4.
  They count the messages of an iteration.
- The cryptography: the signatures, the hash function and the random oracle.
  Section 2 replaces them with symbolic values.

Each change to a statement of the paper is minimal.
Section 6 gives each change with its counterexample.

## 2. Model

### 2.1 Processes and faults

- The processes are a list `processes` with no duplicates.
  n is the length of this list.
- The liveness and counting theorems have the hypothesis that each value of the type `Process` is in `processes`.
  `hfin` in `tendermint/lean/Termination/Theorem.lean` is a similar hypothesis, for the honest validators.
- The faulty processes are fixed before the run, and they do not depend on the leaders.
  f is the number of faulty processes, and 3f < n.
  The other processes are honest.
- A quorum is a set Q of processes with 3|Q| ≥ 2n.
  This is the "≥ 2n/3 unique processes" of the paper.
- Two quorums Q and Q′ have an honest process in common, because 3|Q ∩ Q′| ≥ 3|Q| + 3|Q′| − 3n ≥ n > 3f.
- A faulty process has no local state.
  The adversary controls it, and the adversary sees each message that an honest process sends.

### 2.2 Leaders

- `Leader : Nat → Process` is a constant with no constraint, and Lₕ is `Leader h`.
  With the hypothesis of Section 2.1, each leader is in `processes`.
- The paper picks each leader at random.
  The model has no randomness.
- A property of the schedule, for example "Lₕ is honest", is a hypothesis of a theorem.
  The counting theorems of Section 4.4 sum over the schedules.

### 2.3 Transactions, blocks and blockchains

- A transaction is a value of a type `Tx`.
- Each honest process has a set of pending transactions.
  The step `input` adds a transaction to this set, at any time.
  The set never gets smaller.
- A block is the genesis block b₀, a dummy block ⊥ₕ, or a block (h, parent, txs) with a list txs of transactions.
- The hash function is the identity.
  The parent field of a block holds the parent chain itself.
  Thus equal blocks have equal parent chains, and this replaces collision resistance.
- A blockchain of height h is a list b₀, …, bₕ, where b₀ is the genesis block.
  Each block bᵢ with 1 ≤ i ≤ h is ⊥ᵢ, or it is (i, (b₀, …, bᵢ₋₁), txs) for a list txs.
- linearize(b₀, …, bₕ) is the concatenation of the transaction lists of the blocks.

### 2.4 Messages and signatures

Signatures are symbolic.
Each message has the name of its sender, and a message with the sender p is signed by p.
There are four kinds of messages:

| Message | Meaning | Paper step |
|---|---|---|
| ⟨propose, h, b₀, …, bₕ, S⟩ | A proposal for iteration h. S holds the votes of the notarizations of the parent chain b₀, …, bₕ₋₁. | 1 |
| ⟨vote, h, b⟩ | A vote for the block b of height h. The block b can be ⊥ₕ. | 2, 3 |
| ⟨finalize, h⟩ | A finalize vote for height h. | 4 |
| ⟨notarized, b₀, …, bₕ, S⟩ | A notarized blockchain that a process forwards. S holds the votes of its notarizations. | 4 |

- A faulty process can equivocate.
  In Lean, it can send any message, also a message with the name of an honest process as the sender.
- A `faultyStep` forges when one of these conditions is true:
  - the sender of its message is honest, and the message is not in the pool;
  - a vote inside S has an honest sender, and this vote is not in the pool.
- The ghost flag `forged` becomes true after a step that forges, and no step sets it to false again.
  No guard reads it.
  The Lean safety results have the hypothesis that `forged` is false (Section 4).
- In TLA+, a faulty process can send only a message with its own name as the sender, and it cannot forge.
- The pool `sent` holds each message that an honest process sent.
  A faulty message is not in the pool.

### 2.5 Views, notarizations and finalizations

- The view of an honest process is the set of messages that it received.
  In Lean, a process receives its own messages by a `deliver` step, as the other processes do.
  In TLA+, the view also holds each message that the process sent.
  The votes inside S of each received proposal and forwarded chain are also in the view.
- A notarization for a block b of height h is a set of votes ⟨vote, h, b⟩ whose senders are a quorum.
- A notarized blockchain in a view is a blockchain b₀, …, bₕ such that the view has a notarization for each of b₁, …, bₕ.
- A finalization for height h is a set of finalize votes ⟨finalize, h⟩ whose senders are a quorum.
- A finalized blockchain in a view is one of these:
  - the genesis block alone;
  - a notarized blockchain of height h ≥ 1, if the view also has a finalization for h.
- The honest view is the union of the views of the honest processes.
  In Lemmas 2 and 3, "in honest view" refers to this union, as in the paper.
- The outputs of an honest process are the linearizations of the finalized blockchains in its view.
  Step 5 of the paper outputs a LOG when the process sees a finalized blockchain.
  The model keeps each output of a process, and not only the last one.

### 2.6 Steps of an honest process

The local state of an honest process p has these parts:

- its current iteration;
- the flag `timerFired p`, which tells if the timer of the current iteration fired;
- the flag `checkedProposal p h` for each iteration h, which tells if p checked a proposal of h;
  in TLA+, the flag `checkedProposal[p]` is only for the current iteration of p;
- its pending transactions and its view.

A multicast by an honest process adds the message to the pool.
In TLA+, it also adds the message to the view of the sender.

In the initial state, each process is in iteration 1, its timer of iteration 1 starts, and its set of pending transactions is empty.
Its flags are false.
In Lean, its view is empty, and the flag `forged` is false.
If L₁ is honest, it multicasts its proposal for iteration 1 in the initial state.
This proposal has the parent chain b₀ and a block with no transactions.

An honest process p has three steps:

- `checkProposal p m` is step 3 of the paper.
  - Guard: h is at most the iteration of p, and `checkedProposal p h` is false.
    The message m is a proposal ⟨propose, h, b₀, …, bₕ, S⟩ from Lₕ in the view of p.
    In TLA+, p is in iteration h, and `checkedProposal[p]` is false.
  - Effect: `checkedProposal p h` becomes true.
    If m passes the checks of step 3, p multicasts ⟨vote, h, bₕ⟩.
    The checks are these: bₕ ≠ ⊥ₕ; b₀, …, bₕ is a blockchain; S has a notarization for each of b₁, …, bₕ₋₁.
- `fireTimer p` is step 2 of the paper, at the time when the timer fires.
  - Guard: p is in iteration h, and `timerFired p` is false.
    In `PartialSync`, the clock is also at e + 3Δ or later, where e is the time when p entered h.
  - Effect: `timerFired p` becomes true, and p multicasts ⟨vote, h, ⊥ₕ⟩.
- `nextIteration p c c′` is step 4 of the paper for h, followed by steps 1 and 2 for h+1.
  - Guard: p is in iteration h, and c is a notarized blockchain of height h in its view.
    If p is Lₕ₊₁, c′ is also a notarized blockchain of height h in its view.
    Otherwise, the step does not use c′.
  - Effect, in one step:
    1. p multicasts ⟨notarized, c, S⟩, where S holds the votes in its view for the blocks of c.
    2. If `timerFired p` is false, p multicasts ⟨finalize, h⟩.
       The timer of h then never fires.
    3. p enters iteration h+1, its timer of h+1 starts, and `timerFired p` becomes false.
       In TLA+, `checkedProposal[p]` also becomes false.
    4. If p is Lₕ₊₁, p multicasts a proposal for h+1 with the parent chain c′.
       The new block lists each pending transaction of p that is not in c′, in a fixed order and with no duplicates.

### 2.7 Steps of the network and the environment

- `deliver p M`: the honest process p receives the set M of messages of the pool.
  The adversary picks M, so it can deliver the messages in any order.
  The set M can be empty.
  In TLA+, `Deliver(p)` gives p each message of the pool that it did not receive.
  This is the batched delivery of Tendermint.
- `faultyStep p m c`: the faulty process p sends the message m to the honest process c only.
  In Lean, m can be any message (Section 2.4).
  In TLA+, the sender of m is p, and m does not forge.
- `input p tx`: the environment adds the transaction tx to the pending transactions of the honest process p.

### 2.8 Two levels

The specification has two levels.

- `Async` has no clock.
  A timer can fire at any time, and a delivery has no deadline.
- `PartialSync` adds the clock and the deadlines:
  - the clock `now`, and the constants `gst` for GST, `delta` for δ and `timerDelta` for Δ, with δ < Δ and no lower bound on δ;
  - the send time of each message of the pool;
  - the step `tick`, which adds 1 to `now`;
  - the expiry time of the timer of each honest process, which is e + 3Δ when the process enters an iteration at time e;
  - the ghost entry times `enteredAt p h`, where `enteredAt p h = some e` tells that p entered iteration h at time e.
    In the initial state, `enteredAt p 1 = some 0`, and `enteredAt p h = none` for each other h.
    No step reads them.
- In `PartialSync`, an honest message sent at time s has the deadline max(GST, s+δ), as in the paper.
  A faulty message has no deadline.
- In Lean, the guard of `tick` has two parts:
  1. no honest process can do a step of Section 2.6;
  2. `now` is less than the deadline of each pending delivery of an honest message to an honest process.

  In part 1, a `checkProposal p m` step counts only if m is a proposal of the current iteration of p.
- In TLA+, the guard of `tick` has the three parts of the guard in Tendermint:
  1. a delivery is pending, or the timer of an honest process did not fire;
  2. no honest process can do a step of Section 2.6;
  3. `now` is less than the deadline of each pending delivery of an honest message to an honest process.
- A refinement proof shows that each `PartialSync` step is an `Async` step with the same name, or a stutter step.
  The step `tick` is a stutter step.

The guard of `tick` gives maximal progress.
When `now` goes past a time T, each delivery with a deadline of T or less is done.
Also, at the end of T, no honest process can do a step of Section 2.6.
In Lean, the only exception is a `checkProposal` step for a proposal of an earlier iteration.
Thus each time bound of the paper can be a state invariant over `now`.

The statements use two forms of the paper.
The paper defines the first form as follows.

> When we say that “an honest process has entered iteration h by time t”, we mean that the process previously entered iteration h at some time t′ ≤ t; when time t comes around, the process may well be in a larger iteration h′ > h.

- In a hypothesis, "p entered h by time t" tells that `enteredAt p h = some e` with e ≤ t.
- "C holds by time t" tells that C holds in each state of the run with t < `now`.
  Each such C in this document cannot become false again, so this is the same as "C holds at the end of time t".
- In a conclusion, "q entered h by time T" is the second form, with the first form as C.
  Thus it tells that `enteredAt q h = some e` with e ≤ T, in each state of the run with T < `now`.
  The first form alone is not correct in a conclusion.
  For example, let L₁ be honest, GST = 0, h = 1 and t = 1.
  Then the initial state satisfies the hypotheses of Lemma 5a, but no process has entered iteration 2.

## 3. Protocol readings

At four places, the text of the paper allows more than one reading.
The model uses these readings.

1. **Skipped iterations.**
   A process that sees a notarized blockchain above its iteration goes through each iteration up to it, at one clock value.
   It does one `nextIteration` step for each iteration.
   In each of these iterations, it does the entry steps: it proposes if it is the leader, and it starts a timer.
   Then it sends a finalize vote, because in `PartialSync` the timer cannot fire at the same clock value.
   The proof of Lemma 4 uses this reading: each process "will have incremented its iteration number until it is in iteration h".
   In `Async`, the timer of such an iteration can fire before the next `nextIteration` step.
   This adds runs, and safety holds for them too.
2. **Late proposals.**
   A process fires the timer of h and leaves h only while it is in iteration h.
   Step 3 has no check of the iteration, so in Lean a process can vote for a proposal of an earlier iteration h.
   It votes only if it did not check a proposal of h.
   In TLA+, a process votes for a proposal of h only while it is in iteration h, so a late proposal gets no vote.
   In case 2 of the proof of Lemma 5, a process that did not vote for the proposal of h entered iteration h+1.
3. **Two votes in one iteration.**
   Step 3 has no timer check.
   Thus a process can vote for the block of the leader and also for ⊥ₕ, in either order.
   It votes for at most one block other than ⊥ₕ in each iteration.
4. **Votes inside messages.**
   The votes inside a proposal or inside a forwarded chain go into the view.
   Thus a process that receives a forwarded chain sees a notarized blockchain, and Lemma 4 needs this.
   A process that receives a valid proposal of Lₕ also sees the notarized parent chain.
   Lemma 5b needs this to show a finalized blockchain, and not only a finalized block.

The model also makes two smaller choices:

- Step 3 checks only "the first proposal" from Lₕ.
  A view is a set, so it does not record which proposal from Lₕ came first.
  Thus `checkProposal p m` can check any proposal m from Lₕ in the view of p.
  After this step, p checks no other proposal of iteration h.
  If m fails the checks, p does not vote for a block other than ⊥ₕ in iteration h, as in the paper.
  This adds runs, because m can be a proposal that did not come first.
  An honest leader sends only one proposal, so this choice has no effect when Lₕ is honest.
- Footnote 10 of the paper tells that a timer could also fire when the leader equivocates.
  The paper omits this rule, and the model omits it too.

## 4. Statements

Each statement gives the paper text first, and then the formal text.
In each formal text, p and q are honest processes.
A statement about `Async` is an invariant of its reachable states.
In Lean, each safety statement also has the hypothesis that `forged` is false (Section 2.4).
Its version with the suffix `NF` holds in each state that the steps with no forgery reach.
In Lean, `forged` is false in each state of a run, so no step of a run forges.
A statement about `PartialSync` holds in each state of each run that satisfies its hypotheses.
A hypothesis about a run is a property of each state of the run.

### 4.1 Safety

**Lemma 1** (`lemma1_noForgery`).

> With overwhelming probability in λ, for any honest process i, no honest process will see a valid signature of the form ⟨m⟩ᵢ in honest view unless process i previously signed m.

Formal, on `Async`: if a message with an honest sender i is in the honest view, also inside S of another message, then it is in the pool.
Thus i sent it.

**Lemma 2** (`lemma2_notarizedUnique`).

> Let h ∈ N. Let bₕ and b′ₕ be two distinct blocks s.t. neither are equal to the dummy block ⊥ₕ. It cannot be that both bₕ and b′ₕ are both notarized in honest view (except with negligible probability in λ).

Formal, on `Async`: let b ≠ b′ be blocks of height h, with b ≠ ⊥ₕ and b′ ≠ ⊥ₕ.
Then the honest view does not have a notarization for b and also a notarization for b′.

**Lemma 3** (`lemma3_noDummyNotarization`).

> If there is a finalization for height h in honest view, ⊥ₕ cannot be notarized in honest view (except with negligible probability in λ).

Formal, on `Async`: if the honest view has a finalization for h, it has no notarization for ⊥ₕ.

**Theorem 2** (`theorem2_consistency`, and `partialSync_consistency` on `PartialSync`).

> Suppose that two sequences of transactions, denote LOG and LOG′, are both output in honest view. Then either LOG ⪯ LOG′ or LOG′ ⪯ LOG (with overwhelming probability in λ).

Formal, on `Async` and then on `PartialSync` by refinement: let LOG be an output of p, and let LOG′ be an output of q.
Then LOG is a prefix of LOG′, or LOG′ is a prefix of LOG.

These formal results have no probability, because the signatures and the hash function are symbolic.
In Lean, they hold in each run with no forgery.
In TLA+, they hold in each run, because a faulty process cannot forge.
A block holds its parent chain, so the model has no collisions of a hash function.

### 4.2 Liveness for one schedule

**Lemma 4** (`lemma4_syncIterations`).

> If some honest process has entered iteration h by time t, then every honest process has entered iteration h by time max(GST, t+δ).

Formal, on `PartialSync`: if p entered h by time t, then q entered h by time max(GST, t+δ).

**Lemma 5.**

> Let h be any iteration with an honest leader Lₕ. Suppose that Lₕ entered iteration h by some time t > GST. Then, with all but negligible probability, every honest process will have entered iteration h+1 by time t+2δ. Moreover, every honest process will see a finalized block at height h, proposed by Lₕ, by time t+3δ.

The second claim is false (Section 6.1.1).
The formal text splits the lemma in two.

- **Lemma 5a** (`lemma5a_nextIteration`), on `PartialSync`: let Lₕ be honest.
  If Lₕ entered h by time t, and t > GST, then q entered h+1 by time t+2δ.
- **Lemma 5b** (`lemma5b_finalized`), on `PartialSync`: let Lₕ be honest.
  If Lₕ entered h at time t, and t > GST, then by time t+3δ the view of q has a finalized blockchain of height h.
  The block at height h of this chain is the block that Lₕ proposed for h.

**Lemma 6** (`lemma6_faultyLeader`).

> Suppose every honest process has entered iteration h by time t, for some t > GST. Then every honest process will have entered iteration h+1 by time t+3Δ+δ.

Formal, on `PartialSync`: if each honest process entered h by time t, and t > GST, then q entered h+1 by time t+3Δ+δ.

**Theorem 3** (`theorem3_optimistic`).

> Simplex has an optimistic confirmation time of 5δ.

The paper defines the confirmation time as follows.

> Fix any time t ∈ N. Suppose that (A, Z) is additionally δ-bounded partially synchronous for some δ < Δ and GST < t. Suppose that Z never halts early and that it always delivers some input txs to every honest player by time t. Then txs is in the output of every honest player by time t + T(δ, Δ).

> We say that a protocol has T(δ, Δ) optimistic confirmation time if it is T(δ, Δ)-live when f = 0.

Formal, on `PartialSync`: let f = 0 and t > GST.
If the transaction tx is pending at each process by time t, then by time t+5δ each process has an output that contains tx.

**Theorem 4a** (`theorem4a_worstCase`).
This is the first part of the proof of Theorem 4 of the paper.

> Simplex has worst-case confirmation time of (4δ + ω(log λ) · (3Δ + δ)).

> Now, suppose that at least one iteration i ∈ {h+1, . . . , h+k} has an honest leader Lᵢ, for some choice of k ∈ N. Then, applying Lemmas 5 and 6, every honest process will see a finalized block containing txs by time t + 4δ + k(3Δ + δ).

Formal, on `PartialSync`: let t > GST.
Let the transaction tx be pending at each honest process by time t.
Let h be the highest iteration that an honest process entered by time t.
If one of Lₕ₊₁, …, Lₕ₊ₖ is honest, then by time t + 4δ + k(3Δ+δ) each honest process has an output that contains tx.

**Theorem 5 for one schedule** (`theorem5_oneSchedule`).
This is the first part of the proof of Theorem 5 of the paper.

> Applying Lemma 5, we conclude that every honest process will see a finalized block proposed by L<sub>h+X</sub> by time t+3δ+(X)·(3Δ+δ).

Formal, on `PartialSync`: fix an iteration v, and let these four hypotheses hold.

1. Each honest process has the transaction tx pending when it enters v.
2. No honest process enters v before GST.
3. Each honest process entered v by time tᵥ.
4. `Leader v`, …, `Leader (v+X−1)` are faulty, and `Leader (v+X)` is honest.

Then by time tᵥ + 3δ + X(3Δ+δ), each honest process has an output that contains tx.

Hypothesis 1 has an exact formal form: in each state of the run, if the iteration of p is v or more, then tx is pending at p.
This form is exact because pending sets never get smaller, and no `nextIteration` step adds to them.
Hypothesis 1 is false for v = 1 in each run, because the pending sets are empty in the initial state.
Hypothesis 3 uses the conclusion form of Section 2.8, so it is a property of each state.
Hypothesis 2 is new (Section 6.1.2).

### 4.3 ◇ forms

Theorems 3, 4a and 5 for one schedule have ◇ forms: `theorem3_eventually`, `theorem4a_eventually` and `theorem5_eventually`.
Each ◇ form adds a non-Zeno hypothesis: for each time t, the run has a state with t < `now`.
Under it, a run that satisfies the hypotheses of the time bound has a state where the conclusion holds.

The non-Zeno hypothesis is stronger than the assumption of the paper.
In the paper, an execution is finite, and it ends when the environment halts.
The paper assumes that the environment "never halts early", and it does not define this term.
This document reads it as: the execution continues at least up to the time bound.
The time bounds of Section 4.2 need no hypothesis about the clock.
If the clock goes past the time bound, as in this reading, the time bound gives a state where the conclusion holds.

The ◇ forms need no fairness hypothesis.
With the guard of `tick`, the clock goes past a time only after each due delivery and each enabled honest step.

Let δ = 0, and let each iteration that an honest process enters at GST or later have an honest leader.
Then no run satisfies the non-Zeno hypothesis, so the ◇ forms are vacuous in this case.

- After GST, each honest message must then arrive at the clock value at which it is sent, and `tick` waits for it.
- With honest leaders, each arrival causes new honest messages at the same clock value, so `tick` never happens again.
- The paper has the same vacuous case.
  The environment cannot send the next tick and also obey the delivery rule, but the liveness definitions assume that it never halts early.
- The time bounds of Section 4.2 also hold for δ = 0, because they need no progress of the clock.

With n = 1, the only process is the leader of each iteration, and it sees its own messages at once.
Thus the clock also stops for each δ, and the ◇ forms are vacuous.

`Examples.lean` uses n = 4 and δ = 1 to show a run that satisfies the non-Zeno hypothesis.

### 4.4 Counting over schedules

These results are in Lean only.
A schedule of m iterations is a function from these iterations to the processes, so there are n^m schedules.
Each leader is uniform and independent of the other leaders.
Thus each schedule has the probability 1/n^m, and a count of schedules gives a probability.

**Theorem 4b** (`theorem4b_runCount`).
This is the second part of the proof of Theorem 4 of the paper.

> To help, we analyze the probability that in a sequence of m(λ) unbiased coin flips, there is a consecutive sequence of at least k tails. There are at most (m(λ) − k + 1) · 2<sup>m(λ)−k</sup> possible sequences with at least k consecutive tails, out of 2<sup>m(λ)</sup> total; thus the probability is less than (m(λ) − k + 1)/2<sup>k</sup>.

Formal: let 1 ≤ k ≤ m.
At most (m−k+1)·f^k·n^(m−k) of the n^m schedules of m iterations have k faulty leaders in a row.

**Theorem 5, sum** (`theorem5_sum`).

> Simplex has expected 3.5δ + 1.5Δ view-based liveness.

The paper defines the expected view-based liveness as follows.

> Fix any view v ∈ N. Suppose that (A, Z) is additionally δ-bounded partially synchronous for some δ < Δ and some GST. Suppose that Z never halts early and that it always delivers some input txs to every honest player before they enter view v. Suppose that every honest player enters view v by time t. If t > GST, then txs is in the output of every honest player by time t + T(δ, Δ), in expectation (over the coins of the execution).

Formal: fix `processes`, `faulty`, v and m ≥ 1, and fix the leaders of the iterations other than v, …, v+m−1.
The faulty processes are the same for each schedule, so the adversary cannot pick them after it knows the schedule.

- An adversary picks a run of `PartialSync` for each schedule σ of the iterations v, …, v+m−1.
  The run uses the leaders of σ, and it satisfies hypotheses 1 to 3 of Theorem 5 for one schedule.
  tᵥ(σ) is the least time that satisfies hypothesis 3 in this run.
- T(σ) is the least time T such that, by time T, each honest process has an output that contains tx (Section 2.8).
- cₘ is 3δ + m(3Δ+δ), and D(σ) is min(T(σ) − tᵥ(σ), cₘ).
  If T(σ) does not exist, D(σ) is cₘ.
- The statement has no hypothesis about the clock.
  A run can stop the clock at tᵥ(σ), with no output that contains tx.
  Then "by time tᵥ(σ)" holds for each condition, because no state has tᵥ(σ) < `now`, and D(σ) is 0.
  The bound holds for such a run, but it tells nothing about the run.
  The step on paper in Section 4.5 uses only non-Zeno runs, so the clock of each run goes past tᵥ(σ) + cₘ there.

Then the sum of D(σ) over the n^m schedules is at most n^m·(3.5δ + 1.5Δ).
In natural numbers, the statement is 2·Σ D(σ) ≤ n^m·(7δ + 3Δ).
The adversary picks a run for each schedule, so it knows the schedule.
Section 6.1.2 shows that such an adversary makes Theorem 5 of the paper false.
It also shows that hypothesis 2 excludes the runs that break the bound.

### 4.5 Steps that stay on paper

- **Theorem 4.**
  The proof of Theorem 4 in the paper uses this fact: an execution has at most m(λ) iterations, for a polynomial m.
  A run of `PartialSync` has no such bound, because a process can go through many iterations at one clock value.
  Thus the step on paper assumes that the run has at most m(λ) iterations.
  It takes k = ⌈log² λ⌉, which is ω(log λ), and it makes m(λ) larger if necessary, so that k ≤ m(λ).
  Let a run go past the time bound of Theorem 4a.
  Then Lemma 4 and k uses of Lemma 6 show that the processes enter h+k.
  Thus h+k ≤ m(λ), so the iterations h+1, …, h+k are in the first m(λ) iterations.
  By Theorem 4b, the probability that these m(λ) iterations have k faulty leaders in a row is at most (m−k+1)·(f/n)^k.
  This is less than (m−k+1)/2^k, which is negligible in λ.
  Theorem 4a then gives the bound 4δ + ω(log λ)·(3Δ+δ), except with negligible probability.
- **Theorem 5.**
  Take independent uniform leaders for all iterations, and one measurable adversary strategy.
  The strategy maps each infinite schedule to one non-Zeno run that satisfies hypotheses 1 to 3 of Theorem 5 for one schedule.
  Such a strategy needs δ ≥ 1 and n ≥ 2, because with δ = 0 or n = 1, some schedules have no non-Zeno run (Section 4.3).
  The strategy does not depend on m.
  - Fix m, and fix the leaders of the iterations other than v, …, v+m−1.
    The strategy then gives a run for each schedule σ of v, …, v+m−1, so the sum of Theorem 5 applies.
  - The sum divided by n^m is the mean of min(T − tᵥ, cₘ) over σ.
    The mean over the other leaders then gives E[min(T − tᵥ, cₘ)] ≤ 3.5δ + 1.5Δ, for each m.
  - If T does not exist in a run, T − tᵥ is +∞ there, and min(T − tᵥ, cₘ) = cₘ, as in Section 4.4.
    When m increases, the run of each infinite schedule stays the same, so min(T − tᵥ, cₘ) increases to T − tᵥ.
    The monotone convergence theorem then gives E[T − tᵥ] ≤ 3.5δ + 1.5Δ.
    Thus T exists with probability 1.
- A later Lake package with Mathlib can check these steps.
  This package is not part of this plan.

## 5. Proof plan

### 5.1 Safety on `Async`

Steps 4 and 5 of Section 7.3 do this part.

1. Facts about the pool: each message in the pool has an honest sender, and a step of this sender put it there.
2. Lemma 1, by induction over the steps.
   In Lean, the induction is over the steps with no forgery.
   In TLA+, the guard of `FaultyStep` forbids forgery.
   An honest step forwards only votes from its view.
3. Two facts about the votes of an honest process p, for each height h:
   - p sends at most one vote for a block other than ⊥ₕ;
   - p does not send both ⟨finalize, h⟩ and ⟨vote, h, ⊥ₕ⟩.

   The two flags of Section 2.6 and readings 2 and 3 of Section 3 give these facts.
4. Quorum intersection: two quorums have an honest process in common.
   This is a count on lists with no duplicates, and it replaces `Weight.lean` of Tendermint.
5. Lemmas 2 and 3, from items 2, 3 and 4.
   Two notarizations in the honest view have an honest sender in common, and by Lemma 1 this sender sent both votes.
6. Theorem 2.
   Let c and c′ be finalized blockchains of heights h ≤ h′ in honest views.
   If h = 0, c is the genesis block alone, so c is a prefix of c′.
   If h ≥ 1, Lemma 3 shows that bₕ ≠ ⊥ₕ and b′ₕ ≠ ⊥ₕ, and Lemma 2 then shows that bₕ = b′ₕ.
   The parent field of bₕ then shows that c is a prefix of c′.
   In both cases, linearize(c) is a prefix of linearize(c′).
7. The refinement of `PartialSync` to `Async`.
   Each safety invariant of `Async` then holds in `PartialSync`.

### 5.2 Liveness on `PartialSync`

Steps 6 and 7 of Section 7.3 do this part.

1. Facts about time, from the guard of `tick`:
   - if p sent m at time s, and max(GST, s+δ) < `now`, then m is in the view of q;
   - the timer of p for iteration h fires only at e + 3Δ or later, where e is the time when p entered h;
   - if p is still in h after time e + 3Δ, its timer of h fired;
   - if T < `now`, no honest step was enabled at the end of time T.
2. Lemma 4.
   For h = 1, `enteredAt q 1 = some 0` in the initial state.
   For h ≥ 2, when p enters h at a time e ≤ t, it forwards a notarized blockchain of height h−1.
   Each honest q receives it by max(GST, e+δ), and q then goes through the iterations up to h (reading 1).
3. Lemma 5a, with the two cases of the paper proof.
   The proof also holds for t = GST, and the core lemma of item 4 uses this form.
4. Lemma 5b, from a core lemma.
   Let t be the time when Lₕ enters h, and let t′ be the first time when an honest process enters h.
   The core lemma assumes GST ≤ t and t ≤ t′ + δ.
   Then no honest timer of h fires by time t + 2δ, so the proof of the paper is correct under these hypotheses.
   - For Lemma 5b, t > GST and Lemma 4 give t ≤ t′ + δ.
   - Theorem 5 needs a second form.
     If no honest process enters h before GST, then t′ ≥ GST, and Lemma 4 gives t ≤ t′ + δ.
5. Lemma 6, with the two cases of the paper proof.
   The proof also holds for t = GST, and Theorem 5 uses this form.
6. Theorems 3, 4a and 5 for one schedule, from Lemmas 4 to 6, as in the paper.
   The leader that finalizes enters its iteration after tx is pending.
   Thus its block or its parent chain has tx.
7. The ◇ forms, from the time bounds and the non-Zeno hypothesis.

### 5.3 Counting

Step 8 of Section 7.3 does this part, in Lean only.

1. Theorem 4b.
   A run of k faulty leaders can start at m−k+1 positions.
   For each position, f^k·n^(m−k) schedules have k faulty leaders from this position.
2. Theorem 5, sum.
   - Let X(σ) be the number of faulty leaders in a row from v in the schedule σ, so X(σ) ≤ m.
     If X(σ) < m, Theorem 5 for one schedule gives D(σ) ≤ 3δ + X(σ)·(3Δ+δ).
     If X(σ) = m, the definition of D gives D(σ) ≤ cₘ = 3δ + m·(3Δ+δ).
     Thus D(σ) ≤ 3δ + X(σ)·(3Δ+δ) in both cases.
   - For 1 ≤ j ≤ m, f^j·n^(m−j) schedules have X(σ) ≥ j.
     Thus Σ X(σ) is the sum of f^j·n^(m−j) for j from 1 to m.
   - (n−f) times this sum is f·n^m − f^(m+1).
     With 3f < n, two times this sum is at most n^m.
   - Thus 2·Σ D(σ) ≤ 6δ·n^m + (3Δ+δ)·n^m = n^m·(7δ + 3Δ).

### 5.4 TLA+ and TLC

Steps 3, 5 and 7 of Section 7.3 do this part.

- The TLA+ modules copy the Lean levels, steps and names.
- Before the proofs, TLC checks the safety invariants and the time bounds on small models.
  These models have n = 4, one or two transactions, δ = 1 and Δ = 2.
- In each model, a faulty process sends only the messages of a small fixed set.
  The messages of this set have heights in the bound on the iterations, and each block in them has at most one transaction.
  Without this bound, a faulty block can have a list of transactions of any length, and the views have too many combinations.
- The safety models have f = 1 and two or three iterations, and they use `Async`, which has no clock.
- The models of the time bounds have f = 0, or f = 1 with a faulty process that sends no message.
  In these models, a `deliver p` step happens only when `now` is the deadline of a pending message to p.
  The inputs also have fixed times.
  Without these limits, the order of the `deliver` steps gives too many different views.
  If a model is still too large, it also orders the steps at one clock value.
  First come the due `deliver` steps, and then the other honest steps.
- Each model of a time bound has its own bounds on the iterations and on `now`.
  These bounds let the runs reach a state after the deadline of the conclusion.
  For example, with f = 0 and δ = 1, each process is in iteration 4 by GST + 6.
  Theorem 3 needs `now` ≥ GST + 7, so its model allows 4 iterations or more.
- For each model of a time bound, a reachability `.cfg` makes sure that the runs reach such a state.
  Its invariant tells that no state after the deadline satisfies the hypotheses, and TLC must violate it.
- A hypothesis about pending transactions is a TLC state constraint, and the conclusion is a TLC invariant.
- Each paper change that TLC can show has a counterexample `.cfg`, and TLC must find a violation for it.
  - `SimplexPartialSyncLemma5Counterexample.cfg` checks the second claim of Lemma 5 with the hypothesis of the paper.
    Its model is the run of Section 6.1.1: n = 4, f = 0, δ = 1, Δ = 2 and GST = 6.
    It also has the restriction of the `deliver` steps, and its leaders are p₁, p₂, p₃ and p₄ in turn.
    No message to p₁ is due at time 6, so p₁ enters iteration 2 only at time 7.
    The violation needs `now` = 11, and each process is then in iteration 4 or more.
    Thus this model has a bound of 4 or more on the iterations, and a bound of 11 or more on `now`.
    The `Makefile` makes sure that TLC reports a violation of `Lemma5ClaimTwoPaper`, and not of a different invariant.
  - TLC cannot show the counterexample to Theorem 5, because it is an expectation over schedules.
    Section 6.1.2 gives the calculation.
- The TLAPS proofs run with `tlapm --nofp`.

### 5.5 Checks

The checks are those of Tendermint, with the same tool versions.
There is no CI workflow.

- `make check` in `simplex/lean/` does these checks:
  - it builds the package, and it fails on `sorry`, `native_decide` or `axiom`;
  - it fails on a Mathlib import or a Mathlib dependency;
  - it fails if the name of an action is in no `Examples.lean` file;
  - it fails if the root module does not import each module;
  - it fails if a main theorem depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`.
- If a later step needs Mathlib, delete the no-Mathlib rule, and report the change.
- The `Makefile` of `simplex/tla/` runs `tlapm --nofp` on each proof module and TLC on each model.
  Each counterexample `.cfg` and each reachability `.cfg` must fail with a violation of its named invariant.

## 6. Differences from the paper and from Tendermint

### 6.1 Changes to the statements of the paper

#### 6.1.1 Lemma 5 becomes Lemma 5a and Lemma 5b

The second claim of Lemma 5 is false.
Its proof uses t ≤ t′ + δ, where t′ is the first time when an honest process enters h.
This holds if t is the time when Lₕ enters h, and t > GST.
But the lemma lets t be any later time, so Lₕ can enter h before GST.
In the run below, f = 0, and the timers of iteration 1 fire at GST, before the proposal arrives.

The run has n = 4, f = 0, δ = 1, Δ = 2, GST = 6, h = 1 and L₁ = p₁.

1. At time 0, each process is in iteration 1, and its timer of iteration 1 fires at time 3Δ = 6.
   The leader p₁ multicasts a proposal for a block b₁.
   The proposal is in the view of p₁ at time 0.
   In TLA+, the multicast puts it there, and in Lean, a `deliver` step at time 0 puts it there.
   Thus the guard of `tick` makes p₁ check it at time 0.
   Thus p₁ multicasts ⟨vote, 1, b₁⟩ at time 0.
2. From time 0 to time 5, the adversary delivers no other message.
   The deadline of the proposal and of the vote is max(GST, 0+δ) = 6, so this is allowed.
3. At time 6, the timer of each process fires before each delivery.
   Each process multicasts ⟨vote, 1, ⊥₁⟩.
4. At time 6, each process receives each message that it did not receive.
   Then each view has the proposal, the vote of p₁ for b₁ and the four votes for ⊥₁.
5. Each process sees the notarized blockchain (b₀, ⊥₁), and it enters iteration 2.
   Its timer of iteration 1 fired, so it does not send ⟨finalize, 1⟩.
   The other processes can also vote for b₁ before they enter iteration 2, but this changes nothing.
6. No process ever sends ⟨finalize, 1⟩, and f = 0.
   Thus a finalization for height 1 never exists.
7. Take t = 7.
   Then t > GST, and L₁ entered iteration 1 by time t.
   The second claim tells that each process sees a finalized block at height 1 by time t+3δ = 10, which is false.

The first claim holds in this run, because each process entered iteration 2 at time 6 ≤ t+2δ.
The first claim also holds in general.
Step 3 has no timer check, so a fired timer does not stop a vote for the proposal of Lₕ.
Thus, by time t+δ, each honest process voted for this proposal or entered h+1.

The change:

- Lemma 5a keeps the hypothesis of the paper, with the first claim.
- Lemma 5b has the second claim, with the hypothesis "Lₕ enters h at a time t > GST".
- Theorems 3 and 4 use Lemma 5b only for an iteration that the leader enters after the time t of the theorem.
  Thus their proofs stay as in the paper.

#### 6.1.2 Theorem 5 gets a new hypothesis

Theorem 5 is false as stated, because the adversary knows the leader schedule.

- If Lᵥ is honest, the adversary makes the honest processes enter v long before GST, as in the run of Section 6.1.1.
  Then no honest process sends a finalize vote for v.
- If Lᵥ is faulty, the adversary makes the honest processes enter v at GST.

The proof of the paper uses Lemma 5 for Lᵥ, also when Lᵥ entered v before GST.

The run has n = 4, f = 1, δ = 1, Δ = 10, v = 2, GST = 100 and t = 101.
Thus 3Δ+δ = 31, and the bound of the paper is t + 3.5δ + 1.5Δ = t + 18.5.
The environment gives tx to each honest process at time 0.
T is the time by which each honest process has an output that contains tx.
X′ is the number of faulty leaders in a row from L₃, and E[X′] = 1/4 + 1/16 + … = 1/3.

Case A: L₂ is honest, with the probability 3/4.

1. The adversary delivers the proposal and the votes of iteration 1 at once.
   Each honest process enters iteration 2 by time 30.
   If L₁ is faulty, the timers of iteration 1 fire at time 30, and the votes for ⊥₁ arrive at once.
   The adversary does these `deliver` steps before L₂ enters iteration 2.
   The step of L₂ sends its proposal, its forwarded chain of iteration 1, and possibly its finalize vote for iteration 1.
   A `deliver` step gives all these messages at once, so the adversary holds each of them until GST.
2. L₂ multicasts its proposal, and it votes for its own block before the next `tick`.
   The adversary holds this proposal and this vote until GST.
3. By time 60, the timers of iteration 2 fire, and each honest process votes for ⊥₂.
   The adversary does no `deliver` step until GST, so it holds these votes too.
4. At time 100, each held message arrives.
   The block of L₂ has one vote, and ⊥₂ has the votes of the three honest processes.
   Each honest process sees the notarization for ⊥₂, and it enters iteration 3.
   The other honest processes enter iteration 3 before they vote for the proposal of L₂.
   Each timer of iteration 2 fired, so no honest process sends ⟨finalize, 2⟩.
5. From iteration 3, each message arrives at its deadline.
   Each faulty leader adds 31 to the time.
   The first honest leader enters its iteration at a time e, and each honest output has its block by time e + 3δ = e + 3.
6. Thus T − t = 100 + 31·X′ + 3 − 101 = 2 + 31·X′.

Case B: L₂ is faulty, with the probability 1/4.

1. The adversary holds each message until GST, and the timers of iteration 1 fire at time 30.
   If L₁ is honest, it votes for its own block at time 0, and the adversary holds this vote too.
2. At time 100, each held message arrives, and each honest process enters iteration 2.
   This is before t.
3. L₂ sends nothing.
   The timers of iteration 2 fire at time 130, and each honest process enters iteration 3 at time 131.
4. From iteration 3, the run is as in item 5 of case A.
5. Thus T − t = 131 + 31·X′ + 3 − 101 = 33 + 31·X′.

The expected delay is E[T − t] = 3/4·2 + 1/4·33 + 31·E[X′] ≈ 20.08, which is more than 18.5.
An execution of the paper is finite, and this adversary has a finite form.
From iteration 3, at most two faulty leaders in a row send nothing.
A third faulty leader in a row acts as an honest leader.
Then E[min(X′, 2)] = 1/4 + 1/16 = 5/16, and E[T − t] = 9.75 + 31·5/16 = 19.4375, which is also more than 18.5.
The rest of this section uses the first adversary, with no limit on X′.
Let t = GST + 1, with a large GST, and let n ≥ 4 and δ ≥ 1.
This adversary then gets E[T − t] = 3δ − 1 + (E[X] + f/n)·(3Δ+δ).
Here X is the number of faulty leaders in a row from v.
The formula needs the two conditions on n and δ:

- If n ≤ 3, then f = 0.
  With n = 3, a quorum has two processes, so a finalization can come before 3δ.
- If δ = 0, the clock can stop (Section 4.3), so T does not always exist.

The change:

- Theorem 5 gets the hypothesis "no honest process enters v before GST", for each schedule.
- The bound is then E[T − tᵥ] ≤ 3.5δ + 1.5Δ, where tᵥ is the time when the last honest process enters v.
  The paper form with a time t ≥ tᵥ follows from it.
- With GST = 0, the new hypothesis holds for each v.

Case A of the run above does not satisfy the new hypothesis, because the honest processes enter v before GST.
Case B satisfies it, with tᵥ = 100 and X = 1 + X′.
There, T − tᵥ = 34 + 31·X′ = 3δ + X·(3Δ+δ), which is the bound for one schedule.

#### 6.1.3 Other changes to the statements

- **Theorem 4.**
  The paper states it with the security parameter λ.
  The formal form has two theorems, 4a and 4b, and the step to ω(log λ) stays on paper (Section 4.5).
  The bound (m−k+1)·(f/n)^k of Theorem 4b is less than the bound (m−k+1)/2^k of the paper.
- **Theorem 5.**
  The formal form is a sum over the n^m schedules of m iterations, with the delay capped at cₘ.
  The limit for m → ∞ stays on paper (Section 4.5).
- **No probability in safety.**
  The formal Lemmas 1 to 3 and Theorem 2 have no probability.
  In Lean, they hold in each run with no forgery (Section 2.4).
  In TLA+, they hold in each run.
  The paper adds "with overwhelming probability", because a real signature can be forged and a real hash can have collisions.
- **One hypothesis fewer.**
  The proofs of Theorems 3 and 4 assume that no honest output has tx at time t.
  The proofs do not use this hypothesis, so the formal statements do not have it.

### 6.2 Differences in the model

1. **Symbolic signatures and hashes.**
   A block holds its parent chain (Section 2.3).
   In Lean, a faulty process can forge, and the safety results hold in each run with no forgery (Section 2.4).
   In TLA+, a faulty process cannot forge.
   The paper gets these properties from the signature scheme and the hash function, except with negligible probability.
2. **Leaders.**
   `Leader` is a constant with no constraint.
   The paper computes Lₕ with a random oracle or a PRF.
   The counting theorems of Section 4.4 give the probabilities.
3. **Discrete time.**
   The clock is a natural number, as are the ticks of the paper.
   The events at one clock value have an order in the run, but a ghost time does not show this order.
   Thus a hypothesis about this order is a property of each state of the run, as in hypothesis 1 of Theorem 5.
4. **Batched delivery in TLA+.**
   In Lean, the adversary picks the messages of each `deliver` step, so it can deliver them in any order.
   In TLA+, a `Deliver(p)` step gives p each message of the pool that it did not receive.
   Thus a `deliver` step never gives a process an honest message before an honest message that was sent earlier.
   Two cases do not follow this order: a process sees its own messages at once, and a vote can arrive inside another message.
   In the paper, the adversary can deliver the messages in any order, so the TLA+ model has fewer runs.
   The results hold for the runs of the model, as in Tendermint.
5. **Faulty messages.**
   A faulty message goes only to the honest processes that the adversary picks, with no deadline.
   In the paper too, the delivery rule is only for the messages of honest processes.
6. **Non-Zeno hypothesis.**
   Each ◇ form assumes that the clock goes past each time, so its runs are infinite.
   An execution of the paper is finite, and it has at most m(λ) iterations (proof of Theorem 4).
   The paper assumes only that the environment "never halts early" (Section 4.3).
   The time bounds of Section 4.2 do not need the non-Zeno hypothesis.
7. **Outputs.**
   The outputs of a process are a function of its view, and the model has no output step.
   In the paper, a process outputs a new LOG each time that it sees a finalized blockchain.
   Both give the same set of outputs, because a view never gets smaller.

### 6.3 Differences from Tendermint

| Topic | Tendermint | Simplex |
|---|---|---|
| Deadline of an honest message sent at time s | max(GST, s) + δ | max(GST, s+δ), as in the paper |
| Faulty message | Gossip: each honest process receives it by its deadline | Only the receiver c of `faultyStep p m c` receives it, with no deadline |
| Timers | Three timeouts in each round, which increase with the round | One timer of 3Δ in each iteration |
| Bound on δ | δ > 0 | δ < Δ, with no lower bound |
| ◇ forms | Clock progress, from fairness and a measure of the honest work at one clock value | A non-Zeno hypothesis |
| Votes | Voting power in Lean (`Weight.lean`), and a count of validators in TLA+ | A count of processes |
| Order of the work | TLA+ first, then a port to Lean | For each part, Lean first and then TLA+ |
| Mathlib | Not used | Not used: the probability results are counts, and the limits stay on paper |

The Lean proofs are expected to be faster, so each part starts in Lean.

## 7. Names and steps

### 7.1 Files

```
simplex/
├── design.md          this document
├── lean/
│   ├── lakefile.toml, lean-toolchain, Makefile, SimplexLean.lean
│   ├── Prelude/       copies of Tendermint files, each with its source in a comment
│   ├── Core/          processes, quorums, blocks, blockchains and messages
│   ├── Async/         the Async level and its examples
│   ├── PartialSync/   the PartialSync level and its examples
│   ├── Refinement/    PartialSync to Async
│   ├── Safety/        Lemmas 1 to 3 and Theorem 2
│   ├── Liveness/      Lemmas 4 to 6, Theorems 3, 4a and 5 for one schedule, and the ◇ forms
│   └── Probability/   Theorem 4b and the sum of Theorem 5
└── tla/
    ├── Makefile
    ├── SimplexAsync.tla, SimplexPartialSync.tla
    ├── *MC.tla, *MC.cfg and *Counterexample.cfg files
    └── proof modules for the Lean folders Refinement/, Safety/ and Liveness/
```

The Lean package uses the settings of `tendermint/lean/`: Lean v4.36.0, `autoImplicit` off, and no Mathlib.
The Prelude copies come from `tendermint/lean/Prelude/`, as needed, and `Weight.lean` is not copied.
The READMEs come later.

### 7.2 Names

The TLA+ specification uses the Lean names.
In TLA+, the names of constants, actions and theorems start with a capital letter, as in Tendermint.

| Paper | Lean | TLA+ |
|---|---|---|
| The processes | `processes` | `Processes` |
| The faulty processes | `faulty` | `Faulty` |
| Lₕ | `Leader h` | `Leader[h]` |
| δ, Δ, GST | `delta`, `timerDelta`, `gst` | `Delta`, `TimerDelta`, `GST` |
| Current iteration of p | `iteration p` | `iteration[p]` |
| The timer of the current iteration fired | `timerFired p` | `timerFired[p]` |
| Checked a proposal of iteration h (Lean), or of the current iteration (TLA+) | `checkedProposal p h` | `checkedProposal[p]` |
| Pending transactions | `pending p` | `pending[p]` |
| View | `view p` | `view[p]` |
| Pool of `Async` | `sent` | `sent` |
| A faulty step forged a message | `forged` | none |
| Steps with no forgery, and their reachable states | `NextNF`, `ReachableNF` | none |
| Clock, send times and timer expiry of `PartialSync` | `now`, `sentTime`, `timerExpiry p` | `now`, `sentTime`, `timerExpiry[p]` |
| Ghost entry times of `PartialSync` | `enteredAt p h` | `enteredAt[p][h]` |
| Step 3 | `checkProposal p m` | `CheckProposal(p, m)` |
| Step 2, when the timer fires | `fireTimer p` | `FireTimer(p)` |
| Step 4, then steps 1 and 2 | `nextIteration p c c′` | `NextIteration(p, c, c2)` |
| Delivery | `deliver p M` | `Deliver(p)` |
| Faulty step | `faultyStep p m c` | `FaultyStep(p, m, c)` |
| Input of a transaction | `input p tx` | `Input(p, tx)` |
| Clock step | `tick` | `Tick` |
| Lemma 1 | `lemma1_noForgery` | `Lemma1NoForgery` |
| Lemma 2 | `lemma2_notarizedUnique` | `Lemma2NotarizedUnique` |
| Lemma 3 | `lemma3_noDummyNotarization` | `Lemma3NoDummyNotarization` |
| Theorem 2 | `theorem2_consistency`, `partialSync_consistency` | `Theorem2Consistency`, `PartialSyncConsistency` |
| Lemma 4 | `lemma4_syncIterations` | `Lemma4SyncIterations` |
| Lemma 5a | `lemma5a_nextIteration` | `Lemma5aNextIteration` |
| Lemma 5b | `lemma5b_finalized` | `Lemma5bFinalized` |
| Second claim of Lemma 5, as in the paper | none | `Lemma5ClaimTwoPaper`, in the counterexample `.cfg` |
| Lemma 6 | `lemma6_faultyLeader` | `Lemma6FaultyLeader` |
| Theorem 3 | `theorem3_optimistic` | `Theorem3Optimistic` |
| Theorem 4a | `theorem4a_worstCase` | `Theorem4aWorstCase` |
| Theorem 4b | `theorem4b_runCount` | none, Lean only |
| Theorem 5 for one schedule | `theorem5_oneSchedule` | `Theorem5OneSchedule` |
| Theorem 5, sum | `theorem5_sum` | none, Lean only |
| ◇ forms | `theorem3_eventually`, `theorem4a_eventually`, `theorem5_eventually` | `Theorem3Eventually`, `Theorem4aEventually`, `Theorem5Eventually` |

### 7.3 Steps

1. Write this design document, and get a review of it.
2. Write the Lean specification: `Core`, `Async`, `PartialSync` and their examples, with `make check`.
3. Port the specification to TLA+.
   Run TLC on the small models and on the counterexample `.cfg`.
4. Prove the safety results in Lean (Section 5.1).
5. Prove the safety results in TLAPS.
6. Prove the liveness results for one schedule in Lean (Section 5.2).
7. Prove the results of step 6 in TLAPS.
8. Prove the counting results in Lean (Section 5.3).

At the end of each step, commit the step with no push, and report the result.
Then start the next step, unless the reviewer stops the work.
If a proof finds an error in a specification, change the Lean and the TLA+ specifications in the same commit.
Report each such change.
