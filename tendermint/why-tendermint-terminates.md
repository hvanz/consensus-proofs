# Why Tendermint terminates

This page gives the argument that each correct process eventually decides in one height of Tendermint.
It follows Lemmas 5 to 7 of [The latest gossip on BFT consensus](https://arxiv.org/abs/1807.04938).
It also has the repairs that the TLA+ and Lean proofs found necessary.
It does not refer to one of these proofs.

## The setting

- There are `n = 3f + 1` processes, and at most `f` of them are faulty.
  A quorum has `2f + 1` processes, so the correct processes alone make a quorum.
- Before the global stabilization time (GST), the network can delay messages for any time.
  If a correct process sends or receives a message at time `t`, each correct process receives it by `max(t, GST) + Δ`.
- The argument assumes that `Δ > 0`.
  With `Δ = 0`, a faulty process that sends a new message after each delivery can stop the clock, and no timeout expires.
- The timeout of each step grows with the round: `timeoutX(r) = initTimeoutX + r · timeoutDelta`.
  The argument assumes that `initTimeoutX > 0` and `timeoutDelta > 0`.
- The argument assumes that each correct process is the proposer of a round above each bound.
  A faulty proposer can stay silent, so one correct proposer round is not sufficient.
- A correct process that can do a step eventually does it.
- Time does not advance while a correct process can do a step (maximal progress).
  Thus a correct process acts on a message or a timeout at the time when it occurs.
- When no correct process can do a step, time advances.
  Thus each timeout of a correct process eventually expires, also when a faulty proposer stays silent.

## The argument in five steps

**1. One decision is sufficient.**
A correct process decides when it has a proposal and `2f + 1` precommits for its value.
It got these messages, so each correct process also gets them.
Each correct process then decides on the same value.
Thus the problem is to show that one correct process decides.

**2. The rounds increase.**
Assume that no correct process decides.
Then no correct process stays in a round for ever.
In each step of a round, a timeout expires or a quorum of messages arrives, and the process moves on.
Thus the correct processes reach rounds above each bound, and these rounds start after GST.

**3. A good round decides, or a lock from an old round blocks it.**
A round `r` is good when these conditions are true at the time `t` when the first correct process enters `r`:

- `t ≥ GST + timeoutPrecommit(r - 1)`.
  Let `T = t - timeoutPrecommit(r - 1)`, so `T ≥ GST`.
  The first process started its precommit timer of round `r - 1` at `T`, when it had `2f + 1` precommits of that round.
  These precommits reach each correct process by `T + Δ`, also when they were sent before GST.
  Thus by `T + Δ`, each correct process starts that timer or is in a higher round.
  Each correct process then enters `r` within `Δ` after `t`.
- The proposer of `r` is correct.
- The valid round of the proposer is at or above the lock round of each correct process.
- Each timeout of round `r` is longer than `2Δ`.

The proposer proposes its valid value `v`, and `v` reaches each correct process before its propose timeout expires.
No lock is above the valid round of the proposal, so each correct process accepts `v` and prevotes for it.
The `2f + 1` correct prevotes arrive before each prevote timeout, so each correct process precommits `v`.
The `2f + 1` correct precommits then give a decision.

Each timer waits for two delays of `Δ` only.
In the first delay, gossip brings the event that started the timer to each correct process.
In the second delay, their replies arrive.
The first condition removes the difference between the entry times, so no timeout must be longer than another one.

One event can stop this sequence.
A message of an old round can arrive late.
A correct process can then lock a value at a round above the valid round of the proposer.
That process can reject the proposal.
This document calls such an event a blocking lock.

**4. Good rounds occur again and again.**
The timeouts grow with the round, so from some round on, each timeout is longer than `2Δ`.
The difficult condition is the third one, which needs a proposer whose valid round dominates all correct locks.
A round is high when it starts after GST and has `timeoutPrecommit(r) > 2Δ`.
Each round above a high round is also high.
The other rounds are low, and only a finite number of rounds are low.
Look at the highest correct lock round:

- Assume that a correct process locks at a high round.
  Then the lock evidence reaches each correct process before a correct process enters a higher round.
  Each correct process then has a valid round at or above the lock.
- Assume that each lock stays at a low round.
  Then the highest lock round can increase only a finite number of times.
  After the last increase, the process with that lock dominates each new lock.

Thus some correct process `d` eventually dominates the locks at the start of each new round.
`d` is the proposer of a round above each bound, so good rounds occur again and again.

**5. Blocking locks stop only a finite number of good rounds.**
A blocking lock comes from a late message of an old round `lr`.
The good round starts at least `timeoutPrecommit(lr)` after `2f + 1` precommits of round `lr`.
After GST, a message is late for at most `Δ`.
Thus `lr` started before GST, or `timeoutPrecommit(lr) ≤ Δ`, so `lr` is a low round.
The TLA+ and Lean proofs show this bound.
A correct process locks at most once in each round.
Thus there is only a finite number of pairs of a correct process and a low round, and each blocking lock uses a new pair.
Good rounds occur again and again, so eventually a good round has no blocking lock.
That round decides, by step 3, and step 1 gives the decision of each correct process.

## Repairs to the paper argument

- **The late entry.** The paper puts the delay of round `r - 1` in the propose timeout.
  The proofs use the first condition of a good round instead.
  A round satisfies it when the round before it started after GST.
- **The blocking lock.** The paper proof does not show that no lock occurs during the good round.
  A late message can cause such a lock, so step 5 is necessary.
- **The dominator.** The paper gives only an informal reason that a proposer with a high enough valid round exists.
  Step 4 gives the argument.
- **The timeouts.** With the timeouts of the paper, `timeoutPropose(r) - timeoutPrecommit(r - 1)` is the same at each round.
  Thus the inequality of the paper is true at all rounds, or at no round.
  The argument needs only that each timeout of the good round is longer than `2Δ`, and this is true from some round on.
