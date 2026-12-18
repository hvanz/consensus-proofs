# TLA+ specifications and proofs of Fast Tendermint

This directory has TLA+ specifications of Fast Tendermint and TLAPS proofs of their properties.
The protocol is Algorithm 1 of version 2 of the paper [arXiv:2608.13434](https://arxiv.org/abs/2608.13434v2).
In this document, "L18" is line 18 of Algorithm 1, and "v1" and "v2" are the two versions of the paper.

## Status

The specifications cover one height.
TLAPS proves these theorems:

| Theorem | Statement | Module |
| --- | --- | --- |
| `AgreementThm` | `Spec => []Agreement` | `FastTendermintProofs` |
| `NoConflictingPolkaThm` | `Spec => []NoConflictingPolka` | `FastTendermintProofs` |
| `ValidityThm` | `Spec => []Validity` | `FastTendermintSafetyProofs` |
| `ValidBoundedThm` | `Spec => []ValidBounded`, that is `valid_p.round <= round_p` | `FastTendermintSafetyProofs` |
| `AsyncAgreementThm` | `SpecAsync => []Agreement` | `FastTendermintAsyncProofs` |
| `RefinementThm` | `TSpec => SpecAsync` | `FastTendermintPartialSyncRefinement` |
| `TimedAgreementThm` | `TSpec => []Agreement` | `FastTendermintPartialSyncRefinement` |
| `TerminationThm` | `TSpec => Termination` | `FastTendermintPartialSyncTermination` |

`Agreement` and `Validity` are the properties of Section 2 of the paper, for the correct processes.
`Termination` has a premise:

```tla
Termination ==
  TerminationConditions => \A p \in Correct : <>(decision[p] # nil)

TerminationConditions ==
  /\ EveryCorrectProposesAgain
  /\ TDeltaPropose > TDeltaPrecommit
```

`EveryCorrectProposesAgain` says that each correct process is the proposer of a round above each round.
A proposer function that rotates among all processes satisfies it.
The section [Differences from the paper](#differences-from-the-paper) gives the reason for the second conjunct.

No proof step is `OMITTED`.
The proof modules have no top-level `ASSUME` and no `AXIOM`.
The only axioms are the `ASSUME` statements of `FastTendermint.tla` and `FastTendermintPartialSync.tla`.
The section [Assumptions](#assumptions) lists them.

## Changes from the first version of the paper

Algorithm 1 of v2 has two changes from [v1](https://arxiv.org/abs/2608.13434v1):

1. L40 has an upper bound: `round_p > r > valid_p.round`.
2. `OnTimeoutPrecommit` has two new lines before the call of `StartRound`, which is now L50:

```text
48: if 2f + 1 ⟨PRECOMMIT, round, id(v)⟩ with round > valid_p.round then
49:     valid_p ← (round, id(v))
50: StartRound(round + 1)
```

v2 also deletes footnote 2 of v1, which gave the observation rule priority over the other rules.

Algorithm 1 of v1 does not satisfy Agreement.
A process can leave round `r` through L34 and not through L32.
Then it keeps a valid round below `r`.
In a later round, it can precommit a value other than the value that can commit in round `r`.
Such a trace exists with `n = 6` and no faulty process, and in it two correct processes decide different values.
L48 and L49 put the update of `valid` in the step that leaves round `r`.
The model `FastTendermintCe.cfg` runs the message set of that trace on Algorithm 1 of v2, and it must pass.

## Specifications

There are three specifications.
TLAPS proves that `TSpec` refines `SpecAsync`.
`SpecAsync` is not a refinement of `Spec`, because it splits some steps of `Spec` into two steps.
For example, `WaitForValidStep` sets `valid` to a round below the current round, and it sends no message.
In `Spec`, this update is part of `Propose`, which also sends the proposal.
`Observation` also changes only `valid`, but it sets the current round.
Thus `SpecAsync` has its own proof of Agreement, and `ValidityThm` is only for `Spec`.

| Module | Specification | Content |
| --- | --- | --- |
| `FastTendermint.tla` | `Spec` | Algorithm 1 with no clock. The actions read all sent messages. |
| `FastTendermintAsync.tla` | `SpecAsync` | `Spec` with L34 and L35 in a different step from L46 to L50. |
| `FastTendermintPartialSync.tla` | `TSpec` | `SpecAsync` with a clock, timers, received messages and partial synchrony. |

`Spec` has no clock, no GST, no bound on the message delay and no fairness.
Each `upon` rule and each function of Algorithm 1 is one action, and the actions can occur in any order.
No rule has priority over another rule.
Each conjunct has a comment that gives its line in Algorithm 1, or that says why it has no line.

`SpecAsync` is `Spec` with four changes:

1. `QuorumAny(p, r)` does L34 and L35. `OnTimeoutPrecommitAt(p, r)` does L46 to L50. `Spec` does these lines in one step.
2. The variable `pc` gives the state of the precommit timer of each correct process and each round.
3. L48 counts the precommits in a set `E` that the step selects. `E` is the model of the precommits that the process received.
4. `WaitForValidStep(p)` is the update of L39 to L41. `ProposeAsync(p)` sends the proposal, and it does not change `valid`.

`TSpec` extends `SpecAsync`, so the refinement mapping is the identity.
Each timed action has the prefix `T`, for example `TPropose(p)`, because `SpecAsync` already uses the names.
The model of time and messages is the model of [`TendermintPartialSync.tla`](https://github.com/circlefin/formal-tendermint/blob/0d8a39ee3683c6d0472a4030f6fc337648f0dce1/tendermint/tla/TendermintPartialSync.tla) of Tendermint:

- `now` is a clock in `Nat`. Only `Tick` changes it, and `Tick` adds 1.
- `rcvd[p]` is the set of messages that `p` received. A correct action reads only `rcvd[p]`, and never `sent`.
- `Deliver(p)` gives `p` all the messages that are available to `p`, in one step.
- The delivery deadline of a message is the later of its send time and `GST`, plus `Delta`.
- `Tick` cannot occur while a correct process can do a step, or while a message is late.
- `proposeTimer[p]`, `waitTimer[p]` and `pc[p][r]` are the timers of L17, L10 and L35.
- `enteredAt[p][r]` records the time when `p` entered round `r`.
- `TSpec` has weak fairness on each correct action, on `Deliver(p)` for each correct `p`, and on `Tick`. Faulty processes have no fairness.

The timeouts of round `r` are `T0Propose + r * TDeltaPropose` and `T0Precommit + r * TDeltaPrecommit`.
The timeout of `WaitForValid` in round `r` is the precommit timeout of round `r`, as at L10.

## Proof of Agreement

The inductive invariant is `Helpers /\ EscapeInv`.
It reads only the variables of `Spec`, so the proof needs no history variable and no refinement mapping.

`Helpers` has seven conjuncts.
Examples are `VoteUnique`, which says that a correct process sends at most one precommit in a round.
Another example is `ValidHasQuorum`, which says that a valid round other than `-1` has `2f + 1` precommits for the valid value.

`EscapeInv` is a bound on a count, for each round `r` and each value `v`.
`FastTendermintInv.tla` has these definitions:

| Name | Meaning |
| --- | --- |
| `CanCommit(S, r, v)` | At most `f` correct processes precommitted a payload other than `v` in round `r`. `nil` is such a payload. |
| `Below(round, r)` | The correct processes whose round is `r` or less. |
| `Escaped(round, valid, r)` | The correct processes whose round is above `r` and whose valid round is below `r`. |
| `OtherAbove(S, r, v)` | The correct processes that precommitted a value other than `v` in a round above `r`. |
| `Tainted(...)` | `Escaped` together with `OtherAbove`. |
| `EscapeBound(...)` | If `CanCommit`, then `Tainted` is empty, or `Tainted` together with `Below` has `f` or fewer elements. |

The proof has these steps:

1. `n - f` precommits for `v` in round `r` give `CanCommit(sent, r, v)`, because a correct process precommits once in a round.
2. If `CanCommit(sent, r, v)`, then each set of `n - f` precommits of round `r` has `2f + 1` precommits for `v`. Thus the timer of round `r` and L48 give a valid round of `r` or more.
3. A process can also skip round `r` through the timer of a round `r0 > r`. The quorum of round `r0` has `n - f` senders, and at most `f` correct processes are not in it. Each correct sender is above round `r`. Thus after the first skip, at most `f` correct processes are at or below round `r`.
4. Steps 2 and 3 make `EscapeInv` inductive. The lemma `EscapeStep` has one case for each action.
5. With `EscapeInv`, no value other than `v` has `2f + 1` precommits in a round at or above `r`. A decision needs `n - f` precommits, so two decisions have the same value.

The proof of v2 in Lemma 2 is an induction on rounds.
An SMT solver cannot do this induction, so `EscapeInv` gives the result of the induction as a state invariant.

`FastTendermintCounting.tla` has the counting lemmas, for example Lemma 1 of the paper.
These lemmas use `n > 5 * f` and the cardinality of finite sets.
No fact about quorums is an assumption.

`ValidityThm` uses the invariant `ValidityInv`.
It says that `Validate(v)` is true for each correct precommit for a value `v`.
As in the proof of Theorem 4, the first correct precommit for `v` comes from L19, which checks `Validate(v)`.
`ValidBoundedThm` shows that L27, L33, L41 and L49 give a valid round at or below the current round.

### Agreement at the other levels

`AsyncAgreementThm` uses the invariant `AsyncHelpers /\ EscapeInv`.
`AsyncHelpers` adds two conjuncts to `Helpers`:

- `ScheduledHasQuorum`: if L34 fired for `p` in round `r`, then `sent` has `n - f` precommits of round `r`.
- `PcTypeOK`: the type of `pc`.

`FastTendermintAsyncProofs` uses the lemmas of `FastTendermintProofs` for each step that is also a step of `Spec`.
It proves the other four actions: `ProposeAsync`, `WaitForValidStep`, `QuorumAny` and `OnTimeoutPrecommitAt`.
The lemma `TimeoutAtFacts` gives the valid round of a process at the expiry of its timer.

`RefinementThm` shows that each step of `TSpec` is a step of `SpecAsync` or a stuttering step.
In `TQuorumAny`, the set `E` is the set of precommits of round `r` in `rcvd[p]`.
`Deliver` and `Tick` are stuttering steps of `SpecAsync`.
The invariant `TermInv` gives `rcvd[p] \subseteq sent`, so a quorum in `rcvd[p]` is a quorum in `sent`.
`TimedAgreementThm` follows from `RefinementThm` and `AsyncAgreementThm`.

## Proof of Termination

`TerminationThm` has two parts:

1. `SomeDecidesEv` shows that eventually one correct process decides. This part is Theorem 7 of the paper, with Lemmas 5 and 6.
2. `AnyLeads` shows that one correct decision leads to the decision of each correct process.

This tree shows the main theorems.
A theorem with no module name is in the module of the theorem above it.
In the tree, `...X` is the module `FastTendermintPartialSyncX`.

```text
TerminationThm                              ...Termination
`-- EachDecides
      |-- SomeDecidesEv                     ...TerminationCrossRound, Theorem 7
      |     |-- GoodExists                  from EveryCorrectProposesAgain
      |     `-- NoGoodRoundUndecided        ...TerminationWithinRound, Lemmas 5 and 6
      |           |-- GoodRoundFromGood     ...TerminationWithinRoundFrame
      |           |-- EnteredEvAll          ...TerminationWithinRound
      |           |     `-- EnteredReach    ...TerminationRoundProgress
      |           |           `-- RoundInvThm  ...TerminationRoundInv
      |           `-- NoFirstAt
      |                 |-- WithinRoundBox  ...TerminationWithinRoundInv
      |                 `-- ClockReaches    ...TerminationNonZeno
      |                       `-- ClockInvThm  ...TerminationNonZenoInv
      |-- AnyLeads                          decision propagation
      `-- TermInvThm                        ...TerminationBase
```

A good round is a round `r` with `Good(r)`:

```tla
Good(r) ==
  /\ r > GST + 1
  /\ r > 2 * Delta + T0Precommit
  /\ Proposer[r] \in Correct
```

`SomeDecidesEv` is a proof by contradiction.
Assume that no correct process ever decides.
`GoodExists` gives a good round `r`.
`EnteredEvAll` shows that a correct process eventually enters round `r`.
`WithinRoundBox` gives the invariants of round `r`, and they put a bound on the clock while no correct process decides.
`ClockReaches` shows that the clock gets past each bound.
This is a contradiction.

The modules have these parts:

- `...TerminationBase` proves `TermInvThm`, `TSpec => []TermInv`. `TermInv` has the basic facts of the timed specification, for example `RcvdInSent`.
- `...TerminationNonZenoInv`, `...TerminationNonZenoStep` and `...TerminationNonZeno` prove that the clock grows without a bound while no correct process decides. The proof uses only the weak fairness of each action.
- `...TerminationRoundInv` and `...TerminationRoundProgress` prove that each correct process enters each round while no correct process decides.
- `...TerminationWithinRoundFrame`, `...TerminationWithinRoundInv` and `...TerminationWithinRound` prove Lemmas 5 and 6. The invariants are in `FastTendermintPartialSyncInvWithinRound.tla`.
- `...TerminationCrossRound` proves `GoodExists` and `SomeDecidesEv`.
- `...Termination` proves decision propagation and `TerminationThm`. This part does not use the clock or Agreement.

The paper gives time bounds.
The proof changes each time bound into a state invariant under `NoDecision`, through the guard of `Tick`.
Each invariant says that a fact holds after a time bound, or that the clock is at or below a bound.
The TLA+ proof of Tendermint in [`../../tendermint/tla`](../../tendermint/tla) uses the same method.

## Differences from the paper

This table gives each difference between the TLA+ theorems and the statements of v2.
In the table, `F` is the first time when a correct process enters round `r`, and `D` is `Delta`.

| Subject | v2 | TLA+ |
| --- | --- | --- |
| `Delta` | No lower bound. | `Delta > 0`. With `Delta = 0`, a faulty process can stop the clock. |
| Proposer function | The proposer role rotates among all processes. | `EveryCorrectProposesAgain`, which a rotation satisfies. |
| Increments of the timeouts | Theorem 7 assumes `timeoutPropose(r) > 2 timeoutPrecommit(r)`. | `TDeltaPropose > TDeltaPrecommit`. The assumption of v2 at each round gives this condition. |
| `WaitForValid` | A loop in `StartRound`. | An action of its own. The other rules and timers of the proposer run during the wait, and a round change stops it. |
| Lemma 6, condition (1) | `t > GST + timeoutPrecommit(r - 1)`. | `Good(r)` has `r > GST + 1`. The lemma `EntryLate` shows that each entry into round `r` is at time `r` or later. |
| Lemma 6, conditions (3) and (4) | Strict bounds with `2∆`. | `GoodRound(r)` has `>=` with `2 * Delta + 2`, because time is discrete. `GoodRoundFromGood` gets `GoodRound(r)` from `Good(r)`. |
| Lemma 5, hypotheses | `p` starts round `r` after `GST + timeoutPrecommit(r - 1)`, and no correct process is above round `r`. | `GoodRound(r)`. The lemmas `NoHighEarly`, `NoHighLate` and `PcLate` show that no correct process is above round `r` before the proposal. |
| Lemma 5, conclusion | `vr` is at least each valid round at the entry into round `r`. | `WaitLearned` and `ValidCompatible`: before its precommit of round `r`, each correct process accepts the proposal. |
| Lemma 6, time of the decision | Not stated. The steps of the proof give `t + 4∆ + timeoutPrecommit(r)`. | With no decision, the clock is at or below `F + timeoutPrecommit(r) + 3D + 1`. |
| Lemma 6, conclusion | All correct processes decide in round `r`. | One correct process decides. `AnyLeads` gives the decision of each correct process. |
| Round and clock progress | Not stated. | `...TerminationNonZeno` and `...TerminationRoundProgress`. |

The second conjunct of `TerminationConditions` is necessary.
With equal increments, `timeoutPropose(r) - timeoutPrecommit(r)` is the same at each round.
Then condition (3) of Lemma 6 can be false at each round.
The model `FastTendermintPartialSyncGap.cfg` has equal increments, and TLC finds a correct process in round 3 that did not decide.

## Deviations of the model

These choices of the model add behaviors or remove behaviors.
The header comments of `FastTendermint.tla` and `FastTendermintPartialSync.tla` give each one.

- **Timeouts in `Spec`.** `Spec` has no clock. The update of L41 is optional. L44 can occur at any time while a process that is not the proposer is in the step `propose`. These choices add behaviors.
- **`getValue()`.** It returns only a value that `Validate` accepts. This removes behaviors. The proof of Theorem 4 gets validity from L19, so the proofs do not use this choice.
- **L48 in `Spec`.** `Spec` has no received messages, so L48 reads all of `sent`. This removes behaviors. `SpecAsync` reads a set `E` of received messages, and `AsyncAgreementThm` covers those behaviors.
- **`id(v)`.** It is `v`. Section 4 of the paper assumes that `id` is collision resistant.
- **The loop of L39.** In `Spec`, it is one update in `Propose`. In `SpecAsync` and `TSpec`, each change of `valid` is one step.
- **The timed specification.** It has one propose timer for each process. The pseudo-code does not say what a second call of `StartRound` does during the wait of L10, so the wait does not block the process.

## Assumptions

The theorems depend on these assumptions:

- The `ASSUME` statements of `FastTendermint.tla`: a finite and non-empty set of `n` processes, at most `f` faulty processes, and `n > 5 * f`. There is at least one valid value, `nil` is not a value, and `Proposer` is a function from rounds to processes.
- The `ASSUME` statements of `FastTendermintPartialSync.tla`: `Delta > 0`, `GST` is a natural number, and the four timeout constants are positive natural numbers.
- `ASSUME MessageFields` in `FastTendermintPartialSync.tla`. It gives the type of each field of a message. It is true by the definition of `Messages`, and TLC checks it. It is necessary because `tlapm` cannot unfold a set definition with more than one bound variable.
- Authenticated messages. A faulty step sends only messages whose sender is faulty.
- The fairness conditions of `TSpec`, and `TerminationConditions`, which is the premise of `Termination`.

The assumptions and `TerminationConditions` can be true together.
An example is a rotation of the proposer, `n = 6`, `f = 1`, `TDeltaPropose = 2` and `TDeltaPrecommit = 1`.
No TLC model can evaluate `TerminationConditions`, because each model has a finite set of rounds.

## Files

| Files | Content |
| --- | --- |
| `FastTendermint.tla` | `Spec`, `Agreement` and `Validity`. |
| `FastTendermintInv.tla` | The invariants of the proofs of `Spec`. Definitions only. |
| `FastTendermintCounting.tla` | The counting lemmas. |
| `FastTendermintProofs.tla` | `AgreementThm` and `NoConflictingPolkaThm`. |
| `FastTendermintSafetyProofs.tla` | `ValidityThm` and `ValidBoundedThm`. |
| `FastTendermintAsync.tla`, `FastTendermintAsyncInv.tla` | `SpecAsync` and its invariant. |
| `FastTendermintAsyncProofs.tla` | `AsyncAgreementThm`. |
| `FastTendermintPartialSync.tla` | `TSpec` and `Termination`. |
| `FastTendermintPartialSyncInv.tla`, `FastTendermintPartialSyncInvRound.tla`, `FastTendermintPartialSyncInvWithinRound.tla` | The invariants of the proof of Termination. Definitions only. |
| `FastTendermintPartialSyncTermination*.tla` | The proof of Termination. |
| `FastTendermintPartialSyncRefinement.tla` | `RefinementThm` and `TimedAgreementThm`. |
| `*MC.tla`, `*.cfg` | The TLC models. |
| `Makefile` | The proof checks and the TLC checks. |

## Checks

### Tools

The checks need `tlapm` and TLC.
See the section "Tools" of [the TLA+ README of Tendermint](https://github.com/circlefin/formal-tendermint/blob/0d8a39ee3683c6d0472a4030f6fc337648f0dce1/tendermint/tla/README.md) for the installation.
The checks ran with `tlapm` commit `fd3988f`, and with TLC 2.19 of 8 August 2024 on Java 17.

### Proofs

Run these targets from this directory:

```bash
make safety        # Agreement, Validity and ValidBounded for Spec
make async         # Agreement for SpecAsync
make termination   # Termination, the refinement and Agreement for TSpec
make               # all three
```

`tlapm` checks only the root module, so each module has its own run.
Thus `make async` runs `make safety` first, and `make termination` runs `make async` first.
Each run uses `--nofp`, so a fingerprint from an earlier run cannot hide a failure.
`tlapm` does not report a proof step that has no proof.
Thus each run also makes sure that `tlapm --summary` reports no incomplete proof.
The logs are in `<module>.tlapm.log` and `<module>.summary.log`.

At a high load, an `ENABLED` step of `FastTendermintPartialSyncTerminationNonZenoStep` can time out.
Then run `make termination TLAPMFLAGS="--stretch 4"`, which multiplies each timeout of a backend by 4.

### TLC

```bash
make check         # the TLC checks of Spec, some minutes
make check-term    # the TLC checks of SpecAsync and TSpec, about one hour
```

Each check makes sure that a model passes, or that a model fails with the expected message.
A model that must fail is a coverage guard or a control.
A coverage guard shows that the run gets to a rule or a case of an invariant.
A control shows that a check can find a violation.
For example, `FastTendermintAsyncInvControl.cfg` removes L48 and L49, and `EscapeInv` must fail.

Some other models are simulations, and no target runs them.
Run one with `make tlc MC=<module> CFG=<config> OPTS="-simulate num=100 -depth 60"`.

SANY of `tla2tools.jar` 2.19 does not parse the modules that use `FastTendermintPartialSyncTerminationNonZeno`.
It does not accept `[]` on an action formula that is not of the form `[A]_v`.
`tlapm` accepts these formulas.

### Results

`make all TLAPMFLAGS="--stretch 4"` proved all modules on 9 December 2026, in 41 minutes of wall time.
It ran on an Apple M4 Pro with 14 cores.
`tlapm --summary` reported no incomplete proof.

| Module | Obligations |
| --- | ---: |
| `FastTendermintCounting` | 174 |
| `FastTendermintProofs` | 1,076 |
| `FastTendermintSafetyProofs` | 284 |
| `FastTendermintAsyncProofs` | 535 |
| `FastTendermintPartialSyncTerminationBase` | 1,555 |
| `FastTendermintPartialSyncTerminationNonZenoInv` | 427 |
| `FastTendermintPartialSyncTerminationNonZenoStep` | 974 |
| `FastTendermintPartialSyncTerminationNonZeno` | 897 |
| `FastTendermintPartialSyncTerminationRoundInv` | 545 |
| `FastTendermintPartialSyncTerminationRoundProgress` | 509 |
| `FastTendermintPartialSyncTerminationWithinRoundFrame` | 916 |
| `FastTendermintPartialSyncTerminationWithinRoundInv` | 1,870 |
| `FastTendermintPartialSyncTerminationWithinRound` | 207 |
| `FastTendermintPartialSyncTerminationCrossRound` | 36 |
| `FastTendermintPartialSyncTermination` | 277 |
| `FastTendermintPartialSyncRefinement` | 136 |
| Total | 10,418 |

`make check` and `make check-term` passed on 10 December 2026, in 7 and 20 minutes.
Each guard and each control gave the violation that it names.
This table gives the exhaustive models that must pass.

| Model | Specification | Distinct states |
| --- | --- | ---: |
| `FastTendermintSmall` | `Spec`, `n = 3`, `f = 0` | 38,172 |
| `FastTendermintCe` | `Spec`, `n = 6`, `f = 1`, the trace of v1 | 111,152 |
| `FastTendermintValidAbove` | `Spec`, `n = 6`, `f = 1` | 13,558 |
| `FastTendermintInvSkip` | The invariants of `Spec`, `n = 6`, `f = 1` | 3,854,080 |
| `FastTendermintInvValidity` | The invariants of `Spec`, with an invalid value | 3,781,504 |
| `FastTendermintAsyncInvSmall` | The invariants of `SpecAsync`, `n = 3`, `f = 0` | 169,596 |
| `FastTendermintPartialSyncSmall` | `TSpec`, `n = 3`, `f = 0` | 1,947,131 |
| `FastTendermintPartialSyncWithinRound` | The invariants of one good round | 301,081 |
