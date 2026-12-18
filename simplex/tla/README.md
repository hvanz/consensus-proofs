# TLA+ specification and proofs of Simplex

This directory has the TLA+ specification of Simplex, the TLC models and the TLAPS proofs.
[`../README.md`](../README.md) gives the scope of each proof, the findings, the proof sizes and the check times.
[`../design.md`](../design.md) gives the design of the model, of the statements and of the proofs.
The Lean proofs in [`../lean/`](../lean/README.md) have the same safety and liveness statements, and also the counting results.

## Specifications

The specification has two levels (design, Section 2.8).

| Module | Specification | Content |
| --- | --- | --- |
| `SimplexAsync.tla` | `Spec` | The `Async` level. It has no clock, a timer can fire at any time, and a delivery has no deadline. |
| `SimplexPartialSync.tla` | `PSSpec` | The `PartialSync` level. It extends `SimplexAsync` with the clock `now`, the send times, the timer expiry, `GST`, `Delta` and `TimerDelta`. |

The steps of `Async` are `CheckProposal`, `FireTimer`, `NextIteration`, `Deliver`, `FaultyStep` and `Input`.
`PartialSync` adds the step `Tick`, which adds 1 to `now`.
`PartialSync` also has the ghost variable `enteredAt`, which records the time when each process entered each iteration.
No step reads `enteredAt`.

The names come from the Lean specification.
Design Section 7.2 gives the paper name and the Lean name of each TLA+ name.
`PSSpec` has no fairness.
Each time bound of the paper is a state invariant over `now`, because the guard of `Tick` gives maximal progress.

## Theorems

| Theorem | Statement | Module |
| --- | --- | --- |
| `Lemma1Inv` | `Spec => []Lemma1NoForgery` | `SimplexAsyncPool` |
| `Lemma2Inv` | `Spec => []Lemma2NotarizedUnique` | `SimplexAsyncSafety` |
| `Lemma3Inv` | `Spec => []Lemma3NoDummyNotarization` | `SimplexAsyncSafety` |
| `Theorem2Inv` | `Spec => []Theorem2Consistency` | `SimplexAsyncSafety` |
| `Refinement` | `PSSpec => Spec` | `SimplexPartialSyncRefinement` |
| `PartialSyncLemma1Inv`, `PartialSyncLemma2Inv`, `PartialSyncLemma3Inv`, `PartialSyncConsistencyInv` | The four safety statements for `PSSpec` | `SimplexPartialSyncRefinement` |
| `Lemma4Inv` | `PSSpec => []Lemma4SyncIterations` | `SimplexPartialSyncLivenessLemma4` |
| `Lemma5aInv` | `PSSpec => []Lemma5aNextIteration` | `SimplexPartialSyncLivenessLemma5a` |
| `Lemma5bInv` | `PSSpec => []Lemma5bFinalized` | `SimplexPartialSyncLivenessLemma5b` |
| `Lemma6Inv` | `PSSpec => []Lemma6FaultyLeader` | `SimplexPartialSyncLivenessLemma6` |
| `Theorem3Holds` | `PSSpec => Theorem3Optimistic(t, tx)` | `SimplexPartialSyncLivenessTheorem3` |
| `Theorem4aHolds` | `PSSpec => Theorem4aWorstCase(t, tx, k)` | `SimplexPartialSyncLivenessTheorem4a` |
| `Theorem5Holds` | `PSSpec => Theorem5OneSchedule(v, X, tv, tx)` | `SimplexPartialSyncLivenessTheorem5` |
| `Theorem3EventuallyHolds`, `Theorem4aEventuallyHolds`, `Theorem5EventuallyHolds` | The ◇ forms of Theorems 3, 4a and 5, with the hypothesis `NonZeno` | `SimplexPartialSyncLivenessEventually` |

`Refinement` maps each step of `PSSpec` other than `Tick` to the step of `Spec` with the same name.
`Tick` changes only the clock, so it is a stutter step of `Spec`.
The two levels have the same variables for the `Async` part, so the refinement mapping is the identity.

`NonZeno` says that the clock goes past each time.
Theorem 4b and the sum of Theorem 5 count leader schedules, and only Lean proves them.

## Proof modules

Each proof module extends the modules that it cites.
`tlapm` checks only the root module, so each module has its own `make` target.

| Module | Content |
| --- | --- |
| `SimplexAsyncBlocks` | Facts about the recursive definitions `BlocksOfDepth` and `Linearize` |
| `SimplexAsyncQuorum` | Quorum intersection |
| `SimplexAsyncEffects` | The effects of the steps of `Async` |
| `SimplexAsyncPool` | The invariant of the pool, and Lemma 1 |
| `SimplexAsyncVotes` | The invariant of the votes of a process |
| `SimplexAsyncChains` | Facts about blockchains and about `Linearize` |
| `SimplexAsyncSafety` | Lemmas 2 and 3, and Theorem 2 |
| `SimplexPartialSyncRefinement` | The refinement, and the safety statements for `PSSpec` |
| `SimplexAsyncLivenessChains`, `SimplexAsyncLivenessInv`, `SimplexAsyncLivenessProposals` | Invariants of `Async` for the liveness proofs |
| `SimplexPartialSyncLivenessTime`, `SimplexPartialSyncLivenessInv` | Invariants of `PartialSync` about the clock, the send times, the timers and the entry times |
| `SimplexPartialSyncLivenessBase` | The facts that the proofs of the time bounds share |
| `SimplexPartialSyncLivenessLemma4`, `...Lemma5a`, `...Lemma5b`, `...Lemma6` | Lemmas 4, 5a, 5b and 6 |
| `SimplexPartialSyncLivenessPropTx` | The proposals that carry a pending transaction |
| `SimplexPartialSyncLivenessConfirm` | The facts that the proofs of Theorems 3, 4a and 5 share |
| `SimplexPartialSyncLivenessTheorem3`, `...Theorem4a`, `...Theorem5` | Theorems 3, 4a and 5 for one schedule |
| `SimplexPartialSyncLivenessEventually` | The ◇ forms |

The proofs add no `AXIOM` and no `ASSUME`.
They use the two `ASSUME` statements of the specification, `ConfigAssumption` and `TimingAssumption`, and the TLAPS standard library.
No proof step is `OMITTED`.

## TLC models

The models are small instances with n = 4 (design, Section 5.4).
`SimplexMCBase.tla` has the definitions that the models share.
`SimplexAsyncMC.tla` and `SimplexPartialSyncMC.tla` are the model modules.

| Configuration | Module | Result | Content |
| --- | --- | --- | --- |
| `SimplexAsyncMC.cfg` | `SimplexAsyncMC` | Pass | Lemmas 1 to 3 and Theorem 2, f = 1, in simulation mode |
| `SimplexAsyncReach.cfg` | `SimplexAsyncMC` | Violation of `MCNoFinalization` | The runs reach a finalization |
| `SimplexPartialSyncMC.cfg` | `SimplexPartialSyncMC` | Pass | Consistency, Lemmas 4 to 6, and Theorems 3 and 4a, f = 0 |
| `SimplexPartialSyncReach.cfg` | `SimplexPartialSyncMC` | Violation of `MCUnreachedTheorem3` | The runs reach the deadline of Theorem 3 |
| `SimplexPartialSyncFaultyMC.cfg` | `SimplexPartialSyncMC` | Pass | Consistency, Lemmas 4 to 6, and Theorem 5, f = 1, with a faulty process that sends no message |
| `SimplexPartialSyncFaultyReach.cfg` | `SimplexPartialSyncMC` | Violation of `MCUnreachedTheorem5` | The runs reach the deadline of Theorem 5 |
| `SimplexPartialSyncLemma5Counterexample.cfg` | `SimplexPartialSyncMC` | Violation of `Lemma5ClaimTwoPaper` | The counterexample to the second claim of Lemma 5 of the paper |

A reachability configuration makes sure that the runs of a model reach a state after the deadline of the statement.
Without this check, a model can pass only because no run reaches that state.

## Tools

The checks need `tlapm` and TLC.
See the section "Tools" of [the TLA+ README of Tendermint](https://github.com/circlefin/formal-tendermint/blob/0d8a39ee3683c6d0472a4030f6fc337648f0dce1/tendermint/tla/README.md#tools) for the installation.
The checks ran with `tlapm` commit `fd3988f`, and with TLC 2.19 of 8 August 2024 on Java 17.

The `Makefile` reads `tla2tools.jar` from `$(HOME)/bin/tla2tools.jar`.
To use a different file, set `TLA2TOOLS`, for example `make models TLA2TOOLS=/path/to/tla2tools.jar`.

## Checks

Run these targets from this directory:

```bash
make parse-all   # parse the specification and the model modules with SANY
make models      # run the TLC models
make safety      # check the TLAPS proofs of safety
make liveness    # check the TLAPS proofs of liveness
make             # all four
```

Each run of `tlapm` uses `--nofp`, so a fingerprint from an earlier run cannot hide a failure.
`tlapm` does not report a proof step that has no proof.
Thus `make safety` and `make liveness` also make sure that `tlapm --summary` reports no incomplete proof.
Each module also has its own target, for example `make liveness-lemma5b`.

`make models` makes sure that each model passes, or that it violates the invariant that the table gives.
TLC checks the two models of `SimplexAsyncMC` in simulation mode, because the state space is too large for a full search.
`SIM_TRACES` sets the number of random runs, and the default is 20,000.

To run one model, use `make tlc MC=<module> CFG=<configuration>`, with no file extension.
To parse one module, use `make parse MOD=<module>`.

## Documents

The directory `docs/explain/` has documents for readers who do not know TLA+.
Each claim in a document links to its line in the TLA+ files of this repository.

- `docs/explain/model.html`: the protocol and the model.
- `docs/explain/consistency.html`: the proof of consistency.
- `docs/explain/liveness.html`: the liveness proofs.

The directory `docs/explain/gen/` has the scripts that make these documents.
