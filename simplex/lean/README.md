# Lean specification and proofs of Simplex

This directory is the Lean 4 package `simplex`, with the specification of Simplex and its proofs.
[`../README.md`](../README.md) gives the scope of each proof, the findings, the proof sizes and the check times.
[`../design.md`](../design.md) gives the design of the model, of the statements and of the proofs.
The TLA+ proofs in [`../tla/`](../tla/README.md) have the same safety and liveness statements.
The counting results are only in Lean.

## Specifications

The specification has two levels (design, Section 2.8).

| Level | File | Content |
| --- | --- | --- |
| `Async` | `Async/Spec.lean` | No clock. A timer can fire at any time, and a delivery has no deadline. |
| `PartialSync` | `PartialSync/Spec.lean` | `Async` with the clock `now`, the send times, the timer expiry, and the deadlines of the honest messages. |

The steps of `Async` are the constructors of `Action`: `checkProposal`, `fireTimer`, `nextIteration`, `deliver`, `faultyStep` and `input`.
`PartialSync` adds the step `tick`, which adds 1 to `now`.
`PartialSync` also has the ghost field `enteredAt`, which records the time when each process entered each iteration.
No step reads `enteredAt`.

`Reachable` gives the reachable states of each level.
The safety statements are about reachable states in which the ghost flag `forged` is false (design, Section 2.4).
`ReachableNF` gives the states that the steps with no forgery reach.
Each safety statement also has a version with the suffix `NF` about these states.
The liveness statements are about a `Run`, which is a function from `Nat` to the states of `PartialSync` (`Liveness/Run.lean`).
The flag `forged` is false in each state of a `Run`.
Design Section 7.2 gives the paper name and the TLA+ name of each Lean name.

## Main theorems

The namespace of each theorem starts with `SimplexLean`.

| Theorem | Paper | File |
| --- | --- | --- |
| `Async.lemma1_noForgery` | Lemma 1 | `Safety/Pool.lean` |
| `Async.lemma2_notarizedUnique` | Lemma 2 | `Safety/Notarization.lean` |
| `Async.lemma3_noDummyNotarization` | Lemma 3 | `Safety/Notarization.lean` |
| `Async.theorem2_consistency` | Theorem 2 | `Safety/Consistency.lean` |
| `Refinement.PartialSyncToAsync.reachable_toState` | The refinement | `Refinement/PartialSyncToAsync.lean` |
| `Refinement.partialSync_noForgery`, `Refinement.partialSync_notarizedUnique`, `Refinement.partialSync_noDummyNotarization`, `Refinement.partialSync_consistency` | Lemmas 1 to 3 and Theorem 2 on `PartialSync` | `Refinement/PartialSyncConsistency.lean` |
| `Liveness.lemma4_syncIterations` | Lemma 4 | `Liveness/Lemma4.lean` |
| `Liveness.lemma5a_nextIteration`, `Liveness.lemma5b_finalized` | Lemma 5, in two parts | `Liveness/Lemma5.lean` |
| `Liveness.lemma6_faultyLeader` | Lemma 6 | `Liveness/Lemma6.lean` |
| `Liveness.theorem3_optimistic` | Theorem 3 | `Liveness/Theorems.lean` |
| `Liveness.theorem4a_worstCase` | Theorem 4a | `Liveness/Theorems.lean` |
| `Liveness.theorem5_oneSchedule` | Theorem 5 for one schedule | `Liveness/Theorems.lean` |
| `Liveness.theorem3_eventually`, `Liveness.theorem4a_eventually`, `Liveness.theorem5_eventually` | The ◇ forms of Theorems 3, 4a and 5 | `Liveness/Theorems.lean` |
| `Probability.theorem4b_runCount` | Theorem 4b | `Probability/RunCount.lean` |
| `Probability.theorem5_sum` | Theorem 5, the sum over the schedules | `Probability/Theorem5Sum.lean` |

`reachable_toState` maps each reachable state of `PartialSync` to a reachable state of `Async`.
Thus the safety statements of `Async` also hold on `PartialSync`.
`Liveness.Examples.nonZeno_run` gives a run in which the clock goes past each time.
Thus the hypothesis of the ◇ forms can be true.

## Modules

| Directory | Content |
| --- | --- |
| `Prelude/` | Set and update lemmas. They are copies of files of `tendermint/lean/Prelude/`, and they replace Mathlib. |
| `Core/` | Processes, quorums, blocks, blockchains, messages, notarizations and finalizations |
| `Async/` | The `Async` level, and a run that uses each step |
| `PartialSync/` | The `PartialSync` level, and a run that uses each step, `tick` included |
| `Refinement/` | The refinement of `PartialSync` to `Async`, and the safety statements on `PartialSync` |
| `Safety/` | Quorum intersection, the invariants of the pool and of the votes, Lemmas 1 to 3, and Theorem 2 |
| `Liveness/` | Runs, the invariants of the clock and of the entry times, Lemmas 4 to 6, and Theorems 3, 4a and 5 for one schedule |
| `Probability/` | Leader schedules and their counts, Theorem 4b, and the sum of Theorem 5 |

The root module `SimplexLean.lean` imports each module.

## Install the tools

Install [elan](https://github.com/leanprover/elan), the Lean toolchain manager.
`lean-toolchain` pins Lean 4.36.0, and elan installs it when Lake first runs.
The package has no dependencies, so it uses no Mathlib and no Batteries.

## Checks

Run this command from this directory:

```bash
make check
```

`make check` builds the package. It also makes sure of these items:

- Each step of `Async` and of `PartialSync` occurs in a run of `Async/Examples.lean` or `PartialSync/Examples.lean`.
- The root module imports each module.
- Each main theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
  `MAIN_THEOREMS` in the `Makefile` gives the list.
- No Lean file has `sorry`, `native_decide` or `axiom`.
- No Lean file imports Mathlib, and `lakefile.toml` and `lake-manifest.json` do not name Mathlib.

A specification whose guards cannot be satisfied proves each invariant.
The runs of the two `Examples.lean` files show that each step can occur.
The step check is only a text search, and it finds a step that a change deletes from a run.

## Documents

The directory `docs/explain/` has documents for readers who do not know Lean.
Each claim in a document links to its line in the Lean files of this repository.

- `docs/explain/model.html`: the protocol and the model.
- `docs/explain/consistency.html`: the proof of consistency.
- `docs/explain/liveness.html`: the liveness proofs.
- `docs/explain/counting.html`: the counting proofs.

The directory `docs/explain/gen/` has the scripts that make these documents.
