# FastTendermintLean

This library is a Lean 4 proof of Agreement and Termination of Fast
Tendermint, for one height. The protocol is Algorithm 1 of version 2 of the
paper [arXiv:2608.13434](https://arxiv.org/abs/2608.13434v2). In the Lean
comments, "L18" is line 18 of Algorithm 1.

The library ports the TLA+ specifications and the TLAPS proofs in `../tla/`.
It uses the argument, the invariants and the names of the main lemmas of the
TLA+ proofs. No Lean comment names TLA+. `docs/tla-correspondence.md` gives the
TLA+ counterpart of each Lean declaration, and each deviation from the TLA+
text.

## The specifications

There are three specifications, as in `../tla/README.md`.

| Specification | Lean directory | TLA+ source | Actions | Content |
|---|---|---|---|---|
| `Spec` | `Spec/` | `FastTendermint.tla` | 8 | Algorithm 1 with no clock. The actions read all sent messages. |
| `Async` | `Async/` | `FastTendermintAsync.tla` | 10 | `Spec` with L34 and L35 in a different step from L46 to L50. |
| `PartialSync` | `PartialSync/` | `FastTendermintPartialSync.tla` | 12 | `Async` with a clock, timers, received messages and partial synchrony. |

* `Async.State` extends `Spec.State` with the precommit timers `pc`.
  `PartialSync.State` extends `Async.State` with the clock, the received
  messages, the send times, the timers and the entry times.
* The refinement mapping from `PartialSync` to `Async` is the projection
  `toAsync`. It is the identity on the fields of `Async`.
* `Async` is not a refinement of `Spec`, because it splits some steps of
  `Spec` into two steps. Thus `Async` has its own proof of Agreement. It uses
  the step lemmas of `Spec` for each action that is also an action of `Spec`.

Each specification has the same Lean shape. Each TLA+ action is one
constructor of `Action`. `enabled` gives its guard, and `effect` gives the next
state. `Reachable` gives the reachable states. A behavior of the termination
proof is a function `Nat → State`. `Prelude/Temporal.lean` defines leads-to and
weak fairness over a behavior.

## The main theorems

| Theorem | Statement | Module |
|---|---|---|
| `agreementThm` | Two correct processes that decided agree, in each reachable state of `Spec` | `Spec/Proofs.lean` |
| `noConflictingPolkaThm` | If round `r` has `n - f` precommits for `v`, then only `v` can have `2f + 1` precommits in round `r` or above | `Spec/Proofs.lean` |
| `validityThm` | Each decided value is valid, in each reachable state of `Spec` | `Spec/SafetyProofs.lean` |
| `validBoundedThm` | The valid round of a correct process is at or below its round | `Spec/SafetyProofs.lean` |
| `asyncAgreementThm` | Agreement in each reachable state of `Async` | `Async/Proofs.lean` |
| `refinementThm` | Each reachable state of `PartialSync` projects to a reachable state of `Async` | `PartialSync/Refinement.lean` |
| `timedAgreementThm` | Agreement in each reachable state of `PartialSync` | `PartialSync/Refinement.lean` |
| `terminationThm` | Under `TerminationConditions`, each correct process of a fair behavior decides | `Termination/Theorem.lean` |
| `termination_not_vacuous` | One fair behavior satisfies the hypotheses of `terminationThm` | `Termination/Examples.lean` |

The safety theorems are about the reachable states, so they need no
stuttering, no fairness and no temporal formula. TLA+ states them as
`Spec => []Inv`. `docs/tla-correspondence.md` records this difference.

`docs/termination-report.md` describes the termination proof, its size and its
check time.

## Modules

| Directory | Content |
|---|---|
| `Prelude/` | Sets as predicates, `Function.update`, counts over a list, and the temporal library. They replace Mathlib. |
| `Core/` | The steps, the messages, the valid pair, the constants `Model`, and the quorums of distinct senders |
| `Spec/` | The untimed specification, its invariants, the counting lemmas, the safety proofs, and finite behaviors |
| `Async/` | The asynchronous specification, its invariant, the proof of Agreement, and finite behaviors |
| `PartialSync/` | The timed specification, the invariants of the termination proof, the refinement proof, and finite behaviors |
| `Termination/` | The specification with fairness, the termination proof, and a fair behavior |

The root module `FastTendermintLean.lean` imports each module.

## The constants

`Model` in `Core/Types.lean` holds the constants of a height. The processes
are a list with no duplicates, and the list holds each process. The
cardinality of a set of processes is its count in the list. `Model` also holds
the faulty processes, the bound `f`, the assumption `n > 5 * f`, `validate`
and the proposer of each round. `Timing` in `PartialSync/Spec.lean` holds the
delay bound `Delta`, `GST` and the timeout constants.

A round is a `Nat`. The valid round, the propose timer, the wait timer and the
entry times are an `Int`, where `-1` means "none". The deadline of a precommit
timer is a `Nat`, and `pc` tells if the timer is on. `nil` is `none : Option V`.

## Why the finite behaviors exist

TLC finds a dead action in a TLA+ specification. Lean has no such check. If an
enabling condition is unsatisfiable, the specification still type-checks, and
each invariant is still provable.

The `Examples.lean` modules of `Spec/`, `Async/` and `PartialSync/` give
finite runs that use each action of the three specifications. Each run proves
that each of its steps is enabled. `make coverage` makes sure that each action
occurs in a run. `Termination/Examples.lean` gives one fair behavior, in which
a correct process decides.

## Scope

The model covers one height with a fixed set of processes. It does not cover
validator set changes, accountability, application execution, or networking.

## What is not proved

* Validity is proved on `Spec` only, as in TLA+.
* Termination is proved on `PartialSync` only. A refinement does not transfer
  a liveness property.
* `EveryCorrectProposesAgain` is a premise of Termination. No proposer
  selection is proved.

## Install the tools

Install [elan](https://github.com/leanprover/elan), the Lean toolchain
manager. Then run this command from `fast-tendermint/lean`:

```bash
make setup
```

elan reads `lean-toolchain`, and it installs that Lean version when Lake first
runs.

## Verification

Run this command from `fast-tendermint/lean`:

```bash
make check
```

`make check` builds the library. It also makes sure of these items:

* Each action of the three specifications occurs in a finite behavior.
* The root module reaches each module.
* Each main theorem rests on the axioms `propext`, `Classical.choice` and
  `Quot.sound` only.
* No file contains `sorry`, `admit`, `native_decide` or `axiom`.
* The package has no Mathlib dependency.

A clean build, in a new copy with no `.lake` folder, takes about 17 s on an
Apple M4 Pro with 14 cores. This was measured on 2026-12-19 with
`/usr/bin/time -p lake build`.

## Versions used

* `lean-toolchain` pins Lean 4.36.0, and elan installs it.
* The package has no dependencies, so it uses no Mathlib and no Batteries.

`make check` searches the Lean files, `lakefile.toml` and `lake-manifest.json`
for Mathlib. Thus the second item is a check, and not only a claim.

## Related documents

* `docs/tla-correspondence.md` maps each TLA+ operator to its Lean counterpart,
  and lists each deviation from the TLA+ text.
* `docs/termination-report.md` compares the Lean termination proof with the
  TLA+ proof: the size of each part, the check time, and the differences.
* `docs/explain/` has documents for a reader who does not know Lean. They
  explain the protocol and the model, the proof of Agreement, and the proof of
  Termination.
* `../tla/README.md` describes the TLA+ proofs, which the Lean proofs follow.
