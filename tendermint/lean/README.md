# TendermintLean

This library is a Lean 4 refinement chain for single-height Tendermint. It
proves Agreement for each specification in the chain, and Termination for the
last one. This file is the one place that lists the layers, the refinement
proofs, and what is proved and not proved. The other documents point here.
The HTML documents in `docs/explain/` also state what is proved, for their
readers. When this list changes, revise them too.

```text
Voting  <-  Operational  <-  Byzantine  <-  Async  <-  PartialSync
```

`A <- B` reads "B refines A". Agreement is proved once, on `Voting`. Each
refinement proof then transfers Agreement to the next specification.
Termination is proved directly on `PartialSync`, because a refinement does not
transfer a liveness property.

The chain ports the TLA+ modules in `../../external/formal-tendermint/tendermint/tla/`. No Lean comment names TLA+.
`docs/tla-correspondence.md` gives the TLA+ counterpart of each Lean
declaration, the module map, and each deviation from the TLA+ text.

## The specifications

| Specification | TLA+ source                                    | Actions | Content                                                                                       |
|---------------|------------------------------------------------|---------|-----------------------------------------------------------------------------------------------|
| `Voting`      | `TendermintVoting.tla`                         | 6       | Votes and locks only. A validator can vote at any round, and any validator can propose.       |
| `Operational` | `TendermintOperational.tla`                    | 11      | `Voting` with the round and the step of each validator. All validators are honest.            |
| `Byzantine`   | `TendermintByzantine.tla`                      | 12      | `Operational` with faulty validators, a designated proposer, and one global message pool.     |
| `Async`       | None. It is `TendermintPartialSync.tla` without the clock | 13 | `Byzantine` with a received message pool `rcvd p` for each validator, and a `deliver` action. |
| `PartialSync` | `TendermintPartialSync.tla`                    | 16      | `Async` with a clock, timers, send times, `GST` and the delay bound `delta`.                  |

The TLA+ chain has no `Async` layer. There, `TendermintPartialSync` refines
`TendermintByzantine` directly.

`Voting` has the most behaviors. Each specification below it has fewer
behaviors, so a safety property of `Voting` is also true below it.

All specifications use one message language, in `Core/Types.lean`. A round is
a `Nat`, and a round that can be absent is an `Option Nat`. A proposal of
`Voting` and `Operational` has `sender = none`. A proposal of the three other
specifications has `sender = some p`, where `p` is the validator that sent it.

In `Async` and `PartialSync`, each enabling condition of an honest action reads
the pool of the validator that does the action. There are two exceptions. The
negated conjunct of `propose` reads the global pool `sent`, because a subset of
the pool cannot prove a negation. The `deliver` action reads `sent`, because it
takes messages from it.

## Parts of a specification

Each specification has the same Lean shape. The table gives the Lean
declaration for each part of a TLA+ specification.

| TLA+                                 | Lean                                                       |
|--------------------------------------|------------------------------------------------------------|
| `CONSTANTS` and `ASSUME`             | `Context`, `FaultModel` or `Model`, in `Model.lean`        |
| `VARIABLES`                          | `State`, in `Spec.lean`                                    |
| `Init`                               | `Init`                                                     |
| The disjuncts of `Next`              | The constructors of `Action`                               |
| The enabling condition of an action  | `legal` and `enabled`                                      |
| The primed variables of an action    | `effect`                                                   |
| The reachable states of `Spec`       | `Reachable`                                                |
| `TypeOK`                             | no counterpart. The Lean types give most of it             |
| `Spec => []Inv`                      | A theorem `Reachable M s -> Inv M s`                       |

The constants have two parts. `Context` holds what an implementation must
supply. `FaultModel` holds the faulty validators and the quorum assumptions.
Executable code must not use `FaultModel`. `PartialSync` adds `Timing`, the
delay bound, `GST` and the timeout constants.

The safety proofs are about reachable states, not about behaviors. Safety
needs only an induction over reachable states. It does not need stuttering,
fairness or temporal formulas. The termination proof is about behaviors.
`Prelude/Temporal.lean` defines a behavior as a function `Nat -> State`, with
leads-to and weak fairness.

## The refinement proofs

Each refinement proof has a refinement mapping and a step lemma. Three of
them also have an action map.

* The refinement mapping `proj` sends a concrete state to an abstract state.
  It also substitutes the abstract constants.
* The action map `refineAction` sends each concrete action to one abstract
  action, or to a stuttering step. `PartialSyncToAsync` has no action map,
  because one concrete step can map to two abstract steps. The proof of its
  step lemma `reachable_step` gives the abstract steps for each action.
* The step lemma is the Lean form of the TLA+ step obligation
  `Inv /\ Next => [A!Next]_A!vars`.
* `init_proj` is the Lean form of `Init => A!Init`.
* `reachable_proj` combines the two. The refinement mapping sends each
  reachable concrete state to a reachable abstract state.

The proofs do not state `Spec => A!Spec`, because Lean has no type of
behaviors. Deviation 18 of `docs/tla-correspondence.md` records this.

| Refinement proof              | TLA+ source                             | Refinement mapping                                                   | Invariant used         |
|-------------------------------|-----------------------------------------|----------------------------------------------------------------------|------------------------|
| `OperationalToVoting`         | `TendermintOperationalRefinement.tla`   | Deletes `round`, `step` and `valid`                                  | `VoteStepProgress`     |
| `ByzantineToOperational`      | `TendermintByzantineRefinement.tla`     | Deletes faulty votes, and sets the proposal sender to `none`         | None                   |
| `AsyncToByzantine`            | None                                    | Deletes `rcvd`                                                       | `RcvdSubsetSent`       |
| `PartialSyncToAsync`          | `TendermintPartialSyncRefinement.tla`, which refines `TendermintByzantine` | Deletes the clock, the timers, the send times and the two history fields | None |

TLA+ writes the constant substitution `Validators <- Honest` in an `INSTANCE`
statement. Lean has no substitution operator. Thus `honestModel` builds the
abstract `Model`, and its field `validators` is `F.Honest`.

In `AsyncToByzantine`, the `deliver` action is a stuttering step, because it
changes only `rcvd`. The monotonicity lemmas in `Async/Invariants.lean` change
each enabling condition on `rcvd p` into the same enabling condition on
`sent`.

In `PartialSyncToAsync`, `tick` and the two actions that only schedule a
timeout are stuttering steps. The three timeout actions map to `prevoteNil`,
`precommitNil` and `advanceRound`. A step that broadcasts a message also puts
it into one received pool. It maps to two `Async` steps: the broadcast, and
the delivery of the message to that pool. Deviation 22 of
`docs/tla-correspondence.md` records this.

## The main theorems

| Theorem                             | Statement                                                                                       |
|-------------------------------------|-------------------------------------------------------------------------------------------------|
| `Voting.agreement`                  | Two validators that have decided agree, in each reachable `Voting` state                        |
| `Voting.polkaDescent`               | A polka at or above a commit round is for the committed value                                   |
| `Voting.reachable_inv`              | The invariants of `TendermintVotingProofs.tla` other than `TypeOK` hold in each reachable state |
| `Refinement.byzantine_agreement`    | Two honest validators that have decided agree, in each reachable `Byzantine` state              |
| `Refinement.async_agreement`        | Two honest validators that have decided agree, in each reachable `Async` state                  |
| `Refinement.partialSync_agreement`  | Two honest validators that have decided agree, in each reachable `PartialSync` state            |
| `Async.rcvdSubsetSent_of_reachable` | No validator holds a message that no validator sent                                             |
| `Termination.validity_of_reachable` | Each decision is a valid value, in each reachable `PartialSync` state                           |
| `Termination.decision_stable_of_next` | A `PartialSync` step does not change a decision                                               |
| `Termination.partialSync_termination` | Under `Spec` and `hfin` (each honest validator is in the weights), each honest validator decides if each one proposes again |
| `Termination.Examples.termination_not_vacuous` | One fair behavior satisfies the hypotheses of `partialSync_termination` |
| `Async.Weighting.byzQuorum_iff_unit`, `Async.Weighting.weakQuorum_iff_unit` | With `3f+1` validators of weight 1, the two kinds of quorums are the sets of at least `2f+1` and `f+1` of them |

Agreement reads only `decision`. Each refinement mapping is the identity on
`decision`. Thus Agreement transfers with reachability, and no specification
states it again.

`Voting/Invariants.lean` bundles 7 invariants as one `structure Inv`. TLA+
states each one as a theorem, and 5 of them assume others. One structure needs
one induction. Then 7 corollaries, for example
`decisionHasCommit_of_reachable`, give each invariant as a separate theorem.
`docs/tla-correspondence.md` gives the TLA+ theorem of each corollary.
`TypeOK`, the eighth TLA+ invariant, has no counterpart, because no proof
needs it.

## Quorums by voting power

The paper gives each validator a voting power, and it assumes `n > 3f`, where
`n` is the total voting power and `f` bounds the voting power of the faulty
validators. The paper presents the algorithm for `n = 3f+1`, where a quorum
has a voting power of at least `2f+1`. The TLA+ uses this case with one vote
for each validator. A quorum is then a set of at least `2f+1` validators.

The Lean chain uses voting power. `Async/Model.lean` defines `Weighting`, and
proves the three quorum assumptions of `FaultModel` from the weights.
`Async/UnitWeights.lean` gives the case of `3f+1` distinct validators of weight
1. Then a set of these validators is a Lean quorum if and only if it is a TLA+
quorum. `Weighting.ofUnit` makes a `Weighting` from the TLA+ constants: `3f+1`
validators and at most `f` faulty ones.

## Modules

| Directory      | Content                                                                                      |
|----------------|----------------------------------------------------------------------------------------------|
| `Prelude/`     | The set, update, weight and order lemmas that the chain uses. They replace Mathlib.          |
| `Core/`        | `Step`, `VoteKind`, `LockState`, the message language, and `proposalMsg` with a sender       |
| `Voting/`      | Constants, specification, the 7 invariants, Agreement, and finite behaviors                  |
| `Operational/` | Specification, and the invariant `VoteStepProgress`                                          |
| `Byzantine/`   | Constants, specification, and finite behaviors                                               |
| `Async/`       | The weighted quorum family `Weighting`, the case of weight 1, specification, invariants, and finite behaviors |
| `PartialSync/` | A port of `TendermintPartialSync.tla` with timers and a clock                                |
| `Termination/` | `Spec` with fairness, and the termination proof of `PartialSync`                             |
| `Refinement/`  | The four refinement proofs, and Agreement for `Byzantine`, `Async` and `PartialSync`         |

The root module `TendermintLean.lean` imports each module.

## Why the finite behaviors exist

TLC finds a dead action in a TLA+ specification. Lean has no such check. If an
enabling condition is unsatisfiable, the specification still type-checks, and
each invariant is still provable.

The `Examples.lean` modules give finite behaviors that use each action of
`Voting`, `Byzantine` and `Async`. `make coverage` makes sure of this.
`Operational` has no finite behaviors. `Refinement/ByzantineToOperational.lean`
gives it an equivalent check. If an `Operational` guard could not be
satisfied, the case of the step lemma for that constructor would have no
proof. `Termination/Examples.lean` gives one fair behavior of
`PartialSync`.

## Scope

The model covers one consensus height with a fixed set of validators. It does
not cover validator set changes, accountability, application execution, or
networking.

## What is not proved

* `Validity` is stated at each layer, but it is proved on `PartialSync` only,
  by `validity_of_reachable` in `Termination/Base.lean`. `SafetyGoals` in
  `Byzantine/Spec.lean` and in `Async/Spec.lean` keeps it open on those
  layers.
* Termination is proved on `PartialSync` only.
* Termination needs the hypothesis `hfin`, which the TLA+ theorem does not
  have. The TLA+ constant `Validators` is a finite set. Without a finite honest
  set, termination is false.

## Install the tools

Install [elan](https://github.com/leanprover/elan), the Lean toolchain
manager. Then run this command from `tendermint/lean`:

```bash
make setup
```

elan reads `lean-toolchain`, and it installs that Lean version when Lake first
runs.

## Verification

Run this command from `tendermint/lean`:

```bash
make check
```

`make check` builds the library. It also makes sure of these items:

* Each action of `Voting`, `Byzantine` and `Async` occurs in a finite behavior.
* The root module reaches each module.
* `partialSync_agreement` and `partialSync_termination` rest on the axioms
  `propext`, `Classical.choice` and `Quot.sound` only.
* No file contains `sorry`, `native_decide` or `axiom`.
* The package has no Mathlib dependency.

A clean build, in a new copy with no `.lake` folder, takes about 22 s on an
Apple M4 Pro with 14 cores. This was measured on 2026-12-09 with
`/usr/bin/time -p lake build`. `docs/termination-report.md` compares this time
with the time of TLAPS.

## Versions used

* `lean-toolchain` pins Lean 4.36.0, and elan installs it.
* The package has no dependencies, so it uses no Mathlib and no Batteries.
  `Prelude/` holds the set, update, weight and order lemmas that the chain
  uses.

`make check` searches the Lean files, `lakefile.toml` and `lake-manifest.json`
for Mathlib. Thus the second item is a check, and not only a claim.

## Related documents

* `docs/tla-correspondence.md` maps each TLA+ operator to its Lean counterpart,
  and lists each deviation from the TLA+ text.
* `docs/explain/` has three HTML documents for a reader who does not know
  Lean. They explain the protocol and the model, the proof of Agreement, and
  the proof of Termination. Each claim links to its line in the Lean files.
* `docs/termination-report.md` compares the Lean termination proof with the
  TLA+ proof: the size of each part, the check time, and the differences.
* `../../external/formal-tendermint/tendermint/tla/termination.md` describes the TLA+ termination proof, which the Lean
  proof follows.
