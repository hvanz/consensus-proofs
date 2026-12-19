# Report: the termination proof in Lean

The termination of the timed specification is proved in Lean, with no `sorry`
and no new `axiom`. The proof is 6,744 Lean lines in 18 files. The TLA+ source
has 10,411 lines in 14 modules. The Lean proof uses the argument, the
invariants, the module structure and the names of the main lemmas of the TLA+
proof.

`tla-correspondence.md` maps each Lean declaration to its TLA+ counterpart.

## The result

```lean
theorem terminationThm {σ : Nat → State P V} (hspec : Spec M T σ) :
    Termination M T σ
```

* The proof rests on the axioms `propext`, `Classical.choice` and `Quot.sound`
  only. The target `axioms` of the `Makefile` checks this.
* `Termination` has the meaning of the TLA+ formula. If
  `TerminationConditions` holds, then each correct process eventually decides.
  `TerminationConditions` says that each correct process proposes again above
  each round, and that `TDeltaPropose > TDeltaPrecommit`.
* `Spec` holds the initial state, the steps of `Next` with stuttering, and weak
  fairness on the same families of actions as the TLA+ `TSpec`.
* The theorem has no hypothesis that the TLA+ theorem does not have. The model
  `Model` holds the processes in a list with no duplicates, so the set of
  correct processes is finite.
* `Termination/Examples.lean` gives a fair behavior that satisfies each
  hypothesis. In that behavior, one correct process decides in round 0 in 7
  steps. Thus the theorem is not vacuous.

## The process

* The specifications, the invariants and the statements of the main lemmas
  were written first. Then four agents proved the four parts in parallel: the
  base invariant, the clock progress, the round progress, and the invariant of
  a good round.
* A theorem of one part takes the result of another part as a hypothesis. For
  example, `clockReaches` takes `TermInv` and `ClockInv` in each state of the
  behavior. `Termination/WithinRound.lean` then composes the parts.
* No statement of the plan was false, and no statement changed during the
  proof.

## Size by part

| Part | TLA+ lines | Lean lines |
|---|---|---|
| The base invariant `TermInv` | 2,217 | 1,895 |
| Clock progress: `ClockInv` and `ClockReaches` | 3,030 | 1,518 |
| Round progress: `RoundInv` and `EnteredReach` | 1,456 | 709 |
| Lemmas 5 and 6: `WithinRoundInv` and `NoGoodRoundUndecided` | 3,230 | 1,999 |
| `SomeDecidesEv`, decision propagation and `TerminationThm` | 478 | 225 |
| The specification with fairness, the temporal library and the example | in the modules above | 398 |
| **Total** | **10,411** | **6,744** |

* The TLA+ lines are the 11 modules `FastTendermintPartialSyncTermination*.tla`
  and the 3 invariant modules `FastTendermintPartialSyncInv.tla`,
  `FastTendermintPartialSyncInvRound.tla` and
  `FastTendermintPartialSyncInvWithinRound.tla`.
* The Lean lines are the 14 files of `Termination/`, the 3 files
  `PartialSync/Inv.lean`, `PartialSync/InvRound.lean` and
  `PartialSync/InvWithinRound.lean`, and `Prelude/Temporal.lean`.
  `PartialSync/Inv.lean` also holds `RefinementInv` of the refinement proof.

## Check time

The two proof systems were measured on the same type of laptop: an Apple M4
Pro with 14 cores and 48 GB of memory.

| Proof | TLA+ with TLAPS | Lean |
|---|---|---|
| Agreement, validity and the refinement | 2,205 obligations | 14.2 s, the sum of 15 module times |
| Termination | 8,213 obligations | 16.4 s, the sum of 17 module times |
| **All proofs, real time** | **41 min** | **15 s** |

* The TLA+ numbers come from the section "Results" of `../tla/README.md`.
  `make all TLAPMFLAGS="--stretch 4"` proved all modules on 9 December 2026, in
  41 minutes of wall time. That section gives no time for each module.
* The Lean times come from clean builds on 19 December 2026. `git archive`
  copied `fast-tendermint/lean` of commit `d10fdd2` to an empty folder. Then
  `/usr/bin/time -p lake build` built all 74 jobs in 17.36 s of real time. A
  second build, after the deletion of `.lake/build`, took 14.47 s.
* The termination row counts the 18 files of the table "Size by part",
  except `Termination/Examples.lean`. The agreement row counts each other module,
  except the four example files and the root module.
* Lake gives the time of each module. It builds modules in parallel, so the sum
  of the module times is more than the real time.

## What the Lean proof takes from the TLA+ proof

* The argument comes from the TLA+ proof and from `../tla/README.md`. This
  includes the change of each time bound of the paper into a state invariant
  under `NoDecision`, the guard of `tick`, and the proof of `SomeDecidesEv` by
  contradiction.
* The invariants are the TLA+ invariants, with the same names. Examples are
  `TermInv`, `ClockInv`, `CatchUpInv`, `StepBound`, `EntryDeadline`,
  `WaitLearned` and `DecideBy`.
* The definitions of a good round, `Good` and `GoodRound`, and the bound
  `DecisionBound` are the TLA+ definitions.
* The tree of the main lemmas is the tree of `../tla/README.md`, from
  `TerminationThm` to `ClockInvThm` and `RoundInvThm`. Each lemma of the tree
  has a Lean theorem with the same name and a lower-case first letter.

## What the Lean proof does not take

* The TLAPS proof steps. Many TLA+ lemmas exist only because of the limits of
  the prover. Examples are the `Box` wrappers for PTL, the stability lemmas for
  each guard, and the lemmas that commute a step with a temporal operator. Lean
  needs none of them.
* The measure of `NonZenoStep`. Lean defines `Work` as a `count` over a list of
  work items, with a tag for each kind of item.

## Where the Lean proof is different

* **The clock argument is one contradiction.** `clockMoves` assumes that the
  clock stays at one value. Then `Work` has a minimum, and weak fairness gives
  a step that lowers it, a delivery, or a `tick`.
* **The round progress uses no fairness.** `enteredReach` uses the bounds of
  `RoundInv` and the growth of the clock. The TLA+ proof also uses the time
  bounds.
* **The temporal operators are quantifiers over indices.** `Prelude/Temporal.lean`
  defines leads-to and weak fairness over a behavior `Nat → State`. The limits
  of TLAPS on a quantifier with a temporal body do not apply.
* **A family is enabled only when it can change the state.** A step that does
  not change the state is a stutter, so weak fairness asks for a step that
  changes it.

## Learnings

1. **The cost was in the discovery of the argument.** The TLA+ work had found
   the invariants and the time bounds. With these, the port to Lean needed much
   less work, and no statement changed.
2. **Hypotheses let the parts of the proof go in parallel.** Each part took the
   results of the other parts as hypotheses. Thus four agents worked on four
   files at the same time, and the composition was short.
3. **The example runs need six processes for one action.** With `f = 0`, a
   process that expires its precommit timer always learns the value of the
   proposer. Thus `waitForValidStep` and `tWaitForValidStep` need one faulty
   process, and `n = 6`.
4. **A set as a predicate needs small helper lemmas.** `Set α` is `α → Prop`.
   `simp` does not unfold a membership in a defined set, so the examples use
   lemmas such as `mem_precommitsOf` and `mem_available`.

## What is out of scope

* The transfer of termination to the asynchronous specification. It needs a
  refinement that maps the fairness conditions.
* A proof of a proposer selection. `EveryCorrectProposesAgain` stays a
  premise.
