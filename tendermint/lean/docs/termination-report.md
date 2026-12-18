# Report: the termination proof in Lean

The termination of `PartialSync` is proved in Lean, with no `sorry` and no new
`axiom`. The proof is 8,891 Lean lines in 22 files. The TLA+ source has 20,216
lines in 13 termination modules. The Lean proof uses the argument, the
invariants and the names of the main lemmas of the TLA+ proof. It does not use
the module structure of the TLA+ proof. Several parts of the Lean proof are
shorter than the TLA+ parts.

`tla-correspondence.md` maps each main Lean declaration to its TLA+ counterpart.

## The result

```lean
theorem partialSync_termination (T : Timing) (W : Weighting Validator)
    (hfin : ∀ p, p ∉ W.faulty → p ∈ W.weights.map Prod.fst)
    (σ : Nat → State Validator Value) (hσ : Spec T W σ) :
    Termination W σ
```

* The proof rests on the axioms `propext`, `Classical.choice` and `Quot.sound`
  only. The target `axioms` of the `Makefile` checks this.
* `Termination` has the meaning of the TLA+ formula. If each honest validator
  proposes again above each round, then each honest validator eventually
  decides.
* `Spec` holds the initial state, the steps of `Next` with stuttering, and weak
  fairness on the same families of actions as the TLA+ `Fairness`.
* `hfin` is the one hypothesis that the TLA+ theorem does not have. It says
  that each honest validator is in the list of the weights. Without a finite
  honest set, termination is false. An infinite honest set can always have a
  validator that can compute, and maximal progress then stops the clock.
* `Termination/Examples.lean` gives a fair behavior that satisfies each
  hypothesis. In that behavior, four honest validators decide in round 0 in 24
  steps. Thus the theorem is not vacuous.

## The process

* The work followed a written plan with milestones. Each main statement of the
  plan was proved as stated.
* Codex reviewed each milestone. It found no defect in a statement or in a
  proof. It found 9 documentation errors, and each one is fixed. Most of them
  were a wrong TLA+ counterpart in `tla-correspondence.md`.

## Size by part

| Part | TLA+ lines | Lean lines |
|---|---|---|
| The base invariants | 2,332 | 813 |
| Clock progress, round progress and the lock window | 5,511 | about 2,850 |
| Lemma 5: `WithinRound` and the four cascade modules | 8,948 | 3,159 |
| Lemma 6, the dominator and the selection | 1,774 | 703 |
| The lock retry and the composition | 1,651 | 267 |
| The specification, the temporal library and the example | in the modules above | 1,148 |
| **Total** | **20,216** | **8,891** |

The TLA+ module `RoundProgress` holds the lock window invariants. Lean holds
them in `Timed.lean` and `LockWindow.lean`, and the second row counts them.
The Lean lines are the 21 files of `Termination/` and `Prelude/Temporal.lean`.

## Check time

The two proof systems were measured on the same type of laptop: an Apple M4
Pro with 14 cores and 48 GB of memory.

| Proof | TLA+ with TLAPS | Lean |
|---|---|---|
| Agreement | 3 min 45 s, 1,127 obligations | 30.5 s, the sum of 30 module times |
| Termination | 6 h 33 min, 12,892 obligations | 21.1 s, the sum of 22 module times |
| **Both proofs, real time** | **6 h 37 min** | **22 s** |

* The TLA+ times come from the table "Measured results" in
  `../../../external/formal-tendermint/tendermint/tla/README.md`. They were measured on 2026-08-09 with
  `/usr/bin/time -p` and `tlapm --nofp`, one module after the other.
* The Lean times come from one clean build on 2026-12-09. `git archive` copied
  `tendermint/lean` of commit `aa342c0` to an empty folder. Then
  `/usr/bin/time -p lake build` built all 108 jobs in 21.96 s of real time and
  51.72 s of user time. A second clean build took 21.60 s of real time.
* The agreement row counts each module outside `Termination/`, except
  `Prelude/Temporal.lean` and the root module. The termination row counts the
  22 files of the table "Size by part".
* Lake gives the time of each module. It builds modules in parallel, so the sum
  of the module times is more than the real time.
* Thus Lean checks the two proofs about 1,000 times faster. TLAPS sends each
  obligation to external provers, and it tries the next prover after one fails.
  Lean runs each tactic one time, and its kernel checks the proof term that the
  tactic makes.

## What the Lean proof takes from the TLA+ proof

* The argument comes from the TLA+ proof and `../../../external/formal-tendermint/tendermint/tla/termination.md`. This
  includes the case split of Lemma 5, the joint induction of the clauses P, N
  and Q, the latches, Lemma 6 as a state invariant, the dominator staircase,
  and the count of the used pairs in the lock retry.
* Most Lean invariants are the TLA+ invariants, with the same names. Examples
  are `CrossingBacked`, `LockWindowCore`, `LateLockDelivery`, `PrecommitBacked`
  and `NilPrevoteBlocks`.
* The TLA+ work found several facts that the paper does not give: the late
  entry, the branch of the blocking lock, the disjunct `lr < GST` of the lock
  window, and the lock clause of a fresh entry. The Lean proof uses each of
  them as it is.

## What the Lean proof does not take

* The module structure. The cascade is in four TLA+ modules because TLAPS was
  too slow on one module.
* The TLAPS proof steps. The TLA+ modules have about 860 lemmas and theorems.
  Many of them exist only because of the limits of the prover, for example the
  boxing for PTL, the `Box*` wrappers, and the arithmetic lemmas that keep SMT
  fast. Lean needs none of them.

## Where the Lean proof is different

* **No `ComputeWork`.** A validator that can compute keeps its enabled family
  until it takes a step. Weak fairness then gives the step directly. Thus the
  1,801 lines of `NonZeno` become about 300 lines in `Steps.lean`.
* **`Work b` is a sum.** It is the sum, over the honest list, of a measure for
  each validator. The TLA+ proof encodes three counts in one number.
* **The clock argument uses one clock value at a time.** At one clock value,
  the count of the honest validators with an old pending message does not grow.
  The TLA+ proof uses the measure `ClockWork(t)`.
* **The dominator staircase needs no maximum lock.** A lock round that reaches
  `j` is sufficient.
* **The temporal operators are quantifiers over indices.** A latch is an
  induction from an index. The limits of TLAPS on a quantifier with a temporal
  body do not apply.

## Learnings

1. **The cost was in the discovery of the argument.** The TLA+ work had found
   the invariants and the counterexamples. With these, the port to Lean needed
   much less work than the TLA+ proof, and no main statement changed.
2. **A shallow embedding is sufficient for liveness.** A behavior is a function
   `Nat → State`, and leads-to and weak fairness are quantifiers over indices.
   One rule needed a change. In `LeadsTo.wf1`, the premise that `P` enables the
   fair action applies only to the states of the behavior, because only a
   reachable state enables a delivery.
3. **A global invariant with a premise is better than a latch.** A latch holds
   only at or after the hypothesis index. An invariant with the premise
   `RoundOrigin` holds in each reachable state, so each later lemma can use it
   directly. The Lean proof uses a latch only where the TLA+ fact is true only
   after the hypothesis state.
4. **Frame lemmas save work.** A few lemmas say that an action changes only the
   state of its own validator, its own timers, and the messages of that
   validator. With these lemmas and the macros `agent_split` and
   `unfold_effect`, most invariants have short proofs over the 16 actions.
5. **Two facts of Lean caused most build errors.**
   * The package has no Mathlib and no Batteries. Thus `set`, `swap`,
     `by_contra`, `split_ifs` and `<;> [ ; ]` are not available, and each one
     needs a form of core Lean.
   * A comma after `by cases h` or `nomatch` in `⟨…⟩` is part of the tactic.
     Each such function needs parentheses.
6. **`Nat` in place of `Int` caused no problem.** Each TLA+ subtraction `t - x`
   became `a + x ≤ t`. Each round of `-1` and each time `OFF` became `none`.
   The reviews found no wrong sign.
7. **The reviews found errors in the documents, not in the proofs.** Lean
   checks the proofs. Each review finding was about the meaning of a document,
   for example a wrong TLA+ counterpart or a hypothesis that a summary did not
   give.

## What is out of scope

* The transfer of termination to `Async`. It needs a refinement that maps the
  fairness conditions.
* A proof of a proposer selection. `EveryHonestProposesAgain` stays a premise.
