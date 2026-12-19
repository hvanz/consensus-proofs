# Simplex: specifications and proofs

This directory has formal specifications and machine-checked proofs of the Simplex consensus protocol.
The source is the paper of Chan and Pass, "Simplex Consensus: A Simple and Fast Consensus Protocol" (TCC 2023, [DOI](https://doi.org/10.1007/978-3-031-48624-1_17)).
The work follows the NSF version of the paper, and it uses its numbering: Lemmas 1 to 7 and Theorems 1 to 5.

## Contents

- [`design.md`](design.md): the design of the model, of the statements and of the proofs. It also gives the differences from the paper.
- `lean/`: the Lean 4 specification and proofs, with no Mathlib.
  `lean/docs/explain/` has documents that explain the Lean proofs.
- `tla/`: the TLA+ specification, the TLC models and the TLAPS proofs.
  `tla/docs/explain/` has documents that explain the TLA+ proofs.

## Model

The model has two levels (design, Section 2.8).

- `Async` has no clock. The safety results hold on this level.
- `PartialSync` adds a clock, the global stabilization time GST, the message delay δ and the timer length Δ.
  The liveness results hold on this level.
  A refinement maps each run of `PartialSync` to a run of `Async`, so the safety results also hold on `PartialSync`.

Signatures and hashes are symbolic.
In Lean, a faulty process can forge a message, and the ghost flag `forged` records it.
The Lean safety results hold in each run with no forgery (design, Section 2.4).
In TLA+, a faulty process cannot forge a message.
A quorum is a set Q of processes with 3|Q| ≥ 2n.
The leader of each iteration is a constant.
The probability results count the leader schedules, and do not use a probability measure.

## Results

- **Safety:** Theorem 2 (consistency), with Lemma 1 (no forgery) and Lemma 3 (a finalization excludes a dummy notarization). Lemma 2 gives at most one non-dummy notarized block for each height.
  These results are proved in Lean and in TLAPS, on `Async`, and on `PartialSync` by the refinement.
- **Liveness for one schedule:** Lemma 4, Lemmas 5a and 5b, Lemma 6, Theorem 3, Theorem 4a and Theorem 5 for one schedule.
  These results are proved in Lean and in TLAPS, on `PartialSync`.
  Theorems 3, 4a and 5 also have an eventual (◇) form, under a non-Zeno hypothesis.
- **Counting:** Theorem 4b and the sum of Theorem 5 over the schedules, in Lean only.
- **TLC:** small models check the safety statements, the liveness statements and the counterexample to Lemma 5.

## How to check

- In `lean/`, run `make check`.
  It builds each module, and it makes sure that no proof has `sorry`, `native_decide` or a new axiom.
  It also makes sure that each main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.
- In `tla/`, run `make all`.
  It parses the modules, runs the TLC models and checks the TLAPS proofs of safety and liveness.

## Size and check time

The times are from one run on a laptop with a load average of 24 to 40, so a free machine is probably faster.

- **TLAPS, safety:** 8 modules, 1,796 lines, 69 theorems and lemmas, 525 proof steps and 1,360 obligations.
  `make all safety` takes about 4 minutes, with the TLC models.
- **TLAPS, liveness:** 16 modules, 6,096 lines, 134 theorems and lemmas, 1,903 proof steps and 4,892 obligations.
  `make liveness` takes about 23 minutes.
- **Lean:** 32 files and 6,713 lines, with 306 theorems.
  The specification has 1,105 lines, safety has 1,273, liveness has 3,536 and counting has 799.
  A clean `make check` takes 13 seconds.

## Findings

### Statements of the paper that are false

1. **The second claim of Lemma 5 is false** (design, Section 6.1.1).
   The proof uses t ≤ t′ + δ, but the lemma lets the leader enter the iteration before GST.
   In a counterexample with no faulty process, the timers fire at GST before the proposal arrives, and no finalization exists.
   The fix splits Lemma 5 into Lemma 5a (the first claim, as in the paper) and Lemma 5b.
   Lemma 5b has the hypothesis that the leader enters the iteration after GST.
   Theorems 3 and 4 use Lemma 5b only in this case, so their proofs stay as in the paper.
   The TLC model `SimplexPartialSyncLemma5Counterexample.cfg` finds the counterexample.
2. **Theorem 5 is false as stated** (design, Section 6.1.2).
   The adversary knows the leader schedule.
   If the leader of v is honest, the adversary makes the honest processes enter v long before GST.
   Then no honest process sends a finalize vote for v.
   In an example with n = 4, δ = 1 and Δ = 10, the expected delay is about 20.08, but the bound of the paper is 18.5.
   The fix adds the hypothesis "no honest process enters v before GST".
   With GST = 0, this hypothesis holds for each v.

### Hypotheses that the proofs do not need

The formal statements below have fewer hypotheses than the paper, so they are stronger.

1. **Theorems 3 and 4.**
   The paper assumes that no honest output has tx at time t.
   The proofs do not use this hypothesis (design, Section 6.1.3).
2. **Lemma 4.**
   The paper assumes that an honest process entered iteration h by time t.
   The Lean statement `lemma4_syncIterations` lets this process be any process.
3. **Theorem 5 for one schedule.**
   The paper uses X, the number of faulty leaders in a row from v.
   The proof does not use that these X leaders are faulty.
   The statement `theorem5_oneSchedule` needs only that the leader of v+X is honest.
   The TLA+ statement keeps the hypothesis of the paper, but its TLAPS proof does not use it.
4. **Theorem 5, sum.**
   The statement `theorem5_sum` has no hypothesis about the clock.
   If a run stops the clock at tᵥ(σ), the delay D(σ) is 0, and the bound holds with no information about the run.
   The step on paper uses only non-Zeno runs, so the clock goes past each time there (design, Section 4.4).
   Before this change, design Section 4.4 listed the clock hypothesis as a hypothesis of the statement.
   The design said that without it, a run can stop the clock and make D(σ) equal to 0.
   But a delay of 0 is in the bound, so such a run cannot make the sum larger.
   The Lean proof showed this, and it did not use the hypothesis.
   Thus Section 4.4 now tells that the statement has no clock hypothesis.
   The hypothesis is necessary only for the step on paper, where the bound must tell something about each run.
5. **Theorem 4a.**
   The paper does not state k ≥ 1, because "one of the leaders of h+1, …, h+k is honest" implies it.
   The design was wrong on this point: it added k ≥ 1 as a hypothesis, and the TLA+ statement copied it.
   The TLAPS proof did not use it, so the hypothesis is now deleted from the design and from TLA+.
   The Lean statement `theorem4a_worstCase` never had it.

### Other differences from the paper

1. **Theorem 4b has a smaller bound.**
   The bound is (m−k+1)·(f/n)^k, and the bound of the paper is (m−k+1)/2^k.
2. **Three steps stay on paper.** Section 4.5 of the design gives the last two steps.
   The step from a count of leader schedules to a probability is not in the Lean files.
   The step of Theorem 4 to ω(log λ) uses the security parameter λ.
   The limit m → ∞ of Theorem 5 needs measure theory, so it needs Mathlib.
3. **The eventual forms need a non-Zeno hypothesis** (design, Sections 4.3 and 6.2).
   With δ = 0, the clock can stop, and then no run satisfies the hypothesis.
   The time bounds do not need this hypothesis.
   The example `nonZeno_run` has n = 4, δ = 1 and a faulty leader in each iteration.
   It shows that the hypothesis can hold, but it has no honest leader, so no eventual form applies to it.
4. **The TLA+ model has fewer runs than the paper** (design, Section 6.2).
   A `Deliver` step gives a process all its pending messages at one time.
   The TLA+ results hold for the runs of this model.
   In Lean, the adversary picks the messages of each `deliver` step, so it can deliver them in any order.
5. **Safety has no probability.**
   The paper adds "with overwhelming probability", because a real signature can be forged.
   In Lean, the formal results hold with no exception in each run in which no faulty step forges.
   In TLA+, a faulty process cannot forge, so the formal results hold in each run.

### Notes on the TLA+ and Lean work

1. The TLA+ specification has two definitions that differ in form from the Lean specification.
   `Linearize` is a recursive function in a `LET`, and the set of blocks of each depth is a set of records.
   They give the same values as the Lean definitions, so the Lean specification did not change.
2. The TLC safety model of `Async` runs in simulation mode, because its full state space is too large.
   It checked 30,844,116 states in 200,000 random runs with no violation.
   A search of all states found no violation in 1,427,018 distinct states, but it did not finish.
3. The TLC models of `PartialSync` order the steps at one clock value, as design Section 5.4 allows.
4. The Lean proofs use no axioms other than the three standard axioms of Lean: `propext`, `Classical.choice` and `Quot.sound`.
5. The TLA+ proofs add no axioms or `ASSUME` statements.
   They use the two `ASSUME` statements of the specification, which are assumptions of the paper, and the theorems of the TLAPS standard library.
