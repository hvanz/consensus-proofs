# Correspondence to the TLA+ specifications

This document maps the Lean proof onto the TLA+ specifications and proofs in `../tla/`.
Read it with the TLA+ sources open.
`../tla/README.md` has the theorem table, the module tree and the deviations of the model.

The Lean comments describe the Lean code only, and they do not name TLA+.
This document gives the TLA+ counterpart of each principal Lean declaration.
Private helper lemmas have no row.
The modules `Prelude/Count.lean`, `Prelude/Set.lean` and `Prelude/Update.lean` hold only general definitions and lemmas, so they have no section.
The document also lists each deviation: a place where the Lean text says something that the TLA+ text does not, or the other way round.
The deviations have one number each, across the full document.
Check this list when you review the port.

The proof follows the argument, the invariants and the main lemma names of the TLA+ proof.
A definition keeps its TLA+ name, for example `TermInv`, `EscapeInv` and `Good`.
A theorem has the TLA+ name with a lower-case first letter, for example `AgreementThm` is `agreementThm`.
A TLA+ action of `Spec` has the name of the action with a lower-case first letter, for example `Propose` is `propose`.
A timed action has the prefix `t`, as in TLA+, for example `TPropose` is `tPropose`.
A comment cites a line of Algorithm 1, for example "L48".

In the tables, "no counterpart" means that the declaration or the TLA+ operator has no match on the other side.
The layers are `Spec/` for `Spec`, `Async/` for `SpecAsync`, `PartialSync/` for `TSpec`, and `Termination/` for the termination modules.

Each layer uses the same translation.
Each TLA+ action is one `Action` constructor.
Each TLA+ existential witness that the next state depends on is a parameter of the constructor.
The conjuncts of the action split between `enabled`, the guard, and `effect`, the next state.
The `UNCHANGED` conjunct has no counterpart, because a field that `effect` does not write keeps its value.
`Next` is the relation `∃ a, enabled a s ∧ s' = effect a s`.
`Reachable` replaces `Spec`, and a theorem `Reachable M s → Inv M s` replaces `Spec => []Inv`.

## Sources

| TLA+ module | Lean modules |
|---|---|
| `FastTendermint.tla` | `Core/Types.lean`, `Spec/Spec.lean` |
| `FastTendermintInv.tla` | `Spec/Inv.lean` |
| `FastTendermintCounting.tla` | `Spec/Counting.lean` |
| `FastTendermintProofs.tla` | `Spec/Helpers.lean`, `Spec/Proofs.lean` |
| `FastTendermintSafetyProofs.tla` | `Spec/SafetyProofs.lean` |
| `FastTendermintMC.tla` and the `Cov*.cfg` models of `Spec` | `Spec/Examples.lean` |
| `FastTendermintAsync.tla` | `Async/Spec.lean` |
| `FastTendermintAsyncInv.tla` | `Async/Inv.lean` |
| `FastTendermintAsyncProofs.tla` | `Async/Proofs.lean` |
| `FastTendermintAsyncMC.tla` and its `.cfg` files | `Async/Examples.lean` |
| `FastTendermintPartialSync.tla` | `PartialSync/Spec.lean`, `Termination/Spec.lean` |
| `FastTendermintPartialSyncInv.tla` | `PartialSync/Inv.lean`, the work measure in `Termination/NonZenoStep.lean` |
| `FastTendermintPartialSyncInvRound.tla` | `PartialSync/InvRound.lean` |
| `FastTendermintPartialSyncInvWithinRound.tla` | `PartialSync/InvWithinRound.lean` |
| `FastTendermintPartialSyncRefinement.tla` | `PartialSync/Refinement.lean` |
| `FastTendermintPartialSyncMC.tla` and its `.cfg` files | `PartialSync/Examples.lean`, `Termination/Examples.lean` |
| `FastTendermintPartialSyncTerminationBase.tla` | `Termination/Base.lean` |
| `FastTendermintPartialSyncTerminationNonZenoInv.tla` | `Termination/NonZenoInv.lean` |
| `FastTendermintPartialSyncTerminationNonZenoStep.tla` | `Termination/NonZenoStep.lean` |
| `FastTendermintPartialSyncTerminationNonZeno.tla` | `Termination/NonZeno.lean` |
| `FastTendermintPartialSyncTerminationRoundInv.tla` | `Termination/RoundInv.lean` |
| `FastTendermintPartialSyncTerminationRoundProgress.tla` | `Termination/RoundProgress.lean` |
| `FastTendermintPartialSyncTerminationWithinRoundFrame.tla` | `Termination/WithinRoundFrame.lean` |
| `FastTendermintPartialSyncTerminationWithinRoundInv.tla` | `Termination/WithinRoundInv.lean` |
| `FastTendermintPartialSyncTerminationWithinRound.tla` | `Termination/WithinRound.lean`, and `withinRoundBox` of the module above |
| `FastTendermintPartialSyncTerminationCrossRound.tla` | `Termination/CrossRound.lean` |
| `FastTendermintPartialSyncTermination.tla` | `Termination/Theorem.lean` |

Each TLA+ module of the table is a file in `../tla/`.

## Modules

| Lean module | Content |
|---|---|
| `Prelude/Set.lean` | `Set α := α → Prop`, with no Mathlib |
| `Prelude/Count.lean` | `count`, the number of elements of a list that satisfy a predicate |
| `Prelude/Update.lean` | `Function.update` |
| `Prelude/Temporal.lean` | Leads-to, weak fairness and their rules, over behaviors `Nat → S` |
| `Core/Types.lean` | `Step`, `Msg`, `ValidPair`, `Model`, and the quorum predicates |
| `Spec/Spec.lean` | The state, the 8 actions, `enabled`, `effect`, `Reachable`, `Agreement`, `Validity` |
| `Spec/Inv.lean` | The invariants of the safety proofs, definitions only |
| `Spec/Counting.lean` | The counting lemmas |
| `Spec/Helpers.lean` | The helper invariants are inductive |
| `Spec/Proofs.lean` | `EscapeInv` is inductive, `agreementThm`, `noConflictingPolkaThm` |
| `Spec/SafetyProofs.lean` | `validityThm` and `validBoundedThm` |
| `Spec/Examples.lean` | Two instances and three runs |
| `Async/Spec.lean` | The state with `pc`, the 10 actions, `Reachable` |
| `Async/Inv.lean` | `ScheduledHasQuorum` and `AsyncHelpers` |
| `Async/Proofs.lean` | `asyncInvThm` and `asyncAgreementThm` |
| `Async/Examples.lean` | Two runs |
| `PartialSync/Spec.lean` | The state with a clock and timers, the 12 actions, `Reachable`, the termination conditions |
| `PartialSync/Inv.lean` | `TermInv`, `ClockInv`, `RefinementInv`, `NoDecision` |
| `PartialSync/InvRound.lean` | `RoundInv` |
| `PartialSync/InvWithinRound.lean` | `Good`, `GoodRound`, `WithinRoundInv` |
| `PartialSync/Refinement.lean` | `refinementInvThm`, `refinementStep`, `refinementThm`, `timedAgreementThm` |
| `PartialSync/Examples.lean` | Two runs |
| `Termination/Spec.lean` | The families of actions, `Fairness`, `Spec`, `Termination`, `RCore` |
| `Termination/Base.lean` | `termInvThm` and `entryLate` |
| `Termination/NonZenoInv.lean` | `clockInvThm` |
| `Termination/NonZenoStep.lean` | The measure `Work` and the step lemmas of the clock |
| `Termination/NonZeno.lean` | `clockMoves` and `clockReaches` |
| `Termination/RoundInv.lean` | `roundInvThm` |
| `Termination/RoundProgress.lean` | `roundsReach` and `enteredReach` |
| `Termination/WithinRoundFrame.lean` | `goodRoundFromGood`, the frame lemmas, `noHighEarly`, `pcLate`, `noHighLate` |
| `Termination/WithinRoundInv.lean` | `withinRoundStep` and the step lemma of each invariant |
| `Termination/WithinRound.lean` | `rBox`, `withinRoundBox`, `enteredEvAll`, `noFirstAt`, `noGoodRoundUndecided` |
| `Termination/CrossRound.lean` | `goodExists` and `someDecidesEv` |
| `Termination/Theorem.lean` | Decision propagation and `terminationThm` |
| `Termination/Examples.lean` | A fair behavior that satisfies the hypotheses of `terminationThm` |

## Prelude

### `Prelude/Temporal.lean`

Source: the temporal operators and the rules of TLA+ that the termination modules use.
A behavior is a function `Nat → S`, so a temporal formula is an ordinary proposition (deviation 11).

| Lean | TLA+ | Note |
|------|------|------|
| `LeadsTo σ P Q` | `P ~> Q` | The index of `Q` is at or after the index of `P`. |
| `InfOften σ P` | `[]<>P` | |
| `EventuallyAlways σ P` | `<>[]P` | |
| `WeakFair σ En A` | `WF_vars(A)` | `En` is the enabling condition. |
| `LeadsTo.wf1` | the WF1 rule, which `PTL` and the fairness steps give | |
| `LeadsTo.measure` | the argument on the measures `WorkM` and `UndelM` | |
| `LeadsTo.refl`, `trans`, `mono`, `or`, `eventually` | the rules of `~>` that `PTL` proves | |

## Core

### `Core/Types.lean`

Source: `FastTendermint.tla`, sections "Constants", "Assumptions on the constants" and "Messages".

| Lean | TLA+ | Note |
|------|------|------|
| `Step` | `Steps` | |
| `Msg.proposal` | `Proposal(sender, r, v, vr)` | `vr` is an `Int`. See deviation 1. |
| `Msg.precommit` | `Precommit(sender, r, v)` | The payload `none` is `nil`. |
| `Msg.sender`, `Msg.round` | `m.sender`, `m.round` | |
| `Msg.WellFormed` | `m \in Messages` | The type gives the other fields. See deviation 14. |
| `ValidPair` | `ValidType` | |
| `ValidPair.none` | `[round |-> -1, value |-> nil]` | |
| `Model` | the constants and the `ASSUME` statements of `FastTendermint.tla` | See deviation 14. |
| `Model.procs` | `Processes` | A list with no duplicate. See deviation 2. |
| `Model.faulty` | `Faulty` | |
| `Model.f`, `Model.faultBound` | `f`, `FaultBound` | |
| `Model.resilience` | `Resilience` | `n > 5 * f`. |
| `Model.validate`, `Model.validNonEmpty` | `Validate`, `ValidNonEmpty` | |
| `Model.proposer` | `Proposer` | |
| `Model.Correct` | `Correct` | |
| `Model.n` | `n` | |
| `Model.card` | `Cardinality` | See deviation 2. |
| `Model.SendersIn` | `SendersIn(S, r, x)`, `PrecommitSenders(r, x)` | The set of messages is a parameter. |
| `Model.AnySendersIn` | `AnySendersIn(S, r)`, `AnyPrecommitSenders(r)` | |
| `Model.SmallIn` | `SmallIn(S, r, x)`, `SmallQuorum(r, v)`, `SmallAmong(E, r, v)` | One definition covers the three TLA+ forms. |
| `Model.LargeIn` | `LargeIn(S, r, x)`, `LargeQuorum(r, v)`, `LargeAmong(E, r, v)` | |
| `Model.LargeAnyIn` | `LargeAnyIn(S, r)`, `LargeAnyQuorum(r)`, `LargeAnyAmong(E, r)` | |
| no counterpart | `ProcessesFinite`, `FaultyType`, `NilNotAValue`, `ProposerType`, `ValuesNonEmpty` | The types and `Model` give them. See deviation 14. |
| no counterpart | `Rounds`, `getValue`, `Messages`, `Proposals`, `Precommits` | |

## Spec

### `Spec/Spec.lean`

Source: `FastTendermint.tla`, sections "State", "Actions", "Next-state relation" and "Properties".

| Lean | TLA+ | Note |
|------|------|------|
| `State` | the variables `round`, `step`, `valid`, `decision`, `sent` | See deviation 13. |
| no counterpart | `TypeOK`, `LocalTypeOK` of the module | The types give them. See deviation 6. |
| `Init` | `Init` | |
| `Proposed` | `Proposed(p, r)` | |
| `ProposalFromProposer` | `ProposalsFromProposerAt(r)` | Lean gives the message, and TLA+ gives a set. |
| `WaitForValidResult` | `WaitForValidResult(p, valid_p)` | |
| `LearnsAt` | `LearnsAt(p, r)` of `FastTendermintInv.tla` | The condition of L48. |
| `Action` | the actions of `Next` | |
| `Action.propose` | `Propose(p)` | `vp` is `valid_p`, and `v` is the proposed value. |
| `Action.freshProposal` | `FreshProposal(p)` | |
| `Action.reProposal` | `ReProposal(p)` | |
| `Action.observation` | `Observation(p)` | |
| `Action.onTimeoutPropose` | `OnTimeoutPropose(p)` | |
| `Action.onTimeoutPrecommit` | `OnTimeoutPrecommit(p)` | `r` is the round of the quorum, and `w` is the value of L49. See deviation 4. |
| `Action.decision` | `Decision(p, v)` | |
| `Action.faultyStep` | `FaultyStep(p)` | `m` is the message of the existential. |
| `freshPayload`, `ReAccepts` | the inline tests of L19 and L25 | |
| `enabled` | the guards of the actions | |
| `effect` | the next state of each action | |
| `Next` | `Next` | |
| `Reachable` | `Spec == Init /\ [][Next]_vars` | A stuttering step adds no reachable state. See deviation 3. |
| `Agreement` | `Agreement` | |
| `Validity` | `Validity` | |

### `Spec/Inv.lean`

Source: `FastTendermintInv.tla`.
Each operator takes the parts of the state that it reads, as in TLA+.

| Lean | TLA+ | Note |
|------|------|------|
| `OtherVoters` | `OtherVoters(S, r, v)` | |
| `CanCommit` | `CanCommit(S, r, v)` | |
| `Below` | `Below(rnd, r)` | |
| `Escaped` | `Escaped(rnd, vld, r)` | |
| `OtherAbove` | `OtherAbove(S, r, v)` | |
| `Tainted` | `Tainted(S, rnd, vld, r, v)` | |
| `EscapeBound` | `EscapeBound(S, rnd, vld, r, v)` | |
| `EscapeInv` | `EscapeInv` | |
| `LocalTypeOK` | `LocalTypeOK` | Lean states only `-1 ≤ valid.round`. See deviation 6. |
| `CorrectPrecommitRound` | `CorrectPrecommitRound` | |
| `ProposeStepFresh` | `ProposeStepFresh` | |
| `VoteUnique` | `VoteUnique` | |
| `ValidHasQuorum` | `ValidHasQuorum` | Lean is stronger. See deviation 6. |
| `DecisionHasQuorum` | `DecisionHasQuorum` | |
| `Helpers` | `Helpers` | A structure with 6 fields. TLA+ has 7 conjuncts. |
| `NoConflictingPolka` | `NoConflictingPolka` | |
| `ValidBounded` | `ValidBounded` | |
| `PrecommitValid` | `PrecommitValid` | |
| `ValidityInv` | `ValidityInv` | |
| no counterpart | `SentSenders`, `PValues`, `ValueUniverse` | The types give them. See deviation 6. |
| no counterpart | `NoConflict` | `noConflictFromEscape` states it as a theorem. |

### `Spec/Counting.lean`

Source: `FastTendermintCounting.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `Model.card_le_n`, `card_mono`, `card_congr`, `card_union_le`, `card_union_add_inter`, `card_split`, `card_eq_zero`, `exists_of_card_pos` | the facts of `FiniteSets` that the TLA+ proofs use | The counts of a list prove them. See deviation 2. |
| `processesFacts` | `ProcessesFacts` | |
| `correctShare` | `CorrectShare` | |
| `fewLeft` | `FewLeft` | |
| `smallHasCorrect` | `SmallHasCorrect` | |
| `largeHasCorrect` | `LargeHasCorrect` | |
| `lemma1` | `Lemma1` | Lemma 1 of the paper. |
| `largeIsSmall` | `LargeIsSmall` | |
| `splitCount` | `SplitCount` | |
| `frameMono`, `frameSkip` | `FrameMono`, `FrameSkip` | |
| `smallIn_mono`, `largeIn_mono`, `largeAnyIn_mono` | `SendersMono`, `AmongMono`, `AnySendersMono` | |
| `smallIn_of_largeIn` | `LargeInIsSmallIn` | |
| no counterpart | `SubsetOfProcesses` | The types give it. |

### `Spec/Helpers.lean`

Source: `FastTendermintProofs.tla`, the part before `HelpersInv`.

| Lean | TLA+ | Note |
|------|------|------|
| `sent_mono` | `StepGrows` | |
| `initHelpers` | `InitHelpers` | |
| `precommitStep` | `PrecommitStep` | |
| `helpersStep` | `HelpersStep` | The cases of `StepFacts` are inside. See deviation 5. |
| `helpersInv` | `HelpersInv` | |
| `validOnlyHelpers`, `timeoutAtHelpers` | `ValidOnlyHelpers`, `TimeoutAtHelpers` of `FastTendermintAsyncProofs.tla` | Lean proves them for `Spec`, and the asynchronous proof reuses them. |
| no counterpart | `QuorumEq`, `SendersInProcesses`, `NewPrecommitFields`, `NewProposalFields`, `SmallQuorumRound`, `StepFacts` | See deviation 5. |

### `Spec/Proofs.lean`

Source: `FastTendermintProofs.tla`, the part from `CanCommitLearns`.

| Lean | TLA+ | Note |
|------|------|------|
| `canCommitLearns` | `CanCommitLearns` | |
| `skipBelowBound` | `SkipBelowBound` | |
| `largeImpliesCanCommit` | `LargeImpliesCanCommit` | |
| `noConflictFromEscape` | `NoConflictFromEscape` | |
| `noSmallConflict` | `NoSmallConflict` | |
| `agreementFromInv` | `AgreementFromInv` | |
| `initEscape` | `InitEscape` | |
| `escapeStep` | `EscapeStep` | The helper lemmas `canCommit_anti`, `validConflict`, `escapeFrame`, `validOnlyEscape` and `timeoutAtEscape` hold the cases. |
| `escapeInvThm` | `EscapeInvThm` | See deviation 3. |
| `agreementThm` | `AgreementThm` | |
| `noConflictingPolkaFromInv` | `NoConflictingPolkaFromInv` | |
| `noConflictingPolkaThm` | `NoConflictingPolkaThm` | |

### `Spec/SafetyProofs.lean`

Source: `FastTendermintSafetyProofs.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `smallHasCorrectPrecommit` | `SmallHasCorrectPrecommit` | |
| `initValidity` | `InitValidity` | |
| `precommitValidStep`, `validityStep` | `ValidityFrame`, `ValidityStep` | |
| `validityInvThm` | `ValidityInvThm` | |
| `validityThm` | `ValidityThm` | |
| `validBoundedThm` | `ValidBoundedThm` | One induction. `ValidBoundedStep` and `InitValidBounded` are inside it. See deviation 5. |

### `Spec/Examples.lean`

Source: `FastTendermintMC.tla` and the coverage models of `Spec`.
The examples replace the TLC coverage models (deviation 12).
The instance `M1` has one correct process.
The instance `M6` has six processes, and the process 5 is faulty.
Both instances have two values, and each value is valid.

| Lean | TLA+ | Note |
|------|------|------|
| `M1`, `M6`, `V` | the constants of the `.cfg` models | |
| `run1`, `run1_steps`, `run1_decides`, `run1_learns` | the vacuity guards for decisions and for round changes | One process proposes, and its precommit timer expires. L49 sets the valid value, and the process goes to round 1. It re-proposes this value and decides. |
| `run6`, `run6_steps`, `run6_reachable` | `FastTendermintCovFaulty.cfg` | A faulty proposal, and the timeout of a process that is not the proposer. |
| `runLate`, `runLate_steps`, `runLate_learns` | `FastTendermintCovL41.cfg` | The process 0 does not learn a value at L49. A late third precommit arrives, and L41 sets its valid pair in round 1. |

## Async

### `Async/Spec.lean`

Source: `FastTendermintAsync.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `PcState` | `PcStates` | |
| `State` | the variables of `Spec`, and `pc` | `toState` is the state of `Spec`. |
| `Init` | `InitAsync` | |
| `PrecommitsOf` | the set `{ m \in sent : m.type = "PRECOMMIT" /\ m.round = r }` | |
| `LearnsAtIn` | `LearnsAt(p, r)` with the set `E` | |
| `TimeoutTest` | the test of L47 in `OnTimeoutPrecommitAt` | |
| `Action.proposeAsync` | `ProposeAsync(p)` | |
| `Action.waitForValidStep` | `WaitForValidStep(p)` | |
| `Action.quorumAny` | `QuorumAny(p, r)` | `E` is the existential set. See deviation 4. |
| `Action.onTimeoutPrecommitAt` | `OnTimeoutPrecommitAt(p, r)` | `E` and `w` are the existentials. See deviation 4. |
| the six other constructors | the actions of `FastTendermint.tla` with `UNCHANGED pc` | They call `Spec.enabled` and `Spec.effect`. |
| `enabled`, `effect`, `Next` | the guards, the next state, `NextAsync` | |
| `setPc` | `[pc EXCEPT ![p][r] = x]` | |
| `Reachable` | `SpecAsync` | See deviation 3. |

### `Async/Inv.lean`

Source: `FastTendermintAsyncInv.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `ScheduledHasQuorum` | `ScheduledHasQuorum` | |
| `AsyncHelpers` | `AsyncHelpers` | A structure of `Spec.Helpers` and `ScheduledHasQuorum`. `PcTypeOK` is dropped. See deviation 6. |

### `Async/Proofs.lean`

Source: `FastTendermintAsyncProofs.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `commonStep` | `NextAsyncCases`, `AsyncStepFacts` | A common action is a step of `Spec`. |
| `proposeAsyncStep` | `ProposeAsyncHelpers` | |
| `timeoutAtFacts` | `TimeoutAtFacts` | |
| `initAsyncInv` | `InitAsyncInv` | |
| `scheduledStep` | `PcStep`, `QuorumAnyFacts` | |
| `asyncInvStep` | `AsyncHelpersStep`, `AsyncEscapeNew`, `AsyncEscapeStep` | |
| `asyncInvThm` | `AsyncInvThm` | |
| `asyncAgreementThm` | `AsyncAgreementThm` | |
| no counterpart | `AmongEq`, `CanCommitInSubset`, `ValidMonotone` | See deviation 5. |

### `Async/Examples.lean`

Source: `FastTendermintAsyncMC.tla` and its `.cfg` files.
The runs use the instances `M1` and `M6` of `Spec/Examples.lean` (deviation 12).

| Lean | TLA+ | Note |
|------|------|------|
| `run1`, `run1_steps`, `run1_reachable`, `run1_decides` | `FastTendermintAsyncReach.cfg`, `FastTendermintAsyncReachL49.cfg` | The precommit timer expires, L49 sets the valid value, and the process decides in round 1. |
| `run6`, `run6_steps`, `run6_reachable`, `run6_learns` | `FastTendermintCovL41.cfg` | `waitForValidStep` writes the valid pair (L41). |

## PartialSync

### `PartialSync/Spec.lean`

Source: `FastTendermintPartialSync.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `Timing` | `Delta`, `GST`, `T0Propose`, `T0Precommit`, `TDeltaPropose`, `TDeltaPrecommit` and their `ASSUME` statements | See deviation 14. |
| `Timing.TimeoutPropose`, `Timing.TimeoutPrecommit` | `TimeoutPropose(r)`, `TimeoutPrecommit(r)` | |
| `OFF` | `OFF` | An `Int`. See deviation 1. |
| `State` | the variables of `tvars` | `toAsync` is the state of `SpecAsync`. |
| `ProposedAmong` | `ProposedAmong(E, p, r)` | |
| `DeliveryDeadline` | `DeliveryDeadline(m)` | |
| `Available` | `Available(p)` | |
| `Pending` | `PendingDeliveries` | A predicate on a process and a message. |
| `CanCompute` | `CanCompute(p)` | |
| `TickUseful` | `TickUseful` | |
| `Init` | `TInit` | |
| `Action.tPropose` ... `Action.tOnTimeoutPrecommit` | `TPropose(p)` ... `TOnTimeoutPrecommit(p, r)` | One constructor for each correct action. `tOnTimeoutPrecommit` has the value `w`. See deviation 4. |
| `Action.tFaultyStep` | `TFaultyStep(p)` | `c` is the correct process that receives the message. See deviation 4. |
| `Action.deliver` | `Deliver(p)` | |
| `Action.tick` | `Tick` | |
| `enabled`, `effect`, `Next` | the guards, the next state, `TNext` | |
| `broadcast` | `TBroadcast(p, m)` | |
| `startRound` | `TStartRound(p, r)` | |
| `Reachable` | `TInit /\ [][TNext]_tvars`, with no `Fairness` | See deviation 11. |
| `EveryCorrectProposesAgain` | `EveryCorrectProposesAgain` | |
| `TerminationConditions` | `TerminationConditions` | |

### `PartialSync/Inv.lean`

Source: `FastTendermintPartialSyncInv.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `RcvdInSent`, `SentTimeBounded`, `DeliveredByDeadline`, `OwnSentRcvd`, `CorrectProposalRound`, `ValidRcvdQuorum` | the TLA+ invariants of the same names | |
| `PrecommitHasFresh`, `ValidHasFresh`, `SentFieldTypes`, `ValidValueType` | the TLA+ invariants of the same names | |
| `ScheduledQuorum`, `ScheduledQuorumEarly`, `DecisionInRcvd`, `TTimerNotPassed`, `TWaitTimerOwned` | the TLA+ invariants of the same names | |
| `ProposeTimerExact`, `WaitTimerExact`, `PcDeadlineBound`, `PcDeadlineLower` | the TLA+ invariants of the same names | |
| `EntryHistory`, `EntryChain`, `PrecommitEntered`, `ValidRoundEntered`, `PrecommitStepSent`, `PcDoneLeft`, `PrecommitAfterProposalOrTimeout` | the TLA+ invariants of the same names | |
| `FreshProposalIn`, `SentBy` | `FreshProposalIn(S, v)`, `SentBy(E, st, t)` | |
| `TimedTypeOK`, `TLocalTypeOK` | `TimedTypeOK`, `TLocalTypeOK` | `PcTypeOK` is dropped. See deviation 6. |
| `TermInv` | `TermInv` | A structure with 30 fields. `SentSenders` is dropped. See deviation 6. |
| `ProposeStepTimer`, `ProposalBacked`, `PrecommitHasProposal`, `ProposalUnique`, `RoundEnteredByTimer` | the TLA+ invariants of the same names | |
| `ClockInv` | `ClockInv` | |
| `NoDecision` | `NoDecision` | |
| `RefinementInv` | no counterpart | Four fields of `TermInv`. See deviation 7. |

### `PartialSync/InvRound.lean`

Source: `FastTendermintPartialSyncInvRound.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `DueBefore` | `DueBefore(snt, st, t)` | |
| `CatchUpInv` | `CatchUpInv` | |
| `StepBound` | `StepBound` | |
| `RoundInv` | `RoundInv` | |

### `PartialSync/InvWithinRound.lean`

Source: `FastTendermintPartialSyncInvWithinRound.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `Good` | `Good(r)` | |
| `GoodRound` | `GoodRound(r)` | |
| `EnteredIn` | `EnteredIn(ea, r)` | |
| `First` | `First(ea, r)` | `IsFirst` is the specification of the choice. See deviation 15. |
| `QuorumsBelow`, `PrecommitDue` | `QuorumsBelow(snt, st, t, r, x)`, `PrecommitDue(F, t)` | |
| `NoProposal` | the premise `ProposalsFromProposerAmong(sent, r) = {}` | |
| `EntryDeadline`, `PrecommitFreshEarly`, `EntryBound`, `ProposeBy`, `WaitLearned` | the TLA+ invariants of the same names | |
| `ProposalFacts`, `ValidEarly`, `ValidCompatible`, `OnlyProposalValue`, `AllPrecommitBy`, `DecideBy` | the TLA+ invariants of the same names | |
| `WithinRoundInv` | `WithinRoundInv` | |
| `DecisionBound` | `DecisionBound(r)` | |

### `PartialSync/Refinement.lean`

Source: `FastTendermintPartialSyncRefinement.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `refinementInvThm` | no counterpart | The proof of `RefinementInv`. See deviation 7. |
| `notProposed` | `RcvdProposed` | See deviation 10. |
| `refinementStep` | `RefineStep` | The cases `RefineTPropose` to `RefineDeliverTick` are inside. |
| `refinementThm` | `RefinementThm` | The reachable-state form. See deviation 3. |
| `timedAgreementThm` | `TimedAgreementThm` | |
| no counterpart | `RcvdQuorum`, `RefineBox` | `smallIn_mono` and the induction give them. |

### `PartialSync/Examples.lean`

Source: `FastTendermintPartialSyncMC.tla` and its `.cfg` files.
The runs use the instances `M1` and `M6` of `Spec/Examples.lean` (deviation 12).

| Lean | TLA+ | Note |
|------|------|------|
| `T` | the timing constants of the `.cfg` models | The bound on the delay is large. |
| `run1`, `run1_steps` | `FastTendermintPartialSyncReach.cfg` | The process decides, and then its timer expires. |
| `run6`, `run6_steps`, `run6_reachable`, `run6_effects` | `FastTendermintPartialSyncReachPropose.cfg`, `ReachRound.cfg` | A round change, a proposal above round 0, and `tWaitForValidStep`. `run6_effects` checks the valid pair and the precommit of the re-proposal. |

## Termination

### `Termination/Spec.lean`

Source: `FastTendermintPartialSync.tla`, sections "Fairness" and "Properties", and `FastTendermintPartialSyncTermination*.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `Family` | the actions of one `WF` conjunct | See deviation 11. |
| `familyOf` | the map from an action to its conjunct | A faulty step has none. |
| `FamEnabled` | `ENABLED <<A>>_tvars` | |
| `FamStep` | `<<A>>_tvars` | |
| `Fairness` | `Fairness` | |
| `Spec` | `TSpec` | A predicate on a behavior `Nat → State`. |
| `Termination` | `Termination` | |
| `RCore` | `RCore` | |
| `SomeEntered`, `SomeDecided`, `FirstAt` | `SomeEntered(r)`, `SomeDecided`, `FirstAt(r, c)` | |
| `reachable_of_spec` | no counterpart | Each state of a behavior of `Spec` is reachable. |

### `Termination/Base.lean`

Source: `FastTendermintPartialSyncTerminationBase.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `initTermInv` | `InitTermInv` | |
| `termInvStep` | `TermInvStep` | The cases `StepTPropose` to `StepTOnTimeoutPrecommit` are inside. See deviation 5. |
| `termInvThm` | `TermInvThm` | The reachable-state form. The four fields of `RefinementInv` use `PartialSync/Refinement.lean`. See deviation 7. |
| `entryLate` | `EntryLate` | |

### `Termination/NonZenoInv.lean`

Source: `FastTendermintPartialSyncTerminationNonZenoInv.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `initClockInv` | `InitClockInv` | |
| `clockStepTPropose` and the other `clockStep*` lemmas | `ClockStepTPropose` and the other `ClockStep*` lemmas | |
| `clockInvStep` | `ClockInvStep` | |
| `clockInvThm` | `ClockInvThm` | See deviation 8. |

### `Termination/NonZenoStep.lean`

Source: `FastTendermintPartialSyncTerminationNonZenoStep.tla` and `Work` of `FastTendermintPartialSyncInv.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `roundBound`, `precommitBound`, `largeAnyBound`, `smallBound`, `pcBound` | `RoundBound`, `PrecommitBound`, `LargeAnyBound`, `SmallBound`, `PcBound` | |
| `WorkItems`, `WorkLive`, `Work` | `WorkDom`, `WorkLive`, `Work` | A count over a list. The tags are numbers. See deviation 9. |
| `MonoFacts` | `MonoFacts(c)` | |
| `workLive_mono`, `work_le`, `work_lt` | `WorkMono`, `WorkRemove` | |
| `workCorrect` | `WorkCorrectStep` | The cases `WorkTPropose` to `WorkTOnTimeoutPrecommit` are inside. |
| `NetFrame`, `netFrame_deliver`, `netFrame_faulty` | `NetStep`, `NetFrame` | |
| `next_cases` | the case split of `TNext` | |
| `work_net` | `WorkNetStep` | |
| `UndelP`, `undel_net`, `undel_deliver`, `undel_available`, `undel_famEnabled` | `Undelivered`, `UndelNetStep`, `UndelDeliver`, `UndelFaulty`, `DeliverEnabled` | |
| `effect_ne` | the facts that an enabled correct action changes the state | |
| `enabled_of_canCompute` | `CanComputeSplit`, `EnabledTPropose` to `EnabledTOnTimeoutPrecommit` | |
| `enabled_stable` | `StableGPropose` to `StableGTimeoutPrecommit`, `NetMono` | A step of the network keeps an enabled action enabled. See deviation 5. |
| `timeoutW` | no counterpart | The choice of `w` of L48 and L49. |
| `quiescentUseful` | `QuiescentUseful` | |
| `tick_famEnabled` | `TickEnabled` | |

### `Termination/NonZeno.lean`

Source: `FastTendermintPartialSyncTerminationNonZeno.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `clockMoves` | `ClockMoves`, `LevelProgress` | The measure `Work` has a minimum, then no correct step occurs. See deviation 5. |
| `clockReaches` | `ClockReaches`, `ClockProgress` | It takes `TermInv`, `ClockInv` and `NoDecision` as hypotheses. See deviation 8. |

### `Termination/RoundInv.lean`

Source: `FastTendermintPartialSyncTerminationRoundInv.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `RFrameQ`, `MsgFrame`, `RFrame` | `RFrameQ(q)`, `RFrame` | |
| `frameStep` | `FrameStep` | The cases `FrameTPropose` to `FrameTFaultyStep` are inside. |
| `catchUpFrame`, `stepBoundFrame` | `CatchUpFrame`, `StepBoundFrame` | |
| `catchUpTick`, `stepBoundTick` | `CatchUpTick`, `StepBoundTick` | |
| `initRoundInv` | `InitRoundInv` | |
| `roundInvStep` | `RoundInvStep` | |
| `roundInvThm` | `RoundInvThm` | See deviation 8. |

### `Termination/RoundProgress.lean`

Source: `FastTendermintPartialSyncTerminationRoundProgress.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `SomeAtLeast`, `AllAtLeast`, `AllAbove`, `DueQuorum`, `EnteredBy`, `AllPrecommitted` | the TLA+ definitions of the same names | |
| `catchUpState`, `enterQuorum`, `kStart`, `kDone`, `pcQuorum`, `aboveSome` | `CatchUpState`, `EnterQuorum`, `KStart`, `KDone`, `PCQuorum`, `AboveSome` | |
| `roundStep` | `RoundStep` | |
| `roundsReach` | `RoundsReach`, `RoundsUnbounded` | It takes `RCore` and the clock as hypotheses. See deviation 8. |
| `enteredDown`, `someEnteredState` | `EnteredDown`, `SomeEnteredState` | |
| `enteredReach` | `EnteredReach`, `EachRoundEntered` | It uses the clock and `RCore`, and not fairness. See deviation 9. |
| no counterpart | `CatchUpLeads`, `KLeads`, `CatchUpExists`, `KExists` | Private lemmas `catchUpLeads` and `kLeads`. See deviation 5. |

### `Termination/WithinRoundFrame.lean`

Source: `FastTendermintPartialSyncTerminationWithinRoundFrame.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `goodRoundFromGood` | `GoodRoundFromGood`, `GoodRoundFacts` | |
| `first_spec`, `isFirst_unique`, `first_congr`, `firstFacts` | `FirstUnique`, `FirstFacts` | See deviation 15. |
| `QFrame`, `qFrame` | `QFrame(q)`, `QFrameStep`, `OwnFrame` | The cases `OwnTPropose` to `OwnTOnTimeoutPrecommit` are inside. |
| `NextFrame`, `nextFrame` | `NextFrame`, `NextFrameStep` | The TLA+ lemma is in `FastTendermintPartialSyncTerminationWithinRoundInv.tla`. |
| `now_next` | no counterpart | |
| `firstStable` | `FirstStable` | |
| `firstNew` | `FirstNew` | |
| `newProposal` | `NewProposal` | |
| `newPrecommit` | `NewPrecommit` | |
| `deadlineLE`, `tickDelivered` | `DeadlineLE`, `TickDelivered` | |
| `hasPropEntered`, `aboveEntered`, `entryNext` | `HasPropEntered`, `AboveEntered`, `EntryNext` | |
| `catchUpRound` | `CatchUpRound` | |
| `noHighEarly` | `NoHighEarly` | |
| `pcLate` | `PcLate` | |
| `noHighLate` | `NoHighLate` | |

### `Termination/WithinRoundInv.lean`

Source: `FastTendermintPartialSyncTerminationWithinRoundInv.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `qbMono`, `qbHigh` | `QBMono`, `QBHigh` | |
| `notProposedOfTermInv` | `NotProposed` | See deviation 10. |
| `dueArith` | `DueArith` | |
| `firstNext`, `newProposalFirst` | `FirstNext`, `NewProposalFirst` | |
| `initWithinRound` | `InitWithinRound` | |
| `entryDeadlineStep`, `precommitFreshEarlyStep`, `entryBoundStep`, `proposeByStep`, `waitLearnedStep` | the lemmas of the same names, with a capital first letter | |
| `proposalFactsStep`, `validEarlyStep`, `validCompatibleStep`, `onlyProposalValueStep`, `allPrecommitByStep`, `decideByStep` | the lemmas of the same names, with a capital first letter | |
| `withinRoundStep` | `WithinRoundStep` | |
| no counterpart | `WithinRoundBox` | It is in `Termination/WithinRound.lean`. See deviation 8. |

### `Termination/WithinRound.lean`

Source: `FastTendermintPartialSyncTerminationWithinRound.tla`, and `WithinRoundBox` and `RBox` of the modules above.

| Lean | TLA+ | Note |
|------|------|------|
| `rBox` | `RBox` | The TLA+ theorem is in `FastTendermintPartialSyncTerminationRoundProgress.tla`. See deviation 8. |
| `withinRoundBox` | `WithinRoundBox` | The TLA+ theorem is in `FastTendermintPartialSyncTerminationWithinRoundInv.tla`. See deviation 8. |
| `now_mono`, `now_le` | `NowMono` of `RoundProgress` | |
| `decisionBoundState` | `DecisionBoundState` | |
| `enteredEvAll` | `EnteredEvAll` | |
| `noFirstAt` | `NoFirstAt` | |
| `noGoodRoundUndecided` | `NoGoodRoundUndecided` | Lemmas 5 and 6 of the paper. |
| no counterpart | `GoodRoundLeads`, `GoodRoundDecides` | `someDecidesEv` uses `noGoodRoundUndecided`. See deviation 5. |

### `Termination/CrossRound.lean`

Source: `FastTendermintPartialSyncTerminationCrossRound.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `GoodMin` | `GoodMin` | |
| `goodAboveMin` | `GoodAboveMin` | |
| `exists_correct` | no counterpart | `n > 5 * f` gives a correct process. |
| `goodExists` | `GoodExists` | |
| `someDecidesEv` | `SomeDecidesEv`, `SomeDecides` | Theorem 7 of the paper. |

### `Termination/Theorem.lean`

Source: `FastTendermintPartialSyncTermination.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `DecIn`, `SentDec`, `RcvdDec`, `SentDecAny`, `Dec` | `DecIn(E, v)`, `SentDec(v)`, `RcvdDec(q, v)`, `SentDecAny`, `Dec(q)` | |
| `decIn_mono`, `decSent`, `decStable` | `SentDecStable`, `RcvdDecStable`, `DecSent`, `DecStable` | |
| `deliverLeads` | `DeliverLeads` | |
| `decideLeads` | `DecideLeads` | |
| `anyLeads` | `ValueLeads`, `AnyLeads` | |
| `decisionPropagates` | `Propagates`, `DecisionPropagates` | |
| `eachDecides` | `EachDecides` | |
| `terminationThm` | `TerminationThm` | |

### `Termination/Examples.lean`

Source: `FastTendermintPartialSyncReach.cfg` and the other vacuity guards of the timed models.

| Lean | TLA+ | Note |
|------|------|------|
| `σ`, `spec_σ` | a behavior of `TSpec` | The run of `M1` of the timed examples, which then stays in its last state. |
| `terminationConditions` | `TerminationConditions` | |
| `termination_not_vacuous` | the vacuity guards | A behavior satisfies `Spec` and `TerminationConditions`, and the process decides. |

## Deviations

1. **Rounds are `Nat`, and some values are `Int`.**
   A round is a `Nat`, as `Rounds == Nat`.
   The valid round of a `ValidPair`, the valid round `vr` of a proposal, the propose timer, the wait timer and each entry time are `Int`.
   The deadline `pcDeadline` of a precommit timer is a `Nat`, with the initial value 0, and `pc` tells if the timer is on.
   The value `-1` means none, and `OFF` is `-1`.
   `nil` is `none : Option V`, so `NilNotAValue` has no counterpart.
2. **There is no `Set` library.**
   `Set α := α → Prop`, with no Mathlib.
   The cardinality of a set of processes is `count` over the list `M.procs`, which has no duplicate (`Model.card`).
   `n > 5f` is the field `resilience`.
3. **Safety theorems are about reachable states.**
   A theorem has the form `Reachable M s → Inv M s`, and not `Spec => []Inv`.
   `refinementThm` has the form `Reachable M T s → Async.Reachable M s.toAsync`.
   Its step lemma is `refinementStep`.
4. **Some actions have more parameters.**
   An asynchronous action carries the set `E` and the value `w` as constructor parameters, which are the TLA+ existentials.
   In `onTimeoutPrecommitAt`, `w` is free when the test of L47 is false, and `effect` ignores it.
   The timed `tOnTimeoutPrecommit` requires `w = none` when the test of L47 is false.
   The timed `tQuorumAny` has no `E`, because the set is `PrecommitsOf (rcvd p) r`.
   The timed `tFaultyStep` has the parameter `c`, which is the correct process that receives the message.
5. **Some TLA+ helper lemmas are not ported.**
   Each invariant, and each lemma of the tree of `../tla/README.md`, has a Lean declaration.
   The other helper lemmas are combined or dropped.
   The lemmas of `FastTendermintProofs.tla` on message fields and on senders are dropped, because the types of `Msg` and `Model` give them.
   The per-action step lemmas of `StepFacts`, of `Step*` in `Base`, of `ClockStep*`, of `Frame*` and of `Work*` are cases inside one step lemma.
   `ValidBoundedStep` and `InitValidBounded` are inside `validBoundedThm`.
   `AmongEq`, `CanCommitInSubset` and `ValidMonotone` are dropped, because the Lean quorum predicates take the set as a parameter.
   The progress theorems of `NonZeno`, from `ProgressPropose` to `ProgressTick`, are one argument in `clockMoves`.
   The temporal lemmas `Box*`, `BoxFO*`, `Commute*` and `Stable*` are not ported, because a behavior is `Nat → State` and the proofs use the indices.
   `GoodRoundLeads`, `GoodRoundDecides`, `SomeDecides`, `CatchUpExists` and `KExists` have no counterpart.
   `ValueLeads` and `Propagates` are inside `anyLeads` and `decisionPropagates`.
6. **Some type invariants are dropped or different.**
   `SentSenders` and `PcTypeOK` are dropped, because the types give them.
   `LocalTypeOK` has only the field `-1 ≤ (valid q).round`, because the types give the other fields.
   `ValidHasQuorum` is stronger in Lean.
   It says that the valid value is `some v` with `SmallIn` of the valid round, and TLA+ allows any value of `ValueUniverse(sent)`.
   `Helpers` has 6 fields, and the TLA+ definition has 7 conjuncts.
   `TermInv` has no `SentSenders`.
7. **`RefinementInv` has no TLA+ counterpart.**
   Its four fields are `RcvdInSent`, `OwnSentRcvd`, `ProposeTimerExact` and `ScheduledQuorum`.
   They are fields of `TermInv`, and `PartialSync/Refinement.lean` proves them.
   TLA+ uses `TermInv` in the refinement.
   Lean has `refinementThm` before `termInvThm`, and `Termination/Base.lean` reuses the proofs of the four fields.
8. **Some theorems take the result of another theorem as a hypothesis.**
   `clockReaches` takes `hinv : ∀ i, TermInv ∧ ClockInv`.
   `enteredReach` takes `hcore : ∀ i, RCore` and `hclock`.
   `rBox`, `withinRoundBox`, `enteredEvAll` and `noFirstAt` in `Termination/WithinRound.lean` compose them.
   In TLA+, `RBox` is in `RoundProgress`, and `WithinRoundBox` is in `WithinRoundInv`.
   `clockInvThm` is in `NonZenoInv.lean`, and `roundInvThm` is in `RoundInv.lean`, as in TLA+.
   Both have the reachable-state form, and not `[](TermInv /\ ClockInv)`.
9. **Some measures have another form.**
   `Work` in `NonZenoStep.lean` is a `count` over a list of work items.
   The list has the tags `0` to `5`, and the propose timer has only the round `0`.
   `Undelivered` is the predicate `UndelP`, and not a set.
   `enteredReach` in `RoundProgress.lean` uses the clock and `RCore`, and not fairness.
10. **Two lemmas of the same idea have two forms.**
    `notProposed` in `PartialSync/Refinement.lean` takes `RefinementInv`, and it matches `RcvdProposed`.
    `notProposedOfTermInv` in `Termination/WithinRoundInv.lean` takes `TermInv`, and it matches `NotProposed`.
11. **Behaviors and fairness have another form.**
    A behavior is `σ : Nat → State`.
    `Spec σ` says that `σ 0` is initial, that each step is a `Next` step or a stutter, and that `Fairness` holds.
    `Fairness` has one weak fairness condition for each `Family`.
    A family is a group of actions with the same constructor and the same parameters, except the choices of the step.
    A family is enabled when one of its actions is enabled and changes the state (`FamEnabled`).
    The TLA+ `WF_tvars(A)` uses `ENABLED <<A>>_tvars` in the same way.
    A faulty step is in no family.
    `Termination` is a definition with the premise `TerminationConditions`.
12. **Examples replace the TLC coverage models.**
    `make coverage` makes sure that each action occurs in a run, and each step of a run is enabled.
    The runs correspond to these TLC models.
    `run1_decides` and the runs of the later layers correspond to the vacuity guards for decisions, for a proposal above round 0, and for round changes.
    The `faultyStep` runs correspond to `FastTendermintCovFaulty.cfg`.
    `runLate` in `Spec/Examples.lean`, `waitForValidStep` in `Async/Examples.lean` and `tWaitForValidStep` in `PartialSync/Examples.lean` correspond to `FastTendermintCovL41.cfg`.
    `termination_not_vacuous` corresponds to the vacuity guards of the timed models.
    `run1` in `Spec/Examples.lean` and `Async/Examples.lean` takes the branch of L49 in which `w` is `some v`.
    Thus these runs correspond to `FastTendermintCovL49.cfg` and `FastTendermintAsyncReachL49.cfg`.
    The examples have no invalid value, so `FastTendermintCovInvalid.cfg` has no counterpart.
    The exhaustive models, the controls, `...Gap.cfg`, `...Bound.cfg` and the probes have no counterpart, because Lean proves the properties.
13. **State functions are total.**
    A field such as `round : P → Nat` has a value for each process.
    TLA+ gives these variables a value for the correct processes only.
    Each invariant has the premise `M.Correct p`, and no action reads the variables of a faulty process.
14. **`Model` and `Timing` hold the assumptions.**
    `Model` has the fields `procs_nodup`, `mem_procs`, `faultBound`, `resilience` and `validNonEmpty`.
    `Timing` has the fields `deltaPos`, `t0ProposePos`, `t0PrecommitPos`, `tDeltaProposePos` and `tDeltaPrecommitPos`.
    `Msg` is an inductive type, so `Messages`, `Proposals`, `Precommits` and `ASSUME MessageFields` have no counterpart.
    `Msg.WellFormed` keeps the bound `-1 ≤ vr` of a proposal.
15. **`First` is a total function.**
    TLA+ uses `CHOOSE` over `EntryTimes(ea, r)`.
    Lean uses `Classical.choose` over `IsFirst`, and the value is `0` when no correct process entered the round.
    Each use of `First` has the premise `EnteredIn`.
