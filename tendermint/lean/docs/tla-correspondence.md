# Correspondence to the TLA+ specifications

This document maps the Lean chain onto the TLA+ specifications in
`external/formal-tendermint/tendermint/tla/` of this repository. Read this document with the TLA+ sources
open. `explain/agreement-proof.html` describes the proof route.

The Lean comments describe the Lean code only, and they do not name TLA+. This
document gives the TLA+ counterpart of each principal Lean declaration. The
helper modules `Prelude/Compat.lean`, `Prelude/Set.lean`, `Prelude/Update.lean`
and `Prelude/Weight.lean` hold only general definitions and lemmas, so they have
no section. The document also lists each deviation: a place where the Lean text says something that the TLA+ text
does not, or the other way round. The deviations have one number each, across
the full document. Check this list when you review the port.

`../README.md` gives the chain of layers, where `A <- B` reads "B refines A".
`PartialSync` is a port with timers and a clock.

In the tables, "no counterpart" means that the declaration or the TLA+
operator has no match on the other side. The line numbers are the lines of
Algorithm 1 of "The latest gossip on BFT consensus", which the TLA+ source also
cites.

Each layer uses the same translation. Each TLA+ action is one `Action`
constructor. Each TLA+ existential witness that the next state depends on is a
parameter of the constructor. The conjuncts of the action split between
`enabled`, the guard, and `effect`, the next state. The `UNCHANGED` conjunct
has no counterpart, because a field that `effect` does not write keeps its
value. `Reachable` replaces `Spec`, and a theorem `Reachable M s → Inv M s`
replaces `Spec => []Inv`.

## Sources

| TLA+ module | Lean modules |
|---|---|
| `TendermintVoting.tla` | `Core/Types.lean`, `Voting/Model.lean`, `Voting/Spec.lean` |
| `TendermintVotingProofs.tla` | `Voting/Invariants.lean`, `Voting/Agreement.lean` |
| `TendermintVotingMC.cfg` | `Voting/Examples.lean` |
| `TendermintOperational.tla` | `Operational/Spec.lean` |
| `TendermintOperationalRefinement.tla` | `Operational/Invariants.lean`, `Refinement/OperationalToVoting.lean` |
| `TendermintByzantine.tla` | `Core/Types.lean`, `Byzantine/Model.lean`, `Byzantine/Spec.lean` |
| `TendermintByzantineMC.cfg` | `Byzantine/Examples.lean` |
| `TendermintByzantineRefinement.tla` | `Refinement/ByzantineToOperational.lean` |
| `TendermintPartialSync.tla` | `PartialSync/`, and its clock-free operators in `Async/` |
| `TendermintPartialSyncRefinement.tla` | `Refinement/PartialSyncToAsync.lean`, `Refinement/PartialSyncAgreement.lean` |

Each TLA+ module of the table is a file in `external/formal-tendermint/tendermint/tla/`.

## Modules

| Lean module | Content |
|---|---|
| `Core/Types.lean` | `Step`, `VoteKind`, `LockState` and the message language, which every layer shares, and `Byzantine.proposalMsg` with a sender |
| `Voting/Model.lean` | The constants and the pool projections of the two abstract layers |
| `Voting/Spec.lean` | The Voting state, the 6 actions, reachability, the safety properties |
| `Voting/Invariants.lean` | The 7 invariants, bundled, with one corollary each |
| `Voting/Agreement.lean` | `polkaDescent` and Agreement |
| `Voting/Examples.lean` | One concrete instance and two runs |
| `Operational/Spec.lean` | The Operational state, the 11 actions, reachability, the safety properties |
| `Operational/Invariants.lean` | `VoteStepProgress` and the four guard lemmas |
| `Byzantine/Model.lean` | The constants, the assumptions, the pool projections, the quorum predicates |
| `Byzantine/Spec.lean` | The state, `Init`, the actions, `Next`, reachability, the safety properties |
| `Byzantine/Examples.lean` | One concrete instance and three runs |
| `Async/Model.lean` | `Weighting`, the weighted quorum families, the four quorum theorems |
| `Async/UnitWeights.lean` | The case of `3f+1` validators of weight 1 |
| `Async/Spec.lean` | The state with `rcvd`, the 13 actions, reachability, the safety properties |
| `Async/Invariants.lean` | `RcvdSubsetSent` and the monotonicity lemmas |
| `Async/Examples.lean` | One concrete instance and three runs |
| `PartialSync/Types.lean` | The timer kinds |
| `PartialSync/Model.lean` | The timing constants and their assumptions |
| `PartialSync/Spec.lean` | The state with timers and a clock, the 16 actions, reachability, the safety properties |
| `Prelude/Temporal.lean` | Leads-to, weak fairness and their rules, over behaviors `Nat → S` |
| `Termination/Spec.lean` | The families of actions, `Fairness`, `Spec`, the predicates and the main statements of the termination proof |
| `Termination/Composition.lean` | The two compositions and the three short proofs |
| `Termination/Base.lean` | The step facts of a behavior and the base invariants |
| `Termination/Propagation.lean` | `DecisionPropagates` |
| `Termination/Quiescence.lean` | The invariants that free a waiting validator, and the deadlock lemma |
| `Termination/Steps.lean` | The computation step of an honest validator that can compute |
| `Termination/Work.lean` | The sums over a list, and the measure `Work b` |
| `Termination/Clock.lean` | The clock reaches the deadline of a live honest timer |
| `Termination/RoundProgress.lean` | `ProgressBeyond` and `ClockUnbounded` |
| `Termination/Timed.lean` | The timed invariants: clock bounds, dated quorums, `CrossingBacked`, `PrecommitBacked` |
| `Termination/LockWindow.lean` | `LockWindowCore`, `LateLockDelivery` and the two lock window invariants |
| `Termination/CascadeInv.lean` | The global invariants of the cascade, `QuorumDecides` and the case split |
| `Termination/CascadeRegion.lean` | The round origin, `ProposalDated`, `NilPrevoteRefusedOrTimedOut` and the two latches of the region |
| `Termination/CascadeCore.lean` | The dates of the honest votes of a good round, and the joint induction of the clauses P, N and Q |
| `Termination/Cascade.lean` | The latches of Case B, `Lemma5OrBlockingLock`, `Lemma5OrPriorLock` and `RecurringResolution` |
| `Termination/CrossRound.lean` | Lemma 6: `ValidCatchUpInv` and `HighLockCatchUpInv` |
| `Termination/Dominator.lean` | `DominatorExists` |
| `Termination/Selection.lean` | The selection of good rounds, and `GoodRoundRecurrence` |
| `Termination/LockRetry.lean` | `LockRetryDecides` and `LockRetryTerminates` |
| `Termination/Theorem.lean` | `Lemma7Selection` and `partialSync_termination` |
| `Termination/Examples.lean` | A fair behavior that satisfies the hypotheses of `partialSync_termination` |
| `Refinement/OperationalToVoting.lean` | The refinement proof from `Operational` to `Voting` |
| `Refinement/ByzantineToOperational.lean` | The refinement proof from `Byzantine` to `Operational` |
| `Refinement/ByzantineAgreement.lean` | Agreement at the Byzantine layer |
| `Refinement/AsyncToByzantine.lean` | The refinement proof from `Async` to `Byzantine` |
| `Refinement/AsyncAgreement.lean` | Agreement at the Async layer |
| `Refinement/PartialSyncToAsync.lean` | The refinement proof from `PartialSync` to `Async` |
| `Refinement/PartialSyncAgreement.lean` | Agreement at the PartialSync layer, the end to end theorem of the chain |

## Core

### `Core/Types.lean`

Source: `TendermintVoting.tla`, sections "Types and operators" and "Message
types", and `TendermintByzantine.tla`, section "Types and operators".

| Lean | TLA+ | Note |
|------|------|------|
| `Nat`, for a round | `Rounds == Nat` | |
| `Option Nat`, with `none` for `-1` | `Rounds \cup {-1}` | Lean uses it for `Proposal.polRound` and for the round of a lock record. See deviation 1. |
| `none` of `Option Value` | `nil` | See deviation 2. |
| `Option Value` | `ValuesOrNil` | |
| no counterpart | `Range(a, b)` | `∃ vr ∈ prop.polRound, vr < r` states its one use. |
| `Step` | `Step` | |
| `VoteKind` | the two vote types of `PrevoteMsg` and `PrecommitMsg` | |
| `LockState` | `LockState == [value : ValuesOrNil, round : Rounds \cup {-1}]` | |
| `LockState.value` | `locked[p].value` | `none` is `nil`. |
| `LockState.round` | `locked[p].round` | `none` is `-1`. |
| `LockState.unset` | `[value \|-> nil, round \|-> -1]` | |
| `LockState.RoundLe` | `locked[p].round <= r` | An unset round is `-1`, which is below every `r`, so the predicate holds. |
| `LockState.RoundGe` | `locked[p].round >= r`, for `r >= 0` | An unset round is `-1`, so the predicate fails. |
| `LockState.RoundLt` | `valid[p].round < r` | An unset round is `-1`, which is below every `r`, so the predicate holds. |
| `LockState.instDecidableRoundLe` | no counterpart | It makes the prevote value of `OnProposalWithPOL` computable. |
| `Proposal` | `ProposalMsg` | The Lean structure adds an optional sender. |
| `Proposal.round` | `round` | |
| `Proposal.value` | `value` | |
| `Proposal.polRound` | `validRound` | `none` is `-1`. |
| `Vote` | `PrevoteMsg` and `PrecommitMsg` | The two TLA+ types differ in the field `type` only. Lean has the field `kind : VoteKind`. |
| `Vote.sender` | `sender` | |
| `Vote.round` | `round` | |
| `Vote.valueID` | `valueID` | `none` is `nil`. |
| `Message` | `Message == ProposalMsg \cup PrevoteMsg \cup PrecommitMsg` | The Lean types give the round bounds. |
| `Message.round` | `m.round` | TLA+ reads `m.round` on a proposal and on a vote. |
| `prevoteMsg` | `Prevote(p, r, v)` | |
| `precommitMsg` | `Precommit(p, r, v)` | |
| `Byzantine.proposalMsg` | `Proposal(p, r, v, vr)` of `TendermintByzantine` | The sender is the proposer `p`. |
| no counterpart | `TypeOK` | See deviation 3. |

* TLA+ has no proposal sender at the `Voting` and `Operational` layers. For
  this reason a proposal of these layers has `sender = none`.

### Deviations of every layer

1. **The sentinel `-1` is `none`.** A round that can be absent is an
   `Option Nat`: `polRound`, and the round of a lock record. This removes all
   sentinel arithmetic from the proofs. `prop.validRound \in Range(0,
   round[p])` becomes `∃ vr ∈ prop.polRound, vr < round`. `valid[p].round <
   round[p]` becomes `RoundLt`, which holds of the unset record. Every layer
   uses the same encoding, so no refinement proof converts rounds.
2. **`nil` is `none`.** TLA+ uses `CHOOSE v : v \notin Values`.
3. **`TypeOK` has no counterpart.** The Lean types give most of `TypeOK`. For
   example, `step \in [Honest -> Step]` and `decision \in [Honest ->
   ValuesOrNil]` are Lean types, and so are the round bounds and the structure
   of a message. Two facts remain. A lock or valid record sets its value
   exactly when it sets its round. Each message sender is a validator. TLA+
   `LockState` admits records that break the first fact, such as `[value |->
   v, round |-> -1]` and `[value |-> nil, round |-> 3]`, and so does the Lean
   structure. No invariant states the two facts, because no proof needs them.
   So `TypeOK` and its theorem `TypeOKInv` have no counterpart at any layer.
4. **`Spec` becomes `Reachable`.** There is no behavior type, no stuttering and
   no temporal operator. Safety needs none of them.

## Voting

`TendermintVoting.tla` and `TendermintOperational.tla` declare the same four
constants, the same two assumptions on `Quorum`, and the same pool
projections. One Lean copy serves both. The constants and the pool projections
are in namespace `TendermintLean.Abstract`, in `Voting/Model.lean`. The message
types are in `Core/Types.lean`, because every layer shares them.

### `Voting/Model.lean`

Source: `TendermintVoting.tla`, sections "Constants", "Assumptions on the
constants" and "Helper operators".

| Lean | TLA+ | Note |
|------|------|------|
| `Abstract.proposalMsg` | `Proposal(r, v, vr)` | The proposal has no sender. |
| `Model.validators` | `Validators` | |
| the type parameter `Value` | `Values` | |
| `Model.valid` | `Valid(_)` | `ASSUME ValidIsBoolean` needs no proof, because `valid` returns `Bool`. |
| `Model.quorum` | `Quorum` | |
| `Model.validatorsNonEmpty` | `ASSUME ValidatorsNonEmpty` | |
| `Model.validNonEmpty` | `ASSUME ValidNonEmpty` | |
| `Model.quorumSub` | `ASSUME QuorumType` | See deviation 5. |
| `Model.quorumIntersection` | `ASSUME QuorumIntersection` | |
| `sentProposals` | `SentProposals` | |
| `sentVotes` | `SentPrevotes`, `SentPrecommits` | One definition covers both vote kinds. |
| `ExistsProposal` | `ExistsProposal(v, r)` | |
| `proposalsAt` | `ProposalsAt(r)` | |
| `ExistsMessageAt` | `ExistsMessageAt(r)` | It is the guard of `SkipRound` in `TendermintOperational`. |
| `votesAt` | `PrevotesAt(v, r)`, `PrecommitsAt(v, r)` | One definition covers both vote kinds. |
| `voteSendersFor` | `PrevoteSendersFor(v, r)`, `PrecommitSendersFor(v, r)` | One definition covers both vote kinds. TLA+ writes the image `{ m.sender : m \in ... }`. |
| `NoPrevoteAtOrAboveRound` | `NoPrevoteAtOrAboveRound(p, r)` | |
| `NoHigherRoundPrevote` | `NoHigherRoundPrevote(p, r)` | |
| `NoPrecommitAtOrAboveRound` | `NoPrecommitAtOrAboveRound(p, r)` | |
| `ExistsPrevoteQuorum` | `ExistsPrevoteQuorum(v, r)` | |
| `ExistsPrecommitQuorum` | `ExistsPrecommitQuorum(v, r)` | |
| `sentVotes_union_prop` | `ProposeKeepsState` | The part on the two vote sets. |
| `ExistsPrevoteQuorum.mono` | `PrevoteQuorumMono` | |
| `ExistsPrecommitQuorum.mono` | the commit counterpart of `PrevoteQuorumMono` | |

* TLA+ substitutes `Validators <- Honest` inside an `INSTANCE`. Lean has no
  substitution operator, so the validator scope is the field
  `Model.validators`.

### `Voting/Spec.lean`

Source: `TendermintVoting.tla`, sections "State variables", "Initial state",
"Actions", "Next-state relation" and "Safety properties".

| Lean | TLA+ | Note |
|------|------|------|
| `State` | the variables `sent`, `locked` and `decision` | |
| `State.sent` | `sent` | |
| `State.locked` | `locked[p]` | |
| `State.decision` | `decision[p]` | `none` is `nil`. |
| no counterpart | `TypeOK` | See deviation 3. |
| `Init` | `Init` | |
| `State.broadcast` | `sent' = sent \cup {m}` | |
| `State.setLocked` | `locked' = [locked EXCEPT ![p] = l]` | |
| `State.setDecision` | `decision' = [decision EXCEPT ![p] = v]` | |
| `Action` | the 6 actions of `Next` | |
| `Action.propose` | `Propose(r)` | The action is leaderless: it has no agent. |
| `Action.prevoteNil` | `PrevoteNil(p, r)` | |
| `Action.prevoteValue` | `PrevoteValue(p, r)` | `v` is the prevoted value. |
| `Action.precommitNil` | `PrecommitNil(p, r)` | |
| `Action.precommitValue` | `PrecommitValue(p, r)` | `v` is the precommitted value. |
| `Action.decide` | `Decide(p)` | `v` is the decided value. |
| `legal` | `\E p \in Validators` of `Next` | `Propose` is outside that quantifier in `Next`, so it needs no validator. |
| `enabled` | the guards of the 6 actions | The guards are the TLA+ guards, word for word. |
| `effect` | the next state of each action | |
| `Next` | `Next` | |
| `Reachable` | `Spec == Init /\ [][Next]_vars` | A stuttering step keeps the state, so it adds no reachable state. |
| `Agreement` | `Agreement` | |
| `Validity` | `Validity` | |

* The existential `vr` of the proof of lock disjunct stays in the guard. It is
  not a parameter of the constructor.
* The three disjuncts of the `prevoteValue` guard are the TLA+ lock rule.

### `Voting/Invariants.lean`

Source: `TendermintVotingProofs.tla`.

TLA+ states each invariant as its own `Spec => []Inv` theorem, and each proof
does the same case analysis on the six actions again. Five of the eight TLA+
proofs also assume other invariants. Lean bundles seven of the invariants into
`structure Inv`. It proves `inv_init` and `inv_effect` once, and it gives one
corollary for each field. The eighth invariant, `TypeOK`, has no counterpart.
See deviation 3.

| Lean | TLA+ | Note |
|------|------|------|
| `sentGrows` | `SentGrows` | |
| `proposeKeepsState` | `ProposeKeepsState` | |
| `Inv` | seven of the eight invariants of `TendermintVotingProofs.tla` | |
| `inv_init` | the `Init` case of each invariant proof | |
| `inv_effect` | the `Next` case of each invariant proof | |
| `prevoteValue_justified` | the lock analysis of the `PrevoteValue` case | See deviation 9. |

| TLA+ invariant | TLA+ theorem | `Inv` field | Corollary |
|---|---|---|---|
| `TypeOK` | `TypeOKInv` | no counterpart | no counterpart |
| `DecisionImpliesPrecommitQuorum` | `DecisionImpliesPrecommitQuorumInv` | `decisionHasCommit` | `decisionHasCommit_of_reachable` |
| `PrecommitHasPrevoteQuorum` | `PrecommitHasPrevoteQuorumInv` | `precommitHasPolka` | `precommitHasPolka_of_reachable` |
| `LockedHasPrevoteQuorum` | `LockedHasPrevoteQuorumInv` | `lockedHasPolka` | `lockedHasPolka_of_reachable` |
| `VoteUniqueness` | `VoteUniquenessInv` | `voteUniqueness` | `voteUniqueness_of_reachable` |
| `PrecommitBelowLock` | `PrecommitBelowLockInv` | `precommitBelowLock` | `precommitBelowLock_of_reachable` |
| `LockedRoundHasPrecommitWitness` | `LockedRoundHasPrecommitWitnessInv` | `lockedHasWitness` | `lockedHasWitness_of_reachable` |
| `PrevoteAfterPrecommitJustification` | `PrevoteAfterPrecommitJustificationInv` | `prevoteJustified` | `prevoteJustified_of_reachable` |

* Each field of `Inv` ports one TLA+ invariant. The corollaries give one Lean
  theorem for each TLA+ theorem, so the translation stays a table.

### `Voting/Agreement.lean`

Source: `TendermintVotingProofs.tla`, the section after the eight invariants.

| Lean | TLA+ | Note |
|------|------|------|
| no counterpart | `NilNotInValues` | See deviation 6. |
| no counterpart | `NatSetMax` | See deviation 7. |
| `quorumsShareSender` | `QuorumsShareSender` | |
| `commitImpliesPolka` | `CommitImpliesPolka` | |
| `sameRoundPolkaAgreement` | `SameRoundPolkaAgreement` | |
| `polkaDescent` | `PolkaDescent`, `PolkaDescentInv` | |
| `precommitQuorumAgreement` | `PrecommitQuorumAgreement`, `PrecommitQuorumAgreementInv` | |
| `agreement` | `AgreementInv` | |
| no counterpart | `ValidityInv` | Lean does not port it. |

* The Lean proof of Agreement follows the TLA+ proof route.

### `Voting/Examples.lean`

Source: `TendermintVotingMC.cfg`.

The instance is the bounded model of `TendermintVotingMC.cfg`. It fixes four
validators (`Fin 4`), all honest, two application-valid values (`Fin 2`), and
`validators := Set.univ`. A quorum holds every validator except at most one,
which is the `2f+1 = 3` counterpart.

| Lean | TLA+ | Note |
|------|------|------|
| `V`, `Val`, `M` | the bounded model of `TendermintVotingMC.cfg` | |
| `quorum` | the quorums of `TendermintVotingMC.cfg` | |

| Run | Content | Actions it uses |
|---|---|---|
| `run1_decides` | One round, ends in a decision | `propose`, `prevoteValue`, `precommitValue`, `decide` |
| `run2_unlocks` | A validator locks at round 0, a polka for another value forms at round 1 without it, and it prevotes that value at round 2 | adds `prevoteNil`, `precommitNil`, and the proof of lock disjunct of `prevoteValue` |

* Together the runs use all 6 actions. TLC checks a TLA+ specification for a
  dead action. Lean has no such check, so the runs replace it.
* `Operational` has no runs. `Refinement/ByzantineToOperational.lean` gives it
  an equivalent check. If an `Operational` guard could not be satisfied, the
  case of the step lemma for that constructor would have no proof.

### Deviations of `Voting`

5. **`QuorumType` is a field, not a free assumption.** `Model.quorumSub` states
   `Q ⊆ validators` for every quorum.
6. **`NilNotInValues` has no counterpart.** TLA+ needs it because `nil` is a
   `CHOOSE`. In Lean `none` and `some v` are distinct constructors.
7. **`NatSetMax` is dropped.** `TendermintVotingProofs` declares it, and no
   later step cites it.
8. **The comment above `PrevoteAfterPrecommitJustification` is not ported.** It
   says that the upper bound is not strict. The definition writes
   `vr < pv.round`, and the module header calls the bound strict. Lean ports
   the definition.
9. **`prevoteValue_justified` drops one TLA+ hypothesis.** TLA+ assumes
   `pc.round < pv.round`. The guard `NoPrecommitAtOrAboveRound` already places
   every earlier precommit of the validator below the prevote round, so the
   proof does not need the hypothesis.

## Operational

### `Operational/Spec.lean`

Source: `TendermintOperational.tla`, sections "State variables", "Initial
state", "Actions", "Next-state relation" and "Safety properties".

| Lean | TLA+ | Note |
|------|------|------|
| `State.sent` | `sent` | |
| `State.locked` | `locked[p]` | |
| `State.decision` | `decision[p]` | `none` is `nil`. |
| `State.round` | `round[p]` | |
| `State.step` | `step[p]` | |
| `State.valid` | `valid[p]` | |
| no counterpart | `TypeOK` | See deviation 3. |
| `Init` | `Init` | |
| `voteForFresh` | `voteValueID` of `OnProposalNoPOL` | |
| `voteForPOL` | `voteValueID` of `OnProposalWithPOL` | |
| `Action` | the 11 actions of `Next` | |
| `Action.propose` | `Propose` | |
| `Action.prevoteNil` | `PrevoteNil(p)` | |
| `Action.onProposalNoPOL` | `OnProposalNoPOL(p)` | |
| `Action.onProposalWithPOL` | `OnProposalWithPOL(p)` | |
| `Action.onPrevoteQuorumValueFirstTime` | `OnPrevoteQuorumValueFirstTime(p)` | |
| `Action.onPrevoteQuorumValueLateUpdate` | `OnPrevoteQuorumValueLateUpdate(p)` | |
| `Action.onPrevoteQuorumNil` | `OnPrevoteQuorumNil(p)` | |
| `Action.precommitNil` | `PrecommitNil(p)` | |
| `Action.onPrecommitQuorumValue` | `OnPrecommitQuorumValue(p)` | See deviation 14. |
| `Action.advanceRound` | `AdvanceRound(p)` | |
| `Action.skipRound` | `SkipRound(p)` | `r` is the target round. |
| `legal` | `\E p \in Validators` of `Next` | |
| `enabled` | the guards of the 11 actions | The guards are the same, with the two changes of deviation 1. |
| `effect` | the next-state conjuncts of the 11 actions | See deviation 10. |
| `Next` | `Next` | |
| `Reachable` | the reachable states of `Spec == Init /\ [][Next]_vars` | |
| `Agreement` | `Agreement` | |
| `Validity` | `Validity` | |

* The TLA+ source also cites the pseudo-code lines of Algorithm 1 that the Lean
  comments give.
* TLA+ computes `voteValueID` inside each of the two proposal actions. Lean
  makes each rule a definition of its own.
* `voteForFresh_eq_some` and `voteForPOL_eq_some` give the conditions of lines
  23 and 29, as the TLA+ actions write them.
* `Propose` is outside the quantifier `\E p \in Validators` of TLA+ `Next`. So
  `legal` asks for no validator for `propose`.

### `Operational/Invariants.lean`

Source: `TendermintOperationalRefinement.tla`.

`VoteStepProgress` has no single TLA+ name. It is the round and step
discipline that the TLA+ refinement proof uses case by case. It gives the four
`Voting` guards of the table.

| Lean | TLA+ | Note |
|------|------|------|
| `VoteStepProgress` | no counterpart | It is the round and step discipline. |
| `voteStepProgress_init` | no counterpart | `Init` establishes the discipline. |
| `noPrevoteAtOrAboveRound_inPropose` | `NoPrevoteAtOrAboveRound(p, round[p])`, in step propose | |
| `noPrecommitAtOrAboveRound_inPropose` | `NoPrecommitAtOrAboveRound(p, round[p])`, in step propose | |
| `noPrecommitAtOrAboveRound_inPrevote` | `NoPrecommitAtOrAboveRound(p, round[p])`, in step prevote | |
| `noHigherRoundPrevote` | `NoHigherRoundPrevote(p, round[p])` | |

* The TLA+ refinement proof cites `NoHigherRoundPrevote` in the step prevote
  cases only. The Lean lemma holds in every step.

### Deviations of `Operational`

10. **`Operational.effect` reads the proof of lock round as
    `polRound.getD 0`.** The guard of `onProposalWithPOL` forces
    `polRound = some vr`, so `effect` never reads the default. A total
    function needs one.

## Byzantine

### `Byzantine/Model.lean`

Source: `TendermintByzantine.tla`, sections "Constants", "Assumptions on the
constants" and "Helper operators".

| Lean | TLA+ | Note |
|------|------|------|
| the type parameter `Validator` | `Validators` | |
| the type parameter `Value` | `Values` | |
| `Context` | the constants that an implementation also needs | |
| `Context.valid` | `Valid(_)` | `ASSUME ValidIsBoolean` needs no proof, because `valid` returns `Bool`. |
| `Context.proposer` | `Proposer` | See deviation 13. |
| no counterpart | `ASSUME ProposerType` | It needs no proof, because `proposer` is a total function. |
| `Context.validNonEmpty` | `ASSUME ValidNonEmpty` | |
| no counterpart | `ASSUME ValidatorsNonEmpty` | Lean drops it, because `FaultModel.honestNonEmpty` implies it. |
| `FaultModel` | the constants `Faulty`, `ByzQuorum` and `WeakQuorum`, with their assumptions | `ASSUME FaultyType`, `ByzQuorumType` and `WeakQuorumType` need no proof, because the field types state them. |
| `FaultModel.faulty` | `Faulty` | |
| `FaultModel.byzQuorum` | `ByzQuorum` | |
| `FaultModel.weakQuorum` | `WeakQuorum` | |
| `FaultModel.honestNonEmpty` | `ASSUME HonestNonEmpty` | |
| `FaultModel.byzQuorumIntersection` | `ASSUME ByzQuorumIntersection` | |
| `FaultModel.weakQuorumHasHonest` | `ASSUME WeakQuorumHasHonest` | `SkipRound` uses it. |
| `FaultModel.Honest` | `Honest == Validators \ Faulty` | |
| `sentProposals` | `SentProposals` | |
| `sentVotes` | `SentPrevotes` and `SentPrecommits` | One definition covers both vote kinds. |
| `sentVotesNonNilValue` | `SentPrevotesNonNilValue` and `SentPrecommitsNonNilValue` | One definition covers both vote kinds. |
| `proposalsAt` | `ProposalsAt(r)` | |
| `proposalsFromProposerAt` | `ProposalsFromProposerAt(r)` | |
| `votesAt` | `PrevotesAt(v, r)` and `PrecommitsAt(v, r)` | One definition covers both vote kinds. |
| `voteSendersFor` | `PrevoteSendersFor(v, r)` and `PrecommitSendersFor(v, r)` | TLA+ writes the image `{ m.sender : m \in ... }`. |
| `proposalSendersAt` | `SendersOfTypeAtRound("Proposal", r)` | |
| `voteSendersAt` | `SendersOfTypeAtRound(t, r)` for the two vote kinds | |
| `sendersOfAnyMessageAt` | `SendersOfAnyMessageAt(r)` | |
| `ExistsPrevoteQuorum` | `ExistsPrevoteQuorum(v, r)` | |
| `ExistsPrecommitQuorum` | `ExistsPrecommitQuorum(v, r)` | |
| `ExistsAnyPrevoteQuorum` | `ExistsAnyPrevoteQuorum(r)` | |
| `ExistsAnyPrecommitQuorum` | `ExistsAnyPrecommitQuorum(r)` | |
| `ExistsWeakQuorumAt` | the weak quorum guard of `SkipRound` | |
| `getValue` | `getValue == {v \in Values : Valid(v)}` | |

* The split between `Context` and `FaultModel` is deliberate. `Context` holds
  what an implementation must supply. `FaultModel` holds the adversary and the
  quorum axioms, and no executable code may depend on them.

### `Byzantine/Spec.lean`

Source: `TendermintByzantine.tla`, sections "State variables", "Initial state",
"Honest actions", "Faulty action", "Next-state relation" and "Safety
properties". The TLA+ source cites the same pseudo-code lines of Algorithm 1.

| Lean | TLA+ | Note |
|------|------|------|
| `LocalState` | the variables `round`, `step`, `locked`, `valid` and `decision` at one index | See deviation 12. |
| `LocalState.round` | `round[p]` | |
| `LocalState.step` | `step[p]` | |
| `LocalState.locked` | `locked[p]` | |
| `LocalState.valid` | `valid[p]` | |
| `LocalState.decision` | `decision[p]` | `none` is `nil`. |
| `State` | the state variables | |
| `State.sent` | `sent` | |
| no counterpart | `vars` | The Lean state is one record. |
| no counterpart | `TypeOK` | See deviation 3. |
| `Init` | `Init` | |
| `State.broadcast` | `sent' = sent \cup {m}` | |
| `State.setStep` | `step' = [step EXCEPT ![p] = st]` | |
| `Action` | the 12 actions of `Next` | The first 11 are the `TendermintOperational` actions unchanged. |
| `Action.propose` | `Propose(p)`, lines 14 to 19 | |
| `Action.prevoteNil` | `PrevoteNil(p)`, lines 57 to 60 | |
| `Action.onProposalNoPOL` | `OnProposalNoPOL(p)`, lines 22 to 27 | |
| `Action.onProposalWithPOL` | `OnProposalWithPOL(p)`, lines 28 to 33 | |
| `Action.onPrevoteQuorumValueFirstTime` | `OnPrevoteQuorumValueFirstTime(p)`, lines 36 to 43 | |
| `Action.onPrevoteQuorumValueLateUpdate` | `OnPrevoteQuorumValueLateUpdate(p)`, lines 36 to 43 | |
| `Action.onPrevoteQuorumNil` | `OnPrevoteQuorumNil(p)`, lines 44 to 46 | |
| `Action.precommitNil` | `PrecommitNil(p)`, lines 61 to 64 | |
| `Action.onPrecommitQuorumValue` | `OnPrecommitQuorumValue(p)`, lines 49 to 54 | See deviation 14. |
| `Action.advanceRound` | `AdvanceRound(p)`, lines 65 to 67 | |
| `Action.skipRound` | `SkipRound(p)`, lines 55 to 56 | `r` is the target round. |
| `Action.faultyStep` | `FaultyStep(p)` | `m` is the injected message. See deviation 11. |
| `legal` | the split of `Next` into `\E p \in Honest` for the 11 honest actions and `\E p \in Faulty` for `FaultyStep` | |
| `voteForFresh` | `voteValueID` of `OnProposalNoPOL` | The TLA+ guard is `Valid(v) /\ (locked[p].round = -1 \/ locked[p].value = v)`. See deviation 16. |
| `voteForPOL` | `voteValueID` of `OnProposalWithPOL` | The TLA+ guard is `Valid(v) /\ (locked[p].round <= vr \/ locked[p].value = v)`. `RoundLe` holds of an unset lock, as `-1 <= vr` does. |
| `enabled` | the guards of the 12 actions | The guards are the TLA+ guards, except for the two conditions of deviation 1. |
| `effect` | the next-state conjuncts of the 12 actions | |
| `Next` | `Next` | |
| `Reachable` | the reachable states of `Spec == Init /\ [][Next]_vars` | |
| `Agreement` | `Agreement` | |
| `Validity` | `Validity` | |
| `SafetyGoals` | `Agreement` and `Validity` | The TLA+ module proves neither of them. It derives both by refinement onto `TendermintOperational`. |

* The action parameters are the proposed value of `Propose`, the proposal of
  the four proposal actions, the target round of `SkipRound` and the injected
  message of `FaultyStep`.
* TLA+ computes `voteValueID` inside the two proposal actions. Lean computes it
  with `voteForFresh` and `voteForPOL`.

### `Byzantine/Examples.lean`

Source: `TendermintByzantineMC.cfg`.

The instance is the bounded model of `TendermintByzantineMC.cfg`. It fixes four
validators (`Fin 4`), one faulty validator (validator 3), and two
application-valid values (`Fin 2`). A Byzantine quorum holds every validator
except at most one, which is the `2f+1 = 3` counterpart. A weak quorum holds at
least two validators, the `f+1 = 2` counterpart. The designated proposer of
round 0 is honest. The designated proposer of every later round is the faulty
validator.

| Lean | TLA+ | Note |
|------|------|------|
| `V`, `Val`, `instContext` and `F` | the bounded model of `TendermintByzantineMC.cfg` | |
| `instContext.proposer` | a function that `ASSUME ProposerType` allows, of type `Rounds -> Validators` | |
| `voteForPOL_unlocked` | the unset lock round `-1`, which is below every `vr` | |

| Run | Content | Actions it uses |
|---|---|---|
| `run1_decides` | One round, all honest, ends in a decision | `propose`, `onProposalNoPOL`, `onPrevoteQuorumValueFirstTime`, `onPrecommitQuorumValue` |
| `run2_decides` | The faulty proposer of round 1 injects a proposal with a round 0 proof of lock; both quorums hold a faulty sender | adds `faultyStep`, `advanceRound`, `onProposalWithPOL`, `prevoteNil`, `precommitNil`, `onPrevoteQuorumValueLateUpdate` |
| `run3_skips` | A nil polka, then a round skip | adds `onPrevoteQuorumNil`, `skipRound` |

* Together the runs use all 12 actions. `make check` greps for the 12
  constructor names. The grep finds a deleted run step, but it proves nothing
  by itself.
* TLC checks a TLA+ specification for a dead action. Lean has no such check, so
  the runs replace it. A reviewer can compare the reading of the guards in the
  runs with the TLA+ source.

### Deviations of `Byzantine`

11. **`faultyStep` states no type guard.** TLA+ restricts the injected message
    to the set `Message`, which forces `round \in Nat` and
    `validRound \in Nat \cup {-1}`. The Lean types give both bounds.
12. **State is total on `Validator`.** TLA+ gives the five state functions the
    domain `Honest`. Lean replaces them with one `LocalState` record for each
    validator, and `State.locals` is total on `Validator`. A faulty validator
    has an entry, it keeps its initial value for ever, and no action and no
    property reads it.
13. **`proposer` has type `Nat → Validator`.** This is the TLA+ type
    `[Nat -> Validators]`.
14. **`onPrecommitQuorumValue` takes only `prop`.** The TLA+ round `r` is
    `prop.round`. The TLA+ filter `p.round = r` then holds by construction, so
    the guard reads "`prop` is in the pool, and its sender is the designated
    proposer of `prop.round`".
15. **`DecidableEq` is an instance binder, not a `Context` field.** A class
    field of class type gives a semireducible instance, which Lean warns about.
16. **`voteForFresh` and `voteForPOL` take `valid` as an argument.** Their
    signatures mention `Validator` nowhere else, so Lean could not resolve a
    `Context` instance.

## Async

The `Async` layer ports no TLA+ module of its own. It is `TendermintByzantine`
with the received pool and the delivery action of `TendermintPartialSync`, and
without the clock.

### `Async/Model.lean`

Source: no module of its own. The weighted quorum family replaces the
cardinality constants and assumptions of `TendermintByzantine.tla`, sections
"Constants" and "Assumptions on the constants".

| Lean | TLA+ | Note |
|------|------|------|
| `Weighting.faultBound` | `n = 3f+1` with `\|Faulty\| <= f` | It is the weighted form, which is more general than the cardinality form. |
| `Weighting.byzQuorum` | `ByzQuorum` | A quorum holds more than two thirds of the total weight. |
| `Weighting.weakQuorum` | `WeakQuorum` | A weak quorum holds more than one third of the total weight. |
| `Weighting.Honest` | `Honest == Validators \ Faulty` | |
| `Weighting.byzQuorumIntersection` | `ASSUME ByzQuorumIntersection` | It is a theorem, not an assumption. |
| `Weighting.weakQuorumHasHonest` | `ASSUME WeakQuorumHasHonest` | It is a theorem. |
| `Weighting.quorumAvailable` | `ASSUME QuorumAvailable` | It is a theorem, and not a field of `FaultModel`. |
| `Weighting.honestNonEmpty` | `ASSUME HonestNonEmpty` | It is a theorem. |

* The weighted quorum family discharges all three proof fields of
  `Byzantine.FaultModel`.
* `Weighting.byzQuorum` unfolds to `2 * total < 3 * weight`, and
  `Weighting.weakQuorum` unfolds to `total < 3 * weight`. The TLA+ counts
  validators. Deviation 24 records this.

### `Async/UnitWeights.lean`

Source: the quorum definitions of `TendermintPartialSync.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `unitWeights` | no counterpart | Each validator of the list has weight 1. |
| `countIn` | `Cardinality` | `countIn vs Q` counts the entries of `vs` that are in `Q`. |
| `Weighting.byzQuorum_iff_unit` | `ByzQuorum` | With `3f+1` distinct validators of weight 1, a set of these validators is in `byzQuorum` if and only if it is in `ByzQuorum`. |
| `Weighting.weakQuorum_iff_unit` | `WeakQuorum` | With `3f+1` distinct validators of weight 1, a set of these validators is in `weakQuorum` if and only if it is in `WeakQuorum`. |
| `faultBound_unitWeights_iff` | `ASSUME ValidatorsCardinality`, `ASSUME FaultyCardinality` | With `3f+1` validators of weight 1, the fault bound allows at most `f` faulty validators. |
| `map_fst_unitWeights` | no counterpart | |
| `Weighting.ofUnit` | the constants `Validators`, `Faulty` and `f` | It makes a `Weighting` from `3f+1` distinct validators and at most `f` faulty ones. |
| `unitProbe` | no counterpart | One model of the hypotheses, with `f = 1` |

### `Async/Spec.lean`

Source: `TendermintPartialSync.tla`, the clock-free operators. The TLA+ source
cites the same pseudo-code lines of Algorithm 1 as the Lean comments.

| Lean | TLA+ | Note |
|------|------|------|
| `State.sent` | `sent` | |
| `State.rcvd` | `rcvd` | |
| `Init` | `Init` | |
| `State.broadcast` | `sent' = sent \cup {m}` | |
| `State.setStep` | `step' = [step EXCEPT ![p] = st]` | |
| `State.deliverTo` | `rcvd' = [rcvd EXCEPT ![p] = rcvd[p] \cup ms]` | |
| `Action.propose` | `Propose(p)` | |
| `Action.prevoteNil` | `PrevoteNil(p)` | |
| `Action.onProposalNoPOL` | `OnProposalNoPOL(p)` | |
| `Action.onProposalWithPOL` | `OnProposalWithPOL(p)` | |
| `Action.onPrevoteQuorumValueFirstTime` | `OnPrevoteQuorumValueFirstTime(p)` | |
| `Action.onPrevoteQuorumValueLateUpdate` | `OnPrevoteQuorumValueLateUpdate(p)` | |
| `Action.onPrevoteQuorumNil` | `OnPrevoteQuorumNil(p)` | |
| `Action.precommitNil` | `PrecommitNil(p)` | |
| `Action.onPrecommitQuorumValue` | `OnPrecommitQuorumValue(p)` | |
| `Action.advanceRound` | `AdvanceRound(p)` | |
| `Action.skipRound` | `SkipRound(p)` | `r` is the target round. |
| `Action.faultyStep` | `FaultyStep(p)` | `m` is the injected message. |
| `Action.deliver` | `Deliver(p)`, batched | `ms` is the delivered set. |
| `legal` | the split of `Next` into `\E p \in Honest` and `\E p \in Faulty` | `\E p \in Honest` covers the 12 actions other than `FaultyStep`. |
| `enabled` | the guards of the 13 actions | The two conditions of deviation 1 change shape, as in `Byzantine.enabled`. |
| `Next` | `Next` | |
| `Reachable` | the reachable states of `Spec == Init /\ [][Next]_vars` | |
| `Agreement` | `Agreement` | |
| `Validity` | `Validity` | |
| `SafetyGoals` | `Agreement` and `Validity` | `TendermintPartialSync.tla` proves neither of the two properties. `TendermintPartialSyncRefinement.tla` derives both by refinement onto `TendermintByzantine`. |

* The action parameters are the proposed value of `Propose`, the proposal of
  the four proposal actions, the target round of `SkipRound`, the injected
  message of `FaultyStep`, and the delivered set of `Deliver`.

### `Async/Invariants.lean`

| Lean | TLA+ | Note |
|------|------|------|
| `rcvdSubsetSent_init` | `Init` establishes the subset invariant | |
| no counterpart | `TypeOK` | See deviation 3. |

* `RcvdSubsetSent` bounds `rcvd` by `sent`, so the `rcvd` part of `TypeOK`
  needs no clause of its own.

### `Async/Examples.lean`

* The three runs are `run1_decides`, `run2_late_update` and `run3_skips`.
  Together they use all 13 actions.
* TLC checks a TLA+ specification for a dead action. Lean has no such check,
  so the runs replace it.

### Deviations of `Async`

23. **The layer `Async` has no TLA+ module.** The TLA+ chain has four layers,
    and `TendermintPartialSync` refines `TendermintByzantine` directly. The
    Lean chain has five layers. `Async` is `PartialSync` without `now`,
    `timer`, `sentTime`, `enteredAt` and `decidedRound`. It has no `tick` and
    no action that schedules a timeout. Deviation 22 describes the two
    refinement proofs.
24. **The quorums are by voting power.** The paper gives each validator a
    voting power, and it assumes `n > 3f` for the total voting power `n`. The
    TLA+ uses the case of `3f+1` validators with one vote each, and it counts
    validators with `Cardinality`. `Weighting` uses weights, with the bound
    `3 * faulty weight < total weight`. `Async/UnitWeights.lean` proves that,
    with `3f+1` distinct validators of weight 1, the two models have the same
    quorums of these validators. `Weighting.ofUnit` makes a `Weighting` from
    the TLA+ constants.

## PartialSync

### `PartialSync/Types.lean`

Source: `TendermintPartialSync.tla`, the `TimerType` definition in section
"Types and operators".

| Lean | TLA+ | Note |
|------|------|------|
| `TimerKind` | `TimerType == {"propose", "prevote", "precommit"}` | |

### `PartialSync/Model.lean`

Source: `TendermintPartialSync.tla`, sections "Constants" and "Assumptions on
the constants". This module holds the clock-free constants of that module.

| Lean | TLA+ | Note |
|------|------|------|
| `Timing` | the six timing constants | |
| `Timing.deltaPos` | `ASSUME DeltaType == Delta \in Nat /\ Delta > 0` | |
| `Timing.gst` | `GST` | It has no positivity assumption, as in the TLA+ source. |
| `Timing.propose` | `TimeoutPropose(r) == T0Propose + r * TDelta` | |
| `Timing.prevote` | `TimeoutPrevote(r) == T0Prevote + r * TDelta` | |
| `Timing.precommit` | `TimeoutPrecommit(r) == T0Precommit + r * TDelta` | |

* The termination proof of the TLA+ source uses `Delta > 0` in one lemma only:
  a message that is sent at `now` has a delivery deadline later than `now`.
  `now_lt_deliveryDeadline_of_sent_now` states this fact in Lean.
* The TLA+ source has no assumption on the timeout constants other than
  positivity. Thus `Timing` has no timeout margins.

### `PartialSync/Spec.lean`

Source: `TendermintPartialSync.tla`, sections "State variables", "Initial
state", "Helper operators", "Honest actions", "Faulty action", "Network",
"Time", "Next-state relation" and "Safety properties".

| Lean | TLA+ | Note |
|------|------|------|
| `State.sentTime` | `sentTime` | |
| `State.enteredAt` | `enteredAt` | Lean defines it for each validator, not only for each honest validator. `none` stands for `OFF`. |
| `State.decidedRound` | `decidedRound` | Lean defines it for each validator. `none` stands for `OFF`. |
| `sent` | `sent == { m \in Message : sentTime[m] # OFF }` | It is a derived operator, not a variable. |
| `available` | `Available(p) == { m \in sent : m \notin rcvd[p] /\ now >= sentTime[m] }` | |
| `Init` | `Init` | |
| `State.setTimer` | `[timer EXCEPT ![p][k] = v]` | |
| `State.setEnteredAt` | `[enteredAt EXCEPT ![p][r] = now]` | |
| `State.setDecidedRound` | `[decidedRound EXCEPT ![p] = r]` | |
| `State.broadcast` | `Broadcast(p, m)` | It records the activation time, and delivers `m` to `p`. |
| `State.receiveAvailable` | `rcvd' = [rcvd EXCEPT ![p] = @ \cup Available(p)]` | It is the effect of `Deliver`. |
| `resetTimers` | `ResetTimersFor(p, r)` | |
| `Action.propose` | `Propose(p)` | |
| `Action.onTimeoutPropose` | `OnTimeoutPropose(p)` | |
| `Action.onProposalNoPOL` | `OnProposalNoPOL(p)` | |
| `Action.onProposalWithPOL` | `OnProposalWithPOL(p)` | |
| `Action.scheduleTimeoutPrevote` | `ScheduleTimeoutPrevote(p)` | |
| `Action.onPrevoteQuorumValueFirstTime` | `OnPrevoteQuorumValueFirstTime(p)` | |
| `Action.onPrevoteQuorumValueLateUpdate` | `OnPrevoteQuorumValueLateUpdate(p)` | |
| `Action.onPrevoteQuorumNil` | `OnPrevoteQuorumNil(p)` | |
| `Action.onTimeoutPrevote` | `OnTimeoutPrevote(p)` | |
| `Action.scheduleTimeoutPrecommit` | `ScheduleTimeoutPrecommit(p)` | |
| `Action.onPrecommitQuorumValue` | `OnPrecommitQuorumValue(p)` | |
| `Action.onTimeoutPrecommit` | `OnTimeoutPrecommit(p)` | |
| `Action.skipRound` | `SkipRound(p, r)` | |
| `Action.deliver` | `Deliver(p)` | |
| `Action.faultyStep` | `FaultyStep(p)` | `m` is the injected message, and `c` is the first correct receiver. |
| `Action.tick` | `Tick` | |
| `Action.isComputation` | `HonestStep(p)`, the 13 disjuncts | |
| `legal` | `\E p \in Honest` for the 15 non-faulty actions, `\E p \in Faulty` for `faultyStep` | |
| `pendingDeliveries` | `PendingDeliveries == { pm \in Honest \X sent : pm[2] \notin rcvd[pm[1]] }` | |
| `deliveryDeadline` | `DeliveryDeadline(m) == (IF sentTime[m] >= GST THEN sentTime[m] ELSE GST) + Delta` | Lean applies it only to `m \in sent`, where `sentTime[m]` is defined. |
| `now_lt_deliveryDeadline_of_sent_now` | no counterpart | The lemma `EmptyFrontierDeadlineOk` of the termination proof uses the same fact. |
| `timerLive` | `TimerLive(p, k)` | |
| `tickUseful` | `TickUseful` | |
| `canComputeTranscribed` | `CanCompute(p)`, copied disjunct by disjunct | |
| `canCompute` | `CanCompute(p)`, derived from `enabled` | |
| `effect_onTimeoutPrecommit_enteredAt` | no counterpart | It states the `enteredAt'` conjunct of `OnTimeoutPrecommit(p)`. |
| `effect_skipRound_enteredAt` | no counterpart | It states the `enteredAt'` conjunct of `SkipRound(p, r)`. |
| `effect_onPrecommitQuorumValue_decidedRound` | no counterpart | It states the `decidedRound'` conjunct of `OnPrecommitQuorumValue(p)`. |
| `enabled_history_independent` | no counterpart | |
| `Next` | `Next` | |
| `Reachable` | the reachable states of `Spec == Init /\ [][Next]_vars` | Lean drops `Fairness`. |
| `Agreement` | `Agreement` | |
| `Validity` | `Validity` | |

* The TLA+ history variables `enteredAt` and `decidedRound` are the fields
  `State.enteredAt` and `State.decidedRound`. `enabled_history_independent`
  shows that no guard reads them.
* The duplicate check of `propose` and the guard of `tick` read the global
  `sent`, as the TLA+ source does.
* `canCompute_iff` makes sure that each guard in `enabled` agrees with the
  disjunct that `canComputeTranscribed` copies from the TLA+ `CanCompute` text.

### Reasons for the form of `PartialSync`

* **The message language of `Byzantine`.** `TendermintPartialSync.tla` says
  that its types and operators are identical to `TendermintByzantine.tla`.
  Thus `PartialSync` uses the message types of `Core/Types.lean` and
  `Byzantine.LocalState`. The refinement mapping `PartialSyncToAsync.proj`
  then keeps `locals` unchanged. A new message language would need a message
  map in the refinement mapping.
* **No `R*` helpers.** The helpers of `TendermintByzantine.tla`, for example
  `PrevoteSendersFor(v, r)`, read the variable `sent`. Thus
  `TendermintPartialSync.tla` adds 12 `R*` helpers that read `rcvd[p]`, for
  example `RPrevoteSendersFor(p, v, r)`. The helpers of `Byzantine/Model.lean`
  take the pool as an argument. Thus a guard applies the same helper to
  `s.rcvd p`, for example `ExistsPrevoteQuorum F (s.rcvd p) v r`. The
  monotonicity lemmas of `Async/Invariants.lean`, for example
  `sentProposals_mono`, replace the `Mono*` lemmas of
  `TendermintPartialSyncRefinement.tla`.
* **The guard of `tick` copies the TLA+ text.** `tick` needs that no honest
  validator has an enabled computation step. The TLA+ `CanCompute(p)` writes
  this as 13 disjuncts, one for each computation action.
  `canComputeTranscribed` copies them, and the guard of `tick` uses it.
  `canCompute` derives the same predicate from `enabled` in one line, and
  `canCompute_iff` proves that the two predicates are equal. No agreement
  proof reads the guard of `tick`, because `tick` maps to a stuttering step.
  Thus `canCompute_iff` is the check that the copy agrees with the guards in
  `enabled`. The termination proof uses `canCompute_iff` to read the guard of
  `tick` as `canCompute`.
* **The history fields.** `enteredAt` and `decidedRound` record the time when
  a validator enters each round, and the round of the proposal of each
  decision. The termination proof reads them, for example in
  `Termination/Timed.lean`. No guard reads them
  (`enabled_history_independent`), so `PartialSyncToAsync.proj` drops them.

### Deviations of `PartialSync`

25. **The `R*` helper family is not ported.** The `Byzantine` pool helpers are
    applied to `rcvd p` instead of `RProposals(p)`, `RPrevotes(p)` and the
    other `R*` operators.
26. **`CanCompute` is derived from `enabled`.** The TLA+ disjunction is ported
    as a second definition, `canComputeTranscribed`, and `canCompute_iff`
    proves that the two are equal.
27. **The three quorum `ASSUME`s are theorems.** `Weighting` proves
    `ByzQuorumIntersection`, `WeakQuorumHasHonest` and `QuorumAvailable` from
    the weights.
28. **`faultyStep` takes the receiving validator as a parameter.** The TLA+
    action quantifies over it.
29. **The timeout functions take a `Nat` round and give a `Nat` deadline.**
    These are the TLA+ types. A timer that is `OFF` in the TLA+ is `none`.
30. **`deliver` is batched, as in the TLA+.** One step delivers each message
    that is available to the validator.

## Termination

The deviations of the termination proof are 31 to 35, at the end of this
section.

### `Prelude/Temporal.lean`

Source: the temporal operators of TLA+, the rule `WF1`, and the rules that
the `PTL` backend of `TLAPS` checks.

| Lean | TLA+ | Note |
|------|------|------|
| `LeadsTo σ P Q` | `P ~> Q` | |
| `InfOften σ P` | `[]<>P` | |
| `EventuallyAlways σ P` | `<>[]P` | |
| `WeakFair σ En A` | `WF_vars(A)` | `En` is `ENABLED <<A>>_vars`, and `A` is `<<A>>_vars`. |
| `LeadsTo.refl`, `LeadsTo.trans`, `LeadsTo.mono`, `LeadsTo.or` | the leads-to rules of `PTL` | |
| `LeadsTo.wf1` | the rule `WF1` | |
| `LeadsTo.measure` | no counterpart | The TLA+ proof writes each measure argument in place, with `NatInduction`. |
| `LeadsTo.eventually`, `InfOften.exists`, `InfOften.leadsTo`, `EventuallyAlways.and`, `eventuallyAlways_not_of_not_infOften`, `not_infOften_of_eventuallyAlways_not` | `PTL` | |

* At the start of a behavior, `<>P` is `∃ i, P (σ i)`, and `[]P` is
  `∀ i, P (σ i)`.

### `Termination/Spec.lean`

Source: `TendermintPartialSync.tla`, sections "Fairness" and
"Termination", and the definitions of the termination modules
`TendermintPartialSyncTermination*.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `Family` | the 15 actions under `WF_vars` in `Fairness` | `skipRound p r` is one family for each round, as `\A r \in Rounds : WF_vars(SkipRound(p, r))`. |
| `Family.agent` | the `p` of each fair action | |
| `familyOf` | no counterpart | It maps a Lean action, with its witness, to its family. |
| `FamEnabled` | `ENABLED <<A>>_vars` | |
| `FamStep` | `<<A>>_vars` | |
| `Fairness` | `Fairness` | |
| `Spec` | `Spec == Init /\ [][Next]_vars /\ Fairness` | |
| `HasDecided` | `HasDecided(p)` | |
| `SomeCorrectDecided` | `SomeCorrectDecided` | |
| `AllCorrectDecided` | `AllCorrectDecided` | |
| `VotedPrecommit` | `VotedPrecommit(p, v, r)` | |
| `RoundLeOpt` | `<=` on rounds with `-1` | `none` stands for `-1`. |
| `Lemma5Timeouts` | `Lemma5Timeouts(r)` | |
| `FirstToEnter` | `FirstToEnter(p, r)` | |
| `Lemma5Hyp` | `Lemma5Hyp(p, r)` | |
| `GoodRoundExists` | `GoodRoundExists` | |
| `BlockingLockDuring` | `BlockingLockDuring(p, r)` | |
| `Lemma5BlockingOutcome` | `Lemma5BlockingOutcome(p, r)` | |
| `PostGSTPriorRoundLock` | `PostGSTPriorRoundLock(r)` | |
| `SomeLockAfterGST` | `SomeLockAfterGST` | |
| `RoundAbove` | `RoundAbove(b)` | |
| `FreshEntry` | `FreshEntry(r)` | |
| `SelDominates` | `SelDominates(d)` | |
| `EntryDominator` | `EntryDominator(d)` | |
| `SomeStableDominator` | `SomeStableDominator` | |
| `domCeiling` | `DomCeiling` | |
| `ValidCatchUp` | `ValidCatchUp` | |
| `HighLockCatchUp` | `HighLockCatchUp` | |
| `EveryHonestProposesAgain` | `EveryHonestProposesAgain` | |
| `Termination` | `Termination` | |
| `Lemma7Selection` | `THEOREM Lemma7Selection` | |
| `DecisionPropagates` | `LEMMA DecisionPropagates` | |
| `AllDecidedLeadsToEach` | `LEMMA AllDecidedLeadsToEach` | |
| `ProposerRecurrence` | `ProposerRecurrence` | |
| `TimeoutsSufficientBeyond` | `TimeoutsSufficientBeyond` | |
| `ProgressBeyond` | `ProgressBeyond` | |
| `Lemma5OrBlockingLock` | `THEOREM Lemma5OrBlockingLock` | |
| `RecurringResolution` | `LEMMA RecurringResolution` | |
| `ValidCatchUpInv` | `THEOREM ValidCatchUpInv` | |
| `HighLockCatchUpInv` | `THEOREM HighLockCatchUpInv` | |
| `DominatorExists` | `THEOREM DominatorExists` | |
| `GoodRoundRecurrence` | `THEOREM GoodRoundRecurrence` | |
| `LockRetryTerminates` | `THEOREM LockRetryTerminates` | |

* A Lean main statement is the TLA+ statement without `Spec`. Each other
  `ASSUME` is a premise. The theorem that proves it takes `Spec`.
* A round of `-1` and the time `OFF` are `none`. Each comparison with one of
  them has the truth value of the TLA+ comparison. For example,
  `enteredAt[c][r] = OFF \/ enteredAt[c][r] >= now` is
  `∀ t ∈ s.enteredAt c r, s.now ≤ t`.
* Weak fairness is on each family of Lean actions. Weak fairness on each
  witness of a Lean action is a different condition.

### `Termination/Composition.lean`

Source: `TendermintPartialSyncTermination.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `proposerRecurrence_of_conditions` | `LEMMA ProposerRecurrenceL` | |
| `timeoutsSufficientBeyond` | `LEMMA TimeoutsSufficientBeyondL` | |
| `allDecidedLeadsToEach` | the proof of `LEMMA AllDecidedLeadsToEach` | |
| `lemma7Selection_of_parts` | the proof of `THEOREM Lemma7Selection` | The parts are hypotheses. |
| `termination_of_parts` | the proof of `THEOREM TerminationThm` | The parts are hypotheses. |

### `Termination/Base.lean`

Source: `TendermintPartialSyncTerminationBase.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `reachable_of_spec`, `spec_step_induction` | no counterpart | They carry a state invariant or a step fact from `Reachable` to a behavior. |
| `now_le_of_next`, `now_mono` | `NowMonotoneStep`, `GSTLatch`, `NowGeLatch`, `GSTLatchStrict` | One monotone fact replaces the three latches. |
| `sent_subset_of_next`, `sent_mono` | `SentMonotoneStep` | |
| `rcvd_subset_of_next`, `rcvd_mono` | `RcvdMonotoneStep` | |
| `decision_stable_of_next`, `decision_mono` | no counterpart | A decision does not change. The termination proof uses this fact. |
| `RcvdSubsetSent` | `RcvdSubsetSent` of `TendermintPartialSyncRefinement.tla` | |
| `SentTimeLeNow` | `SentTimeLeNow` | |
| `validity_of_reachable` | `Validity` | |
| `DecidedStep` | `DecidedStepOp` | |
| `ProposeTimerArmed` | `ProposeTimerArmedOp` | |
| `ValidBelowRound` | `ValidBelowRound` | |
| `LockedLeValid` | `LockedLeValid` | |
| `SelfVoteEvidence` | `SelfVoteEvidenceOp` | |
| `DecidedRoundConsistent` | `DecidedRoundConsistent` | |
| `DecidedBacked` | `DecidedBackedByQuorum` | Lean also gives the proposal of the decided value. |
| `decidedRound_stable_of_next` | `DecidedRoundRLatch` | |
| `stepRank`, `LocalAdvance`, `localAdvance_effect` | no counterpart | The order of the steps, which the proof of `SentInv` uses. |
| `HonestSentOK`, `SentInv` | `HonestSentOK(m)`, `SentInv` | |
| `sentTime_stable_of_next` | `SentTimeFrozenPred`, `SentTimeFrozenInv` | |
| `RoundClock` | `RoundClockInv`: `RoundBelowNow` and `PrecommitTimerLB` | |

* Each Lean invariant holds for each validator, honest or faulty, except
  `HonestSentOK`. A faulty validator keeps its initial local state, so the
  stronger form is true.

### `Termination/Propagation.lean`

Source: `TendermintPartialSyncTermination.tla`, the proof of
`DecisionPropagates`.

| Lean | TLA+ | Note |
|------|------|------|
| `deliver_eventually` | the delivery step of `CertPropagatesAll` | It takes any set of sent messages. |
| `Cert`, `decide_eventually` | the decision step of `CertPropagatesAll` | |
| `decisionPropagates_of_spec` | `LEMMA DecisionPropagates` | It takes `hfin`, for one index with all the decisions. |
| `exists_common_index` of `Prelude/Temporal.lean` | the induction over the finite set `Honest` | |

### `Termination/Quiescence.lean`

Source: `TendermintPartialSyncTerminationRoundProgress.tla`,
layers 1 and 2.

| Lean | TLA+ | Note |
|------|------|------|
| `PrecommitArmedQuorum` | `PrecommitArmedQuorum` | |
| `PrevoteSelfEvidence` | `PrevoteSelfEvidence` | |
| `PrecommitQuorumInSent`, `RoundBacked` | `PrecommitQuorumInSent(r)`, `RoundBacked` | |
| `exists_min_round` | `MinRoundExists` | It takes the minimum over the list of the weights. |
| `LiveTimer` | the second disjunct of `TickUseful` | |
| `canCompute_of_expired` | no counterpart | |
| `deadlock` | `QuiescentDeadlockDecides`, `QuiescentTailWitness` | Lean takes the sent messages of one earlier state, and not `AllDelivered`. |

### `Termination/Steps.lean`

Source: `TendermintPartialSyncTerminationNonZeno.tla` and
`TendermintPartialSyncTerminationRoundProgress.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `CompStep` | `HonestStep(p)` | |
| `effect_ne_of_computation` | the `<<A>>_vars` part of the 13 `Enabled*` lemmas | |
| `enabled_mono` | the `G*NetworkStable` lemmas | |
| `frozen_effect`, `frozen_of_not_compStep` | no counterpart | |
| `compStep_eventually` | `GuardedHonestStep` | |

* Lean needs no `ComputeWork`. A validator that can compute keeps its
  enabled family until it takes a step, so weak fairness gives the step.

### `Termination/Work.lean`

Source: `TendermintPartialSyncTerminationRoundProgress.tla`,
layer 3.

| Lean | TLA+ | Note |
|------|------|------|
| `lsum`, `lsum_le`, `lsum_lt`, `lsum_eq_zero`, `lsum_pos` | `Cardinality` and the lemmas of `FiniteSetTheorems` | The sums are over the list of the weights. |
| `stepBudget`, `bottom`, `mu` | `StepBudget(p)`, `BurstBottom`, the terms of `Work(b)` | Lean has one term for each validator. |
| `work` | `Work(b)` | |
| `work_le_of_step`, `work_lt_of_compStep` | `WorkUnchangedNonHonest`, `WorkDecreasesHonest` | |
| `eventually_no_compStep` | `BoxWorkDrop` and the staircase of `RoundGrowth` | |

### `Termination/Clock.lean`

Source: `TendermintPartialSyncTerminationRoundProgress.tla`,
the clock region.

| Lean | TLA+ | Note |
|------|------|------|
| `OldPending`, `oldCount` | `OldPending(c)`, `OldCount` | |
| `oldPending_of_step` | `OldSetQuietMono` | |
| `not_oldPending_deliver` | `OldSetDeliverEmpties` | |
| `tick_enabled` | `TickEnabledInClockRegion`, `EmptyFrontierDeadlineOk` | |
| `clock_advances`, `clock_reaches` | `ClockRankProgress`, `ClockRegionBreaks` | Lean uses one clock value at a time, and not `ClockWork(t)`. |

### `Termination/RoundProgress.lean`

Source: `TendermintPartialSyncTerminationRoundProgress.tla`,
layer 4.

| Lean | TLA+ | Note |
|------|------|------|
| `progressBeyond_of_spec` | `THEOREM PostGSTRoundProgress`, `RoundGrowth`, `HonestStepsRecur` | It takes `hfin`. |
| `clockUnbounded` | `THEOREM ClockUnbounded` of `TendermintPartialSyncTerminationCascadeRegion.tla` | It takes `hfin`. |

### `Termination/Timed.lean`

Source: `TendermintPartialSyncTerminationRoundProgress.tla`, the
items of the lock window section.

| Lean | TLA+ | Note |
|------|------|------|
| `effect_now_of_ne_tick`, `effect_enteredAt_of_ne`, `effect_enteredAt_of_not_enter`, `effect_precommitTimer`, `effect_prevoteTimer` | no counterpart | Frame lemmas. |
| `ProposeStepPrevoteOff` | `ProposeStepPrevoteOff` | |
| `PrevoteDeadlineNotPassed` | `PrevoteDeadlineNotPassed` | |
| `GossipDeadline` | `GossipDeadline` | |
| `PrevoteOncePerRound` | `PrevoteOncePerRound` | |
| `EnteredAtLeNow`, `EnteredCurrentRound` | `EnteredAtLeNow`, `EnteredCurrentRound` | |
| `AnyPrecommitDated`, `AnyPrevoteDated`, `PolkaDated` | the dated quorums of `PrecommitArmedQuorumTimed` and `CrossingBacked`, `AnyPrevoteDated(rr, T)`, `PolkaDated(rr, vv, T)` | Lean writes `t - x` as `a + x ≤ t`. |
| `PrecommitArmedTimed`, `PrevoteArmedTimed` | `PrecommitArmedQuorumTimed`, `PrevoteArmedQuorumTimed` | |
| `CrossingBacked` | `CrossingBacked` | |
| `round_of_new_msg`, `RoundLeSendTime` | `FreshHonestPrecommitEmitter`, `PrecommitRoundLeSendTime`, `PrevoteRoundLeSendTime` | One invariant covers each honest message. |
| `Backing`, `PrecommitBacked` | `Backing(rr, v, t)`, `PrecommitBacked` | |

### `Termination/LockWindow.lean`

Source: `TendermintPartialSyncTerminationRoundProgress.tla`, items
D to G of the lock window section.

| Lean | TLA+ | Note |
|------|------|------|
| `Justified`, `PrevoteJustified` | `Justified(rr, w, T)`, `PrevoteJustified` | |
| `PrevoteTimerBound` | `PrevoteTimerLE` | Lean states it for each validator. |
| `rcvd_of_tick_enabled`, `delivered_anyPrevote`, `delivered_polka`, `delivered_justified` | `DeliveredAtTick`, `QuorumDeliveredSenders`, `PolkaDeliveredSenders`, `JustifiedDelivered` | |
| `polkas_agree`, `polka_meets_quorum` | `TwoPolkasAgree`, `PolkaMeetsQuorum` | |
| `byzQuorum_weak` | `ByzIsWeak` | |
| `LWClauses`, `LockWindowCore` | `LockWindowCore` | |
| `lw_same`, `lw_enter_prevote`, `lw_arm_prevote`, `lw_leave`, `lw_enter_round` | the step cases of `LockWindowCore` | |
| `LateLockDelivery`, `lateLock_fresh` | `LateLockDelivery` | |
| `LateValueLockGap` | `LateValueLockGap`, `GapFromDelivery` | |
| `LateValueLockWindow` | `LateValueLockWindow`, `WindowFromGap` | |

### `Termination/CascadeInv.lean`

Source: `TendermintPartialSyncTerminationCascadeInvariants.tla` and
`TendermintPartialSyncTerminationWithinRound.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `PrecommitOncePerRound` | `PrecommitOncePerRound` | |
| `HonestProposalUnique` | `HonestProposalUnique` | |
| `ValidStrictAtPropose` | `ValidStrictAtPropose` | |
| no counterpart | `ValidRoundFloor` | A Lean round is never `-1`. |
| `effect_valid_of_not_set`, `effect_proposeTimer`, `enteredAt_stable` | no counterpart | Frame lemmas. |
| `ValidPrevoteBacked` | `ValidPrevoteBacked` of `...WithinRound` | |
| `ValidValueFromProposal` | `ValidValueFromProposal` | |
| `ProposalValidRoundGap` | `ProposalValidRoundGap` | |
| `ProposalJustified` | `ProposalJustified` | |
| `PrecommitTimerLE` | `PrecommitTimerLE` | |
| `PrecommitDeadlineNotPassed` | `PrecommitDeadlineNotPassed` | |
| `ProposeTimerValue` | `ProposeTimerValue` | |
| `PrevoteNeedsProposalOrTimeout` | `PrevoteNeedsProposalOrTimeout` | |
| `EWClauses`, `EntryWindowCore` | `EntryWindowCore` | |
| `DecideEvidence`, `quorumDecides` | `DecideEvidence(r)`, `THEOREM QuorumDecides` | |
| `CaseA`, `EarlyPolka`, `lemma5HypSplit` | `CaseA(p, r)`, `EarlyPolka(p, r)`, `Lemma5HypSplit` | `EarlyPolka` does not repeat `CascadeDurable`, which `Lemma5Hyp` gives. |

### `Termination/CascadeRegion.lean`

Source: `TendermintPartialSyncTerminationCascadeRegion.tla` and
`TendermintPartialSyncTerminationWithinRound.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `EnteredAtLeRound`, `enteredAt_effect_cases` | `RoundEntryHistory` | |
| `PrecommitHasPrevote` | `StepPastProposeHasPrevote`, read at a precommit | |
| `ValidValueValid` | `ValidRecordValid` | |
| `HonestProposalValid` | `ValidProposalValue` | |
| `RoundOrigin`, `roundOrigin_of_lemma5Hyp`, `roundOrigin_step`, `roundOrigin_back` | `RoundOrigin(p, r)`, `Lemma5HypImpliesRoundOrigin` | Lean names the entry time `e`. |
| `sentTime_of_sent` | no counterpart | |
| `proposal_at_ceiling` | `ProposalAtCeiling`, `AllAboveEntryRound`, `EntryCertificateDated` | |
| `ProposalDated` | `ProposalDated` | Lean writes `CascadeCeiling(p, r)` as `e + delta`. |
| `roundLeOpt_trans`, `lockRound_mono`, `validRound_mono` | `LockRoundMonotoneStep`, `ValidRoundMonotoneStep` | |
| `NilPrevoteRefusedOrTimedOut` | `NilPrevoteRefusedOrTimedOut` | |
| `LockDatedAfterEntry`, `LocksDominateOrDated`, `locksDominate_init`, `locksDominate_step` | `LockDatedAfterEntry(p, r, c)`, `LocksDominateOrDated(p, r)`, `Lemma5HypGivesLocksDominate`, `LocksDominateOrDatedStepL` | The honest proposer is a premise of the step lemma. |
| `blocking_step` | `BlockingLockMove` | |
| `NilPrevoteBlocks`, `nilPrevoteBlocks_init`, `nilPrevoteBlocks_step` | `NilPrevoteBlocks(p, r)`, `Lemma5HypGivesNilPrevoteBlocks`, `NilPrevoteBlocksStepL` | Lean writes `CascadeDeadline(p, r)` as `e + 2 * delta`. |
| `refusal_lock`, `propose_of_new_prevote`, `new_msg_unique` | `RefusalIsBlocking`, `FreshNilPrevoteBlocks` | |

### `Termination/CascadeCore.lean`

Source: `TendermintPartialSyncTerminationCascadeCore.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `below_round_bound`, `below_round_at_tick` | `AllAboveEntryRound`, `SpreadArithStrict` | |
| `propose_exit_at_tick` | `ProposeExitAtDeadline`, `ProposeExitEnabled` | |
| `ProposeExitByDeadline` | `ProposeExitByDeadline` | |
| `NilPrevoteInWindow` | `NilPrevoteInWindow` | |
| `VoteAfterEntry`, `vote_after_origin` | `RoundVoteAfterEntry` | It holds for each honest message. |
| `PrecommitQuorumFor` | `PrecommitQuorumFor(rr, v)` | |
| `CascadeEscape`, `escape_step` | `CascadeEscape(p, r, v)`, `CascadeEscapeMove` | |
| `Region` | `CascadeDurable(p, r)` and the latched conjuncts of the region | |
| `nil_prevote_escape` | `NilPrevoteGivesBlocking` | |
| `unique_value_prevote` | `UniqueValuePrevote` | |
| `quorum_assembly`, `polka_assembly` | the readings of the clauses for each correct validator, with `QuorumAvailable` | |
| `CascadeCore` | `CascadeCore(p, r)` | Lean drops the conjunct `CascadeCeiling(p, r) <= T + Delta` of clause P, which `e <= T` implies. |
| `arming_escape` | `ArmingQuorumGivesEscape` | |
| `nil_precommit_escape` | `NilPrecommitGivesEscape` | |
| `first_to_leave` | `AboveGivesEscape` | |
| `proposal_of_prevote` | `ProposalFromCorrectPrevote` | |
| `clauseP_at_tick`, `clauseQ_at_tick` | the `Tick` cases of `CascadeCoreStepL` | |
| `cascadeCore_init`, `cascadeCore_step` | `CascadeCoreLatch` | |

### `Termination/Cascade.lean`

Source: `TendermintPartialSyncTerminationCascade.tla` and
`TendermintPartialSyncTermination.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `latch`, `spec_latch`, `sentTime_stable_spec` | the latches `[](H => []X)` of the TLA+ proof | A Lean latch holds at each index at or after the hypothesis index. |
| `AboveAfter`, `aboveAfter_init`, `aboveAfter_step` | `DepartureAboveWindow` | |
| `NoNilPrecommit`, `noNil_init`, `noNil_step` | `EarlyPolkaNoNil`, `TimerAboveWindow` | Lean states it as a latch with no clock premise. |
| `AbovePrecommitted`, `abovePrecommitted_init`, `abovePrecommitted_step` | `EarlyPolkaAbove` | |
| `caseB_evidence` | `EarlyPolkaGivesQuorum`, `EarlyQuorumReached` | |
| `caseA_escape` | `QuorumReachedAt`, `QuorumReached` | Lean reads the core at one index above `e + 3 * delta`. |
| `lemma5OrBlockingLock_of_spec` | `THEOREM Lemma5OrBlockingLock`, `Lemma5CascadeUnderNoDecision` | It takes `hfin`. |
| `priorLock_of_blocking` | `BlockingImpliesPriorLockBox` | |
| `lemma5OrPriorLock_of_spec` | `THEOREM Lemma5OrPriorLock` | |
| `recurringResolution_of_spec` | `LEMMA RecurringResolution`, `Lemma5ResolutionExists` | It takes `hfin`. |

### `Termination/CrossRound.lean`

Source: `TendermintPartialSyncTerminationCrossRound.tla` and
`TendermintPartialSyncTerminationWithinRound.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `effect_locked_of_not_lock`, `LockBackedByPrecommit` | `LockWriteIsFirstTime`, `LockBackedByPrecommit` | |
| `EnteredAtGeRound` | `EntryTimeGeRound` | |
| `highLock_timer_gap` | `HighLockPrecommitTimerGap` | |
| `catchUp_at_tick` | `OldCatchUpDeadline` | |
| `validCatchUp_of_reachable`, `validCatchUpInv_of_spec` | `ValidCatchUpStepL`, `THEOREM ValidCatchUpInv` | |
| `highLockCatchUp_of_reachable`, `highLockCatchUpInv_of_spec` | `THEOREM HighLockCatchUpInv` | |

### `Termination/Dominator.lean`

Source: `TendermintPartialSyncTerminationDominator.tla` and
`TendermintPartialSyncTermination.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `lockRound_mono_spec`, `validRound_mono_spec` | the latches of the lock round and the valid round | |
| `highLock_dominates` | the high case of `StableEntryDominator` | |
| `lock_above_of_not_dominator`, `fails_often` | the failure step of `MaxLockStaircase` | |
| `dominatorExists_of_spec` | `THEOREM DominatorExists`, `StableEntryDominator`, `MaxLockStaircase` | Lean counts a lock round that reaches `j`, with no maximum over the validators. |

### `Termination/Selection.lean`

Source: `TendermintPartialSyncTerminationSelection.tla` and
`TendermintPartialSyncTermination.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `EnteredBeforeAbove` | `RoundsEnteredDownward`, `RoundsEnteredDownwardInv` | Lean states it for rounds strictly below an honest round. `enteredCurrentRound_of_reachable` gives the equal round. |
| `entered_effect_new`, `exists_first_change` | the fresh entry step of `SelectedEntryFromBound` | |
| `good_at_first_entry` | `SelectedGoodRoundBox`, `FirstEntryLateAfterGST` | |
| `goodRoundRecurrence_of_spec` | `THEOREM GoodRoundRecurrence`, `GoodRoundFromDominator` | |

### `Termination/LockRetry.lean`

Source: `TendermintPartialSyncTerminationLockRetry.tla` and
`TendermintPartialSyncTermination.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `lockCeiling` | `LockCeiling` | |
| `UsedPair`, `usedCount`, `usedCount_le` | `LowPairs`, `LowBudget` and the used pairs | Lean counts over the list of the weights and `List.range`. |
| `blocking_round_low` | `DisruptionRoundCeilingWithGST` | |
| `lockRetryDecides_of_spec` | `THEOREM LockRetryDecides`, `UsedStaircase`, `QuietRoundDecides` | It takes `hfin`. |
| `lockRetryTerminates_of_spec` | `THEOREM LockRetryTerminates` | It takes `hfin`. |

### `Termination/Theorem.lean`

Source: `TendermintPartialSyncTermination.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `lemma7Selection_of_spec` | `THEOREM Lemma7Selection` | It takes `hfin`. |
| `partialSync_termination` | `THEOREM TerminationThm` | It takes `hfin`. The target `axioms` of the `Makefile` checks its axioms. |

### `Termination/Examples.lean`

Source: no TLA+ counterpart. The TLA+ source checks its specification with TLC,
and not with a proof of one behavior.

| Lean | TLA+ | Note |
|------|------|------|
| `σ`, `steps`, `spec_σ` | no counterpart | A behavior of four honest validators that decides in round 0 in 24 steps. |
| `no_family_enabled` | no counterpart | No family is enabled at the last state, so each weak fairness condition holds. |
| `termination_not_vacuous` | no counterpart | |

### Deviations of the termination proof

31. **`hfin` is a hypothesis.** The TLA+ constant `Validators` is a finite
    set. The Lean theorem takes the hypothesis `hfin`: each honest validator
    is in the list of the weights. Without a finite honest set, termination is
    false.
32. **A behavior is a function `Nat → State`.** The temporal operators are
    quantifiers over indices. The Lean proof does not use `PTL`.
33. **Weak fairness is on each family of Lean actions.** The TLA+ `Fairness`
    has weak fairness on each action.
34. **A TLA+ statement is a definition.** A theorem with `ASSUME` and `PROVE`
    becomes a `Prop`-valued definition, and a theorem with `Spec` as a
    premise.
35. **Two TLA+ lemmas are not ported.** No main theorem depends on
    `QuorumHonestLowerBound` or `NoEarlyQuorumInRcvd`.

The Lean proof keeps each difference from the paper that
`external/formal-tendermint/tendermint/tla/termination.md` lists.

## The refinement proofs

TLA+ states each refinement as `Spec => V!Spec`, with an `INSTANCE`
substitution. Lean writes a step lemma instead. It takes one reachable state
and one legal, enabled action. An action map gives the abstract action, and
its `none` is a stuttering step. See deviations 17 and 18.

### `Refinement/OperationalToVoting.lean`

Source: `TendermintOperationalRefinement.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `OperationalToVoting.proj` | the refinement mapping | |
| `OperationalToVoting.refineAction` | the action map | |
| `OperationalToVoting.stepOrStutter`, `sim` | one step | `sim` is the step lemma. |
| `init_proj` | `Init => V!Init` | |
| `reachable_proj` | `Spec => V!Spec` | The theorem transfers reachability. It does not state trace inclusion. |
| `agreement` | Agreement for `TendermintOperational` | |

* The refinement mapping drops `round`, `step` and `valid`, and it is the
  identity on the other three variables.
* Three actions map to a stuttering step: `onPrevoteQuorumValueLateUpdate`,
  `advanceRound` and `skipRound`.
* The two proposal actions branch on the vote that they send. For this reason
  the action map reads the state before the step.

### `Refinement/ByzantineToOperational.lean`

Source: `TendermintByzantineRefinement.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `strip` | the message map | |
| `Kept` | the kept messages | |
| `projSent` | the pool map | |
| `ByzantineToOperational.proj` | the refinement mapping | See deviation 19. |
| `honestQuorums`, `honestModel` | the `INSTANCE` that substitutes `Validators <- Honest` | |
| the proof fields of `honestModel` | `ConstantAssumptions` | They show that the substituted constants satisfy the abstract assumptions. |
| `ByzantineToOperational.refineAction` | the action map | |
| `ByzantineToOperational.stepOrStutter`, `sim` | one step | See deviation 21. |
| `voteForPOL_proj` | the comparison `locked[p].round <= vr` | Both layers use `RoundLe`. |
| `init_proj` | `Init => O!Init` | |
| `ByzantineToOperational.reachable_proj` | reachability transfer | |

* `honestModel` sets `validators := F.Honest` and
  `quorum := {B ∩ F.Honest | B ∈ F.byzQuorum}`.
* The pool map drops faulty votes. It keeps faulty proposals, because the
  abstract `Propose` is leaderless and permissive.
* The line numbers in the comments of `proj_lockAndPrecommit`, `proj_setValid`,
  `proj_decide`, `proj_setRound`, `voteForFresh_proj` and `voteForPOL_proj` are
  the lines of Algorithm 1. The TLA+ source cites the same lines.

### `Refinement/ByzantineAgreement.lean`

Source: no TLA+ module.

| Lean | TLA+ | Note |
|------|------|------|
| `Refinement.byzantine_agreement` | Agreement for `TendermintByzantine` | See deviation 20. |

### `Refinement/AsyncToByzantine.lean`

Source: no TLA+ module.

| Lean | TLA+ | Note |
|------|------|------|
| `AsyncToByzantine.proj` | the refinement mapping | |
| `AsyncToByzantine.refineAction` | the action map | |
| `AsyncToByzantine.agent_refineAction`, `legal_transfer` | the `legal` transfer | |
| `AsyncToByzantine.guard_transfer` | the guard transfer | |
| `AsyncToByzantine.effect_transfer` | the effect transfer | |
| `AsyncToByzantine.deliver_stutters` | the stuttering step | |
| `AsyncToByzantine.stepOrStutter`, `sim` | one step | |
| `init_proj` | `Init => B!Init` | |
| `AsyncToByzantine.reachable_proj` | reachability transfer | |

* The refinement mapping drops the received pools, so it is a field drop.
* One action maps to a stuttering step: `deliver`, for every delivered set.
* The step lemma reads one invariant, `Async.RcvdSubsetSent`, and the
  monotonicity lemmas of `Async/Invariants.lean`. It needs no other invariant,
  because the refinement mapping changes no field that a guard reads.

### `Refinement/AsyncAgreement.lean`

Source: no TLA+ module.

| Lean | TLA+ | Note |
|------|------|------|
| `Refinement.async_agreement` | no counterpart | It is Agreement at the `Async` layer. |

### `Refinement/PartialSyncToAsync.lean`

Source: `TendermintPartialSyncRefinement.tla`. The TLA+ proof
refines `TendermintByzantine`, and the Lean proof refines `Async`. See
deviation 22.

| Lean | TLA+ | Note |
|------|------|------|
| `PartialSyncToAsync.proj` | the substitution of `B == INSTANCE TendermintByzantineRefinement` | Lean keeps `rcvd`. |
| `PartialSyncToAsync.proj_eq` | no counterpart | It compares the three fields of two `Async` states. |
| `PartialSyncToAsync.init_proj` | the `Init` step of `THEOREM Refinement` | |
| `PartialSyncToAsync.sent_broadcast` | `SentExtend` | |
| `PartialSyncToAsync.reachable_of_eq`, `reachable_send_deliver` | no counterpart | |
| `PartialSyncToAsync.reachable_step` | the `Next` step of `THEOREM Refinement` | |
| `PartialSyncToAsync.reachable_proj` | `THEOREM Refinement` | |

* The refinement mapping keeps the received pools, and it maps `sentTime` to
  its support.
* Three actions map to a stuttering step: `tick`, `scheduleTimeoutPrevote` and
  `scheduleTimeoutPrecommit`.
* Eight actions broadcast a message and put it into one received pool. Each
  one maps to two `Async` steps: the action, and a `deliver` of the message.
* The step lemma needs no invariant, because the guards of the two layers read
  the same pools.

### `Refinement/PartialSyncAgreement.lean`

Source: `TendermintPartialSyncRefinement.tla`.

| Lean | TLA+ | Note |
|------|------|------|
| `Refinement.partialSync_agreement` | `THEOREM AgreementInv` | Lean transfers `async_agreement`. TLA+ transfers the agreement of `TendermintByzantine`. |

### Deviations of the refinement proofs

17. **There is no `INSTANCE`.** Each layer is a separate set of definitions.
    The mapping is a Lean function `proj`, and the constant substitution is
    the Lean function `honestModel`.
18. **A step lemma proves each refinement, not `Spec => V!Spec`.** Trace
    inclusion is not stated, because there is no behavior type.
19. **The refinement mapping of `ByzantineToOperational` reads a record for
    each validator.** TLA+ maps `locked` and `decision` by name. Lean reads
    each of the five functions off the `LocalState` record of the validator.
20. **Agreement at the Byzantine layer stays honest-scoped.** The Operational
    image sets `validators := F.Honest`, so the abstract property unfolds to
    the Byzantine property with no restatement.
21. **`VoteStepProgress` is not necessary in `ByzantineToOperational`.** The
    TLA+ `Refinement` theorem of `TendermintByzantineRefinement` assumes it,
    and no case cites it. The Lean step lemma does not use it either.
22. **`PartialSync` refines `Async`, not `TendermintByzantine`.** The TLA+
    proof lifts each guard from `rcvd[p]` to `sent` with `RcvdSubsetSent` and
    the monotonicity lemmas. Lean maps `PartialSync` onto `Async`, which keeps
    the received pools, so each guard transfers without a lemma.
    `AsyncToByzantine` lifts the guards to `sent` one time. A step that
    broadcasts a message maps to two `Async` steps, because `Async` delivers
    the message in a separate step.

