"""Hand-written content of the page: the backbone, the roles, the module descriptions.

All prose follows ASD-STE100. Names go in backticks; build.py turns them into <code>.
"""

# Parts of the argument. Each part is a cluster in the backbone view.
# (key, label, [result names]). A name can be qualified as "Module::Name".
PARTS = [
    ("top", "Composition: TerminationThm", [
        "TerminationThm", "Lemma7Selection", "TendermintPartialSyncTerminationWithinRound::AllDecidedLeadsToEach",
        "ProposerRecurrenceL", "TimeoutsSufficientBeyondL",
    ]),
    ("sel", "Lemma 7: recurring good rounds", [
        "GoodRoundRecurrence", "DominatorExists", "GoodRoundFromDominator", "SelectedEntryFamily",
        "SelRoundRecurs", "SelectedGoodRoundBox", "LateEntryInvThm", "EntryLateAfterGST",
        "SelectedEntryRecurs", "SelectedEntryFromBound", "StableDominatorElim",
    ]),
    ("dom", "Lemma 7: the dominator", [
        "StableEntryDominator", "HighRegimeStable", "MaxLockStaircase", "DomInvThm",
    ]),
    ("l6", "Lemma 6: a high lock reaches all", [
        "ValidCatchUpInv", "HighLockCatchUpInv", "EntryTimeGeRoundInv",
    ]),
    ("l5", "Lemma 5: one good round (the cascade)", [
        "RecurringResolution", "Lemma5ResolutionExists", "Lemma5OrPriorLock", "Lemma5OrBlockingLock",
        "Lemma5CascadeUnderNoDecision", "QuorumReached", "EarlyQuorumReached", "CascadeCoreLatch",
        "ProposalReached", "LocksDominateLatch", "NilPrevoteBlocksLatch", "Lemma5HypSplitBox",
        "QuorumDecides",
    ]),
    ("retry", "Lemma 7, case 2: the lock retry", [
        "LockRetryTerminates", "LockRetryDecides", "QuietRoundDecides", "UndisruptedGoodRoundExists",
        "UsedStaircase", "FreshRecurs", "LateValueLockWindowInv", "LateValueLockGapInv",
        "PrecommitOncePerRoundInv",
    ]),
    ("prog", "Clock and round progress", [
        "PostGSTRoundProgress", "RoundGrowth", "HonestStepsRecur", "QuiescenceBreaks",
        "ClockRegionBreaks", "DeliverRegionBreaks", "EmptyFrontierDeadlineOk",
        "AggregateComputationFairness", "ValidatorComputationProgress", "ClockUnbounded",
    ]),
    ("prop", "Decision propagation", [
        "DecisionPropagates", "CertPropagatesAll", "CertFromDecision", "DecidedBackedByProposalInv",
        "DecidedBackedByQuorumInv", "EnabledDecide", "EnabledDeliver", "HonestFinite",
    ]),
    ("safe", "Safety and base invariants", [
        "InvProof", "TendermintPartialSyncRefinement::ValidityInv", "CrossingBackedInv",
        "HonestMessageAfterEntryInv", "RoundBelowNowInv", "SentTimeLeNowInv",
    ]),
]
# The assumptions part is filled by build.py: the ASSUME statements of
# TendermintPartialSync and the library theorems that the backbone reaches.

ROLE = {
    "TerminationThm": "`Spec => Termination`. Under `TerminationConditions`, each correct validator eventually decides.",
    "Lemma7Selection": "Paper Lemma 7. Under `Spec` and `TerminationConditions`, eventually a correct validator decides.",
    "DecisionPropagates": "One correct decision leads to the decision of each correct validator.",
    "AllDecidedLeadsToEach": "This lemma puts the result in the form of `Termination`, with one formula for each validator.",
    "ProposerRecurrenceL": "Each honest validator is the proposer of a round above each bound. It follows from `EveryHonestProposesAgain`.",
    "TimeoutsSufficientBeyondL": "Clause (4) of Lemma 5, `Lemma5Timeouts(r)`, is true at each round `r >= 2 * Delta`.",
    "GoodRoundRecurrence": "Eventually a correct validator decides, or `GoodRoundExists` is true an infinite number of times.",
    "DominatorExists": "If no correct validator decides, then `SomeStableDominator` is true.",
    "GoodRoundFromDominator": "If `EntryDominator(d)` is eventually always true, and no correct validator decides, then good rounds recur.",
    "SelectedEntryFamily": "For each round bound: if all correct rounds are at or below the bound, then a selected entry of `d` eventually occurs.",
    "SelRoundRecurs": "If no correct validator decides, `SelRoundAbove(b)` is true an infinite number of times.",
    "SelectedGoodRoundBox": "A selected entry where `d` dominates is a state that satisfies `Lemma5Hyp`. Thus `GoodRoundExists` is true.",
    "LateEntryInvThm": "The invariants that the late entry needs: `TypeOK`, `CrossingBacked`, `HonestMessageAfterEntry` and `EntryTimeGeRound`.",
    "EntryLateAfterGST": "Each correct entry into a round `r > GST` occurs at or after `GST + TimeoutPrecommit(r - 1)`. This is the late entry.",
    "SelectedEntryRecurs": "If each round bound gives a selected entry, then selected entries of `d` occur an infinite number of times.",
    "SelectedEntryFromBound": "For one constant bound, the first entry into the round `b` of `d` is a selected entry.",
    "StableDominatorElim": "This lemma removes the existential quantifier of `SomeStableDominator` from a temporal conclusion.",
    "StableEntryDominator": "Eventually a correct validator decides, or a correct validator `d` satisfies `EntryDominator(d)` from some time on.",
    "HighRegimeStable": "The high case. A correct lock round above `DomCeiling` gives a stable dominator.",
    "MaxLockStaircase": "The low case. Without a stable dominator, the maximum correct lock round increases without limit.",
    "DomInvThm": "The invariant `DomInv` of the dominator proof. It includes `LockedLeValid`, `LockRoundFloor` and `LateValueLockGap`.",
    "ValidCatchUpInv": "Paper Lemma 6, the inductive form, for correct precommits for a value at rounds above `DomCeiling`.",
    "HighLockCatchUpInv": "Paper Lemma 6. After a high lock plus `Delta`, each correct validator has a valid round at or above the lock round, or it decided.",
    "EntryTimeGeRoundInv": "A correct validator enters round `r` at a time at or above `r`.",
    "RecurringResolution": "If good rounds recur, then eventually a correct validator decides, or a correct validator locks after GST.",
    "Lemma5ResolutionExists": "Each good round leads to a correct decision, or to a correct lock after GST below the good round.",
    "Lemma5OrPriorLock": "Paper Lemma 5 with the lock branch `PostGSTPriorRoundLock(r)`. It is a corollary of `Lemma5OrBlockingLock`.",
    "Lemma5OrBlockingLock": "Paper Lemma 5. After `Lemma5Hyp(p, r)`, eventually a correct validator decides, or `BlockingLockDuring(p, r)` becomes true.",
    "Lemma5CascadeUnderNoDecision": "Lemma 5 under the assumption that no correct validator decides. It combines Case A and Case B.",
    "QuorumReached": "Case A. The stages of the cascade lead to `DecideEvidence(r)`, or to a blocking lock.",
    "EarlyQuorumReached": "Case B. An early polka at round `r` leads to `DecideEvidence(r)`.",
    "CascadeCoreLatch": "The joint induction of clauses P, N and Q. After the hypothesis state in Case A, `CascadeCore(p, r)` stays true.",
    "ProposalReached": "The first stage of the cascade. `Lemma5Hyp(p, r)` leads to `ProposalMilestone(p, r)`.",
    "LocksDominateLatch": "After the hypothesis state in Case A, each correct lock satisfies clause (3), or it is dated at or after the entry.",
    "NilPrevoteBlocksLatch": "After the hypothesis state in Case A, an early correct nil prevote at round `r` gives a blocking lock.",
    "Lemma5HypSplitBox": "The case split. At the hypothesis state, Case A (`CaseA`) or Case B (`EarlyPolka`) is true.",
    "QuorumDecides": "`DecideEvidence(r)` leads to a correct decision, by two WF1 steps: `Deliver(c)`, then `OnPrecommitQuorumValue(c)`.",
    "LockRetryTerminates": "If good rounds recur and a correct lock occurs after GST, then eventually a correct validator decides. The proof does not use the lock premise.",
    "LockRetryDecides": "Recurring good rounds alone give a correct decision. Blocking locks can stop only a finite number of good rounds.",
    "QuietRoundDecides": "A good round that never gets a blocking lock leads to a correct decision.",
    "UndisruptedGoodRoundExists": "If no correct validator decides, some good round never gets a blocking lock.",
    "UsedStaircase": "If each good round gets a blocking lock, the count of used low pairs increases without limit.",
    "FreshRecurs": "If each good round gets a blocking lock, then for each `b`, `FreshLowLock(b)` becomes true. That is a correct precommit in `sent`, at a round at or below `LockCeiling`, sent after `b`.",
    "LateValueLockWindowInv": "Take a correct precommit at a round `lr < r`, sent at or after an entry into `r` after GST. Then `TimeoutPrecommit(lr) <= Delta` or `lr < GST`.",
    "LateValueLockGapInv": "This invariant bounds the send time of a correct precommit at a round `lr < r`. The bound uses the time of an entry into `r` after GST.",
    "PrecommitOncePerRoundInv": "A correct validator sends at most one precommit in each round.",
    "PostGSTRoundProgress": "`ProgressBeyond`. For each round bound, eventually a correct validator decides, or `now > GST` and a correct round is above the bound.",
    "RoundGrowth": "For each bound `b`, eventually a correct validator decides, or a correct round is above `b` and above `GST`.",
    "HonestStepsRecur": "If `Won(b)` is never true, honest steps occur an infinite number of times.",
    "QuiescenceBreaks": "If no correct validator decides, a state where no honest validator can do a step leads to a state where one can.",
    "ClockRegionBreaks": "The case with a live timer. `Deliver` and `Tick` steps reach the expiry, and a timeout action becomes enabled.",
    "DeliverRegionBreaks": "The case without a live timer. `Deliver(c)` gives `c` a quorum certificate of its round, and `c` can then do a step.",
    "EmptyFrontierDeadlineOk": "If no old message is pending, each pending message has a deadline above `now`. This is the only use of `Delta > 0`.",
    "AggregateComputationFairness": "While an honest validator can do a computation step, `ComputeWork` eventually decreases.",
    "ValidatorComputationProgress": "The same fact for one honest validator. It uses the weak fairness of each of the 13 actions.",
    "ClockUnbounded": "If no correct validator decides, then for each `b`, eventually `now > b` is true, and it stays true.",
    "CertPropagatesAll": "A decision certificate in `sent` leads to the decision of each correct validator.",
    "CertFromDecision": "A correct decision puts a decision certificate for a valid value in `sent`.",
    "DecidedBackedByProposalInv": "A correct validator that decided holds the proposal for its decision in `rcvd`.",
    "DecidedBackedByQuorumInv": "A correct validator that decided holds a precommit quorum for its decision in `rcvd`.",
    "EnabledDecide": "A proposal and a precommit quorum in `rcvd[c]` enable `OnPrecommitQuorumValue(c)`.",
    "EnabledDeliver": "A sent message that `c` did not receive enables `Deliver(c)`.",
    "HonestFinite": "`Honest` is a finite set.",
    "InvProof": "`Spec => []Inv`, where `Inv` is `TypeOK /\\ RcvdSubsetSent`.",
    "ValidityInv": "Each correct decision is a valid value.",
    "CrossingBackedInv": "Take a correct entry into round `r`, and a round `lr < r`. A precommit quorum of round `lr` was sent at least `TimeoutPrecommit(lr)` before the entry.",
    "HonestMessageAfterEntryInv": "A correct validator sends its messages of round `r` after its entry into round `r`.",
    "RoundBelowNowInv": "Each correct round is at or below `now`.",
    "SentTimeLeNowInv": "Each `sentTime` is at or below `now`.",
}

# One description for each module. Keys are module names.
MODDESC = {
    "TendermintPartialSyncTermination": "The composition module. It proves `DecisionPropagates`, `Lemma7Selection` and `TerminationThm`.",
    "TendermintPartialSyncTerminationLockRetry": "Lemma 7, case 2. Blocking locks can stop only a finite number of good rounds. The main result is `LockRetryDecides`.",
    "TendermintPartialSyncTerminationDominator": "The stable entry dominator, `StableEntryDominator`. The proof has a high case and a low case.",
    "TendermintPartialSyncTerminationSelection": "Recurring selected entries: fresh entries after GST into rounds where the dominating validator is the proposer.",
    "TendermintPartialSyncTerminationCrossRound": "Paper Lemma 6: `ValidCatchUp` and its corollary `HighLockCatchUp`, for locks above `DomCeiling`.",
    "TendermintPartialSyncTerminationCascade": "Lemma 5, last stage: `QuorumReached`, `EarlyQuorumReached`, `Lemma5OrBlockingLock` and its corollaries.",
    "TendermintPartialSyncTerminationCascadeCore": "Lemma 5: the dates of correct votes, and the joint induction `CascadeCoreLatch`.",
    "TendermintPartialSyncTerminationCascadeRegion": "Lemma 5: the bound on the proposal, `ProposalReached`, three latches and `ClockUnbounded`.",
    "TendermintPartialSyncTerminationCascadeInvariants": "Lemma 5: the vocabulary, the global invariants, the case split and `QuorumDecides`.",
    "TendermintPartialSyncTerminationWithinRound": "The outcomes of Lemma 5, for example `BlockingLockDuring`, the round entry history, and the decide lemmas.",
    "TendermintPartialSyncTerminationRoundProgress": "Round progress, `RoundGrowth` and `PostGSTRoundProgress`. It also has many message and timing invariants that the cascade uses.",
    "TendermintPartialSyncTerminationNonZeno": "Clock progress. At a fixed clock value, if an honest validator can do a computation step, then an honest step occurs.",
    "TendermintPartialSyncTerminationBase": "Clock facts, message facts, decision facts, `HonestFinite`, and the definitions of Lemma 5, for example `Lemma5Hyp`.",
    "TendermintPartialSyncRefinement": "Safety by refinement of `TendermintByzantine`. It proves `InvProof` and transfers `Validity` through the instance `B`.",
    "TendermintPartialSync": "The specification with the clock, the timers and the delivery bound after GST. Its ASSUME statements are the axioms of the proof.",
    "TendermintByzantineRefinement": "Safety of `TendermintByzantine` by refinement of `TendermintOperational`. The proof reaches it through the instance `B`.",
    "TendermintOperationalRefinement": "Safety of `TendermintOperational` by refinement of `TendermintVoting`.",
    "TendermintVotingProofs": "Safety proofs of `TendermintVoting`, the most abstract specification.",
    "TendermintByzantine": "The specification with Byzantine validators and symbolic quorums. The proof reaches its ASSUME statements through the instance `B`.",
    "TendermintOperational": "The specification with message passing and symbolic quorums. The proof reaches its ASSUME statements through an instance.",
    "FiniteSetTheorems": "TLAPS standard library. The graph shows its theorems as leaves, without their proofs.",
    "NaturalsInduction": "TLAPS standard library. The graph shows its theorems as leaves, without their proofs.",
}

# Short label of each part, printed on the backbone nodes.
PARTTAG = {
    "top": "composition", "sel": "Lemma 7: good rounds", "dom": "Lemma 7: dominator", "l6": "Lemma 6",
    "l5": "Lemma 5", "retry": "Lemma 7: lock retry", "prog": "progress", "prop": "propagation",
    "safe": "safety", "ax": "assumption", "lib": "library",
}
