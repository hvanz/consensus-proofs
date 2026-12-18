"""Hand-written content of the agreement page: the backbone, the roles, the module descriptions.

All prose follows ASD-STE100. Names go in backticks; build.py turns them into <code>.
The structure follows tendermint/tla/agreement.md.
"""

# Parts of the argument: (key, label, [result names]). A name can be qualified as "Module::Name".
# The keys select the colors of the part tags in the page (the CSS classes p-<key>).
PARTS = [
    ("top", "Agreement on TendermintPartialSync", [
        "TendermintPartialSyncRefinement::AgreementInv", "TendermintPartialSyncRefinement::Refinement", "InvProof",
    ]),
    ("l6", "Byzantine refinement", [
        "TendermintByzantineRefinement::AgreementInv", "TendermintByzantineRefinement::Refinement",
        "TendermintByzantineRefinement::TypeOKInv", "TendermintByzantineRefinement::VoteStepProgressInv",
        "ConstantAssumptions",
    ]),
    ("sel", "Protocol refinement", [
        "TendermintOperationalRefinement::AgreementInv", "TendermintOperationalRefinement::Refinement",
        "TendermintOperationalRefinement::TypeOKInv", "TendermintOperationalRefinement::VoteStepProgressInv",
    ]),
    ("prop", "Voting proof", [
        "TendermintVotingProofs::AgreementInv", "PrecommitQuorumAgreementInv", "PolkaDescentInv",
        "DecisionImpliesPrecommitQuorumInv", "PrecommitHasPrevoteQuorumInv", "LockedHasPrevoteQuorumInv",
        "VoteUniquenessInv", "PrecommitBelowLockInv", "LockedRoundHasPrecommitWitnessInv",
        "PrevoteAfterPrecommitJustificationInv", "TendermintVotingProofs::TypeOKInv", "CommitImpliesPolka",
        "SameRoundPolkaAgreement", "QuorumsShareSender",
    ]),
]

# The role of each backbone result, in one or two sentences. A key can be qualified as "Module::Name".
ROLE = {
    "TendermintPartialSyncRefinement::AgreementInv": "`Spec => []Agreement` for `TendermintPartialSync`. It transfers `B!AgreementInv` through `Refinement`.",
    "TendermintPartialSyncRefinement::Refinement": "`Spec => B!Spec`. The mapping removes the timers, the delivery and the clock. Each behavior is then a behavior of `TendermintByzantine`.",
    "InvProof": "`Spec => []Inv`, with `Inv` equal to `TypeOK /\\ RcvdSubsetSent`. The messages that a correct validator receives are in `sent`.",
    "TendermintByzantineRefinement::AgreementInv": "`Spec => []Agreement` for `TendermintByzantine`, for the correct validators. It transfers `P!AgreementInv` through `Refinement`.",
    "TendermintByzantineRefinement::Refinement": "`Spec => P!Spec`. The mapping keeps only the votes of correct validators, and it removes the sender of each proposal.",
    "TendermintByzantineRefinement::TypeOKInv": "`Spec => []TypeOK` for `TendermintByzantine`.",
    "TendermintByzantineRefinement::VoteStepProgressInv": "A vote of a correct validator is from an earlier round, or from its current round at the step of the vote or later.",
    "ConstantAssumptions": "The ASSUME statements of `TendermintOperational` hold under the mapping. The honest quorums intersect, by `ByzQuorumIntersection`.",
    "TendermintOperationalRefinement::AgreementInv": "`Spec => []Agreement` for `TendermintOperational`. `Agreement` uses only `decision`, and the mapping keeps `decision`.",
    "TendermintOperationalRefinement::Refinement": "`Spec => V!Spec`. Each action of `TendermintOperational` is an action of `TendermintVoting`, or a stuttering step.",
    "TendermintOperationalRefinement::TypeOKInv": "`Spec => []TypeOK` for `TendermintOperational`.",
    "TendermintOperationalRefinement::VoteStepProgressInv": "A vote is from an earlier round of its sender, or from its current round at the step of the vote or later.",
    "TendermintVotingProofs::AgreementInv": "`Spec => []Agreement` for `TendermintVoting`. A decision has a precommit quorum, and all precommit quorums have the same value.",
    "PrecommitQuorumAgreementInv": "Two precommit quorums have the same value, also in different rounds. It follows from `PolkaDescent` and `CommitImpliesPolka`.",
    "PolkaDescentInv": "A polka at or above the round of a precommit quorum has the value of that quorum. The proof is a course-of-values induction on the polka round.",
    "DecisionImpliesPrecommitQuorumInv": "Each decision has a precommit quorum for its value.",
    "PrecommitHasPrevoteQuorumInv": "Each precommit for a value has a polka for that value in its round.",
    "LockedHasPrevoteQuorumInv": "Each lock has a polka for its value in its round.",
    "VoteUniquenessInv": "A validator sends at most one prevote and one precommit in each round.",
    "PrecommitBelowLockInv": "After a precommit for a value, the lock round of its sender is at or above the round of the precommit.",
    "LockedRoundHasPrecommitWitnessInv": "A locked validator sent a precommit for the locked value in the lock round.",
    "PrevoteAfterPrecommitJustificationInv": "A later prevote for another value has a polka for that value, in a round from the precommit round to the prevote round.",
    "TendermintVotingProofs::TypeOKInv": "`Spec => []TypeOK` for `TendermintVoting`.",
    "CommitImpliesPolka": "A precommit quorum for a value has a polka for that value in the same round.",
    "SameRoundPolkaAgreement": "Two polkas in the same round have the same value, by `QuorumsShareSender` and `VoteUniqueness`.",
    "QuorumsShareSender": "Two quorums have a common validator. This is the single use of `QuorumIntersection`.",
}

MODDESC = {
    "TendermintPartialSyncRefinement": "Agreement for `TendermintPartialSync`, by refinement of `TendermintByzantine` through the instance `B`.",
    "TendermintPartialSync": "The specification with the clock, the timers and the delivery of messages. Its ASSUME statements give the concrete quorum assumptions.",
    "TendermintByzantineRefinement": "Agreement for `TendermintByzantine`, for the correct validators, by refinement of `TendermintOperational` through the instance `P`.",
    "TendermintByzantine": "The specification with faulty validators, Byzantine quorums and designated proposers.",
    "TendermintOperationalRefinement": "Agreement for `TendermintOperational`, by refinement of `TendermintVoting` through the instance `V`.",
    "TendermintOperational": "The specification with rounds, steps, proposals and valid values. All validators are correct.",
    "TendermintVotingProofs": "The agreement proof on `TendermintVoting`: invariants about votes and locks, and the lock chain argument `PolkaDescent`.",
    "TendermintVoting": "The most abstract specification: proposals, votes, locks and decisions only.",
    "NaturalsInduction": "TLAPS standard library. The graph shows its theorems as leaves, without their proofs.",
}

# The second line of each backbone node.
PARTTAG = {
    "top": "composition", "l6": "Byzantine refinement", "sel": "protocol refinement", "prop": "voting proof",
    "ax": "assumption", "lib": "library",
}

# All ASSUME statements are leaves of the backbone, in all the specifications.
LEAF_MODS = None
AXLABEL = "Assumptions of the specifications and the TLAPS library"
