[![Read the documents in a web browser](https://img.shields.io/badge/Read_the_documents-in_a_web_browser-8a3b12?style=for-the-badge&labelColor=1f2328)](https://hvanz.github.io/consensus-proofs/)

# Consensus proofs

This repository has machine-checked proofs of agreement (safety) and termination (liveness) of three consensus protocols: Tendermint, Simplex and Fast Tendermint.
The proofs are in TLA+, checked by TLAPS, and in Lean 4.
AI tools generated the proofs, and they also generated the documents that explain the proofs.

The documents are for readers who know the protocols, but not the proof languages.
Each claim in a document links to its line in the formal source.

## Proofs

| Protocol | TLA+ | Lean 4 | Documents |
|---|---|---|---|
| Tendermint | [`tendermint/tla/`](tendermint/tla/README.md) (submodule) | [`tendermint/lean/`](tendermint/lean/README.md) | TLA+ and Lean |
| Simplex | [`simplex/tla/`](simplex/tla/README.md) | [`simplex/lean/`](simplex/lean/README.md) | TLA+ and Lean |
| Fast Tendermint | [`fast-tendermint/tla/`](fast-tendermint/tla/README.md) | [`fast-tendermint/lean/`](fast-tendermint/lean/README.md) | TLA+ and Lean |

The TLA+ proofs have no `OMITTED` step.
The Lean proofs have no `sorry` and no new `axiom`, and they do not use Mathlib.
For Simplex, three steps of the time bounds stay on paper: the step from a count of leader schedules to a probability, the step to ω(log λ) of Theorem 4, and the limit of Theorem 5.
[`simplex/README.md`](simplex/README.md) gives the scope of each Simplex proof.

The Lean proof of Tendermint uses the argument, the invariants and the main lemmas of the TLA+ proof.
[`tendermint/lean/docs/tla-correspondence.md`](tendermint/lean/docs/tla-correspondence.md) gives the TLA+ counterpart of each main Lean declaration.
The Lean proof of Fast Tendermint also uses the argument, the invariants and the main lemmas of its TLA+ proof.
[`fast-tendermint/lean/docs/tla-correspondence.md`](fast-tendermint/lean/docs/tla-correspondence.md) gives the TLA+ counterpart of each Lean declaration.
[`tendermint/why-tendermint-terminates.md`](tendermint/why-tendermint-terminates.md) gives the termination argument of the paper, and the repairs that the proofs found necessary.

## The skill that makes the documents

The directory [`skill/`](skill/README.md) is a Claude Code plugin with the skill `formal-proof-for-humans`.
The skill makes documents that explain a machine-checked proof to readers who do not know the proof language.
A style guide gives the rules of the documents.
A reviewer agent checks each document against the formal source and the style guide.

## Sources

The Tendermint TLA+ proofs are the submodule `external/formal-tendermint`, a clone of [circlefin/formal-tendermint](https://github.com/circlefin/formal-tendermint).
To get it, run `git submodule update --init` after the clone.

The other files are copies from development branches of circlefin/formal-tendermint, and from the skill repository of the author.
Some copies are changed: the links in the documents, the paths in the scripts, and the references to files that this repository does not have.
`git log` of each file shows the changes.

| Directory | Source commit |
|---|---|
| `tendermint/tla/docs/` | `29eeee6` |
| `tendermint/lean/` | `0554bbd` |
| `simplex/` | `199c505` |
| `simplex/tla/` | `bb89f4d` |
| `fast-tendermint/tla/` | `04e92da` |
| `fast-tendermint/tla/docs/` | `fefe6a7` |
| `fast-tendermint/lean/` | `06b4403` |
| `skill/` | `e1e2b47` |

## Papers

- Tendermint: E. Buchman, J. Kwon and Z. Milosevic. [The latest gossip on BFT consensus](https://arxiv.org/abs/1807.04938), 2018.
- Simplex: B. Y. Chan and R. Pass. [Simplex consensus: a simple and fast consensus protocol](https://doi.org/10.1007/978-3-031-48624-1_17), TCC 2023.
- Fast Tendermint: [Fast Tendermint: speeding up a foundational consensus protocol](https://arxiv.org/abs/2608.13434), DISC 2026.

## License

[Apache License 2.0](LICENSE).
