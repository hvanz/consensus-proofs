# Fast Tendermint

> **Research code.** This repository contains code for academic research.
> The code is not deployed, not a production system, and not maintained.

Fast Tendermint is a variant of [Tendermint](https://arxiv.org/abs/1807.04938).
It gets consensus in two communication steps, with `f < n/5` Byzantine processes.
Tendermint uses three steps, with `f < n/3`.

The paper is _"Fast Tendermint: Speeding Up a Foundational Consensus Protocol"_, DISC 2026.
The full version is [arXiv:2608.13434](https://arxiv.org/abs/2608.13434).

## Contents

- [`tla/`](tla/README.md): TLA+ specifications, TLAPS proofs of Agreement, Validity and Termination, and TLC model checks. The directory `tla/docs/explain/` has documents that explain the proofs.
- [`lean/`](lean/README.md): Lean 4 specifications, and Lean proofs of Agreement and Termination. The directory `lean/docs/explain/` has documents that explain the proofs.
