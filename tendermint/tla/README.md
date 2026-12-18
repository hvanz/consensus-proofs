# TLA+ proofs of Tendermint

The TLA+ specifications and the TLAPS proofs of Tendermint are in the public repository
[circlefin/formal-tendermint](https://github.com/circlefin/formal-tendermint).
This repository includes them as the submodule `external/formal-tendermint`, at commit
[0d8a39e](https://github.com/circlefin/formal-tendermint/tree/0d8a39ee3683c6d0472a4030f6fc337648f0dce1/tendermint/tla).
The TLA+ files are in `external/formal-tendermint/tendermint/tla/`.

To get the submodule, run this command after the clone:

```bash
git submodule update --init
```

The [README of the TLA+ proofs](https://github.com/circlefin/formal-tendermint/blob/0d8a39ee3683c6d0472a4030f6fc337648f0dce1/tendermint/tla/README.md) gives the theorems, the tools and the
commands that check the proofs.
TLAPS checks 1,127 proof obligations for Agreement and 12,892 proof obligations for Termination.

## Documents

The directory `docs/` has documents for readers who do not know TLA+.
Each claim in a document links to its line in the TLA+ files at commit 0d8a39e.

- `docs/explain/protocol-and-model.html`: the protocol, the model, and the notation.
- `docs/explain/agreement-proof.html`: the proof of Agreement.
- `docs/explain/termination-proof.html`: the proof of Termination.
- `docs/agreement-dag.html` and `docs/termination-dag.html`: the graphs of the lemmas that each main theorem uses.

The directories `docs/explain/gen/` and `docs/gen/` have the scripts that make these documents.
The graph pages quote statements of the TLAPS standard library, which has the [TLAPS license](https://github.com/tlaplus/tlapm/blob/main/LICENSE).
