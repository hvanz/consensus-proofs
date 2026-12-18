# The skill formal-proof-for-humans

This directory is a Claude Code plugin with the name `formal-proof-for-humans`.
Its skill makes static HTML documents that explain a machine-checked proof to readers who do not know the proof language.
The proof can be in TLA+, Lean, Rocq, Isabelle, or another proof language.

## Contents

- `skills/formal-proof-for-humans/SKILL.md`: the steps that make and revise the documents.
- `skills/formal-proof-for-humans/RULES.md`: the general writing rules of the documents.
- `skills/formal-proof-for-humans/template/`: the generator that the skill copies into a project, with a small example.
- `skills/formal-proof-for-humans/ste-check/check.py`: the checker of the Simplified Technical English rules of the documents.
- `agents/formal-proof-reviewer.md`: the reviewer agent. It checks each changed document against the formal source and the rules.

The documents in `tendermint/tla/docs/` and `tendermint/lean/docs/explain/` of this repository are examples of the output.

## Install

Run these commands in a shell:

```bash
claude plugin marketplace add hvanz/consensus-proofs
claude plugin install formal-proof-for-humans@consensus-proofs
```

Then ask Claude Code for documents that explain a proof, or run `/formal-proof-for-humans:formal-proof-for-humans`.
