# Notes for agents

## The files are copies

Most files in this repository are copies from development branches of circlefin/formal-tendermint, and from the skill repository of the author.
The table "Sources" in `README.md` gives the source commit of each directory.

- Make a change to a proof or a document in the source branch first. Then copy it here.
- After a copy, change the row of the directory in the table "Sources".
- Do not copy `gen/paper.md`, `gen/pre-commit` or `CLAUDE.md` from a set of documents.
- Build the documents here after you commit the formal files. Compare the result with the build in the source branch.

## The generators

Five sets of documents use the same `gen/build.py`: `tendermint/lean`, `simplex/tla`, `simplex/lean`, `fast-tendermint/tla` and `fast-tendermint/lean`.
It is the skill template `skill/skills/formal-proof-for-humans/template/build.py`, with two additions: a footer for links to a branch, and the lint `lint_tips`.

- Apply each change to `build.py` to all five copies.
- `tendermint/tla/docs/explain/gen/build.py` has its own code. Apply the same change to it by hand.
- That generator does not take the option `--fast`.

Check a set of documents from its folder `docs/explain`:

```sh
STE_CHECK=../../../../skill/skills/formal-proof-for-humans/ste-check/check.py python3 gen/build.py --check
```

## The repository check

Run `python3 tools/check.py` before each commit.
It shows the tips of each document, compares the five copies of `build.py`, and finds each source commit of the table "Sources".
To check the commits, give the local clones with `--formal-tendermint` and `--skills`.

## History

This is a personal repository. You can amend a commit and force-push, but only when the user asks for it.
