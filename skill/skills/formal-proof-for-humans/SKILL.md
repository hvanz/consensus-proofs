---
name: formal-proof-for-humans
description: Use when a machine-checked proof needs documents for readers who do not know its proof language. Also use it when a reader gives feedback on such documents. The proof can be in TLA+, Lean, Rocq, Isabelle, or another proof language.
---

# Formal proof for humans

The result is a set of static HTML documents. They explain the main claims of a machine-checked proof and why each claim is true. The reader knows the domain, but not the proof language. Each claim links to its line in the formal source.

Files of this skill, in `${CLAUDE_SKILL_DIR}`:

- `RULES.md` has the general writing rules. Read it in full before you write or change a document.
- `template/` is the generator that you copy into the project. `template/README.md` gives its markers and its checks, and `template/project.py` gives its settings. `template/src/` and `template/example/` are a small example that passes the check.

The project gets a folder of documents, here called DOCS, with the generator in `DOCS/gen/`. The file `DOCS/gen/STYLE.md` has the rules of the domain of the project.

Take each fact about the model, the proof, or the paper from the formal source or from `gen/paper.md`, not from memory. The fresh reviewer checks each fact again.

Choose the branch:

- **Create**: the proof has no documents yet. Do the steps of "Create".
- **Revise**: the documents exist, and a reader gives feedback or the proof changed. Do the steps of "Revise".

## Create

1. Find the facts in the files. Ask the user only for the decisions of step 2.
   - The formal source: its language, its folder, its git commit, and its git remote.
   - The theorems: each theorem with its statement, and for each proof the theorems that it cites. Get the citations from the formal proof, not from a summary. For a large proof, give each file to a subagent, and ask it for this data, not for a summary.
   - A paper or a specification that the proof follows, and its license.
   - The trust base: the assumed facts, and the steps that the checker did not check, for example `sorry` or `OMITTED`. Also find the command that checks the proof, and the runs of a model checker.
2. Interview the user in one round. Give your recommended answer for each question, from the facts of step 1:
   - Who is the reader? What does the reader know, and what does the reader not know?
   - Which claims are the main claims? Recommend a list without the lemmas that only help the prover.
   - Which folder is DOCS?
   - How do you divide the text into documents? Recommend one model document with the notation, the definitions, and the pseudo-code, and one document for each main theorem.
   - Which paper does the text compare with the proof, if any?
   - Which commit do the links use?

   Wait for the answers.
3. Set up the generator:
   1. Copy `${CLAUDE_SKILL_DIR}/template/` to `DOCS/gen/`.
   2. Run `STE_CHECK=${CLAUDE_SKILL_DIR}/ste-check/check.py python3 DOCS/gen/build.py --check`. The example must give 0 STE problems and 0 broken links, so the tools work.
   3. Delete the example: `gen/src/*.html`, `gen/example/`, `DOCS/model.html`, `DOCS/proof.html`, and the example figures in `gen/diagrams.py`.
   4. Set each value in `gen/project.py` for the project, and replace the lints of the example. Without a git remote, keep `LINK` and `TREE` at None. Set `STE_CHECK` to the absolute path of `${CLAUDE_SKILL_DIR}/ste-check/check.py`.
   5. Give each token of `KINDS` a color in `gen/style.css`, in both themes, and delete the tokens of the example. `build.py --palette` helps you choose the colors.
   6. Write the answers about the reader at the top of `gen/STYLE.md`. Add the letters of each kind of variable, as "Names show their kind" in `RULES.md` says. Delete the example rule.
   7. Write `DOCS/CLAUDE.md`. Give pointers to `gen/STYLE.md`, to `RULES.md` of this skill, to the check, and to this skill for each change.
   8. If the proof follows a paper, write `gen/paper.md`, a Markdown transcript of the paper. Its first line gives the source and the license.
   9. Give the user the commands that install `gen/pre-commit`, from `template/README.md`.
4. Write the model document. Then do "Check and review", give the document to the user, and wait for the feedback.
5. Write each proof document, one at a time. Then do "Check and review", give the document to the user, and wait for the feedback.

`build.py --outline FILE` prints the statements and the comments of a formal file. Read the claims with it.

You can adapt the text of another document, for example a document about an older proof of the same protocol. Then each copied sentence is a claim that you did not check. For each fact in such a sentence, find the formal name in the new source that says it. Record the ids of the adapted sections and the path of the old document for the reviewer.

## Revise

Do these steps for each item of feedback:

1. If you cannot tell what the item asks, ask the user before you change a file.
2. Make the change in `gen/src/` or `gen/diagrams.py`, never in a built document. Change each use of the same phrase, as "Change each use" in `RULES.md` says.
3. If the item applies to more than one place, add a rule to `gen/STYLE.md` with its reason. The reason says what the reader must decode without the rule. If a pattern finds the cases, also add a lint to `gen/project.py`.
4. Run `python3 DOCS/gen/build.py --check --fast`. It skips the check of the figure labels, which can take minutes.

When the formal proof changes, build at the new commit. The build stops at each `<src>` marker whose name the source no longer defines.

When each item is done, do "Check and review".

## Check and review

1. Run `python3 DOCS/gen/build.py --check`. Fix each STE problem and each broken link. Fix each warning, or tell the user why it stays.
2. After a change to a figure, make screenshots with `gen/shot.py --theme both`, and look at them. `gen/shot.py DOC DIR --each` writes one screenshot for each figure.
3. Run `python3 DOCS/gen/build.py --sections REV`, with the last commit that the user reviewed as REV. It gives the changed sections of each document, and each section of a new document.
4. Start one `formal-proof-for-humans:formal-proof-reviewer` agent for each changed document, in parallel. Give it GEN, SOURCE, the section ids, RULES (`${CLAUDE_SKILL_DIR}/RULES.md`), FORMAL, PAPER, and ADAPTED: the ids of the adapted sections and the path of their old document, or "none". Do not give it your view of the change.
   - If the agent type is not in the list of agents, the plugin changed after the session started. Run `/reload-plugins`, or give a `general-purpose` agent the body of `${CLAUDE_SKILL_DIR}/../../agents/formal-proof-reviewer.md` with the same inputs.
   - If the changed sections of a document have more than about 400 lines, divide them into parts of whole sections. Start one reviewer for each part. Each reviewer reads the earlier sections for the definitions.
5. Check each finding against the source, the formal files, and `gen/paper.md`. Apply each finding that is correct and clear. Ask the user about each finding that is unclear or that changes a claim.
6. Run the check again.

The work is done when the check gives 0 STE problems and 0 broken links, and each warning is fixed or explained. Each finding of the reviewer must also be applied, rejected with a reason, or given to the user.

