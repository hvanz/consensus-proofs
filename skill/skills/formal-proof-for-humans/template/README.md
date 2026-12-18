# Generator of the documents

This folder holds the script that makes the documents in the folder above it.
The documents explain a machine-checked proof to readers who do not know the proof language.
The skill formal-proof-for-humans made this folder from its template.

## Build the documents

Run the script from any directory:

```bash
python3 gen/build.py
```

The script needs Python 3, and it uses only the Python standard library.
It also needs git when `COMMIT` in project.py is a git revision.
The script then reads the formal files from that commit with git.
Thus a local change that is not committed does not change the line numbers.
The value `worktree` reads the files on disk, for a draft.

## Files

* `build.py` reads each source file, expands its markers, and writes the document.
  `build.py --where NAME` prints the file and the line of a formal name.
* `project.py` holds the settings of the project, each with a comment. Put each fact about the project here, so that a newer `build.py` can replace the old one.
* `diagrams.py` draws the SVG figures. Each figure is one function. `CLAIM_GRAPHS` holds the arrows of the claim figures.
* `figcheck.py` finds the labels of the figures that a line, a mark, or another label crosses. It opens the built documents in headless Chrome. The check runs it.
* `shot.py` makes a screenshot or a PDF of one part of a built document, for a visual check. `--select CSS` shows only the matches, and `--theme both` writes a light and a dark screenshot in one run. `--each` writes one screenshot for each figure into a folder, for example `python3 gen/shot.py proof /tmp/figs --each`.
* `pre-commit` is a git hook that runs the check when a commit changes the documents. It also stops a commit whose built documents are not staged. The installed hook runs `gen/pre-commit` only in a checkout that has it, so the other worktrees of the repository keep their commits.
  Run the commands below from the root of the repository, with the path of the documents for DOCS. They write a new hook only when the repository has no pre-commit hook.

  ```sh
  hook="$(git rev-parse --git-common-dir)/hooks/pre-commit"
  if [ -e "$hook" ]; then echo "$hook exists: add the two lines below to it"; else
      printf '%s\n' '#!/bin/sh' 'docs="$(git rev-parse --show-toplevel)/DOCS/gen/pre-commit"' \
          '[ -x "$docs" ] || exit 0' 'exec "$docs"' > "$hook" && chmod +x "$hook"; fi
  ```

  If the repository already has a pre-commit hook, add these two lines to that hook. They let the rest of the hook run.

  ```sh
  docs="$(git rev-parse --show-toplevel)/DOCS/gen/pre-commit"
  if [ -x "$docs" ]; then "$docs" || exit 1; fi
  ```
* `STYLE.md` gives the rules of the domain. RULES.md of the skill gives the general rules.
* `style.css` gives the style of the documents, with a light theme and a dark theme.
* `src/<document>.html` holds the text of each document, with markers.
* `paper.md`, if the proof follows a paper, is a transcript of the paper. Use it to check each fact about the paper.

## Proof languages

`LANGUAGES` in `build.py` gives the patterns that find the definitions of each proof language.
It has TLA+, Lean 4, Rocq, and Isabelle. TLA+ and Lean 4 have tests, and Rocq and Isabelle do not.
For a Lean name, the index also has the full name in its namespaces, for example `Channel.State`.
It also has each field and each constructor of a structure or of an inductive type, for example `State.sent`.
For another language, give `LANGUAGE` in project.py as a dict of the same form.

## Markers in the source files

The source files are HTML fragments.
The script expands these markers:

| Marker | Result |
|---|---|
| `<src name="X" file="F"/>` | A reference `[label:N]` to row N of the appendix, in a smaller font and in the color `--src-ref`. `SOURCE_LABEL` in project.py gives the label. The row gives the file and the line of the definition of `X`, with a link when `LINK` is set. A generated appendix (`<appendix/>`) has each formal name once, in the order of its first use. A written appendix, a section with the id `appendix`, has the names of its own `<src>` markers. The attribute `file` is necessary when two files define the same name. It is a path relative to `SOURCE`, or the end of such a path. The attribute `hide` records the name but shows no reference. |
| `<m>...</m>` | Inline math. |
| `<mb>...</mb>` | Display math. A line can break only where the source has three spaces. |
| `<mb label="(a)">...</mb>` | Display math with a label on the left. |
| `<mb>...</mb><src .../>` | Display math with references at the right edge. Write the `<src>` markers just after `</mb>`. In a statement box with one formula, the references go to the line of the label. |
| `<pseudo>...</pseudo>` | Pseudo-code. Each line has the lines of the paper, a `\|`, and the code. Two spaces of indentation give one level. The kinds of project.py have their colors, and a legend above the table gives them. |
| `<fig name="N">caption</fig>` | The figure `N` of `DIAGRAMS` in diagrams.py, with a numbered caption. |
| `<insight><li>...</li></insight>` | An Insight block. |
| `<reminder><li ref="#id">...</li></reminder>` | A Reminder block. The attribute `ref` adds a link to the definition. An item about a claim starts with the name of the claim and a colon, for example `C1: ...`, because the qualifier lint reads this form. |
| `<note title="T">...</note>` | A note. The title is optional. |
| `<stmt label="L">...</stmt>` | A statement with a label, for example "Claim". With `name="N"`, the top line is "Label: N.", for example with the term that a definition defines. Then a `<p>` before the first formula goes on the same line. In a statement, a `<p>` just after an `<mb>` holds the words for that formula. In a claim or a theorem with parts, a line with "and" is between two parts. |
| `<stmt label="Claim (a)" id="X">...</stmt>` | A statement with an anchor. Use it to split a claim into parts with their own proofs. The proof after it uses `X` for its step ids. |
| `<proof>...</proof>` | A proof, with a label and an end mark. It holds one paragraph, or a list of numbered steps. |
| `<step n="2.1">claim ...</step>` | A numbered step of a proof. The claim ends at its `<pf>`, its `<sketch>`, its first sub-step, or a paragraph. A step with sub-steps shows them in an open `<details>` element. The script stops with an error if the number is not the next number of its level. |
| `<pf>...</pf>` | The proof of a step that has no sub-steps, with the label "Proof:". |
| `<sketch>...</sketch>` | A proof sketch before the steps of a level, with the label "Sketch:". |
| `<hyp n="H1">...</hyp>` | A named assumption in the claim of a step "It suffices to assume", "Assume", or "Case". It shows on its own line. |
| `<sr>2.1</sr>` | A link to step 2.1, or with `H1` to an assumption, of the proof in the same section. With `sec="c2"`, the link goes to the proof of the section `c2`. The script stops with an error if the target does not exist. |
| `<repair title="T">...</repair>` | A Repair block. It tells how the proof changes a statement of the paper, and it can hold a figure. |
| `<pl>line 5</pl>` | A link to the row of line 5 in the pseudo-code of `MODEL_DOCUMENT`. The first number in the text gives the line. With `n="7"`, the link goes to line 7. |
| `<tip text="T">word</tip>` | A word with a dashed underline. On a wide screen, an icon in the right margin marks the note. A click on the word or on the icon shows the text `T`. On a narrow screen, the text opens in a box above the word. In print, the text of each note is in the right margin. The text can hold `<m>`, but no other marker and no quotes. |
| `<toc/>` | The table of contents, from the `h2` and `h3` headings that have an `id`. |
| `<appendix/>` | A table of the formal names of all `<src>` markers of the document, grouped by heading. |

A `<div class="paper">` holds a paragraph that compares the proof with the paper.
A `<p class="spec">` holds a paragraph that talks only about the formal files.
A `<ul class="defs colored">` is a list of definitions whose formulas get the colors of the pseudo-code.

## Names and links

The heading of a claim has the name of the claim in lowercase as its id.
The text of the heading starts with the name and a period.
An example is `<h3 id="c1">C1. Received DATA was sent</h3>`.
`CLAIM` in project.py gives the form of the names.
The section of the main theorem can have the id `theorem`.
A part of a document has the id `partA`, `partB`, and so on.

The script gives each `<dfn>` the id `def-` and its term, for example `def-reachable`.
It links the first use of each defined term in each section to its `<dfn>`.
It does this when the definition is in an earlier section or in `MODEL_DOCUMENT`.
It also links each name of a claim, "Part A", "Figure 2", "the appendix", and the words of `DOCUMENTS` that name another document.
A name in a heading, in a figure, in a link, or in its own section stays as it is.
Write the names as plain text.

## Math and colors

In math and in pseudo-code, `x_p` becomes `x` with the subscript `p`.
This works only after a letter. For a symbol such as ⊥, write `⊥<sub>h</sub>`, with no `<var>` in the subscript: the script makes `h` italic.
A single letter and a name with a subscript are italic, and so is each name of `VARIABLES`.
Other names are upright.
Write `&lt;` and `&gt;` for the signs "less than" and "greater than".

Each kind of `KINDS` in project.py has a color token.
`style.css` gives the color of each token in both themes.
The script colors the items of each kind in the math and in the pseudo-code.
In a figure, give the item the class `t-<token>`, or use `msg()` for a message.
The math words of `MATH_WORDS` are in italics and in the color `--math-word`.
In a figure text, `math_words()` shows a word between asterisks as a math word, for example `"is in the *propose* step"`.

## Check the documents

Run the check after each change:

```bash
python3 gen/build.py --check
```

The check builds the documents and then does these things:

* It runs the STE checker on the prose of each document, on the text of each figure, and on STYLE.md and README.md. `STE_CHECK` in project.py, or the environment variable `STE_CHECK`, gives the path of the checker.
* It finds the internal links that have no target.
* It writes a warning for each match of `WORD_LINTS` in the prose and in the figures, and of `MATH_LINTS` in the formulas.
* It writes a warning for a range of claims, such as "C1 to C3". It also warns about a math word in the prose that is not math.
* It writes a warning for a sentence with `PAPER_WORDS` outside a `<div class="paper">`, and for a term that a document uses before its `<dfn>`.
* It writes a warning for a paragraph about the formal files without `class="spec"`.
* It writes a warning for a proof that breaks a rule of "Structured proofs" in RULES.md. It checks the reference rule, the scope of each assumption, Q.E.D. as the last step of each level, the size of a level, a step without a proof, and a long proof without steps.
* It writes a warning for the words of a formula without the qualifier of `QUALIFIER_LINTS`, and for a Reminder of such a claim without it.
* It writes a warning for a word written two times in a row.
* It writes a warning when the arrows of a claim figure differ from the citations in the proofs.
* It writes a warning for a Reminder item about the section just before it. It also warns about a liveness claim, a formula with ◇ or ↝, without a figure after it.
* It writes a warning for a caption whose first sentence has no verb. `CAPTION_VERBS` in project.py adds the verbs of the domain.
* It writes a warning for a text color with a contrast below 4.5 on the background, in each theme. It also warns when the colors of two kinds are too close (`MIN_DISTANCE` in `build.py`), and when a token has no color.
* It writes a warning for a label of a figure that a line, a mark, or another label crosses. This part needs Google Chrome. Without Chrome, the summary says "skipped". A cold start of Chrome can take minutes. Thus use `--check --fast` while you edit, which skips this part, and run the full check before a review and before a commit.

The check stops with exit code 1 on an STE problem or a broken link. A warning does not stop it.

## Other options

* `--sections [REV]` prints the ids of the sections that changed since REV, the default is HEAD. A document that is new since REV gets each of its sections. The fresh reviewer starts on these sections.
* `--prose DOC` prints the prose of a document, with each formula replaced by `X`.
* `--palette [COLOR...]` prints each color token, or each candidate color `#rrggbb`, with its contrast, its hue, and the nearest token, in each theme. Use it to choose a new color.
* `--commit REV` reads the formal source at REV, in place of `COMMIT` of project.py.
* `--outline FILE` prints each definition of a formal file, with its line, its statement, and the comment above it. FILE is a path below `SOURCE`, or the end of one, for example `Spec.lean`. Use it to find the claims of a proof, in place of a search.
