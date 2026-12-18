# Generator of the explanatory documents

This folder holds the script that makes the documents in `tendermint/tla/docs/explain/`.
The documents explain the machine-checked proofs of Tendermint to readers who do not know TLA+.

## Build the documents

Run the script from any directory:

```bash
python3 tendermint/tla/docs/explain/gen/build.py
```

The script needs Python 3 and git.
It uses only the Python standard library.

The script reads the TLA+ files from the submodule `external/formal-tendermint`.
Run `git submodule update --init` first.
By default, the links go to the commit of the submodule.
To link to another commit of the submodule, use `--commit REV`.
The script reads the TLA+ files from that commit with git.
Thus a local change that is not committed does not change the links.
If the commit is not in `origin/master` of the submodule, the script writes a warning, because the links can then fail on GitHub.

## Files

* `build.py` reads each source file, expands its markers, and writes the document.
  `build.py --where NAME` prints the file and the line of a TLA+ name at the commit.
* `diagrams.py` draws the SVG diagrams. Each diagram is one function.
* `figcheck.py` finds the labels of the figures that a line, a mark, or another label crosses. It opens the built documents in headless Chrome. The check runs it.
* `shot.py` makes a screenshot or a PDF of one part of a built document, for a visual check. `--select CSS` shows only the matches, and `--theme both` writes a light and a dark screenshot in one run. Run `python3 shot.py --help` for the options.
* `STYLE.md` gives the rules for the text of the documents.
* `style.css` gives the style of the documents, with a light theme and a dark theme.
* `src/<document>.html` holds the text of each document, with markers.

## Markers in the source files

The source files are HTML fragments.
The script expands these markers:

| Marker | Result |
|---|---|
| `<tla name="X" file="F.tla"/>` | A reference `[tla:N]` to row N of the appendix of the document, in a smaller font and in the color `--tla-ref`. The row links to the definition of `X` in `F.tla` at the commit. A generated appendix (`<appendix/>`) has each TLA+ name once, in the order of its first use. A written appendix, a section with the id `appendix`, has the names of its own `<tla>` markers, in their order. The script stops with an error if a name in the text is not in the written appendix. |
| `<m>...</m>` | Inline math. |
| `<mb>...</mb>` | Display math. A line can break only where the source has three spaces. |
| `<mb label="(a)">...</mb>` | Display math with a label on the left. |
| `<mb>...</mb><tla .../>` | Display math with TLA+ references at the right edge. Write the `<tla>` markers just after `</mb>`. In a statement box with one formula, the references go to the line of the label. |
| `<pseudo>...</pseudo>` | Pseudo-code. Each line has the lines of the paper, a `\|`, and the code. Two spaces of indentation give one level. The messages, the lock variables, the decision, and the timeouts have the colors of the figures. STYLE.md, rule "Figures", gives the meaning of the colors, and `style.css` gives their values. A legend above the table gives the colors. |
| `<fig name="N">caption</fig>` | The diagram `N` of `diagrams.py`, with a numbered caption. |
| `<insight><li>...</li></insight>` | An Insight block. |
| `<reminder><li ref="#id">...</li></reminder>` | A Reminder block. The attribute `ref` adds a link to the definition. |
| `<note title="T">...</note>` | A note. The title is optional. |
| `<stmt label="L">...</stmt>` | A statement with a label, for example "Claim". With `name="N"`, the top line is "Label: N.", for example with the term that a definition defines. Then a `<p>` before the first formula goes on the same line. In a statement, a `<p>` just after an `<mb>` holds the words for that formula. The document shows the formula on a shaded panel and its words below it in a smaller font. In a claim or a theorem with parts, a line with "and" is between two parts. |
| `<stmt label="Claim (a)" id="X">...</stmt>` | A statement with an anchor. Use it to split a claim into parts with their own proofs. The proof after it uses `X` for its step ids, so two proofs in one section do not share ids. |
| `<proof>...</proof>` | A proof, with a label and an end mark. It holds one paragraph, or a list of numbered steps. |
| `<step n="2.1">claim ...</step>` | A numbered step of a proof. The claim ends at its `<pf>`, its `<sketch>`, its first sub-step, or a paragraph. A step with sub-steps shows them in an open `<details>` element, and the reader can close it. The script stops with an error if the number is not the next number of its level. |
| `<pf>...</pf>` | The proof of a step that has no sub-steps, with the label "Proof:". |
| `<sketch>...</sketch>` | A proof sketch before the steps of a level, with the label "Sketch:". |
| `<hyp n="H1">...</hyp>` | A named assumption in the claim of a step "It suffices to assume" or "Assume". It shows on its own line, after "H1:". |
| `<fact n="P">...</fact>` | A named fact that the step proves, in a claim with several facts. It shows on its own line, after "(P)" in italics. A step can cite it as an assumption. |
| `<sr>2.1</sr>` | A link to step 2.1, or with `H1` to an assumption, of the proof in the same section. With `sec="t2"`, the link goes to the proof of the section `t2`. The script stops with an error if the target does not exist. |
| `<repair title="T">...</repair>` | A Repair block. It tells how the proof changes a statement of the paper, and it can hold a figure. |
| `<pl>line 29</pl>` | A link to the row of line 29 in the pseudo-code of the protocol document. The first number in the text gives the line. With `n="21"`, the link goes to line 21. |
| `<tip text="T">word</tip>` | A word with a dashed underline. On a wide screen, an icon in the right margin, at the line of the word, marks the note. A click on the word or on the icon shows the text `T` next to the icon, and a second click hides it. On a narrow screen, the text opens in a box above the word on hover, on keyboard focus, or after a click. In print, the text of each note is in the right margin. The text cannot hold markers or quotes. |
| `<toc/>` | The table of contents, from the `h2` and `h3` headings that have an `id`. |
| `<appendix/>` | A table of the TLA+ names of all `<tla>` markers of the document, grouped by heading. |

The script gives each `<dfn>` the id `def-` and its term, for example `def-refines`, so that a link can go to the definition.

The script links the first use of each defined term in each section to its `<dfn>`. It does this when the definition is in an earlier section or in the protocol document. It also links each name of a claim of the same document to its section. It links "T1 (b)" to the part (b) when this part has its own id. It also links "Part B", "Figure 2", "the appendix", and "the agreement proof" or "the termination proof" in another document. A name in a heading, in a figure, in a link, or in its own section stays as it is. Write the names as plain text.

A `<div class="paper">` holds a paragraph that compares the proof with the paper. The document shows it on a colored background.

In the math of each document, each message name and each variable of a process has the color of the pseudo-code. The variables are round, step, decision, the lock, and the valid value. The variables of the model, now, sent, rcvd, entry, entered, and sendTime, have one brown color of their own.

In math, the step names propose, prevote, precommit, and decided are in italics and in green. Write a step name in the prose as math, for example `<m>propose</m>`. In a figure text, `steps()` in `diagrams.py` shows a word between asterisks as a step name, for example `"is in the *propose* step"`.

A `<ul class="defs colored">` is a list of definitions whose formulas get the colors of the pseudo-code. The Notation list of the protocol document uses it.

A `<p class="spec">` holds a paragraph that talks only about the TLA+ files, for example the TLA+ links of a claim. The document shows it in a muted style.

The script stops with an error if a `<tla>` marker names something that the TLA+ files do not define.
The attribute `file` is necessary if two files define the same name.
The attribute `hide` records the name but shows no link.

Each row of the pseudo-code that starts a rule gets an anchor `L<n>` for each line `n` of the paper in its first column.
If an earlier row already has line `n`, the anchor is `L<n>b`.
The script stops with an error if a `<pl>` marker, or a `ref` of a Reminder item, names a line that has no anchor.

In math and in pseudo-code, `x_p` becomes `x` with the subscript `p`.
A single letter and a name with a subscript are italic.
Other names are upright.
Write `&lt;` and `&gt;` for the signs "less than" and "greater than".

## Check the documents

Run the check after each change, with the STE checker of the skill:

```bash
STE_CHECK=skill/skills/formal-proof-for-humans/ste-check/check.py python3 tendermint/tla/docs/explain/gen/build.py --check
```

The check builds the documents and then does these things:

* It runs the STE checker on the prose of each document, on the text of each figure, and on STYLE.md and README.md. The environment variable `STE_CHECK` gives the path of the checker.
* It finds the internal links that have no target.
* It writes a warning for each TLA+ word, for "validator" and "honest", and for each round that the text compares with a time. This lint also reads the figures.
* It writes a warning for a sentence about the paper outside a `<div class="paper">`, and for a term that a document uses before its `<dfn>`.
* It writes a warning for a step name in the prose that is not math.
* It writes a warning for H or F as the name of a set of processes in a formula.
* It writes a warning for a paragraph about TLA+ locations without `class="spec"`.
* It writes a warning for a proof that breaks a rule of "Structured proofs" in STYLE.md. It checks the reference rule, the scope of each assumption, Q.E.D. as the last step of each level, the size of a level, a step without a proof, and a long proof without steps.
* It writes a warning when the words of a formula with `∈ V` say "value" without "non-nil". It also warns when the Reminder of such a claim lacks "non-nil".
* It writes a warning for a word written twice in a row.
* It writes a warning when the arrows of a claim figure differ from the citations in the proofs. The arrows are in `CLAIM_GRAPHS` of `diagrams.py`.
* It writes a warning for a text color in `style.css` with a contrast below 4.5 on the background, in each theme. It also warns when the colors of two kinds of items are too close (`MIN_DISTANCE` in `build.py`).
* It writes a warning for a label of a figure that a line, a mark, or another label crosses. This part needs Google Chrome, and it is skipped without it.

The check stops with exit code 1 on an STE problem or a broken link. A warning does not stop it.
The rules for the text are in [STYLE.md](STYLE.md).

The option `--sections [REV]` prints the ids of the sections that changed since REV, the default is HEAD. The skill `explain-review` uses it to start the reviewer on these sections.

The option `--prose DOC` prints the prose of a document, with each formula replaced by `X`.

The option `--palette [COLOR...]` prints each color token, or each candidate color `#rrggbb`, with its contrast, its hue, and the nearest token, in each theme. Use it to choose a new color.
