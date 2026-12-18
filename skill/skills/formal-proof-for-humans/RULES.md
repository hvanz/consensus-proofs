# Rules for the text of the documents

These rules are for documents that explain a machine-checked proof to a person.
The reader knows the domain of the proof, but not the proof language and not the details of the system.
The STYLE.md of the project says who the reader is and what the reader knows.
Each rule removes something that this reader must decode.
The reason of a rule says what the reader must decode without the rule.
The examples come from documents that explain the TLA+ proofs of the Tendermint consensus protocol.

This file has the general rules. The file `gen/STYLE.md` of each project has the rules of its domain.
When the two files do not agree, `gen/STYLE.md` wins.
Read both files before you change a source file in `gen/src/`.
The fresh reviewer checks each changed section against both files.

`python3 gen/build.py --check` finds the cases of a rule marked "(check)", in the prose and in the text of the figures.
For a rule marked "(project lint)", the check finds only the words that `gen/project.py` lists.
Add the words of the domain to `gen/project.py` when you set up the project.
Add more words when a review finds a new case.

## Structure

* **Main claims only.** Explain the main claims of the machine-checked proof and why each claim is true.
  Leave out the lemmas that only help the prover.
  Reason: a prose version of each lemma gives a very long document. For example, the termination proof of Tendermint has more than 10,000 lines.
* **Known background.** Explain only what is new to the reader.
  For example, a reader of a consensus proof knows Byzantine faults, quorums, and partial synchrony.
  The text then explains only the mechanisms of the protocol, such as the locks and the timeouts.
  Give each general proof term, for example "inductive invariant", a plain definition at its first use.
  Give each symbol its usual name in its definition, for example "always" for □, "eventually" for ◇, and "leads to" for ↝.
  Reason: the reader then reads only what is new. With the usual name, the reader can read a formula in words and find the symbol in other texts.
* **Math, not the proof language.** Write each claim in math with quantifiers and sets.
  Leave out the operators, the keywords, and the module names of the proof language.
  A term of the proof language is correct in the text when it says exactly what the text means, for example "transition rule".
  The goal is a text that is easy to understand and exact, not a text without words of the proof language.
  Link each claim to its file and line in the formal source, and give the formal names only in an appendix.
  Reason: the reader does not know the proof language, but can still find the machine-checked version of each claim.
* **Layers of the proof.** Follow the layers of the machine-checked proof.
  For example, the agreement proof of Tendermint proves agreement on a small voting model first. Refinement steps then transfer it to the full model.
  Reason: the small model shows the main ideas without the details of the full model.
* **Statement boxes.** Put each claim in one box with the label Theorem, Claim, or Definition.
  Give each formula its words just below it, in a different format. In a claim with parts, write "and" between the parts.
  Reason: the reader must see which text is the formula, which text is its words, and how the parts combine.
* **Time in three forms** (check). Give each liveness claim and each claim with a time bound in three forms.
  First give the words with explicit times, then the formula, and then a timeline figure.
  Reason: a reader can take a temporal symbol, such as ◇, for the syntax of the proof language.
  The words and the timeline give the same claim without the symbols.
* **Block order.** The section of a claim has these blocks, in this order:
  1. the statement box and its formal references,
  2. a remark about the formal claim or about the paper, if necessary,
  3. the Reminder,
  4. the proof,
  5. the Insight.

  Reason: the reader first sees the claim, and then the earlier facts that its proof uses.
* **Notes about the formal source** (check). Put a paragraph that talks only about the formal files in `<p class="spec">`, which shows it in a muted style.
  Examples are the formal references of a claim, and a difference between the formal claim and the text.
  Put a sentence about the proof or a figure in a different paragraph.
  Reason: these paragraphs are for the reader who checks the formal source, and the other readers can skip them.
* **Reminder** (check). A Reminder lists at most four earlier definitions, rules, or claims that the proof uses, each with a link to its place.
  Leave out an item of the section just before it, because the reader just read that section.
  Reason: the reader does not have to search back for a fact that the proof uses.
* **Words of a Reminder** (project lint). A Reminder item uses the words of its fact, for example a claim, a definition, or a rule. A shorter form keeps the same qualifiers.
  The check warns when a qualifier lint of `gen/project.py` finds a qualifier in a claim but not in its Reminder.
  Start an item about a claim with the name of the claim and a colon, for example "C1: in each reachable state, ...". The check reads only items of this form.
  Reason: a Reminder with other words than its fact looks like a different fact.
* **Insight.** After each main claim and each repair, an Insight gives two or three points.
  Each point says why a rule or an assumption is necessary, what fails without it, or the main idea of the step.
  Reason: a proof shows that a claim is true, but not why each rule is necessary.
* **Repairs at the claim.** When the machine-checked proof changes a statement of the paper, show the change at that claim.
  Give the statement of the paper, a scenario figure of a counterexample, and the repaired statement.
  A counterexample can come from a run of a model checker, or from a proof step that failed.
  A table at the end of the document lists all the differences.
  Reason: the reader sees why the change is necessary at the place where the claim is used.
* **Own pseudo-code.** When the model is a protocol, give pseudo-code that agrees with the model.
  Add a column for the line numbers of the paper, and a note for each difference from the paper. Link each mention of a line to its row.
  Without a paper, number the lines of the pseudo-code in the first column. A row can give a range, for example `3–4`, for a rule with two lines.
  Give the items of the pseudo-code the colors of their kinds, as "Figures and colors" says.
  Reason: the reader can compare the model with the paper line by line.
* **Trust base.** One section tells what the machine checked and what the proof assumes.
  It names the proof checker, the assumed facts, and the steps that the checker did not check.
  It also gives the limits of the model-checker runs and the scope of the model.
  Examples of steps that the checker did not check are `sorry` in Lean and `OMITTED` in TLA+.
  When you can run the checker, give the axioms that it reports, for example the output of `#print axioms` in Lean.
  Reason: the reader must know what the proof gives and what it does not give.
* **Labels, not a guide.** Each block has a label that gives its kind, and no section explains the blocks.
  Reason: a reader who knows proofs reads a labeled block without a guide.
* **Static documents.** The documents have no JavaScript, and they follow the light or dark setting of the reader.
  On a wide screen, a tip is an icon in the right margin. A click on the word or on the icon shows its text.
  A hidden check box and CSS do this. In print, the text of each tip is in the right margin.
  Reason: static documents are easy to check and print well.
* **References to the appendix.** Write the marker `<src name="X" file="F"/>` for each formal name that a claim or a definition uses.
  Its reference is `[label:N]`, in a smaller font and in its own color.
  The label names the proof language, for example `tla` or `lean`, and `gen/project.py` gives it.
  N is the number of a row of the appendix. That row links to the file and the line at one fixed commit.
  Without a git remote, the row gives the path and the line as text.
  Reason: the documents explain specific formal files, and they must agree with these files.
  At a fixed commit, the line numbers stay correct when the files change.
  A file name and a line number in a sentence make the sentence long and hard to read.

## Statements

* **One word for each concept.** Use one word for each concept of the model, and use that word for nothing else.
  For example, call a condition with an effect, such as an "upon" clause, a transition rule, or a rule for short.
  A step is one use of a rule. Write "this condition" for the bound on delivery, not "rule".
  Reason: a word with two meanings makes the reader stop and choose one. For example, "rule" alone can mean a requirement on the protocol.
* **Claim, not Lemma.** Call each statement that a document proves a claim, with a name such as A1 or T5.
  Reason: the paper numbers its lemmas, and the formal source has many lemmas. A claim is not always one formal lemma.
  "Lemma T5" would look like Lemma 5 of the paper, or like one formal lemma.
* **Reference in the box.** Put the formal reference of a claim inside its statement box, at the right edge.
  With one formula, it is on the line of the label "Claim". With several parts, each part has its reference on the line of its label, for example (a).
  A `<p class="spec">` after the box holds only the other references and the notes about the formal files.
  Reason: the reader sees which formal theorem states which formula.
* **Name the idea.** The words below a formula name a known idea, and the formula gives the exact quantifiers.
  Examples are "eventually", "an infinite number of", and "no upper limit".
  An example is "Either a correct process eventually decides, or after GST the rounds of the correct processes have no upper limit".
  Reason: a reader who reads the quantifiers one by one must find the idea alone.
* **An infinite number** (project lint). For `□◇`, write "an infinite number of times", or "of rounds" when the proof counts rounds.
  Use this form, not "again and again".
  Reason: "again and again" can mean "several times", which does not give `□◇`.
* **State each restriction** (project lint). When a set of a formula excludes a usual case, the words of the formula say so.
  For example, the set V of values excludes nil. The words of `v ∈ V` then say "a non-nil value v", not "a value v".
  Reason: the reader reads each word with its usual meaning.
  For example, "value" can also mean nil, because a vote can be for nil. A claim about two prevote quorums "for values" is then false.
* **Name each case.** When a claim is true in several cases, name each case, for example "in the same round or in different rounds".
  Write each case as a fact, without "also" or "possibly".
  Reason: "also" makes one case look special, and "possibly" makes it look uncertain, but a claim states a fact for each case.
* **Bind near.** Put each quantifier of a formula next to the variables that it binds, for example `◇ someDecided ∨ ∀ b ∈ ℕ : ◇ (…)`.
  Reason: a quantifier far from its variables makes the reader check whether its position changes the meaning.
* **Names show their kind.** Give each kind of variable its own letters, and use the same letters in all formulas.
  For example, use b, r, and s for rounds, t and e for times, and c, p, and q for processes.
  Name a set by what it holds, for example CP and FP for the sets of correct and faulty processes.
  Give a local value its own name, for example t′ for a local time.
  In one claim, use each name for one thing only. The STYLE.md of the project lists the letters of each kind.
  Reason: the reader then knows the kind of each variable from its letter.
* **Names in math.** Write each variable, set, and formula in math, also in the prose, for example "the rounds <m>r</m> and <m>s</m>".
  Reason: the math font and the colors show that a name is a part of the model. The reader can then find the same name in the formulas.
* **Values of one kind** (project lint). Compare a value only with a value of the same kind.
  For example, compare a round with a round and a time with a time.
  Use a function between the kinds, such as `start(r)`, the time when the first correct process enters round r.
  If the formal claim compares values of two kinds, add a note that names the formal condition.
  Reason: values of two kinds have different units, so a comparison of the two reads as an error.
  For example, a round is a count and a time is a value of the clock.
* **The model as it is.** Describe the model and the proof as they are now.
  Show a weaker premise or an earlier form of a claim as an alternative, not as an older version.
  Reason: the reader cannot see the history of the formal files, and the history does not help to understand the proof.
* **Facts about the paper.** Check each fact about the paper in `gen/paper.md`, the transcript of the paper.
  Reason: a fact about the paper that nobody checked can be wrong, and the reader trusts it.
* **Faithful to the formal claim.** Each statement says what the linked formal theorem proves.
  If the statement differs, a note after the formal references says how.
  Reason: a reader who follows the link must find the same claim.

## Proofs

* **Proof sketch.** Start a proof with more than three steps with a sketch.
  A sketch is a short paragraph with the method, the idea, and the main steps.
  Give the method in the first sentence, for example "The proof is by contradiction".
  A lower level can also start with a sketch, when its steps do not show the idea.
  Reason: the reader then knows what each step of the proof is for, and a reader can read the sketch and skip the steps.
* **Proof only** (check). Put a remark about the paper or about the formal proof after the formal references and before the Reminder.
  Put each paragraph that compares the proof with the paper in a `<div class="paper">`, which gives it a background color.
  The check warns about a sentence that names the paper outside such a block.
  Reason: a remark in a proof is between two steps, and the reader must find where the proof continues. The color makes the comparisons easy to find.
* **Define once.** Mark a term with `<dfn>` where the text defines it, also in a proof. The section "Definitions" gives the order of the definitions.
  Put a detail that only some readers need in a `<tip>`, and keep the main text short.
  Reason: the reader finds each definition at its mark, and a term that a proof defines is easy to miss.
* **Links for navigation.** Link each mention of a place in the documents, so that the reader can move by the links.
  The script links the names of claims, parts, and figures. It also links "the appendix" and the names of the other documents.
  Write a list of claims in full, for example "T5, T6, and T7", not "T5 to T7".
  Link each other mention by hand, for example "a table at the end of the document".
  When the next lines name each claim, give only the number of claims, for example "The proof has ten claims in five parts".
  The check finds each internal link without a target.
  Reason: the documents are for navigation. A range hides the names between its ends, so these names get no link.
* **Link to a far definition.** The script links the first use of each defined term in each section to its `<dfn>`.
  It does this when the definition is in an earlier section or in another document.
  Link a short form by hand, with `class="term"`, for example "rule" for "transition rule".
  Each `<dfn>` gets the id `def-` and its term, for example `#def-refines`.
  Use a link, not a Reminder. A Reminder is for the facts that one proof uses.
  Reason: a link costs nothing to a reader who remembers the term, and a Reminder repeats the definition for each reader.
* **Things of the domain act** (project lint). The subject of a sentence is a thing of the domain, for example a process, a message, or a value.
  For example, write "the current time" for `now`, "was sent" for "is in sent", and "each correct process receives" for "the deliveries".
  A sentence that compares a value with the clock can use `now`.
  Reason: a formal name as the subject makes the reader learn the model.
* **Each event has its reason.** Say why each event of a run occurs, for example "weak fairness makes it occur".
  Reason: an event without its reason looks like an extra assumption.
* **A fact, not a condition.** When a condition is always true, write it as a fact and give its reason.
  An example is "A first entry into round r is never a round skip, so it is always the precommit timeout of round r − 1".
  Reason: "If X" tells the reader that X can be false, and the reader then looks for the other case.
* **Change each use.** When you change a phrase, change the same phrase in the near sentences, the Reminders, the figures, and the table of differences.
  Reason: an old phrase near the change gives the same thing in different words, and the reader looks for a difference.

## Structured proofs

The proofs follow Leslie Lamport, [How to Write a 21st Century Proof](https://lamport.azurewebsites.net/pubs/proof.pdf) (2011).
Many machine-checked proofs have the same structure, for example a proof in TLAPS, or a Lean proof with `have` steps.

* **Numbered steps** (check). A proof with more than three sentences is a list of numbered steps.
  Each step states one fact and has its own proof. A shorter proof stays one paragraph.
  Reason: in a prose proof, the reader cannot tell if a sentence states a new fact or gives the reason for an earlier fact.
  With steps, the reader can also read only the facts and skip their proofs.
* **Levels.** The proof of a step can again be a list of steps: step 2.1 is the first step of the proof of step 2.
  A lower level is in an open `<details>` element.
  Reason: more detail does not hide the structure, because the reader can close a level and read the level above it. The open element also prints.
* **Q.E.D. last** (check). The last step of each level is "Q.E.D.", and its proof says how the earlier steps give the goal of the level.
  Reason: a proof cannot stop at a fact that is not its goal. Lamport found a published proof that never said why it proved its theorem.
* **Level size** (check). A level has at most 10 steps.
  Reason: Lamport finds a level with 4 to 10 steps the easiest to read.
* **Forms of words.** Write the claim of a step in one of these forms:
  * "It suffices to assume H and prove G", or "It suffices to prove G". The goal of the rest of the level becomes G. The proof of the step shows that G gives the earlier goal.
  * "Assume H. Prove G." The assumption H holds only in the proof of this step.
  * "Case: F." It means "Assume F. Prove the goal." The Q.E.D. step shows that the cases cover all possibilities.
  * "Pick x with P(x)." The proof of the step shows that such an x exists.
  * "Let x be e." This step defines x for the rest of the level, and it has no proof.
  * Any other claim is a simple fact.

  Start a proof by contradiction with "It suffices to assume ¬F and prove a contradiction".
  This step has no proof, because its claim already gives the method.
  Reason: each form has a fixed meaning and a fixed proof obligation, so the reader knows what the proof of the step must show.
  In prose, the scope of an assumption is not clear.
* **Name the assumptions.** Give each assumption of a step a name H1, H2, and so on, which is unique in the proof.
  The assumption F of a step "Case: F" can also have a name. Its sub-steps then cite that name, because the reference rule does not let a step cite the step that contains it.
  Reason: a step can then cite the exact assumption that it uses.
  Lamport writes 1.1 and 1.2 for the assumptions of step 1, but in these documents 1.1 is also the name of a step.
* **Reference rule** (check). The proof of a step cites only the earlier steps of its own level and the earlier steps of each level above it.
  The assumptions of "It suffices to assume" hold in the later steps of its level. The assumptions of "Assume" hold in the proof of that step.
  A sketch and a figure caption can name any step.
  Reason: a step can use assumptions that do not hold at the place of the citation.
  A reference to a step in another part of the proof also goes outside the hierarchy, and the reader must search for it.
* **Cite each fact.** The proof of a step without sub-steps names each fact that it uses.
  An example is "By 2, H1, A1 (b), and the rule PrevoteValue".
  A fact can be a step, an assumption, an earlier claim, a rule, or a fact of the model, such as weak fairness.
  Reason: the reader does not have to find which earlier facts a sentence uses.
* **Step numbers only.** Cite a step of a proof by its number only, for example "by 2.1".
  Write "proof step 2" when a word is necessary, and "case 4" for a step of the form "Case".
  Reason: the word "step" often has a meaning in the domain already, for example the propose step of a protocol or a step of the model.
  A third meaning makes the reader stop and decide which one it is.
* **Depth.** Stop at the level where a reader who knows the domain sees why the step is true.
  The formal reference of a step goes to the lower levels.
  Reason: the machine-checked proof has all the levels, and the document explains only the main claims.

## Definitions

* **Purpose first.** Before a group of terms, say in one sentence why the text needs them.
  Then give the intuition in one sentence: what the defined thing makes possible.
  An example is "In such a round, each correct process receives the proposal and the votes before its timers expire, so the round can decide".
  Write "such a round", not the term, because the term is not defined yet. Give an invariant the same intuition after its statement.
  An example is "This invariant gives a lower limit on how early a process can enter a round".
  Reason: without a purpose, the reader keeps each new term in mind and does not know where the text uses it.
* **Parts before the whole** (check). Define a term before its first use, and define its parts before it.
  Put the parts in the order in which the whole uses them.
  The plan of a document or of a part, and a sentence with "defined below", can name a term earlier.
  Reason: a reader who sees a term before its definition must search forward or guess.
* **Say the kind.** Say what kind of thing a term is. Examples are a step, a time, a duration, a state, a property of one state, and a process.
  Reason: the reader cannot read a formula when the kind of a term is not known.
* **Say which state.** A property of one state that describes an event also says which state: the state at the time of the event.
  An example is "The current time is entry_p(r), so the state is at the entry of p".
  Reason: without it, the condition on the time looks like a repetition of the event.
* **One name for each thing.** Use the notation of the document everywhere, for example `entry_p(r)`.
  A proof can give a short local name, such as e, if it says what the name stands for.
  Say it before the first use of the name, for example "at the time e = entry_p(r)", also in the words of a statement.
  Use the defined terms again in the words of a formula. Remove a name that only stands for one formula.
  Reason: a second name for one thing makes the reader look for a second thing.
* **Say it once.** Each term has one `<dfn>`.
  The sentence before a Definition box gives the term and its purpose, and it does not repeat the clauses.
  Reason: when two places give the same clauses, the reader compares them to find a difference.
* **No repeated facts.** Delete a sentence that only repeats what a formula, the next sentence, or a figure already says.
  Say the kind of a term in a sentence that the text needs for another reason.
  An example is "Thus a late entry occurs at least one full precommit timeout of round r − 1 after GST".
  Reason: the reader reads the same fact two times.
* **List the conditions.** Put three or more conditions of a definition in a list, with one condition in each item.
  Reason: the reader can then count the conditions and find each one.
* **One purpose for each block.** A Definition box (`<stmt label="Definition" name="N">`) gives the formal definition, with a formula and its words.
  A figure gives a picture, an Insight gives a consequence, and a `<div class="paper">` gives the comparison with the paper.
  Reason: the reader then knows what each kind of block gives.
* **A figure for a complex definition.** Give a definition a figure when its formula has more than three conditions.
  Also give it a figure when it has conditions on values of two kinds, for example rounds and times. Put the figure just after the definition box.
  Reason: the reader must otherwise build the picture from the formula alone.
* **A figure that contrasts.** Show a case where a condition is true and a case where it is false.
  Give a timeline figure to a definition that compares times.
  Draw each part of a figure as its own kind of thing. For example, a duration must not look like a timer.
  Reason: a figure with one case does not show what the condition excludes.

## Figures and colors

* **One color for each kind.** Give each kind of item one color, the same in all figures, in the pseudo-code, and in the math.
  `gen/project.py` lists the kinds and their patterns, and `gen/style.css` gives their colors.
  Give related kinds near colors, and give two groups of kinds two families of colors, for example cool and warm.
  For example, the messages of Tendermint are magenta and pink, and the two votes are one pink in two shades.
  The variables of Tendermint have earth colors. Color only the name of an item, for example the name of a message.
  The script colors the items in the math. In a figure, give each such item the class of its color.
  Reason: the reader then finds the same item in the same color everywhere, and the near colors show which items are related.
  With many unrelated colors, the reader cannot tell a message from a variable.
* **Math words** (check). Write each math word of `gen/project.py` as math, also in the prose, for example "the <m>propose</m> step".
  The math shows these words in italics and in a color of their own, also in the figures.
  For example, the math words of Tendermint are its step names: propose, prevote, precommit, and decided.
  Reason: one word can name several things, and the style shows which thing it is. For example, "prevote" names a step, a message, and an action.
* **Contrast and distance** (check). Give each text color a contrast of at least 4.5 on the background, in both themes.
  Keep the colors of two kinds far enough apart that the reader can tell the kinds apart.
  `build.py --palette` gives the contrast and the distances, and `MIN_DISTANCE` in `build.py` gives the limit.
  Reason: 4.5 is the limit of WCAG level AA for normal text, and two near colors look like one kind.
* **Clear labels** (check). Keep each label of a figure clear of lines, marks, and other labels. This check needs Google Chrome.
  Reason: a line across a label makes the label hard to read.
* **Captions** (check). Start each caption with a full sentence, for example "This figure shows the lock-shift run."
  Reason: a caption that starts with a noun, such as "The lock-shift run.", is a fragment, and the reader must guess its verb.
* **Numbered events.** Number the events of a scenario figure, and use the same numbers in the text.
  Draw a run that a model checker or the formal model gives, not a run from memory.
  Reason: the reader can then find each event from its number. A run from memory can break a rule of the model.
* **Claim figures** (check). A figure of the claims has an arrow from a claim to each claim whose proof cites it.
  Make the arrows from the citations in the formal proof, and give them as data in `CLAIM_GRAPHS` of `gen/diagrams.py`.
  The check compares them with the citations in the proofs of the document.
  A claim that almost all proofs use can go in the caption, as an "implied" claim, without arrows.
  Reason: a figure made from a summary copies the errors of the summary.

## Words

* **STE** (check). The prose uses ASD-STE100 Simplified Technical English.
  The check runs the STE checker on the prose and on the text of the figures. It also warns about a word written two times in a row.
  Reason: STE makes technical writing clearer, and a proof must be exact.
* **Name the referent.** Write the full name of the thing that a sentence is about.
  Examples are "the machine-checked proof" when the paper also has a proof, and "the four conditions as a property of one state".
  A short reference such as "this form" or "the last part" is correct only when its thing is in the same sentence.
  Reason: a short reference makes the reader stop and look for its thing.
* **Words of the paper** (project lint). Use the words of the paper for the things of the domain, without a note about other names.
  For example, write "process" and "correct", as the Tendermint paper does, not "validator" and "honest".
  Attach an adjective that can have a second meaning to its thing, for example "the lock round of a correct process", not "a correct lock".
  Reason: the reader can then compare the text with the paper word for word.
* **Names that say what a thing holds.** Give a thing a name that says what it holds. Give the special name of the domain in one note.
  For example, write "prevote quorum" for 2f + 1 or more prevotes for one value in one round, and give the name "polka" in one note.
  Reason: the words say what the set holds, and the reader does not know the special names of the domain.
* **Documents.** Call the HTML files "documents", not "pages".
  Reason: the files are HTML, but they are not web pages.
* **Rule names.** Give each rule of a model a name of one word in CamelCase, for example PrecommitValue and PrevoteNil.
  Reason: a name of plain words, for example "Precommit a value", reads as part of the sentence.
* **Titles.** Capitalize only the first word of a title.
  Reason: this is the style of the author.
