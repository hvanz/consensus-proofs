# Writing rules of the explanatory documents

The reader knows consensus protocols, but not TLA+ and not the details of Tendermint.
Each rule below removes something that this reader must decode.
The reason of a rule says what the reader must decode without the rule.
It often also gives the question of the reviewer that caused the rule.
A reason marked "(inferred)" is a guess of the writer, and the reviewer did not make sure of it yet.
Read these rules before you change a source file in `src/`.
The `explain-reviewer` agent checks a changed section against them.
`python3 build.py --check` finds the mechanical cases (the words marked "check" below), in the prose and in the text of the figures.

## Structure

* **Main claims only.** Explain the main claims of the machine-checked proof and why each claim is true.
  Leave out the lemmas that only help the prover.
  Reason: a prose version of each lemma gives a very long document, because the termination proof has more than 10,000 lines.
* **Known background.** The reader knows Byzantine faults, quorums and their intersection, and partial synchrony with GST.
  Explain only the mechanisms of the protocol, for example the locks, the valid values, the round skips, and the timeouts.
  Give each general proof term, for example "inductive invariant", a plain definition at its first use.
  Give each symbol its usual name in its definition, for example "always" for □, "eventually" for ◇, and "leads to" for ↝.
  Reason: the reader then reads only what is new.
  With the usual name, the reader can read a formula in words and find the symbol in other texts.
  The reviewer asked for the names of the temporal operators.
* **Math, not TLA+.** Write each claim in math with quantifiers and sets, without TLA+ operators or module names.
  A TLA+ term is allowed in the text when it says exactly what the text means, for example "transition rule".
  The goal is a text that is easy to understand and exact, not a text without TLA+ words.
  Link each claim to its TLA+ file and line, and give the TLA+ names only in an appendix.
  Reason: the reader does not know TLA+, but can still find the machine-checked version of each claim.
  The reviewer chose math over a form with words and only a few symbols.
* **Layers of the proof.** Follow the layers of the machine-checked proof.
  For example, the agreement document proves agreement on a voting core first, and then transfers it to the full model with refinement steps.
  Reason: the voting core shows the main ideas without the rounds, the steps, and the timers.
* **Statement boxes.** Put each claim in one box with the label Theorem, Claim, or Definition.
  Give each formula its words just below it, in a different format.
  In a claim with parts, write "and" between the parts.
  Reason: the reader must see which text is the formula, which text is its words, and how the parts combine.
  The reviewer found the same format for both confusing, and asked if the parts of a claim are a conjunction.
* **Time in three forms.** Give each liveness claim and each claim with a time bound in three forms.
  First give the words with explicit times, then the formula with □, ◇, and ↝, and then a timeline figure.
  Reason: a reader can take the temporal symbols for TLA+ syntax, and the words and the timeline give the same claim without them.
  The reviewer asked for the three forms.
* **Block order.** The section of a claim has these blocks, in this order:
  1. the statement box and its TLA+ links,
  2. a remark about the TLA+ claim or about the paper, if necessary,
  3. the Reminder,
  4. the proof,
  5. the Insight.

  Reason: the reader first sees the claim, and then the earlier facts that its proof uses.
  The reviewer moved the claim before the Reminder.
* **TLA+ notes** (check). Put a paragraph that talks only about the TLA+ files in `<p class="spec">`, which shows it in a muted style.
  For example, the TLA+ links of a claim, or a difference between the TLA+ claim and the text.
  Put a sentence about the proof or a figure in a different paragraph.
  Reason (inferred): these paragraphs are for the reader who checks the TLA+ files, and the other readers can skip them.
  The reviewer asked for a muted style for these paragraphs.
* **Reminder.** A Reminder lists at most four earlier definitions, rules, or claims that the proof uses, each with a link to its place.
  It does not repeat an item of the section just before it.
  Reason: the reader does not have to search back for a fact that the proof uses.
  The reviewer asked for blocks with the earlier concepts and proofs that a step uses.
* **Reminder of a claim** (check). A Reminder item of a claim uses the words of the claim, or a shorter form with the same qualifiers.
  The check warns when the claim says "non-nil" and its Reminder does not, and when a word is written twice in a row.
  Reason: a Reminder with other words than its claim looks like a different fact.
  The user found "two processes that decided decided the same value", which was not the words of A6 (b).
* **Insight.** After each main claim and each repair, an Insight gives two or three points.
  Each point says why a rule or an assumption is necessary, what fails without it, or the main idea of the step.
  Reason: a proof shows that a claim is true, but not why each rule is necessary.
  The reviewer asked for blocks like the Insight blocks of the Explanatory output style of Claude Code.
* **Repairs at the claim.** When the machine-checked proof changes a statement of the paper, show the change at that claim.
  Give the statement of the paper, a scenario figure of the failing model-checker run, and the repaired statement.
  A table at the end of the document lists all the differences.
  Reason: the reader sees why the change is necessary at the place where the claim is used.
* **Own pseudo-code.** Give pseudo-code that agrees with the model, with a column for the line numbers of the paper.
  Add a note for each difference from the paper.
  Link each mention of a line to its row.
  Give the messages, the locks, the decision, and the timeouts the colors of the figures.
  Give the round, the step, and the decision one color, and the valid value and round another color.
  Use these colors also in the messages.
  Reason: the reader can compare the model with the paper line by line.
  The reviewer asked for the links and the colors.
* **Trust base.** One section tells what the machine checked and what the proof assumes.
  It names the proof checker, the assumed facts, the limits of the model-checker runs, and the scope of the model.
  Reason: the reader must know what the proof gives and what it does not give.
* **Labels, not a guide.** Each block has a label that gives its kind, and no section explains the blocks.
  Reason: the readers know consensus proofs and do not need a guide to the blocks.
  The reviewer deleted the section "How to read the pages", because it was not necessary for these readers.
* **Static documents.** The documents have no JavaScript, and they follow the light or dark setting of the reader.
  On a wide screen, a tip is an icon in the right margin. A click on the word or on the icon shows its text.
  A hidden check box and CSS do this. In print, the text of each tip is in the right margin.
  Reason: static documents are easy to check and print well, and the reviewer wants to print them.
  The reviewer asked to hide the text of each tip behind an icon until a click.
* **Figures.** Give each kind of item one color, the same in all figures and in the pseudo-code.
  Give the messages magenta and pink: the proposal magenta, and the two votes one pink in two shades. The colors then show which messages are votes.
  Give the variables earth colors: round, step, and decision one olive, the two lock variables one rust, and the two valid variables one ochre.
  Give the variables of the model one brown: now, sent, rcvd, entry, entered, and sendTime.
  Reason: they are variables, but the pseudo-code does not have them. Thus their color is near the earth colors, but different. The user asked for this.
  Reason: the messages are cool and the variables are warm, so a reader can tell a message from a variable before the kind.
  Color only the name of a message, for example PROPOSAL.
  Use the same colors in the formulas of the Notation list.
  Write each step name as math, also in the prose, for example "the <m>propose</m> step" (check).
  The step names are propose, prevote, precommit, and decided. The math shows them in italics and in green, also in the figures.
  Give each text color a contrast of at least 4.5 on the background, in both themes (check).
  Keep the colors of two kinds of items far apart, so that the reader can tell the kinds apart (check). `build.py --palette` gives the distances.
  Keep each label of a figure clear of lines, marks, and other labels (check).
  Number the events of a scenario figure, and use the same numbers in the text.
  Reason: the reader can then find each item from its color and each event from its number.
  With many unrelated colors, the reader cannot tell a message from a variable.
  The reviewer found that the colors of the pseudo-code mixed up, and asked for fewer colors.
  The reviewer asked for the message colors of the simulator, and for color only on the name of a message.
  The words "prevote" and "precommit" name a step, a message, and an action, and the style shows which one is the step (inferred).
  The reviewer asked for italics and a green color for the step names in all documents.
  A text with less contrast is hard to read, and 4.5 is the limit of WCAG level AA for normal text.
* **Colors in math.** In the math of each document, each message name and each variable of a process has the color of the pseudo-code. The script adds the colors.
  In a figure, give each message name and each variable of a process the class of its color too.
  Reason: the reader then sees the same message or variable in the same color in the pseudo-code, the text, and the figures.
  The user asked for the colors of the pseudo-code in all documents, for messages and for variables.
* **Claim figures** (check). A figure of the claims has an arrow from a claim to each claim whose proof cites it.
  Give the arrows as data in `CLAIM_GRAPHS` of `diagrams.py`. The check compares them with the citations in the proofs.
  A claim that almost all proofs use can go in the caption, as an "implied" claim, without arrows.
  Reason: a figure made from a summary copies the errors of the summary.
  The first claim figure of the agreement document came from a list that left out five uses.
  The termination figure had an arrow from T9 to T10, but T10 does not use T9.
* **References to the appendix.** A reference to a TLA+ definition is `[tla:N]`, in a smaller font and in its own color.
  N is the number of a row of the appendix, and that row links to the file and the line at one fixed commit.
  Reason: the documents explain specific TLA+ files, and they must agree with these files.
  At a fixed commit, the line numbers stay correct when the files change.
  The file names and the line numbers were long, and they took attention from the text, also in a smaller font.
  The reviewer asked for the numbers of the appendix and for a color of their own.

## Statements

* **Transition rule.** Call a condition with an effect, such as an "upon" clause of the pseudo-code, a transition rule, or a rule for short.
  Use the full name in its definition and in headings. A step is one use of a rule.
  Use "rule" for nothing else, for example write "this condition" for the bound on delivery.
  Reason: "rule" alone can mean a requirement on the protocol. "Transition" says that the rule allows a change of state.
  "Action" in TLA+ also covers the delivery and the tick, and "step" is one change of state, not the rule that allows it.
  The user chose "transition rule, or rule for short".
* **Claim, not Lemma.** Call each statement that a document proves a claim, with a name such as T5 or A1.
  Reason: the paper numbers its lemmas, and the TLA+ files have many LEMMA steps. A claim is not always one TLA+ lemma.
  "Lemma T5" would look like Lemma 5 of the paper, or like one TLA+ lemma.
  The user chose "Claim" for these reasons.
* **Reference in the box.** Put the TLA+ reference of a claim inside its statement box, at the right edge. With one formula, it is on the line of the label "Claim". With several parts, each part has its reference on the line of its label, for example (a).
  A `<p class="spec">` after the box holds only the other references and the notes about the TLA+ files.
  Reason: the reader sees which TLA+ theorem states which formula.
  The user asked to move the references from the paragraph below the box into the box.
* **Name the idea.** The words below a formula name a known idea, and the formula gives the exact quantifiers.
  Examples are "eventually", "an infinite number of", and "no upper limit".
  An example is "Either a correct process eventually decides, or after GST the rounds of the correct processes have no upper limit".
  Reason: a reader who reads the quantifiers one by one must find the idea alone.
  The reviewer found the form with "no upper limit" easier to read than a form with "any round b".
* **An infinite number** (check). For `□◇`, write "an infinite number of times", or "of rounds" when the proof counts rounds. Do not write "again and again".
  Reason: "again and again" can mean "several times", which does not give `□◇`.
  The user asked for a more exact form.
* **Non-nil values** (check). When a formula has `v ∈ V`, its words say "a non-nil value v", not "a value v".
  Reason: V excludes nil, but in the text "value" can also mean nil, because a vote can be for nil.
  Without "non-nil", a claim about two prevote quorums "for values" is false.
  A quorum for nil and a quorum for a value can exist in one round.
  The user asked for "non-nil" in A1, then in the other claims, and then in A6 (a).
* **Name each case.** When a claim is true in several cases, name each case, for example "in the same round or in different rounds".
  Do not write "also" or "possibly" for a case.
  Reason: "also" makes one case look special, and "possibly" is a hedge, but a claim states a fact for each case.
  The user asked about "also in different rounds" in A6 (a).
* **Bind near.** Put each quantifier of a formula next to the variables that it binds, for example `◇ someDecided ∨ ∀ b ∈ ℕ : ◇ (…)`.
  Reason: a quantifier far from its variables makes the reader check whether its position changes the meaning.
  The reviewer asked if two positions of `∀ b` give equivalent formulas.
* **Names show their kind.** Use b, r and s for rounds, t and e for times, and c, p and q for processes.
  Use ℓ for the round of a lock, σ for a state, and d only for the dominator of the termination proof.
  When a claim needs more times, use t₁ and t₂.
  Use CP and FP for the sets of correct and faulty processes (check).
  Give a local time its own name, for example t′.
  In one claim, use each name for one thing only.
  Reason: the reader then knows the kind of each variable from its letter.
  The reviewer asked what "with b = t" means, because b is a round and t is a time.
  The names H and F came from "honest" and "faulty", but the documents do not use the word "honest".
  The reviewer asked for CP and FP, and for the same names in all formulas.
* **Rounds and times stay apart** (check).
  Compare a round number only with a round number, and a time only with a time.
  Use `start(r)`, the time when the first correct process enters round r.
  Also use this fact: each new round starts at least one time unit after the round before it.
  If the TLA+ claim compares a round with a time, add a note that names the TLA+ condition.
  Reason: a round is a count and a time is a value of the clock, so a comparison of the two reads as an error.
  The reviewer rejected a sentence that compared the round of a process with the current time.
* **The model as it is.** Describe the model and the proof as they are now. Do not tell how the TLA+ files changed.
  Show a weaker premise or an earlier form of a claim as an alternative, not as an older version.
  Reason: the reader cannot see the history of the TLA+ files, and the history does not help to understand the proof.
  The user asked why the reader would care about "an older form of the premise of the theorem".
* **Facts about the paper.** Check each fact about the paper in arXiv 1807.04938 v3.
  Reason: a fact about the paper that nobody checked can be wrong, and the reader trusts it.
* **Faithful to TLA+.** Each statement says what the linked TLA+ theorem proves.
  If the statement differs, a note after the TLA+ links says how.
  Reason: a reader who follows the link must find the same claim.
  The reviewer asked if the two parts of a claim can be about different processes.
  The words then changed to "some correct process".

## Proofs

* **Proof sketch.** Start a proof with more than three steps with a sketch: a short paragraph with the method, the idea, and the key steps.
  Give the method in the first sentence, for example "The proof is by contradiction".
  A lower level can also start with a sketch, when its steps do not show the idea.
  Reason: the reader then knows what each step of the proof is for, and a reader can read the sketch and skip the steps.
  The reviewer first asked for the method in one sentence.
  Later, the reviewer chose the proof sketch of Lamport, see "Structured proofs" below.
* **Proof only.** A remark about the paper or about the TLA+ proof goes after the TLA+ links and before the Reminder.
  Put each paragraph that compares the proof with the paper in a `<div class="paper">`, which gives it a background color.
  `--check` warns about a sentence that names the paper outside such a block.
  Reason: a remark in a proof breaks the chain of steps, and the color makes the comparisons easy to find.
  The reviewer moved a remark about the paper out of the proof of T1, and asked for the color.
* **Define once.** Mark a term with `<dfn>` where the text defines it, also in a proof.
  The section "Definitions" below gives the order of the definitions.
  Put a detail that only some readers need in a `<tip>`, and keep the main text short.
  Reason: the reader finds each definition at its mark, and a term that a proof defines is easy to miss.
  The reviewer asked for "measure" in italics, and then for the other terms that the proofs define.
* **Links for navigation** (check). Link each mention of a place in the documents, so that the reader can move by the links.
  The script links the names of claims, parts, and figures. It also links "the appendix" and the names of the other proof documents.
  Write a list of claims in full, for example "T5, T6, and T7", not "T5 to T7". Link each other mention by hand, for example "a table at the end of the document".
  When the next lines name each claim, give only the number of claims, for example "The proof has ten claims in five parts".
  Reason: the documents are for navigation. A range hides the names between its ends, so these names get no link.
  The user asked for as many links as possible, and for no list that the next lines repeat.
* **Link to a far definition** (check). The script links the first use of each defined term in each section to its `<dfn>`. It does this when the definition is in an earlier section or in the protocol document.
  Link a short form by hand, with `class="term"`, for example "rule" for "transition rule".
  Each `<dfn>` gets the id `def-` and its term, for example `#def-refines`.
  Use a link, not a Reminder. A Reminder is for the facts that one proof uses.
  Reason: a link costs nothing to a reader who remembers the term, and a Reminder repeats the definition for each reader.
  The user asked for a link to the definition of "refines" at the top of "Transfer to the full model", not a Reminder.
* **A process acts** (check).
  The subject of a sentence is a process, a message, or a value, not a TLA+ name.
  Write "the current time" for `now`, "was sent" for "is in sent", and "each correct process receives" for "the deliveries".
  A sentence that compares a value with the clock can use `now`.
  Reason: a TLA+ name makes the reader learn the model.
  The reviewer did not understand "the deliveries", "is in sent", and "tick".
* **Each event has its reason.** Say why each step occurs, for example "weak fairness makes it occur".
  Reason: a step without its reason looks like an extra assumption.
  The reviewer asked "why?" after "so such a measure exists" and after "these messages were sent".
* **A fact, not a condition.** When a condition is always true, write it as a fact and give its reason.
  An example is "Each entry into round r comes at least timeoutPrecommit(r − 1) after precommits of round r − 1 from a quorum".
  Reason: "If X" tells the reader that X can be false, and the reader then looks for the other case.
  The reviewer asked why the late entry uses round r − 1, because a process can also come from round r − 2.
* **Change the neighbours.** When you change a phrase, change the same phrase in the near sentences, the Reminders, the figures, and the table of differences.
  Reason: an old phrase near the change gives the same thing in different words, and the reader looks for a difference.
  The reviewer asked to fix the next sentence after a change, and to apply the criteria of part (a) to part (b).

## Structured proofs

The proofs follow Leslie Lamport, [How to Write a 21st Century Proof](https://lamport.azurewebsites.net/pubs/proof.pdf) (2011).
The reviewer chose these rules from that paper.
The machine-checked proofs in TLAPS use the same structure.

* **Numbered steps** (check). A proof with more than three sentences is a list of numbered steps.
  Each step states one fact and has its own proof.
  A shorter proof stays one paragraph.
  Reason: in a prose proof, the reader cannot tell if a sentence states a new fact or gives the reason for an earlier fact.
  With steps, the reader can also read only the facts and skip their proofs.
* **Levels.** The proof of a step can again be a list of steps: step 2.1 is the first step of the proof of step 2.
  A lower level is in an open `<details>` element.
  Reason: more detail does not hide the structure, because the reader can close a level and read the level above it.
  The open element also prints, and the reviewer prints the documents.
* **Q.E.D. last** (check). The last step of each level is "Q.E.D.", and its proof says how the earlier steps give the goal of the level.
  Reason: a proof cannot stop at a fact that is not its goal.
  Lamport found this omission in a published proof that never said why it proved its theorem.
* **Level size** (check). A level has at most 10 steps.
  Reason: Lamport finds a level with 4 to 10 steps the easiest to read.
* **Forms of words.** Write the claim of a step in one of these forms:
  * "It suffices to assume H and prove G", or "It suffices to prove G". The goal of the rest of the level becomes G. The proof of the step shows that G gives the earlier goal.
  * "Assume H. Prove G." The assumption H holds only in the proof of this step.
  * "Case: F." It means "Assume F. Prove the goal." The Q.E.D. step shows that the cases cover all possibilities.
  * "Pick x with P(x)." The proof of the step shows that a value x with P(x) exists.
  * "Let x be e." A definition for the rest of the level. It has no proof.
  * Any other claim is a simple fact.
  Start a proof by contradiction with "It suffices to assume ¬F and prove a contradiction".
  This step has no proof, because its claim already gives the method.
  Reason: each form has a fixed meaning and a fixed proof obligation, so the reader knows what the proof of the step must show.
  In prose, the scope of an assumption is not clear.
* **Name the assumptions.** Give each assumption of a step a name H1, H2, and so on, which is unique in the proof.
  Reason: a step can then cite the exact assumption that it uses.
  Lamport writes 1.1 and 1.2 for the assumptions of step 1, but in these documents 1.1 is also the name of a step.
* **Reference rule** (check). The proof of a step cites only the earlier steps of its own level and the earlier steps of each level above it.
  The assumptions of "It suffices to assume" hold in the later steps of its level.
  The assumptions of "Assume" hold in the proof of that step.
  A sketch and a figure caption can name any step.
  Reason: a step can use assumptions that do not hold at the place of the citation.
  A reference to a step in another part of the proof also breaks the hierarchy, and the reader must search for it.
* **Cite each fact.** The proof of a step without sub-steps names each fact that it uses.
  An example is "By 2, H1, A1 (b), and the rule PrevoteValue".
  A fact can be a step, an assumption, an earlier claim, a rule, or a fact of the model, such as weak fairness.
  Reason: the reader does not have to find which earlier facts a sentence uses.
  This rule makes "Each event has its reason" exact.
* **Step numbers only.** Cite a step of a proof by its number only, for example "by 2.1".
  Write "proof step 2" when a word is necessary, and "case 4" for a step of the form "Case".
  Reason: the word "step" already names a step of the protocol, for example the propose step, and a step of the model.
  A third meaning makes the reader stop and decide which one it is.
* **Depth.** Stop at the level where a reader who knows consensus proofs sees why the step is true.
  The TLA+ link of a step goes to the lower levels.
  Reason: the machine-checked proof has all the levels, and this document explains only the main claims.

## Definitions

* **Purpose first.** Before a group of terms, say in one sentence why the text needs them.
  Then give the intuition in one sentence: what the defined thing makes possible.
  An example is "In such a round, each correct process receives the proposal and the votes before its timers expire, so the round can decide".
  Write "such a round", not the term, because the term is not defined yet.
  Give an invariant the same intuition after its statement.
  An example is "This invariant gives a lower limit on how early a process can enter a round".
  Reason: without a purpose, the reader keeps each new term in mind and does not know where the text uses it.
  The reviewer found that this sentence about the entry invariant of T2 gives a good intuition of why the proof needs it.
  The reviewer asked why the text needs the definitions of the section "Good rounds".
* **Parts before the whole** (check). Define a term before its first use, and define its parts before it.
  Put the parts in the order in which the whole uses them.
  The plan of a document or of a part, and a sentence with "defined below", can name a term earlier.
  `--check` warns about other early uses.
  Reason: a reader who sees a term before its definition must search forward or guess.
  The reviewer asked to define the late entry first, and then the first entry before the late entry.
* **Say the kind.** Say what kind of thing a term is: a step, a time, a duration, a state, a property of one state, or a process.
  Reason: the reader cannot read a formula when the kind of a term is not known.
  The reviewer asked what it means to be "timeoutPrecommit(r − 1) after GST", and if "the entry" is a step.
* **Say which state.** A property of one state that describes an event also says which state: the state at the time of the event.
  An example is "The current time is entry_p(r), so the state is at the entry of p".
  Reason: without it, the condition on the time looks like a repetition of the event.
  The reviewer asked if "p entered round r at the current time" repeats the sentence before it.
* **One name for each thing.** Use the notation of the document everywhere, for example `entry_p(r)`.
  A proof can give a short local name, such as e, if it says what the name stands for.
  Say it before the first use of the name, for example "at the time e = entry_p(r)", also in the words of a statement.
  Reuse the defined terms in the words of a formula. Remove a name that only stands for one formula.
  Reason: a second name for one thing makes the reader look for a second thing.
  The reviewer asked why the text defines entry_p(r) and does not use it, and asked to replace goodRoundExists with its formula.
  The reviewer found that the words of T2 used e before they said what e is.
* **Say it once.** Each term has one `<dfn>`.
  The sentence before a Definition box gives the term and its purpose, and it does not repeat the clauses.
  Reason: when two places give the same clauses, the reader compares them to find a difference.
  The reviewer found that the sentence before the Good round box repeated the box.
* **No extra gloss.** Delete a sentence that only repeats what a formula, the next sentence, or a figure already says.
  Say the kind of a term in a sentence that the text needs for another reason.
  An example is "Thus a late entry occurs at least one full precommit timeout of round r − 1 after GST".
  Reason: the reader reads the same fact two times.
  The reviewer deleted "Here timeoutPrecommit(r − 1) is a duration" as not necessary, and the next sentence and Figure 3 show the duration.
* **List the conditions.** Put three or more conditions of a definition in a list, with one condition in each item.
  Reason: the reader can then count the conditions and find each one.
  The reviewer asked for the three conditions of a first entry as a list.
* **One job for each block.** A Definition box (`<stmt label="Definition" name="N">`) gives the formal definition, with a formula and its words.
  A figure gives a picture, an Insight gives a consequence, and a `<div class="paper">` gives the comparison with the paper.
  Reason: the reader then knows what each kind of block gives.
  This rule comes from a review of the blocks of the section "Good rounds" and of their order.
* **A figure for a complex definition.** Give a definition a figure when its formula has more than three conditions.
  Also give it a figure when it has conditions on rounds and on times together.
  Put the figure just after the definition box.
  Reason: the reader must otherwise build the picture from the formula alone.
  The user asked for a figure for the definition of a blocking lock, and for a figure in each such case.
* **A figure that contrasts.** Show a case where a condition is true and a case where it is false.
  Give a timeline figure to a definition that compares times.
  A part of a figure must not look like a different kind of thing, for example a duration like a timer.
  Reason: a figure with one case does not show what the condition excludes.
  The reviewer asked for a timeline of the entries, and read the duration in it as a timer.
  Later, the reviewer found that Figure 3 had no entry that is both first and late.

## Words

* The prose uses ASD-STE100 Simplified Technical English. `--check` runs the STE checker on the prose.
  Reason: STE makes technical writing clearer, and a proof must be exact.
* **Name the referent.** Write the full name of the thing that a sentence is about.
  Examples are "the machine-checked proof" when the paper also has a proof, and "the four conditions as a property of one state".
  A short reference such as "this form" or "the last part" is correct only when its thing is in the same sentence.
  Reason: a short reference makes the reader stop and look for its thing.
  The reviewer asked "which proof?", "which form?", and what "the last part" means.
* Write "process" and "correct", as the paper does, not "validator" and "honest" (check).
  Use these words without a note about other names.
  When "correct" describes a lock, a round, an entry, or a step, write "of a correct process". An example is "the lock round of a correct process".
  Reason: the reader can then compare the text with the paper word for word, and "a correct lock" can mean "a lock that is right".
  The reviewer deleted the sentence "Tendermint calls these processes validators", because it was not necessary and it was wrong.
* Write "prevote quorum" and "precommit quorum" for 2f + 1 or more votes for one value in one round.
  Give the Tendermint names "polka" and "commit" in one note.
  Reason: the words say what the set contains, and the reader does not know the names of Tendermint.
* Call the HTML files "documents", not "pages".
  Reason: the files are HTML, but they are not web pages.
* Give a rule of a model a name in one word, in CamelCase, for example PrecommitValue and PrevoteNil.
  Reason: a name of plain words, for example "Precommit a value", reads as part of the sentence.
  The user found "The rule Precommit a value puts ..." hard to read.
* Capitalize only the first word of a title.
  Reason: the author prefers this style.
