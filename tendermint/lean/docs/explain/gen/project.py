"""The settings of the documents of one project. build.py and diagrams.py read them.

Put each fact about the project here, and keep build.py general. Then a newer
build.py from the skill formal-proof-for-humans can replace the old one, and
this file stays. The values below are the settings of the documents that
explain the Lean proofs of agreement and termination of Tendermint.
"""

# -- The documents ------------------------------------------------------------

SITE = "Tendermint proofs in Lean"   # the name in the top bar and in each title

# One row for each document: (name of src/<name>.html, title, words that the prose
# uses for the document, or None). The script links these words to the document,
# for example "the agreement proof". The title is in the top bar. Do not start it
# with an article, for example "Agreement proof", not "The agreement proof".
DOCUMENTS = [
    ("protocol-and-model", "Protocol and model", "the model document"),
    ("agreement-proof", "Agreement proof", "the agreement document"),
    ("termination-proof", "Termination proof", "the termination document"),
]

# The document with the notation, the definitions, and the pseudo-code. The
# other documents link to its definitions and to its lines of pseudo-code.
MODEL_DOCUMENT = "protocol-and-model"

# The headings of the two columns of the pseudo-code: the lines of the paper, and the rules.
PSEUDO_HEAD = ("Lines", "Rule")

# -- The formal source --------------------------------------------------------

SOURCE = "../../.."       # tendermint/lean, relative to this folder
LANGUAGE = "lean"         # a key of LANGUAGES in build.py, or a dict of the same form
SOURCE_LABEL = "lean"     # a reference to row 3 of the appendix is [lean:3]

# The git revision of the formal source: a commit with both proofs. "worktree"
# reads the files on disk, with no git: use it only for a draft, because the line
# numbers can change.
COMMIT = "HEAD"

# The links to the host of the repository, or None. Without a link, the appendix
# gives the path and the line as text. {path} is the path from the root of the
# repository.
LINK = "https://github.com/hvanz/consensus-proofs/blob/main/{path}#L{line}"
TREE = "https://github.com/hvanz/consensus-proofs/tree/main/{path}"

# A branch, for example "origin/main". If it is set, the build warns when the
# commit is not in this branch, because the links can then fail on the host.
UPSTREAM = "origin/main"

# The STE checker. The environment variable STE_CHECK has a higher priority.
STE_CHECK = ""

# -- Names --------------------------------------------------------------------

# The name of a claim, as a regular expression without groups. The section of
# claim A1 has the id "a1". A is agreement on the voting model, and T is
# termination. R1 to R4 are the refinement steps, and R5 transfers agreement
# down the refinements. Do not use H1, H2, ...: these are the assumptions of a
# proof.
CLAIM = r"[ART][1-9]\d*"

# The ids of the sections that name terms before their definitions on purpose,
# for example the plan of a document.
PLAN_SECTIONS = ["plan", "what"]

# -- Math and colors ----------------------------------------------------------

# The names that are italic in math without a subscript. A single letter and a
# name with a subscript, such as x_p, are always italic.
VARIABLES = ["vr", "now", "sent", "rcvd"]

# The words in bold in the pseudo-code.
KEYWORDS = ["Initialization", "upon", "if", "then", "else", "while", "broadcast",
            "schedule", "after", "function"]

# The math words: the words that the prose writes as math, in italics and in the
# color --math-word. The step names of a process name a step, a message, and a
# rule, and the style shows which one is the step.
MATH_WORDS = {"step": ["propose", "prevote", "precommit", "decided"]}

# The kinds of items with a color of their own, in the pseudo-code, the math,
# and the figures. style.css gives the color --<token> in both themes. The
# messages are cool colors, and the variables are earth colors.
KINDS = [
    {"token": "prop", "label": "proposal", "messages": ["PROPOSAL"]},
    {"token": "pv", "label": "prevote", "messages": ["PREVOTE"]},
    {"token": "pc", "label": "precommit", "messages": ["PRECOMMIT"]},
    {"token": "state", "label": "round, step, decision", "variables": ["round", "step", "decision"]},
    {"token": "lock", "label": "lock", "variables": ["lockedValue", "lockedRound"]},
    {"token": "valid", "label": "valid value", "variables": ["validValue", "validRound"]},
    {"token": "model", "label": "variable of the model", "legend": False,
     "variables": ["now", "sent", "rcvd", "entry", "sendTime", "timer"]},
    {"token": "time", "label": "timeout", "words": [r"(?:OnTimeout|timeout)(?:Propose|Prevote|Precommit)"]},
]

# Other colors of the figures: the correct and the faulty processes.
FIGURE_TOKENS = ["correct", "faulty"]

# -- Lints of the domain ------------------------------------------------------

# Words that the reader must decode: (pattern, message). A pattern can include
# <m>...</m>. The check skips a sentence that names the proof language. A
# third field True skips MODEL_DOCUMENT, which defines the formal names.
WORD_LINTS = [
    (r"\bagain and again\b", "write \"an infinite number of times\" or \"of rounds\""),
    (r"\b(?:simp|omega|rfl|linarith|aesop|grind)\b", "a Lean tactic: say what the step of the proof does"),
    (r"\bReachable\b", "a Lean name: write \"reachable\""),
    (r"<m>now</m>", "the variable now: write \"the current time\" if the sentence does not compare with the clock", True),
    (r"\bticks?\b", "the Lean action tick: write what the clock does", True),
    (r"\bin <m>sent(?:_\w+)?</m>", "\"in sent\" reads as \"in transit\": write \"was sent\"", True),
    (r"\b(?:the deliveries|deliver)\b", "a Lean action name: make a process the subject", True),
    (r"<m>[^<]*\b[rsbℓL](?: − 1)?\s*(?:&gt;|≥|&lt;|≤)\s*(?:B \+ )?GST\b[^<]*</m>",
     "a round compared with a time: use start(r)"),
    (r"<m>[^<]*(?:\b[rsbℓL]\s*\+\s*GST\b|\bGST\s*\+\s*[rsbℓL]\b)[^<]*</m>",
     "a round added to a time: use start(r)"),
    # The words of the paper.
    (r"(?<![\w\"`])[Vv]alidators?\b", "write \"process\", as the paper does"),
    (r"(?<![\w\"`])[Hh]onest\b", "write \"correct\", as the paper does"),
    (r"(?<![\w\"`])weights?\b", "write \"voting power\", as the paper does"),
    (r"\bcorrect (?:locks?|rounds?|entry|entries|steps?|parts?|prevotes|precommits|votes)\b",
     "\"correct\" can read as \"right\": write \"of a correct process\""),
    (r"(?<!<i>)\bpolkas?\b", "a name of Tendermint: write \"prevote quorum\""),
    # Idioms and pictures that the reader must decode.
    (r"\bgo(?:es)? on\b", "an idiom: write \"continue\""),
    (r"\bcomes? again\b", "an idiom: write \"recur\""),
    (r"\bstops? to \w+", "not grammatical: write \"no ... occurs after\""),
    (r"\bmore true\b", "vague: say which condition stays true"),
    (r"\bstaircase\b", "a picture: name the argument, for example an induction"),
    (r"(?<!<m>)\b(?:GST|Δ) = \d", "a constant of the model: write it as math, <m>GST = 6</m>"),
]

# Patterns in the formulas (<m>, <mb>, and <pseudo>): (pattern, message).
MATH_LINTS = [
    (r"(?<![\w&;])[HF](?![\w(])", "write CP and FP for the sets of correct and faulty processes"),
]

# Qualifiers: (formula pattern, words pattern, qualifier). When the formula of a
# claim matches, and its words match, the words must also contain the
# qualifier. A Reminder of the claim must then contain it too.
QUALIFIER_LINTS = [
    ("∈ V", r"\bvalues?\b", "non-nil"),
]

# The words that name the paper. The check warns about a sentence with these
# words outside a <div class="paper">.
PAPER_WORDS = r"\b(?:[Tt]he paper|Buchman|Algorithm 1)\b"
