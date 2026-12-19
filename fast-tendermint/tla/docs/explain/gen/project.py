"""The settings of the documents of one project. build.py and diagrams.py read them.

Put each fact about the project here, and keep build.py general. Then a newer
build.py from the skill formal-proof-for-humans can replace the old one, and
this file stays. The values below are the settings of the documents that
explain the TLA+ proofs of agreement and termination of Fast Tendermint.
"""

# -- The documents ------------------------------------------------------------

SITE = "Fast Tendermint proofs in TLA+"   # the name in the top bar and in each title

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

# The folder of the formal source: an absolute path, or a path relative to this
# folder. The attribute file of a <src> marker and the appendix give the paths
# of the files relative to SOURCE.
SOURCE = "../../.."       # fast-tendermint/tla, relative to this folder
LANGUAGE = "tla"          # a key of LANGUAGES in build.py, or a dict of the same form
SOURCE_LABEL = "tla"      # a reference to row 3 of the appendix is [tla:3]

# The git revision of the formal source. "worktree" reads the files on disk,
# with no git: use it only for a draft, because the line numbers can change.
# The links go to the branch main of the public repository, so build at the
# commit whose TLA+ files that branch holds.
COMMIT = "HEAD"

# The links to the host of the repository, or None. Without a link, the appendix
# gives the path and the line as text. {path} is the path from the root of the
# repository.
LINK = "https://github.com/hvanz/consensus-proofs/blob/main/{path}#L{line}"
TREE = "https://github.com/hvanz/consensus-proofs/tree/main/{path}"

# A branch, for example "origin/main". If it is set, the build warns when the
# commit is not in this branch, because the links can then fail on the host.
UPSTREAM = None

# The STE checker. The environment variable STE_CHECK has a higher priority.
# The path is local, so give it in the environment.
STE_CHECK = None

# -- Names --------------------------------------------------------------------

# The name of a claim, as a regular expression without groups. The section of
# claim A1 has the id "a1". A is agreement on the model without a clock, R
# transfers it to the other models, and T is termination. Do not use H1, H2,
# ...: these are the assumptions of a proof.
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
            "schedule", "after", "function", "do", "with"]

# The math words: the words that the prose writes as math, in italics and in the
# color --math-word. The step names of a process name a step, a message, and a
# rule, and the style shows which one is the step.
MATH_WORDS = {"step": ["propose", "precommit"]}

# The kinds of items with a color of their own, in the pseudo-code, the math,
# and the figures. style.css gives the color --<token> in both themes. The
# messages are cool colors, and the variables are earth colors.
KINDS = [
    {"token": "prop", "label": "proposal", "messages": ["PROPOSAL"]},
    {"token": "pc", "label": "precommit", "messages": ["PRECOMMIT"]},
    {"token": "state", "label": "round, step, decision", "variables": ["round", "step", "decision"]},
    {"token": "valid", "label": "valid pair", "variables": ["valid"]},
    {"token": "model", "label": "variable of the model", "legend": False,
     "variables": ["now", "sent", "rcvd", "entry", "sendTime", "pc"]},
    {"token": "time", "label": "timeout", "words": [r"(?:OnTimeout|timeout)(?:Propose|Precommit)"]},
]

# Other colors of the figures: the correct and the faulty processes.
FIGURE_TOKENS = ["correct", "faulty"]

# -- Lints of the domain ------------------------------------------------------

# Words that the reader must decode: (pattern, message). A pattern can include
# <m>...</m>. The check skips a sentence that names the proof language. A
# third field True skips MODEL_DOCUMENT, which defines the formal names.
WORD_LINTS = [
    (r"\bagain and again\b", "write \"an infinite number of times\" or \"of rounds\""),
    (r"\b(?:PTL|SMT|Zenon|Isabelle|OBVIOUS|Z3|cvc5)\b", "a TLAPS backend: say what the step of the proof does"),
    (r"\b(?:TSpec|SpecAsync)\b", "a TLA+ name: write \"the timed model\" or \"the asynchronous model\""),
    (r"<m>now</m>", "the variable now: write \"the current time\" if the sentence does not compare with the clock", True),
    (r"\bticks?\b", "the TLA+ action Tick: write what the clock does", True),
    (r"\bin <m>sent(?:_\w+)?</m>", "\"in sent\" reads as \"in transit\": write \"was sent\"", True),
    (r"\b(?:the deliveries|deliver)\b", "a TLA+ action name: make a process the subject", True),
    (r"<m>[^<]*\b[rsb](?: − 1)?\s*(?:&gt;|≥|&lt;|≤)\s*GST\b[^<]*</m>",
     "a round compared with a time: use start(r)"),
    (r"<m>[^<]*(?:\b[rsb]\s*\+\s*GST\b|\bGST\s*\+\s*[rsb]\b)[^<]*</m>",
     "a round added to a time: use start(r)"),
    # The words of the paper.
    (r"(?<![\w\"`])[Vv]alidators?\b", "write \"process\", as the paper does"),
    (r"(?<![\w\"`])[Hh]onest\b", "write \"correct\", as the paper does"),
    (r"\bcorrect (?:rounds?|entry|entries|steps?|parts?|precommits|votes|valid pairs?)\b",
     "\"correct\" can read as \"right\": write \"of a correct process\""),
    (r"\b(?:[Ss]mall|[Ll]arge)(?:Quorum|Among| quorums?)\b", "a TLA+ name: give the number of precommits, 2f + 1 or n − f"),
    # Idioms and pictures that the reader must decode.
    (r"\bgo(?:es)? on\b", "an idiom: write \"continue\""),
    (r"\bcomes? again\b", "an idiom: write \"recur\""),
    (r"\bmore true\b", "vague: say which condition stays true"),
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
# words outside a <div class="paper">. None turns the lint off.
PAPER_WORDS = r"\b(?:[Tt]he paper|Vander Vos|Cason|Algorithm 1)\b"
