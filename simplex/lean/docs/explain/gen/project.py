"""The settings of the documents of one project. build.py and diagrams.py read them.

Put each fact about the project here, and keep build.py general. Then a newer
build.py from the skill formal-proof-for-humans can replace the old one, and
this file stays. The values below are the settings of the two example documents.
"""

# -- The documents ------------------------------------------------------------

SITE = "Simplex in Lean, explained"   # the name in the top bar and in each title

# One row for each document: (name of src/<name>.html, title, words that the prose
# uses for the document, or None). The script links these words to the document,
# for example "the agreement proof". The title is in the top bar. Do not start it
# with an article, for example "Agreement proof", not "The agreement proof".
DOCUMENTS = [
    ("model", "Protocol and model", "the model document"),
    ("consistency", "Consistency proof", "the consistency proof"),
    ("liveness", "Liveness proofs", "the liveness proofs"),
    ("counting", "Counting proofs", "the counting proofs"),
]

# The document with the notation, the definitions, and the pseudo-code. The
# other documents link to its definitions and to its lines of pseudo-code.
MODEL_DOCUMENT = "model"

# The headings of the two columns of the pseudo-code: the lines of the paper, and the rules.
PSEUDO_HEAD = ("Paper", "Rule")

# -- The formal source --------------------------------------------------------

# The folder of the formal source: an absolute path, or a path relative to this
# folder. The attribute file of a <src> marker and the appendix give the paths
# of the files relative to SOURCE.
SOURCE = "../../.."        # simplex/lean, relative to this folder
LANGUAGE = "lean"         # a key of LANGUAGES in build.py, or a dict of the same form
SOURCE_LABEL = "lean"     # a reference to row 3 of the appendix is [lean:3]

# The git revision of the formal source. "worktree" reads the files on disk,
# with no git: use it only for a draft, because the line numbers can change.
COMMIT = "HEAD"

# The links to the host of the repository, or None. Without a link, the appendix
# gives the path and the line as text. {path} is the path from the root of the
# repository. For GitHub:
#   LINK = "https://github.com/OWNER/REPO/blob/{sha}/{path}#L{line}"
#   TREE = "https://github.com/OWNER/REPO/tree/{sha}/{path}"
LINK = "https://github.com/hvanz/consensus-proofs/blob/main/{path}#L{line}"
TREE = "https://github.com/hvanz/consensus-proofs/tree/main/{path}"

# A branch, for example "origin/main". If it is set, the build warns when the
# commit is not in this branch, because the links can then fail on the host.
UPSTREAM = "origin/main"

# The STE checker. The environment variable STE_CHECK has a higher priority.
STE_CHECK = ""

# -- Names --------------------------------------------------------------------

# The name of a claim, as a regular expression without groups. The section of
# claim C1 has the id "c1". Do not use H1, H2, ...: these are the assumptions of a proof.
# C: the consistency proof, P: the liveness proofs, K: the counting proofs.
CLAIM = r"[CPK][1-9]\d*"

# The ids of the sections that name terms before their definitions on purpose,
# for example the plan of a document.
PLAN_SECTIONS = ["overview", "plan"]

# -- Math and colors ----------------------------------------------------------

# The names that are italic in math without a subscript. A single letter and a
# name with a subscript, such as x_p, are always italic.
VARIABLES = ["iteration", "timerFired", "checkedProposal", "pending", "view", "sent", "forged",
             "now", "sentTime", "timerExpiry", "enteredAt"]

# The words in bold in the pseudo-code.
KEYWORDS = ["Initialization", "upon", "with", "do", "multicast", "if", "then", "for", "each", "and", "not"]

# The math words: the words that the prose writes as math, in italics and in the
# color --math-word. Each key is the word that names them in the prose. For
# example {"step": ["propose", "prevote"]}: the check then warns about "the
# propose step" without math.
MATH_WORDS = {}

# The kinds of items with a color of their own, in the pseudo-code, the math,
# and the figures. style.css gives the color --<token> in both themes. A kind
# can have "messages" (names in capitals), "variables" (names in italics), and
# "words" (regular expressions for whole words). With "math": False, only the
# pseudo-code colors the kind. With "legend": False, the legend of the
# pseudo-code leaves it out.
KINDS = [
    {"token": "prop", "label": "propose message", "messages": ["propose"]},
    {"token": "vote", "label": "vote message", "messages": ["vote"]},
    {"token": "fin", "label": "finalize message", "messages": ["finalize"]},
    {"token": "ntz", "label": "notarized message", "messages": ["notarized"]},
    {"token": "state", "label": "iteration and flags", "variables": ["iteration", "timerFired", "checkedProposal"]},
    {"token": "view", "label": "view", "variables": ["view"]},
    {"token": "pend", "label": "pending transactions", "variables": ["pending"]},
    {"token": "model", "label": "variable of the model", "legend": False,
     "variables": ["sent", "forged", "now", "sentTime", "timerExpiry", "enteredAt"]},
]

# Other colors of the figures: the honest and the faulty processes.
FIGURE_TOKENS = ["honest", "faulty"]

# -- Lints of the domain ------------------------------------------------------

# Words that the reader must decode: (pattern, message). A pattern can include
# <m>...</m>. The check skips a sentence that names the proof language. A
# third field True skips MODEL_DOCUMENT, which defines the formal names.
WORD_LINTS = [
    (r"\b[Rr]uns?\b", "STYLE: write \"execution\" for a sequence of states, not \"run\""),
    (r"\bagain and again\b", "write \"an infinite number of times\" or \"of iterations\""),
    (r"\b(?:simp|omega|rfl|linarith|aesop|grind|decide)\b", "a Lean tactic: say what the step of the proof does"),
    (r"\bReachable\b", "a Lean name: write \"reachable\""),
    (r"\b(?:timerDelta|gst|nextIteration|checkProposal|fireTimer|faultyStep)\b",
     "a Lean name: write the math name or the rule name", True),
    (r"\bticks?\b", "the Lean action tick: write what the clock does", True),
    (r"\bin <m>sent</m>", "\"in sent\" reads as \"in transit\": write \"was sent\"", True),
    # The words of the paper.
    (r"(?<![\w\"`])[Vv]alidators?\b", "write \"process\", as the paper does"),
    (r"(?<![\w\"`])[Cc]orrect process(?:es)?\b", "write \"honest process\", as the paper does"),
    (r"\bhonest (?:messages?|votes?|blocks?|iterations?|entry|entries)\b",
     "\"honest\" describes a process: write \"of an honest process\""),
    # Idioms and pictures that the reader must decode.
    (r"\bgo(?:es)? on\b", "an idiom: write \"continue\""),
    (r"(?<!<m>)\b(?:GST|Δ|δ) = \d", "a constant of the model: write it as math, <m>GST = 6</m>"),
]

# Patterns in the formulas (<m>, <mb>, and <pseudo>): (pattern, message).
MATH_LINTS = []

# Qualifiers: (formula pattern, words pattern, qualifier). When the formula of a
# claim matches, and its words match, the words must also contain the
# qualifier. A Reminder of the claim must then contain it too.
QUALIFIER_LINTS = [
    ("∈ HP", r"\bprocess(?:es)?\b", "honest"),
]

# The words that name the paper. The check warns about a sentence with these
# words outside a <div class="paper">.
PAPER_WORDS = r"\b(?:[Tt]he paper|Chan and Pass)\b"
