"""The settings of the documents of one project. build.py and diagrams.py read them.

Put each fact about the project here, and keep build.py general. Then a newer
build.py from the skill formal-proof-for-humans can replace the old one, and
this file stays. The values below are the settings of the two example documents.
"""

# -- The documents ------------------------------------------------------------

SITE = "Channel proofs explained"   # the name in the top bar and in each title

# One row for each document: (name of src/<name>.html, title, words that the prose
# uses for the document, or None). The script links these words to the document,
# for example "the agreement proof". The title is in the top bar. Do not start it
# with an article, for example "Agreement proof", not "The agreement proof".
DOCUMENTS = [
    ("model", "Model", "the model document"),
    ("proof", "Proof", "the proof document"),
]

# The document with the notation, the definitions, and the pseudo-code. The
# other documents link to its definitions and to its lines of pseudo-code.
MODEL_DOCUMENT = "model"

# The headings of the two columns of the pseudo-code: the lines of the paper, and the rules.
PSEUDO_HEAD = ("Line", "Rule")

# -- The formal source --------------------------------------------------------

# The folder of the formal source: an absolute path, or a path relative to this
# folder. The attribute file of a <src> marker and the appendix give the paths
# of the files relative to SOURCE.
SOURCE = "example"
LANGUAGE = "lean"         # a key of LANGUAGES in build.py, or a dict of the same form
SOURCE_LABEL = "lean"     # a reference to row 3 of the appendix is [lean:3]

# The git revision of the formal source. "worktree" reads the files on disk,
# with no git: use it only for a draft, because the line numbers can change.
COMMIT = "worktree"

# The links to the host of the repository, or None. Without a link, the appendix
# gives the path and the line as text. {path} is the path from the root of the
# repository. For GitHub:
#   LINK = "https://github.com/OWNER/REPO/blob/{sha}/{path}#L{line}"
#   TREE = "https://github.com/OWNER/REPO/tree/{sha}/{path}"
LINK = None
TREE = None

# A branch, for example "origin/main". If it is set, the build warns when the
# commit is not in this branch, because the links can then fail on the host.
UPSTREAM = None

# The STE checker. The environment variable STE_CHECK has a higher priority.
STE_CHECK = "~/dev/hvanz/hvanz-skills/skills/ste-check/check.py"

# -- Names --------------------------------------------------------------------

# The name of a claim, as a regular expression without groups. The section of
# claim C1 has the id "c1". Do not use H1, H2, ...: these are the assumptions of a proof.
CLAIM = r"C[1-9]\d*"

# The ids of the sections that name terms before their definitions on purpose,
# for example the plan of a document.
PLAN_SECTIONS = ["plan"]

# -- Math and colors ----------------------------------------------------------

# The names that are italic in math without a subscript. A single letter and a
# name with a subscript, such as x_p, are always italic.
VARIABLES = ["sent", "rcvd", "acked"]

# The words in bold in the pseudo-code.
KEYWORDS = ["Initialization", "upon", "with", "do", "send"]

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
    {"token": "data", "label": "DATA message", "messages": ["DATA"]},
    {"token": "ack", "label": "ACK message", "messages": ["ACK"]},
    {"token": "count", "label": "counter", "variables": ["sent", "rcvd", "acked"]},
]

# Other colors of the figures, for example "correct" and "faulty" for processes.
FIGURE_TOKENS = []

# -- Lints of the domain ------------------------------------------------------
# The lints below are those of the example. Replace them with the lints of the project.

# Words that the reader must decode: (pattern, message). A pattern can include
# <m>...</m>. The check skips a sentence that names the proof language. A
# third field True skips MODEL_DOCUMENT, which defines the formal names.
WORD_LINTS = [
    (r"\bagain and again\b", "write \"an infinite number of times\""),
    (r"\b(?:simp|omega|rfl|linarith|aesop)\b", "a Lean tactic: say what the step of the proof does"),
    (r"\bReachable\b", "a Lean name: write \"reachable\""),
]

# Patterns in the formulas (<m>, <mb>, and <pseudo>): (pattern, message). For
# example (r"(?<!\w)[HF](?!\w)", "write CP and FP for the sets of processes").
MATH_LINTS = []

# Qualifiers: (formula pattern, words pattern, qualifier). When the formula of a
# claim matches, and its words match, the words must also contain the
# qualifier. A Reminder of the claim must then contain it too. For example
# ("∈ V", r"\bvalues?\b", "non-nil").
QUALIFIER_LINTS = [
    ("□", r"\bstates?\b", "reachable"),
]

# The words that name the paper. The check warns about a sentence with these
# words outside a <div class="paper">. None turns the lint off.
PAPER_WORDS = r"\binformal description\b"

# Optional: the verbs of the domain, as a regular expression, for the check that
# the first sentence of each caption has a verb. build.py has the common verbs.
# CAPTION_VERBS = r"\b(?:acks?|retransmits?)\b"
