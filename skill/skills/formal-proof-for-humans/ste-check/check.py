#!/usr/bin/env python3
"""Check prose against the user's STE rules.

Usage:
  check.py FILE...            check whole Markdown or text files
  check.py PAGE.html          check the visible prose of an HTML page, without code, SVG and style
  check.py -                  check text on stdin
  git diff | check.py --added -   check only the added lines of a unified diff
  check.py --shared [--root DIR] FILE...   also find records that colleagues cannot open

Checks: sentence length (20 words for steps, 25 for other sentences),
dash separators, and words that the rules replace.
With --shared it also checks each line, code included, for home and session paths (/Users/,
/private/tmp/, /var/folders/), "scratchpad", and repository paths that exist on disk but that git
does not track. The repository is the one of DIR, else of the first FILE, else of the current
directory.
It does not check metaphors or fragments. Check those by eye.
Exit code 1 when it finds a problem.
"""
import html
import os
import re
import subprocess
import sys

STEP_MAX = 20
OTHER_MAX = 25

# Word to avoid -> word to use. Keys are regular expressions (case-insensitive).
WORDS = {
    r"\baudit(s|ed|ing)?\b": "check",
    r"\bwip(e|es|ed|ing)\b": "delete",
    r"\bconfirm(s|ed|ing)?\b": "make sure",
    r"\bverif(y|ies|ied|ying)\b": "make sure",
    r"\bbring(s|ing)? up\b|\bbrought up\b": "start",
    r"\bkill(s|ed|ing)?\b": "stop",
    r"\bdir\b": "directory",
}

# First words that make a sentence an instruction (20-word limit).
VERBS = set("""add ask change check copy create delete do find get give install keep make move
open put read remove replace restart run send set start stop update upgrade use wait write
""".split())

FENCE = re.compile(r"^\s*(`{3,}|~{3,})")
MARKER = re.compile(r"^\s*(>\s*)*(\[![A-Z]+\]\s*)?(#+\s+|[-*+]\s+(\[[ xX]\]\s+)?|\d+[.)]\s+)?")
STEP = re.compile(r"^\s*(>\s*)*\d+[.)]\s+")
TABLE_RULE = re.compile(r"^\s*\|?\s*:?-{3,}")
# A single word in double quotes names the word and does not use it, as in: write "make sure", not "verify".
MENTION = re.compile(r"[\"“][A-Za-z-]+[\"”]")


def clean(text):
    text = re.sub(r"<!--|-->", " ", text)
    text = re.sub(r"`[^`]*`", "X", text)
    text = re.sub(r"!?\[([^\]]*)\]\([^)]*\)", r"\1", text)
    text = re.sub(r"https?://\S+", "X", text)
    text = re.sub(r"\*\*|__", "", text)
    return text


def words(sentence):
    return [w for w in sentence.split() if re.search(r"[A-Za-z0-9]", w)]


# "an" before a lowercase word that starts with a consonant sound. Uppercase words are
# left out: code becomes "X", and abbreviations such as "an SMT" are correct. So are
# mixed-case abbreviations such as "an mTLS", which start with a letter name.
AN_WORD = r"(?!(?:hour|honest|honor|honour|heir)\w*\b)(?![a-z][A-Z])[b-df-hj-np-tv-z]\w*"
ARTICLE = re.compile(r"\b[Aa]n\s+(" + AN_WORD + ")")


def check_line(raw, report):
    if TABLE_RULE.match(raw):
        return
    is_step = bool(STEP.match(raw))
    body = MARKER.sub("", raw, count=1)
    cells = body.strip().strip("|").split("|") if raw.lstrip().startswith("|") else [body]
    for cell in cells:
        text = clean(cell).strip()
        if not text:
            continue
        if re.search("[–—]", text):
            report("dash", "em or en dash", text)
        if re.search(r"\S\s+--?\s+\S", text):
            report("dash", "hyphen used as a separator", text)
        m = ARTICLE.search(text)
        if m:
            report("article", f'"an {m.group(1)}": write "a {m.group(1)}"', text)
        used = MENTION.sub("X", text)
        for pattern, use in WORDS.items():
            m = re.search(pattern, used, re.I)
            if m:
                report("word", f'"{m.group(0)}": write "{use}"', text)
        for sentence in re.split(r"(?<=[.!?:])\s+", text):
            n = len(words(sentence))
            first = (words(sentence) or [""])[0].lower()
            limit = STEP_MAX if is_step or first in VERBS else OTHER_MAX
            if n > limit:
                report("length", f"{n} words (max {limit})", sentence)


# Session and home paths only: /tmp/ and ~/ also name normal program defaults, such as /tmp/reth.ipc.
PRIVATE = re.compile(r"/Users/\w|/private/tmp/|/private/var/|/var/folders/|/tmp/claude-|\bscratchpad\b", re.I)
REPO_PATH = re.compile(r"(?<![\w/:.~-])((?:[\w.-]+/)+[\w.-]*)")


class Repo:
    """The tracked files of the git repository that contains `where`, and their directories."""

    def __init__(self, where):
        where = where if os.path.isdir(where) else os.path.dirname(os.path.abspath(where))
        top = subprocess.run(["git", "-C", where, "rev-parse", "--show-toplevel"],
                             capture_output=True, text=True)
        self.top = top.stdout.strip() if top.returncode == 0 else None
        self.tracked = set()
        if self.top:
            out = subprocess.run(["git", "-C", self.top, "ls-files"], capture_output=True, text=True).stdout
            for f in out.splitlines():
                parts = f.split("/")
                self.tracked.update("/".join(parts[:i]) for i in range(1, len(parts) + 1))

    def untracked(self, text):
        if not self.top:
            return
        for m in REPO_PATH.finditer(re.sub(r"https?://\S+", " ", text)):
            p = m.group(1).rstrip("/.")
            if p.startswith("."):  # .venv and other local tool directories that each clone has
                continue
            if p and p not in self.tracked and os.path.exists(os.path.join(self.top, p)):
                yield p


def check_private(raw, repo, report):
    m = PRIVATE.search(re.sub(r"https?://\S+", " ", raw))
    if m:
        report("private", f'"{m.group(0)}" names a record that colleagues cannot open', raw.strip())
    for p in repo.untracked(raw):
        report("private", f"{p} is not tracked by git", raw.strip())


def check_lines(lines, name, repo=None):
    """lines: iterable of (line_number, text). repo: a Repo for --shared, else None.
    Returns the number of problems."""
    found = 0
    fence = ""  # the open fence; a nested shorter fence does not close it
    prev_an = False  # the line above ends with "an"
    for num, raw in lines:

        def report(rule, msg, text, num=num):
            nonlocal found
            found += 1
            print(f"{name}:{num}: [{rule}] {msg} | {text[:120]}")

        if repo:
            check_private(raw, repo, report)
        m = FENCE.match(raw)
        if m:
            run = m.group(1)
            if not fence:
                fence = run
            elif run[0] == fence[0] and len(run) >= len(fence):
                fence = ""
            continue
        if fence or raw.startswith("    ") and not raw.lstrip()[:1] in "-*+>|" and not STEP.match(raw):
            continue
        if raw.startswith("%%"):  # quoted context in a reply draft, not our prose
            continue
        text = clean(MARKER.sub("", raw, count=1)).strip()
        m = re.match(AN_WORD, text)
        if prev_an and m:
            report("article", f'"an" at the end of the line above, then "{m.group(0)}": write "a"', text)
        prev_an = bool(re.search(r"\b[Aa]n$", text))
        check_line(raw, report)
    return found


def file_lines(f):
    return ((i, l.rstrip("\n")) for i, l in enumerate(f, 1))


# A tag that ends a block of prose in an HTML page, or the border of two legend items.
BLOCK = re.compile(r"</?(p|li|ul|ol|h[1-6]|td|th|tr|table|summary|details|div|br|blockquote|pre)\b[^>]*>"
                   r"|</span>(?=\s*<span)", re.I)


def html_lines(f):
    """Yield (line_number, text) for each block of visible prose of an HTML page."""
    text = f.read()

    def blank(m):
        return "\n" * m.group(0).count("\n")

    text = re.sub(r"<(style|script|svg)\b.*?</\1>", blank, text, flags=re.S | re.I)
    text = re.sub(r"<!--.*?-->", blank, text, flags=re.S)
    text = re.sub(r"<code\b[^>]*>.*?</code>", lambda m: "X" + blank(m), text, flags=re.S | re.I)
    pos = 0
    for m in list(BLOCK.finditer(text)) + [None]:
        chunk = text[pos:m.start() if m else len(text)]
        prose = " ".join(html.unescape(re.sub(r"<[^>]+>", "", chunk)).split())
        if prose:
            start = pos + len(chunk) - len(chunk.lstrip())
            yield text.count("\n", 0, start) + 1, prose
        if m:
            pos = m.end()


def diff_files(f):
    """Yield (path, [(line_number, text)]) for the added lines of a unified diff."""
    path, out, num = None, [], 0
    for line in f:
        line = line.rstrip("\n")
        if line.startswith("+++ "):
            if path and out:
                yield path, out
            path, out = line[4:].removeprefix("b/"), []
        elif line.startswith("@@"):
            m = re.search(r"\+(\d+)", line)
            num = int(m.group(1)) if m else 0
        elif line.startswith("+"):
            out.append((num, line[1:]))
            num += 1
        elif not line.startswith("-"):
            num += 1
    if path and out:
        yield path, out


def fenced(path):
    """The line numbers of the file inside a code fence. A diff hunk can hold only lines inside a fence and not the
    fence itself, for example a JSON line in a fence under a list item. Empty if the file cannot be read."""
    inside, fence = set(), ""
    try:
        with open(path) as f:
            for num, raw in file_lines(f):
                m = FENCE.match(raw)
                if m:
                    run = m.group(1)
                    if not fence:
                        fence = run
                    elif run[0] == fence[0] and len(run) >= len(fence):
                        fence = ""
                elif fence:
                    inside.add(num)
    except OSError:
        pass
    return inside


def main(argv):
    added = "--added" in argv
    shared = "--shared" in argv
    root = None
    if "--root" in argv:
        i = argv.index("--root")
        root = argv[i + 1]
        argv = argv[:i] + argv[i + 2:]
    paths = [a for a in argv if a not in ("--added", "--shared")] or ["-"]
    repo = Repo(root or next((p for p in paths if p != "-"), os.getcwd())) if shared else None
    found = 0
    for p in paths:
        f = sys.stdin if p == "-" else open(p)
        name = "stdin" if p == "-" else p
        if added:
            for path, lines in diff_files(f):
                skip = fenced(path)
                found += check_lines([(n, line) for n, line in lines if n not in skip], path, repo)
        elif p.endswith((".html", ".htm")):
            found += check_lines(html_lines(f), name, repo)
        else:
            found += check_lines(file_lines(f), name, repo)
    print(f"{found} problem(s)", file=sys.stderr)
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
