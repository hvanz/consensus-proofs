#!/usr/bin/env python3
"""Build the documents that explain a machine-checked proof.

The script reads each source file in src/, expands its markers, and writes
the HTML document into the parent folder. project.py holds the settings of
the project. README.md describes the markers, the settings, and the checks.

    python3 build.py                 build each document that has a source file
    python3 build.py --commit REV    read the formal source at REV (default: COMMIT of project.py)
    python3 build.py --check         build, then check the prose, the links, the proofs, and the colors
    python3 build.py --check --fast  the same check without the figure labels, which need Chrome
    python3 build.py --where NAME    print the file and the line of the formal name NAME
    python3 build.py --outline FILE  print each definition of the formal FILE, with its comment
    python3 build.py --prose DOC     print the prose of DOC, with each formula replaced by X
    python3 build.py --sections REV  print the sections that changed since REV (default HEAD)
    python3 build.py --palette [C]   print the color tokens, or each candidate color #rrggbb

The script uses only the Python standard library, and git to read the formal
source at a commit. Keep each fact about one project in project.py, so that a
newer build.py can replace this file.
"""

import argparse
import bisect
import datetime
import html
import math
import os
import re
import subprocess
import sys
import time
from html.parser import HTMLParser
from pathlib import Path

sys.dont_write_bytecode = True  # keep the folder free of __pycache__
import project  # noqa: E402
import diagrams  # noqa: E402

HERE = Path(__file__).resolve().parent
SRC = HERE / "src"
OUT = HERE.parent


class BuildError(Exception):
    pass


def setting(name, default=None):
    return getattr(project, name, default)


DOCUMENTS = [(row[0], row[1], row[2] if len(row) > 2 else None) for row in project.DOCUMENTS]
MODEL = setting("MODEL_DOCUMENT") or DOCUMENTS[0][0]
CLAIM = setting("CLAIM", r"C[1-9]\d*")
if re.compile(CLAIM).groups:
    raise SystemExit("error: project.py: CLAIM must have no groups; write (?:...) for a group")
LABEL = setting("SOURCE_LABEL", "src")


# --------------------------------------------------------------------------
# Index of the names that the formal source defines
# --------------------------------------------------------------------------

# For each proof language: the file suffixes, the patterns of a definition
# (group 1 is the name), the comments, and optional extras. A project can give
# a dict of the same form as LANGUAGE in project.py.
LANGUAGES = {
    "tla": {
        "name": "TLA+",
        "suffixes": [".tla"],
        "defs": [r"^(?:THEOREM|LEMMA|COROLLARY|PROPOSITION|ASSUME|ASSUMPTION|AXIOM)\s+([A-Za-z]\w*)\s*==",
                 r"^(?:LOCAL\s+)?([A-Za-z]\w*)\s*(?:\([^)]*\))?\s*=="],
        "block_comment": ("(*", "*)"),
        "line_comment": "\\*",
        # The names after CONSTANT(S) or VARIABLE(S), also on the next indented lines.
        "decls": r"^(?:CONSTANTS?|VARIABLES?)\b(.*)$",
    },
    "lean": {
        "name": "Lean",
        "suffixes": [".lean"],
        "defs": [r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable|partial|unsafe|nonrec|scoped)\s+)*"
                 r"(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|axiom|opaque)\s+([^\s:({\[⦃]+)"],
        "block_comment": ("/-", "-/"),
        "line_comment": "--",
        # Each name also gets its full name in the namespaces around it, and each
        # constructor and field gets the name of its type in front: State.sent.
        "namespaces": True,
    },
    "rocq": {
        "name": "Rocq",
        "suffixes": [".v"],
        "defs": [r"^\s*(?:#\[[^\]]*\]\s*)?(?:(?:Local|Global|Polymorphic|Program)\s+)*"
                 r"(?:Theorem|Lemma|Corollary|Proposition|Fact|Remark|Definition|Fixpoint|CoFixpoint|Inductive"
                 r"|CoInductive|Record|Structure|Class|Instance|Axiom|Parameter|Hypothesis|Variable|Example|Let)"
                 r"\s+([A-Za-z_][\w']*)"],
        "block_comment": ("(*", "*)"),
    },
    "isabelle": {
        "name": "Isabelle",
        "suffixes": [".thy"],
        "defs": [r"^\s*(?:theorem|lemma|corollary|proposition|definition|abbreviation|fun|function|primrec"
                 r"|datatype|record|inductive|locale|axiomatization|type_synonym)\s+(?:\([^)]*\)\s*)?\"?"
                 r"([A-Za-z_][\w'.]*)"],
        "block_comment": ("(*", "*)"),
    },
}
LANG = LANGUAGES[project.LANGUAGE] if isinstance(project.LANGUAGE, str) else project.LANGUAGE
DEF_PATTERNS = [re.compile(p) for p in LANG["defs"]]
SOURCE_DIR = (HERE / os.path.expanduser(project.SOURCE)).resolve()

LEAN_NAMESPACE = re.compile(r"^\s*namespace\s+(\S+)")
LEAN_SECTION = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:noncomputable|public|private)\s+)*(?:section|mutual)\b")
LEAN_END = re.compile(r"^\s*end\b")
LEAN_CONTAINER = re.compile(r"\b(?:structure|class|inductive)\s+$")
LEAN_MEMBER = re.compile(r"^\s+\|\s*([^\s:({\[⦃]+)|^\s+([A-Za-z_][\w'!?]*)\s*:(?!=)")


# A git hook runs with GIT_DIR and GIT_INDEX_FILE set. Then git takes the root
# of the repository as the current folder, and each path gets a wrong prefix.
# Each git command of this script finds the repository from its own folder.
GIT_ENV = {k: v for k, v in os.environ.items()
           if k not in ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_PREFIX", "GIT_COMMON_DIR")}


def git(folder, *args):
    result = subprocess.run(["git", *args], cwd=folder, capture_output=True, text=True, env=GIT_ENV)
    if result.returncode != 0:
        raise BuildError(f"git {' '.join(args)} (in {folder}): {result.stderr.strip()}")
    return result.stdout


def source_files(sha, prefix):
    """(path, text) of each formal file under SOURCE, at commit sha, or on disk
    when sha is None. The path is relative to SOURCE."""
    suffixes = tuple(LANG["suffixes"])
    if sha is None:
        for path in sorted(SOURCE_DIR.rglob("*")):
            rel = path.relative_to(SOURCE_DIR)
            if path.is_file() and path.suffix in suffixes and not any(p.startswith(".") for p in rel.parts):
                yield rel.as_posix(), path.read_text()
        return
    listing = git(SOURCE_DIR, "ls-tree", "-r", "--full-tree", "--name-only", sha, *([prefix] if prefix else []))
    for path in listing.split("\n"):
        if path.endswith(suffixes):
            yield path[len(prefix):], git(SOURCE_DIR, "show", f"{sha}:{path}")


def code_lines(text):
    """The lines of a file without its comments. A block comment can nest and
    span lines. Each line keeps its number."""
    opening, closing = LANG.get("block_comment", (None, None))
    line_comment = LANG.get("line_comment")
    depth = 0
    for line in text.splitlines():
        out, i = [], 0
        while i < len(line):
            if opening and line.startswith(opening, i):
                depth, i = depth + 1, i + len(opening)
            elif depth and line.startswith(closing, i):
                depth, i = depth - 1, i + len(closing)
            elif depth:
                i += 1
            elif line_comment and line.startswith(line_comment, i):
                break
            else:
                out.append(line[i])
                i += 1
        yield "".join(out)


def index_source(files):
    """Map each defined name to the list of (file, line) where it is defined."""
    index = {}

    def add(name, file, number):
        places = index.setdefault(name, [])
        if (file, number) not in places:
            places.append((file, number))

    decls = re.compile(LANG["decls"]) if LANG.get("decls") else None
    lean = LANG.get("namespaces", False)
    for file, text in files:
        spaces, container, in_decl = [], None, False
        for number, line in enumerate(code_lines(text), 1):
            if line.strip() and line[0] not in " \t":
                container = None
            if lean:
                opened = LEAN_NAMESPACE.match(line)
                if opened or LEAN_SECTION.match(line):
                    spaces.append(opened.group(1) if opened else None)
                    continue
                if LEAN_END.match(line):
                    if spaces:
                        spaces.pop()
                    continue
            match = next((m for m in (p.match(line) for p in DEF_PATTERNS) if m), None)
            if match:
                name = match.group(1)
                full = ".".join([s for s in spaces if s] + [name])
                add(name, file, number)
                add(full, file, number)
                in_decl = False
                container = (name, full) if lean and LEAN_CONTAINER.search(line[:match.start(1)]) else None
                continue
            if container:
                member = LEAN_MEMBER.match(line)
                if member:
                    part = member.group(1) or member.group(2)
                    add(f"{container[0]}.{part}", file, number)
                    add(f"{container[1]}.{part}", file, number)
                continue
            if not decls:
                continue
            decl = decls.match(line)
            if decl:
                in_decl, rest = True, decl.group(1)
            elif in_decl and not line.strip():
                continue  # a line with only a comment does not end the declaration
            elif in_decl and line[0] in " \t":
                rest = line
            else:
                in_decl = False
                continue
            for ident in re.findall(r"[A-Za-z]\w*", rest):
                add(ident, file, number)
    return index


# Lines between a doc comment and its definition, for example `omit x in` in Lean.
OUTLINE_SKIP = re.compile(r"^\s*(?:omit|include|open|variable|set_option)\b.*\bin\s*$|^\s*@\[")


def outline(files, wanted):
    """Print each definition of the formal files whose path ends in wanted: the
    line, the statement up to its body, and the comment just above it."""
    found = False
    for file, text in files:
        if file != wanted and not file.endswith("/" + wanted):
            continue
        found = True
        raw, code = text.splitlines(), list(code_lines(text))
        for i, line in enumerate(code):
            if not any(p.match(line) for p in DEF_PATTERNS):
                continue
            head = []
            for k in range(i, min(i + 8, len(raw))):
                if k > i and (not raw[k].strip() or not code[k].strip()):
                    break  # a blank line or a comment ends the statement
                head.append(raw[k].strip())
                if re.search(r":=|==|\bwhere\b", code[k]):
                    break
            j = i - 1
            while j >= 0 and OUTLINE_SKIP.match(code[j]):
                j -= 1
            comment = []
            while j >= 0 and raw[j].strip() and not code[j].strip():
                comment.insert(0, raw[j].strip())
                j -= 1
            print(f"{file}:{i + 1}: {' '.join(head)[:500]}")
            if comment:
                print("    " + " ".join(comment)[:500])
    if not found:
        print(f"{wanted}: no such file")


# --------------------------------------------------------------------------
# Math and pseudo-code typography
# --------------------------------------------------------------------------

KINDS = setting("KINDS", [])
MESSAGES = set(setting("MESSAGES", [])) | {n for k in KINDS for n in k.get("messages", [])}
KEYWORDS = set(setting("KEYWORDS", []))
VARIABLES = set(setting("VARIABLES", []))
MATH_WORDS = setting("MATH_WORDS", {})
MATH_WORD_SET = {word for words in MATH_WORDS.values() for word in words}
TEMPORAL = {"□", "◇", "↝"}
TOKEN = re.compile(r"<[^>]+>|&#?\w+;|([^\W\d_][^\W_]*)(?:_(\{[^{}]*(?:\{[^{}]*\}[^{}]*)*\}|[^\W_]+))?|.", re.S)


def style_word(word, pseudo, has_sub):
    if word in MESSAGES:
        return f'<span class="msg">{word}</span>'
    if pseudo and word in KEYWORDS:
        return f"<b>{word}</b>"
    if word in MATH_WORD_SET:
        return f'<span class="math-word">{word}</span>'
    if len(word) == 1:
        if word.isupper() and not word.isascii():
            return word  # capital Greek letters stay upright
        return f"<var>{word}</var>"
    if has_sub or word in VARIABLES:
        return f"<var>{word}</var>"
    return word


def mathify(text, pseudo=False):
    """Italic variables, roman function names, and x_y as a subscript."""
    out = []
    for match in TOKEN.finditer(text):
        word, sub = match.group(1), match.group(2)
        if word is None:
            token = match.group(0)
            out.append(f'<span class="op">{token}</span>' if token in TEMPORAL else token)
            continue
        out.append(style_word(word, pseudo, sub is not None))
        if sub is not None:
            if sub.startswith("{"):
                sub = sub[1:-1]
            out.append("<sub>" + mathify(sub) + "</sub>")
    return "".join(out)


def kind_pattern(kind):
    """The pattern of the items of one kind in math that mathify() made."""
    alts = [rf'<span class="msg">{re.escape(name)}</span>' for name in kind.get("messages", [])]
    alts += [rf"<var>{re.escape(name)}</var>(?:<sub>.*?</sub>)?" for name in kind.get("variables", [])]
    alts += [rf"(?<![\w&])(?:{word})(?!\w)" for word in kind.get("words", [])]
    return "|".join(alts) or r"(?!)"


def painter(pseudo):
    """A function that puts each item of a kind in a span with the class
    k-<token>. In math, a kind with "math": False keeps its plain style. Only
    the name of a message gets the color, so each variable in a message keeps
    its own color."""
    kinds = [k for k in KINDS if pseudo or k.get("math", True)]
    if not kinds:
        return lambda text: text
    pattern = re.compile("|".join(f"(?P<k{i}>{kind_pattern(k)})" for i, k in enumerate(kinds))
                         + r"|<[^>]+>", re.S)

    def sub(match):
        for i, kind in enumerate(kinds):
            if match.group(f"k{i}") is not None:
                return f'<span class="k-{kind["token"]}">{match.group(0)}</span>'
        return match.group(0)  # a tag stays as it is
    return lambda text: pattern.sub(sub, text)


PAINT_MATH = painter(pseudo=False)
PAINT_PSEUDO = painter(pseudo=True)
LINE_RANGE = re.compile(r"(\d+)(?:\s*[–-]\s*(\d+))?")


def pseudo_rows(block):
    """Split a pseudo-code block into (lines of the paper, code) pairs."""
    rows = []
    for raw in block.strip("\n").splitlines():
        if "|" not in raw:
            raise BuildError(f"pseudo-code line without '|': {raw!r}")
        lines, code = raw.split("|", 1)
        rows.append((lines.strip(), code[1:] if code.startswith(" ") else code))
    return rows


def colored_list(match):
    """A list with the class "colored": its math gets the colors of the
    pseudo-code, for example the Notation list."""
    body = re.sub(r"<m>(.*?)</m>",
                  lambda m: f'<span class="m">{PAINT_PSEUDO(mathify(m.group(1)))}</span>',
                  match.group(2), flags=re.S)
    return match.group(1) + body + match.group(3)


def line_anchors(cells):
    """The anchor names of the rows: the first row with line n gets "n", a
    later row with the same line gets "nb", then "nc"."""
    seen, result = {}, []
    for cell in cells:
        names = []
        for first, last in LINE_RANGE.findall(cell):
            for number in range(int(first), int(last or first) + 1):
                count = seen.get(number, 0)
                seen[number] = count + 1
                names.append(f"{number}" + ("" if count == 0 else "bcdefgh"[count - 1]))
        result.append(names)
    return result


def display_math(label, body, refs=""):
    """Display math. A line can break only where the source has three spaces.
    The <src> markers in refs go to the right of the formula."""
    parts = [part for part in re.split(r" {3,}", body.strip()) if part]
    inner = " ".join(f'<span class="mpart">{PAINT_MATH(mathify(part))}</span>' for part in parts)
    head = f'<span class="mb-label">{label}</span>' if label else ""
    tail = f'<span class="mb-ref">{refs.strip()}</span>' if refs.strip() else ""
    return f'<div class="mb">{head}<span class="mbody">{inner}</span>{tail}</div>'


# --------------------------------------------------------------------------
# Structured proofs (RULES.md, Structured proofs)
# --------------------------------------------------------------------------

def attrs(text):
    return {k: (v if v is not None else True)
            for k, v in re.findall(r'(\w+)(?:="([^"]*)")?', text)}


STEP_TAG = re.compile(r'<step n="([^"]*)">|</step>')
# The claim of a step ends at its proof, its sketch, its first sub-step, or a block.
CLAIM_END = re.compile(r'<pf>|<div class="pf"|<sketch>|<step |</step>|<p[ >]|<fig\s|<figure|<ul|<ol')
KEYWORD = re.compile(r"^(Case|Assume|It suffices|Pick|Let)\b")
HYP_NAME = re.compile(r"H[1-9]\d*")
SR = re.compile(r'<sr(?: sec="([^"]*)")?>(.*?)</sr>', re.S)


def step_tree(text):
    """Split a proof into a list of strings and steps. A step is (name, body),
    and its body is again a list of strings and steps."""
    root, stack, pos = [], [], 0
    current = root
    for match in STEP_TAG.finditer(text):
        current.append(text[pos:match.start()])
        if match.group(1) is not None:
            node = (match.group(1), [])
            current.append(node)
            stack.append(current)
            current = node[1]
        elif stack:
            current = stack.pop()
        else:
            raise BuildError("a </step> without its <step>")
        pos = match.end()
    if stack:
        raise BuildError("a <step> without its </step>")
    current.append(text[pos:])
    return root


def split_claim(body):
    """The claim of a step, and the rest of its body."""
    head = body[0]
    cut = CLAIM_END.search(head)
    end = cut.start() if cut else len(head)
    return head[:end].strip(), [head[end:]] + body[1:]


def step_id(sec, name):
    """The anchor of step or assumption NAME in the proof of section SEC."""
    return f"{sec}-{name.replace('.', '-')}"


def ref_visible(ref, at):
    """The reference rule: the proof of step AT can cite an earlier step of its
    own level, and an earlier step of each level that contains it."""
    k = len(ref)
    return k <= len(at) and ref[:-1] == at[:k - 1] and ref[-1] < at[k - 1]


def hyp_visible(declared, suffices, at):
    """The assumptions of a step "It suffices to assume" hold in the later steps of
    its level. The assumptions of a step "Assume" hold in the proof of that step."""
    n = len(declared)
    if suffices:
        return len(at) >= n and at[:n - 1] == declared[:-1] and at[n - 1] > declared[-1]
    return at[:n] == declared


# --------------------------------------------------------------------------
# One document
# --------------------------------------------------------------------------

DOC_PHRASES = {phrase.lower(): slug for slug, _, phrase in DOCUMENTS if phrase}


class Document:
    def __init__(self, slug, title, ctx):
        self.slug, self.title, self.ctx = slug, title, ctx
        self.refs = []          # (anchor, name, file, line) of each <src> marker
        self.figures = 0
        self.figure_ids = []
        self.anchor = ""        # id of the latest heading
        self.step_refs = []     # the targets of the <sr> markers

    # -- links to the formal source -------------------------------------------

    def resolve(self, attr_text):
        """The name, the file, and the line of a <src> marker, and whether it is hidden."""
        a = attrs(attr_text)
        name = a.get("name")
        if not name:
            raise BuildError(f"{self.slug}: <src> marker without a name")
        found = self.ctx["index"].get(name, [])
        if "file" in a:
            found = [hit for hit in found if hit[0] == a["file"] or hit[0].endswith("/" + a["file"])]
        files = sorted({hit[0] for hit in found})
        if not found:
            where = f" in {a['file']}" if "file" in a else ""
            raise BuildError(f"{self.slug}: no definition of {name}{where}; build.py --where {name} searches")
        if len(files) > 1:
            raise BuildError(f"{self.slug}: {name} is defined in {', '.join(files)}; add file=")
        file, line = found[0]
        return name, file, line, "hide" in a

    def number_refs(self, text):
        """Number the rows of the appendix. A generated appendix (<appendix/>)
        has each formal name of the document once, in the order of its first
        use. A written appendix (a section with the id "appendix") has the
        names of its own <src> markers, in their order."""
        start = text.find('<h2 id="appendix">')
        self.written_appendix = start >= 0 and "<appendix/>" not in text
        self.rows, self.shown = {}, set()
        for match in re.finditer(r"<src\s+([^>]*?)/>", text[start:] if self.written_appendix else text):
            name, file, line, _ = self.resolve(match.group(1))
            self.rows.setdefault((name, file, line), len(self.rows) + 1)

    def src_ref(self, attr_text):
        name, file, line, hide = self.resolve(attr_text)
        self.refs.append((self.anchor, name, file, line))
        if hide:
            return ""
        number = self.rows.get((name, file, line))
        if number is None:
            raise BuildError(f"{self.slug}: {name} ({file}) is not in the appendix; add a row for it")
        if self.written_appendix and self.anchor == "appendix":
            target = "" if number in self.shown else f' id="src-{number}"'
            self.shown.add(number)
            return (f'<span class="src-ref"{target}><span class="src-n">{LABEL}:{number}</span> '
                    f'[{self.link(file, line)}]</span>')
        return (f'<span class="src-ref">[<a class="src-row" href="#src-{number}" '
                f'title="{name}, {file}:{line}">{LABEL}:{number}</a>]</span>')

    def link(self, file, line):
        sha, link = self.ctx["sha"], setting("LINK")
        if sha and link:
            url = link.format(sha=sha, path=self.ctx["prefix"] + file, line=line)
            return f'<a class="src" href="{html.escape(url)}">{file}:{line}</a>'
        return f'<span class="src">{file}:{line}</span>'

    def appendix(self, text):
        """A table of the formal names of the document, numbered, and grouped by
        the heading of their first use."""
        heads = {anchor: re.sub(r"<[^>]+>", "", title).strip()
                 for anchor, title in re.findall(r'<h[23] id="([^"]+)">(.*?)</h[23]>', text, re.S)}
        first = {}
        for anchor, name, file, line in self.refs:
            first.setdefault((name, file, line), anchor)
        groups = {}
        for key, anchor in first.items():
            groups.setdefault(anchor, []).append(key)
        rows = []
        for anchor, items in groups.items():
            label = f'<a href="#{anchor}">{heads.get(anchor, anchor)}</a>' if anchor else "Introduction"
            for k, (name, file, line) in enumerate(items):
                number = self.rows[(name, file, line)]
                group = f'<td class="grp" rowspan="{len(items)}">{label}</td>' if k == 0 else ""
                rows.append(f'<tr id="src-{number}"><td class="src-n">{LABEL}:{number}</td>{group}'
                            f'<td><code>{name}</code></td>'
                            f'<td><span class="src-ref">[{self.link(file, line)}]</span></td></tr>')
        return ('<div class="table-wrap"><table class="appx"><thead><tr><th>Reference</th>'
                f'<th>Part of this document</th><th>{LANG["name"]} name</th><th>Definition</th></tr></thead>'
                f'<tbody>{"".join(rows)}</tbody></table></div>')

    # -- blocks ---------------------------------------------------------------

    def figure(self, match):
        a = attrs(match.group(1))
        name = a.get("name", "")
        draw = diagrams.DIAGRAMS.get(name)
        if draw is None:
            raise BuildError(f"{self.slug}: no diagram named {name}")
        self.figures += 1
        self.figure_ids.append(f"fig-{name}")
        caption = match.group(2).strip()
        return (f'<figure id="fig-{name}"><div class="fig-scroll">{draw()}</div>'
                f'<figcaption><b>Figure {self.figures}.</b> {caption}</figcaption></figure>')

    def block(self, kind, head, items):
        lis = []
        for match in re.finditer(r"<li([^>]*)>(.*?)</li>", items, re.S):
            a = attrs(match.group(1))
            back = ""
            if "ref" in a:
                line = re.fullmatch(rf"(?:{re.escape(MODEL)}\.html)?#L(\w+)", a["ref"])
                if line:
                    self.line_target(line.group(1))
                back = (f' <a class="back" href="{a["ref"]}" '
                        f'aria-label="Go to the definition">↩</a>')
            lis.append(f"<li>{match.group(2).strip()}{back}</li>")
        return (f'<aside class="blk {kind}"><div class="blk-head">{head}</div>'
                f'<ul>{"".join(lis)}</ul><div class="blk-end"></div></aside>')

    @staticmethod
    def statement(match):
        """A statement box. In a claim or a theorem with parts (a), (b), ...,
        a line with "and" separates the parts, because each part is true."""
        label, name, ident, body = match.group(1), match.group(2), match.group(3), match.group(4).strip()
        part = '<div class="mb"><span class="mb-label">'
        head, *parts = body.split(part)
        if label in ("Claim", "Theorem") and len(parts) > 1:
            body = head + part + ('<div class="stmt-and">and</div>' + part).join(parts)
        if name:
            # "Definition: Name." and, on the same line, a first paragraph before the formulas.
            label = f'{label}:<span class="stmt-name">{name}.</span>'
            lead = re.fullmatch(r"\s*<p>(.*?)</p>\s*", head, re.S)
            if lead:
                label += f'<span class="stmt-lead">{lead.group(1)}</span>'
                body = body[len(head):]
        anchor = f' id="{ident}"' if ident else ""
        label = re.sub(r" (\(\w\))$", r' <span class="stmt-part">\1</span>', label)  # "(a)" stays lowercase
        # One formula: its references go to the label line, on the right.
        # With several formulas, each reference stays on the line of its formula.
        refs = re.findall(r'<span class="mb-ref">.*?</span>', body)
        if body.count('<div class="mb">') == 1 and len(refs) == 1:
            body = body.replace(refs[0], "")
            label += refs[0]
        return (f'<div class="stmt"{anchor}><div class="stmt-label">{label}</div>'
                f'<div class="stmt-body">{body}</div></div>')

    @staticmethod
    def pseudo(match):
        rows = pseudo_rows(match.group(1))
        anchors = iter(line_anchors([lines for lines, _ in rows if lines]))
        groups = [[]]
        for lines, code in rows:
            depth = (len(code) - len(code.lstrip(" "))) // 2
            code = code.strip()
            if not code:
                groups[-1].append('<tr class="gap"><td></td><td></td></tr>')
                continue
            ids = ""
            if lines:
                groups.append([])   # each rule gets its own tbody
                ids = "".join(f'<span class="anchor" id="L{name}"></span>' for name in next(anchors))
            groups[-1].append(f'<tr><td class="pl">{ids}{lines}</td>'
                              f'<td class="pc d{depth}">{PAINT_PSEUDO(mathify(code, pseudo=True))}</td></tr>')
        body = "".join(f"<tbody>{''.join(group)}</tbody>" for group in groups if group)
        legend = "".join(f'<span class="k-{k["token"]}">{k["label"]}</span>'
                         for k in KINDS if k.get("legend", True))
        first, second = setting("PSEUDO_HEAD", ("Paper", "Rule"))
        return (f'<p class="pseudo-legend">{legend}</p>'
                '<div class="pseudo-wrap"><table class="pseudo">'
                f'<thead><tr><th>{first}</th><th>{second}</th></tr></thead>'
                f'{body}</table></div>')

    # -- structured proofs ----------------------------------------------------

    @staticmethod
    def tag_sections(text):
        """Give each <proof> and each <sr> the id of the heading above it, or of
        the statement with an id above it."""
        sec = ""

        def tag(match):
            nonlocal sec
            if match.group(1):
                sec = match.group(1)
                return match.group(0)
            return f'<{match.group(2)} sec="{sec}">'
        return re.sub(r'<(?:h[23]|stmt)\b[^>]*?\bid="([^"]+)"|<(proof|sr)>', tag, text)

    def proof(self, match):
        sec, inner = match.group(1) or "", match.group(2).strip()
        inner = re.sub(r"<sketch>(.*?)</sketch>",
                       lambda m: f'<p class="sketch"><span class="sketch-label">Sketch:</span> {m.group(1).strip()}</p>',
                       inner, flags=re.S)
        inner = re.sub(r"<pf>(.*?)</pf>",
                       lambda m: f'<div class="pf"><span class="pf-label">Proof:</span> {m.group(1).strip()}</div>',
                       inner, flags=re.S)
        inner = re.sub(r'<hyp n="([^"]+)">(.*?)</hyp>',
                       lambda m: (f'<span class="hyp" id="{step_id(sec, m.group(1))}">'
                                  f'<span class="hyp-name">{m.group(1)}:</span> {m.group(2).strip()}</span>'),
                       inner, flags=re.S)
        body = self.steps(step_tree(inner), sec, ())
        return ('<div class="proof"><div class="proof-label">Proof</div>'
                f'{body}<div class="qed" aria-hidden="true">∎</div></div>')

    def steps(self, items, sec, parent):
        """Render a level of a structured proof. A step with sub-steps is a
        <details> element that is open by default, so that it also prints."""
        out, number = [], 0
        for item in items:
            if isinstance(item, str):
                out.append(item)
                continue
            name, body = item
            number += 1
            expected = ".".join(str(k) for k in parent + (number,))
            if name != expected:
                raise BuildError(f"{self.slug}: in the proof of #{sec}, step {name} must be {expected}")
            claim, rest = split_claim(body)
            if claim == "Q.E.D.":
                claim = '<span class="kw">Q.E.D.</span>'
            else:
                claim = KEYWORD.sub(r'<span class="kw">\1</span>', claim)
            num = f'<span class="step-num">{name}.</span>'
            inner = self.steps(rest, sec, parent + (number,))
            if any(not isinstance(x, str) for x in body):
                out.append(f'<details class="step" id="{step_id(sec, name)}" open><summary>{num}'
                           f'<span class="step-claim">{claim}</span></summary>'
                           f'<div class="step-sub">{inner}</div></details>')
            else:
                out.append(f'<div class="step" id="{step_id(sec, name)}">{num}<div class="step-body">'
                           f'<div class="step-claim">{claim}</div>{inner}</div></div>')
        return "".join(out)

    @staticmethod
    def dfn_ids(text):
        """Give each <dfn> the id "def-" and its term, so that a link can go to the
        definition. A second <dfn> of the same term gets "-2"."""
        seen = {}

        def tag(match):
            term = re.sub(r"<[^>]+>", "", match.group(1)).strip().lower()
            ident = "def-" + re.sub(r"[^a-z0-9]+", "-", term).strip("-")
            seen[ident] = seen.get(ident, 0) + 1
            if seen[ident] > 1:
                ident += f"-{seen[ident]}"
            return f'<dfn id="{ident}">{match.group(1)}</dfn>'
        return re.sub(r"<dfn>(.*?)</dfn>", tag, text, flags=re.S)

    # -- links for navigation -------------------------------------------------

    # Text that keeps its words: links, headings, figures, tables of formal names,
    # the table of contents, the label of a figure, and each tag.
    NAV_SKIP = (r'<a\b.*?</a>|<(h[23])\b.*?</\2>|<svg\b.*?</svg>|<nav\b.*?</nav>'
                r'|<table class="appx".*?</table>|<b>Figure \d+\.</b>|<[^>]+>')
    NAV_NAME = (rf'\b({CLAIM})(?: \(([a-z])\))?(?![\w(])'
                r'|\b(Part ([A-Z]))\b|\b(Figure (\d+))\b|\b([Tt]he appendix)\b'
                + ("|(" + "|".join(f"[{p[0].upper()}{p[0]}]{re.escape(p[1:])}"
                                   for p in sorted(DOC_PHRASES, key=len, reverse=True)) + ")"
                   if DOC_PHRASES else ""))

    def nav_links(self, text):
        """Link each name of a claim (C1, or C1 (b) to its part), of a part, of a
        figure, the appendix, and the other documents. A name in its own
        section, in a heading, in a figure, or in a link stays as it is."""
        ids = set(re.findall(r'\bid="([^"]+)"', text))
        here = ""

        def link(href, words):
            return f'<a class="sr" href="{href}">{words}</a>'

        def name(match):
            nonlocal here
            if match.group(1):
                head = re.match(r'<h[23]\b[^>]*\bid="([^"]+)"', match.group(0))
                if head:
                    here = head.group(1)
                return match.group(0)
            claim, part, whole = match.group(3), match.group(4), match.group(0)
            if claim:
                target = claim.lower()
                if target == here:
                    return whole
                if target in ids:
                    if part and target + part in ids:
                        return link(f"#{target}{part}", whole)
                    return link(f"#{target}", claim) + whole[len(claim):]
                # A claim of another document.
                other = next((slug for slug, found in self.ctx.get("doc_ids", {}).items()
                              if slug != self.slug and target in found), None)
                if other is None:
                    return whole
                if part and target + part in self.ctx["doc_ids"][other]:
                    return link(f"{other}.html#{target}{part}", whole)
                return link(f"{other}.html#{target}", claim) + whole[len(claim):]
            if match.group(5):
                target = "part" + match.group(6)
                return link(f"#{target}", whole) if target in ids and target != here else whole
            if match.group(7):
                k = int(match.group(8))
                return link(f"#{self.figure_ids[k - 1]}", whole) if k <= len(self.figure_ids) else whole
            if match.group(9):
                return link("#appendix", whole) if here != "appendix" else whole
            slug = DOC_PHRASES[whole.lower()]
            return whole if slug == self.slug else link(f"{slug}.html", whole)

        return re.sub(f"({self.NAV_SKIP})|{self.NAV_NAME}", name, text, flags=re.S)

    # Text where a term stays as it is: the name linker's list, and also the
    # definitions, the display formulas, the pseudo-code, and code.
    TERM_SKIP = (NAV_SKIP.replace(r"|<[^>]+>", "") + r'|<dfn\b.*?</dfn>|<div class="mb".*?</div>'
                 r'|<table class="pseudo".*?</table>|<code>.*?</code>|<[^>]+>')

    def term_links(self, text):
        """Link the first use of each defined term in each section to its <dfn>,
        when the definition is in an earlier section or in MODEL. A section
        that already links to the definition gets no second link."""
        terms = {}
        for match in re.finditer(r'<dfn id="([^"]+)">(.*?)</dfn>', text, re.S):
            term = re.sub(r"<[^>]+>", "", match.group(2)).strip().lower()
            if term:
                terms.setdefault(term, ("#" + match.group(1), match.start()))
        model = SRC / f"{MODEL}.html"
        if self.slug != MODEL and model.exists():
            for match in re.finditer(r"<dfn>(.*?)</dfn>", model.read_text(), re.S):
                term = re.sub(r"<[^>]+>", "", match.group(1)).strip().lower()
                ident = "def-" + re.sub(r"[^a-z0-9]+", "-", term).strip("-")
                if term:
                    terms.setdefault(term, (f"{MODEL}.html#{ident}", -1))
        if not terms:
            return text
        heads = [(m.start(), m.group(1)) for m in re.finditer(r'<h[23] id="([^"]+)"', text)]
        starts = [start for start, _ in heads]
        ends = starts[1:] + [len(text)]
        done = {name: set(re.findall(r'href="([^"]+)"', text[start:end]))
                for (start, name), end in zip(heads, ends)}
        words = "|".join(re.escape(term) for term in sorted(terms, key=len, reverse=True))

        def link(match):
            if match.group(1):
                return match.group(0)
            k = bisect.bisect_right(starts, match.start()) - 1
            if k < 0 or heads[k][1] in ("appendix", "toc"):
                return match.group(0)
            target, defined = terms[match.group(3).lower()]  # group 2 is the heading tag of NAV_SKIP
            if 0 <= heads[k][0] <= defined or target in done[heads[k][1]]:
                return match.group(0)  # defined in this section or later, or linked already
            done[heads[k][1]].add(target)
            return f'<a class="term" href="{target}">{match.group(0)}</a>'

        return re.sub(f"({self.TERM_SKIP})|\\b({words})(?:s|es)?\\b", link, text, flags=re.S | re.I)

    def step_ref(self, match):
        sec, name = match.group(1) or "", match.group(2).strip()
        target = step_id(sec, name)
        self.step_refs.append(target)
        return f'<a class="sr" href="#{target}">{name}</a>'

    # -- links to lines of the pseudo-code ------------------------------------

    def line_target(self, name):
        if name not in self.ctx["pseudo_lines"]:
            raise BuildError(f"{self.slug}: the pseudo-code has no line {name or '?'}")
        doc = "" if self.slug == MODEL else f"{MODEL}.html"
        return f"{doc}#L{name}"

    def pl_link(self, match):
        a = attrs(match.group(1) or "")
        text = match.group(2)
        number = re.search(r"\d+", text)
        name = a.get("n") or (number.group(0) if number else "")
        return f'<a class="pl" href="{self.line_target(name)}">{text}</a>'

    def toc(self, body):
        items, open_sub = [], False
        for match in re.finditer(r'<h([23]) id="([^"]+)">(.*?)</h\1>', body, re.S):
            level, anchor, text = match.groups()
            text = re.sub(r"<a [^>]*>.*?</a>", "", text)
            if level == "2":
                if open_sub:
                    items.append("</ul></li>")
                    open_sub = False
                elif items:
                    items.append("</li>")
                items.append(f'<li><a href="#{anchor}">{text}</a>')
            else:
                if not open_sub:
                    items.append("<ul>")
                    open_sub = True
                items.append(f'<li><a href="#{anchor}">{text}</a></li>')
        items.append("</ul></li>" if open_sub else "</li>")
        return f'<nav class="toc" aria-label="Contents"><h2>Contents</h2><ul>{"".join(items)}</ul></nav>'

    # -- the whole document ---------------------------------------------------

    def expand(self, source):
        text = self.tag_sections(source)
        text = re.sub(r'<tip text="([^"]*)">(.*?)</tip>',
                      lambda m: (f'<label class="tip"><input type="checkbox" class="tip-box">{m.group(2)}'
                                 f'<span class="tip-icon" aria-hidden="true"></span>'
                                 f'<span class="tip-text" role="note">{m.group(1)}</span></label>'),
                      text, flags=re.S)
        text = re.sub(r"<pseudo>(.*?)</pseudo>", self.pseudo, text, flags=re.S)
        text = re.sub(r"<pl(\s[^>]*)?>(.*?)</pl>", self.pl_link, text, flags=re.S)
        text = self.dfn_ids(text)
        text = re.sub(r'<mb(?: label="([^"]*)")?>(.*?)</mb>((?:[ \t]*<src\s[^>]*/>)*)',
                      lambda m: display_math(m.group(1), m.group(2), m.group(3)), text, flags=re.S)
        text = re.sub(r'(<ul class="defs colored">)(.*?)(</ul>)', colored_list, text, flags=re.S)
        text = re.sub(r"<m>(.*?)</m>",
                      lambda m: f'<span class="m">{PAINT_MATH(mathify(m.group(1)))}</span>', text, flags=re.S)
        text = re.sub(r"<insight>(.*?)</insight>",
                      lambda m: self.block("insight", "★ Insight", m.group(1)), text, flags=re.S)
        text = re.sub(r"<reminder>(.*?)</reminder>",
                      lambda m: self.block("reminder", "↺ Reminder", m.group(1)), text, flags=re.S)
        text = re.sub(r'<note(?: title="([^"]*)")?>(.*?)</note>',
                      lambda m: (f'<div class="note">'
                                 + (f'<p class="note-title">{m.group(1)}</p>' if m.group(1) else "")
                                 + f'{m.group(2).strip()}</div>'), text, flags=re.S)
        text = re.sub(r'<repair title="([^"]*)">(.*?)</repair>',
                      lambda m: (f'<aside class="blk repair"><div class="blk-head">✎ Repair: {m.group(1)}</div>'
                                 f'{m.group(2).strip()}<div class="blk-end"></div></aside>'),
                      text, flags=re.S)
        text = re.sub(r'<stmt label="([^"]*)"(?: name="([^"]*)")?(?: id="([^"]*)")?>(.*?)</stmt>',
                      self.statement, text, flags=re.S)
        text = re.sub(r"<fig\s+([^>]*)>(.*?)</fig>", self.figure, text, flags=re.S)
        text = re.sub(r'<proof(?: sec="([^"]*)")?>(.*?)</proof>', self.proof, text, flags=re.S)
        text = SR.sub(self.step_ref, text)
        for target in self.step_refs:
            if f'id="{target}"' not in text:
                raise BuildError(f"{self.slug}: a step reference has no target #{target}")
        # The references to the formal source, in document order, with the nearest anchor.
        self.number_refs(text)
        pieces, last = [], 0
        for match in re.finditer(r'<h[23] id="([^"]+)"|<src\s+([^>]*?)/>', text):
            pieces.append(text[last:match.start()])
            if match.group(1):
                self.anchor = match.group(1)
                pieces.append(match.group(0))
            else:
                pieces.append(self.src_ref(match.group(2)))
            last = match.end()
        pieces.append(text[last:])
        text = "".join(pieces)
        if "<toc/>" in text:
            text = text.replace("<toc/>", self.toc(text))
        if "<appendix/>" in text:
            text = text.replace("<appendix/>", self.appendix(text))
        text = self.nav_links(text)
        text = self.term_links(text)
        leftover = re.findall(r"</?(?:src|m|mb|fig|insight|reminder|note|stmt|pseudo|proof|appendix|pl|repair|tip"
                              r"|step|pf|sketch|hyp|sr)\b[^>]*>", text)
        if leftover:
            raise BuildError(f"{self.slug}: markers left after expansion: {leftover[:5]}")
        return text

    def render(self, source):
        body = self.expand(source)
        nav = []
        for slug, title, _ in DOCUMENTS:
            if slug == self.slug:
                nav.append(f'<span class="here">{title}</span>')
            elif (SRC / f"{slug}.html").exists():
                nav.append(f'<a href="{slug}.html">{title}</a>')
            else:
                nav.append(f'<span class="todo" title="This document is not written yet">{title}</span>')
        return TEMPLATE.format(
            title=html.escape(self.title),
            site=html.escape(setting("SITE", "Proofs explained")),
            css=self.ctx["css"],
            defs=diagrams.DEFS,
            nav=" · ".join(nav),
            body=body,
            footer=footer(self.ctx),
        )


TEMPLATE = """<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{title} ({site})</title>
<style>
{css}
</style>
</head>
<body>
{defs}
<header class="top"><span class="site">{site}</span><nav aria-label="Documents">{nav}</nav></header>
<main>
<h1>{title}</h1>
{body}
</main>
<footer>{footer}</footer>
</body>
</html>
"""


def footer(ctx):
    lang, sha = LANG["name"], ctx["sha"]
    if sha is None:
        where = f"The line numbers are those of the {lang} files on disk on {ctx['date']}."
    else:
        tree = setting("TREE")
        commit = (f'<a href="{html.escape(tree.format(sha=sha, path=ctx["prefix"].rstrip("/")))}">{sha[:7]}</a>'
                  if tree else sha[:7])
        verb = "The links go to" if setting("LINK") else "The line numbers are those of"
        where = f"{verb} the {lang} files at commit {commit} ({ctx['date']})."
        if tree and "{sha}" not in tree:
            # The links go to a branch, not to a commit.
            path = ctx["prefix"].rstrip("/")
            where = (f'The links go to the {lang} files in <a href="{html.escape(tree.format(sha=sha, path=path))}">'
                     f'{html.escape(path)}</a> on the branch main.')
    return where + " A script made this document from its source file in <code>gen/src/</code>."


def kind_css():
    """The classes of each color token: k-<token> for text, and s-, f-, t-,
    tint-, and qfill-<token> for the figures."""
    rules = []
    for t in diagrams.TOKENS:
        rules += [f".k-{t} {{ color: var(--{t}); }}",
                  f"svg.dg .s-{t} {{ stroke: var(--{t}); }}",
                  f"svg.dg .f-{t}, svg.dg text.t-{t}, svg.dg tspan.t-{t} {{ fill: var(--{t}); }}",
                  f"svg.dg .tint-{t} {{ fill: var(--{t}); fill-opacity: 0.10; }}",
                  f"svg.dg .qfill-{t} {{ fill: var(--{t}); fill-opacity: 0.08; stroke: var(--{t}); stroke-width: 1.4; }}"]
    return "\n".join(rules)


# --------------------------------------------------------------------------
# Prose for the STE check
# --------------------------------------------------------------------------

class ProseExtractor(HTMLParser):
    BLOCK = {"p", "li", "h1", "h2", "h3", "td", "th", "figcaption", "div", "aside", "dd", "dt", "repair",
             "proof", "stmt", "note", "step", "pf", "sketch", "hyp"}
    SKIP = {"pseudo", "code", "mb", "svg", "style", "toc"}

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.out, self.skip, self.tips = [], 0, []

    def handle_starttag(self, tag, attributes):
        if tag == "tip":
            self.tips.append(re.sub(r"<m>.*?</m>", " X ", dict(attributes)["text"]))  # checked after the text
        elif tag in self.SKIP:
            self.skip += 1
        elif tag == "m":
            self.out.append(" X ")
            self.skip += 1
        elif tag in self.BLOCK:
            self.out.append("\n\n")

    def handle_endtag(self, tag):
        if tag in self.SKIP or tag == "m":
            self.skip = max(0, self.skip - 1)
        elif tag in self.BLOCK:
            self.out.append("\n\n")

    def handle_startendtag(self, tag, attributes):
        pass  # <src .../>, <toc/>, and <appendix/> carry no prose

    def handle_data(self, data):
        if not self.skip:
            self.out.append(data.replace("\n", " "))


def prose(source):
    parser = ProseExtractor()
    parser.feed(source)
    text = "".join(parser.out + ["\n\n" + tip for tip in parser.tips])
    paragraphs = [re.sub(r"\s+", " ", p).strip() for p in text.split("\n\n")]
    return "\n\n".join(p for p in paragraphs if p) + "\n"


def pseudo_lines():
    """The anchor names of the lines in the pseudo-code of MODEL."""
    path = SRC / f"{MODEL}.html"
    block = re.search(r"<pseudo>(.*?)</pseudo>", path.read_text(), re.S) if path.exists() else None
    if not block:
        return set()
    cells = [lines for lines, _ in pseudo_rows(block.group(1)) if lines]
    return {name for names in line_anchors(cells) for name in names}


# --------------------------------------------------------------------------
# Checks after the build. Each lint prints its warnings and returns their number.
# --------------------------------------------------------------------------

STE_CHECK = Path(os.path.expanduser(os.environ.get("STE_CHECK") or setting("STE_CHECK") or ""))

# Words that the reader must decode (project.py, WORD_LINTS). Not checked: a
# sentence that names the proof language (a note about the formal claim), the
# display formulas, the pseudo-code, and the tables. A third field True skips MODEL.
WORD_LINTS = [(lint[0], lint[1], len(lint) > 2 and lint[2]) for lint in setting("WORD_LINTS", [])]

# Prose only.
PROSE_LINTS = [(rf"\b(?:{CLAIM}) to (?:{CLAIM})\b", "a range of claims: write each name, so that each one is a link",
                False)]
for _word, _values in MATH_WORDS.items():
    _alts = "|".join(map(re.escape, _values))
    PROSE_LINTS.append((rf"\b{_word}s?(?: are)? (?:{_alts})\b|\b(?:{_alts}) {_word}s?\b",
                        f"a math word: write it as math, for example <m>{_values[0]}</m>", False))

# A figure has no <m>: these lints read its plain text.
FIGURE_LINTS = [lint for lint in WORD_LINTS if "<m>" not in lint[0]] + \
    [(lint[0], lint[1], False) for lint in setting("FIGURE_LINTS", [])]


def where(slug, text, pos):
    return f"src/{slug}.html:{text.count(chr(10), 0, pos) + 1}"


def sentence_at(text, match):
    """The sentence of text around a regex match."""
    start = max(text.rfind(". ", 0, match.start()), text.rfind(">", 0, match.start() - 1))
    end = text.find(". ", match.end())
    return text[start:end if end != -1 else len(text)]


def blank(text, pattern):
    """Replace each match of pattern with spaces, and keep the line numbers."""
    return re.sub(pattern, lambda m: re.sub(r"[^\n]", " ", m.group(0)), text, flags=re.S)


def mask_markup(text):
    """Blank the attributes of each tag, except the text of a tip, so that a lint
    reads only the words that the reader sees. The line numbers stay."""
    def tag(match):
        if match.group(1) == "tip":
            return match.group(0)
        return "<" + match.group(1) + re.sub(r"[^\n]", " ", match.group(2)) + ">"
    return re.sub(r"<(/?\w+)([^>]*)>", tag, text)


def lint_words(slug, source):
    """A warning for each word of WORD_LINTS and PROSE_LINTS in the prose."""
    masked = mask_markup(blank(source, r"<(pseudo|mb|table)\b.*?</\1>"))
    count = 0
    for pattern, message, model_term in WORD_LINTS + PROSE_LINTS:
        if model_term and slug == MODEL:
            continue
        for match in re.finditer(pattern, masked):
            if LANG["name"] in sentence_at(masked, match):
                continue
            print(f"warning: {where(slug, masked, match.start())}: {message} | {match.group(0)[:60]}")
            count += 1
    return count


def figure_texts(source):
    """For each figure of a source file: its name, its line, and its texts.
    The first text is the alternative text of the SVG."""
    figures = []
    for match in re.finditer(r'<fig\s+name="([^"]+)"', source):
        draw = diagrams.DIAGRAMS.get(match.group(1))
        if not draw:
            continue
        svg = draw()
        texts = re.findall(r'aria-label="([^"]*)"', svg)[:1]
        texts += [re.sub(r"<[^>]+>", "", t) for t in re.findall(r"<text\b[^>]*>(.*?)</text>", svg, re.S)]
        texts = [html.unescape(t).strip() for t in texts if t.strip()]
        figures.append((match.group(1), source.count("\n", 0, match.start()) + 1, texts))
    return figures


def lint_figures(slug, source):
    """A warning for each word of FIGURE_LINTS in the texts of the figures."""
    count = 0
    for name, line, texts in figure_texts(source):
        for text in dict.fromkeys(texts):  # a label can repeat in a figure
            for pattern, message, model_term in FIGURE_LINTS:
                if (model_term and slug == MODEL) or LANG["name"] in text:
                    continue
                for _ in re.finditer(pattern, text):
                    print(f"warning: src/{slug}.html:{line}: figure {name}: {message} | {text[:60]}")
                    count += 1
    return count


# Blocks that may compare the proof with the paper.
PAPER_BLOCKS = r'<div class="paper">.*?</div>|<(repair|note|fig|table|insight|h2|h3)\b.*?</\1>'


def lint_paper(slug, source):
    """A sentence that names the paper outside a block for it (RULES.md, Proof only).
    MODEL compares the model with the paper, not the proof, so the lint skips it."""
    words = setting("PAPER_WORDS")
    if not words or slug == MODEL:
        return 0
    masked = mask_markup(blank(source, PAPER_BLOCKS))
    seen = set()
    for match in re.finditer(words, masked):
        sentence = sentence_at(masked, match)
        if sentence in seen:
            continue
        seen.add(sentence)
        excerpt = re.sub(r"<[^>]+>|\s+", " ", sentence).strip(" .>")[:60]
        print(f"warning: {where(slug, masked, match.start())}: a comparison with the paper: put it in "
              f"<div class=\"paper\"> | {excerpt}")
    return len(seen)


def lint_definitions(slug, source):
    """A term that the document uses before its <dfn> (RULES.md, Parts before the whole)."""
    # Not uses: the formulas, the headings, the plan sections (they name the terms
    # ahead on purpose), and a sentence that says "defined below".
    plans = "|".join(map(re.escape, setting("PLAN_SECTIONS", ["plan"]))) or "(?!)"
    text = blank(source, rf"<h2 id=\"(?:{plans})\">.*?(?=<h2|\Z)|<(mb|pseudo|h[1-3])\b.*?</\1>"
                         r"|[^.>]*\bdefined below\b[^.<]*")
    text = re.sub(r"<[^>]+>", lambda m: " " * len(m.group(0)), text)  # the tags go, the positions stay
    count = 0
    for match in re.finditer(r"<dfn>(.*?)</dfn>", source):
        term = re.sub(r"<[^>]+>", "", match.group(1)).strip()
        use = re.search(r"(?i)\b" + re.escape(term) + r"(?:s|es)?\b", text[:match.start()])
        used, defined = (text.count("\n", 0, i) + 1 for i in ((use.start() if use else 0), match.start()))
        if use and used != defined:  # a use in the same paragraph is part of the definition
            print(f"warning: src/{slug}.html:{used}: \"{term}\" is used before its definition at line {defined}")
            count += 1
    return count


def lint_math(slug, source):
    """A pattern of MATH_LINTS in a formula or in the pseudo-code."""
    count = 0
    for pattern, message in setting("MATH_LINTS", []):
        for block in re.finditer(r"<(m|mb|pseudo)\b[^>]*>(.*?)</\1>", source, re.S):
            for match in re.finditer(pattern, block.group(2)):
                print(f"warning: {where(slug, source, block.start(2) + match.start())}: {message}"
                      f" | {match.group(0)}")
                count += 1
    return count


# The start of a paragraph that only gives the places of formal names.
SPEC_PARAGRAPH = setting("SPEC_PARAGRAPH", r"^<p>(?:The (?:\w+ )?(?:claims?|theorems?|invariants?|lemmas?"
                                           r"|definitions?) (?:is|are) at|Part \(a\) is at)")


def lint_spec(slug, source):
    """A paragraph about the formal files without class="spec" (RULES.md, Notes about the formal source)."""
    count = 0
    for match in re.finditer(SPEC_PARAGRAPH, source, re.M):
        print(f"warning: {where(slug, source, match.start())}: a paragraph about the {LANG['name']} files: "
              f"use <p class=\"spec\"> | {source[match.start():match.start() + 50]}")
        count += 1
    return count


def claim_sections(source):
    """(name, start, end) of each section of a claim: a heading whose text starts
    with the name of a claim and a period, or the heading with the id "theorem"."""
    heads = list(re.finditer(r'<h([23]) id="([^"]+)">(.*?)</h\1>', source, re.S))
    for i, head in enumerate(heads):
        title = re.sub(r"<[^>]+>", "", head.group(3)).strip()
        named = re.match(rf"({CLAIM})\.", title)
        name = named.group(1) if named else ("Theorem" if head.group(2) == "theorem" else None)
        if name:
            yield name, head.start(), heads[i + 1].start() if i + 1 < len(heads) else len(source)


FORMULA_WORDS = r"<mb\b[^>]*>(.*?)</mb>(?:\s*<src\b[^>]*/>)*\s*<p>(.*?)</p>"


def claim_words(source):
    """The formulas and the words of each claim: {"C1 (b)": (formula, words)}.
    The words of a part are the <p> after its formula."""
    claims = {}
    for name, start, end in claim_sections(source):
        section = source[start:end]
        for split in re.finditer(r'<stmt label="Claim \((\w)\)"[^>]*>(.*?)</stmt>', section, re.S):
            formulas = " ".join(re.findall(r"<mb\b[^>]*>(.*?)</mb>", split.group(2), re.S))
            claims[f"{name} ({split.group(1)})"] = (formulas, re.sub(r"<mb\b.*?</mb>", "", split.group(2), flags=re.S))
        stmt = re.search(r'<stmt label="(?:Claim|Theorem)">(.*?)</stmt>', section, re.S)
        if not stmt:
            continue
        parts = re.findall(r'<mb label="\((\w)\)">(.*?)</mb>(?:\s*<src\b[^>]*/>)*\s*<p>(.*?)</p>', stmt.group(1), re.S)
        for part, formula, words in parts:
            claims[f"{name} ({part})"] = (formula, words)
        if not parts:
            formulas = " ".join(re.findall(r"<mb\b[^>]*>(.*?)</mb>", stmt.group(1), re.S))
            claims[name] = (formulas, re.sub(r"<mb\b.*?</mb>", "", stmt.group(1), flags=re.S))
    return claims


def lint_qualifiers(slug, source):
    """The words of a formula without the qualifier that its formula needs, and
    a Reminder of a claim without the qualifier of its claim (RULES.md, State
    each restriction, and Words of a Reminder)."""
    count = 0
    claims = claim_words(source)
    for formula_pattern, words_pattern, qualifier in setting("QUALIFIER_LINTS", []):
        for stmt in re.finditer(r"<stmt\b[^>]*>(.*?)</stmt>", source, re.S):
            for part in re.finditer(FORMULA_WORDS, stmt.group(1), re.S):
                formula, words = part.group(1), part.group(2)
                if re.search(formula_pattern, formula) and re.search(words_pattern, words) and qualifier not in words:
                    print(f"warning: {where(slug, source, stmt.start(1) + part.start(2))}: the formula has "
                          f"{formula_pattern}: write \"{qualifier}\" | {re.sub(r'<[^>]+>', '', words)[:60]}")
                    count += 1
        for item in re.finditer(rf"<li[^>]*>({CLAIM}(?: \(\w\))?): (.*?)</li>", source, re.S):
            claim = claims.get(item.group(1))
            if claim and qualifier in claim[1] and qualifier not in item.group(2):
                print(f"warning: {where(slug, source, item.start(2))}: the Reminder of {item.group(1)} lacks "
                      f"\"{qualifier}\", which its claim has")
                count += 1
    return count


def lint_repeats(slug, source):
    """A word written two times in a row, for example "decided decided"."""
    count = 0
    for match in re.finditer(r"(?i)\b([a-z]{2,})\s+\1\b", prose(source)):
        print(f"warning: prose of {slug}: the word is written twice | {match.group(0)}")
        count += 1
    return count


def lint_reminders(slug, source):
    """A Reminder item about the section just before its own section (RULES.md,
    Reminder): a link to that section, or the name of its claim."""
    heads = list(re.finditer(r'<h[23] id="([^"]+)">(.*?)</h[23]>', source, re.S))
    count = 0
    for i in range(1, len(heads)):
        start = heads[i].start()
        end = heads[i + 1].start() if i + 1 < len(heads) else len(source)
        before = source[heads[i - 1].start():start]
        ids = {heads[i - 1].group(1)} | set(re.findall(r'\bid="([^"]+)"', before))
        title = re.sub(r"<[^>]+>", "", heads[i - 1].group(2)).strip()
        named = re.match(rf"({CLAIM})\.", title)
        for block in re.finditer(r"<reminder>(.*?)</reminder>", source[start:end], re.S):
            for item in re.finditer(r"<li\b([^>]*)>(.*?)</li>", block.group(1), re.S):
                ref = re.search(r'ref="#([^"]+)"', item.group(1))
                claim = re.match(rf"\s*({CLAIM})(?: \(\w\))?:", item.group(2))
                if (ref and ref.group(1) in ids) or (claim and named and claim.group(1) == named.group(1)):
                    pos = start + block.start(1) + item.start()
                    print(f"warning: {where(slug, source, pos)}: a Reminder item about the section just "
                          f"before ({heads[i - 1].group(1)}): delete it | {re.sub(r'<[^>]+>', '', item.group(2))[:60]}")
                    count += 1
    return count


LIVENESS = re.compile(r"[◇↝]")


def lint_timelines(slug, source):
    """A liveness claim without a figure after it (RULES.md, Time in three
    forms). A figure in a proof or in a Repair block does not count."""
    count = 0
    stops = [m.start() for m in re.finditer(r"<h[23]\b|<stmt\b", source)] + [len(source)]
    for stmt in re.finditer(r'<stmt label="(?:Claim|Theorem)[^"]*"[^>]*>(.*?)</stmt>', source, re.S):
        formula = " ".join(re.findall(r"<mb\b[^>]*>(.*?)</mb>", stmt.group(1), re.S))
        if not LIVENESS.search(formula):
            continue
        after = source[stmt.end():next(p for p in stops if p >= stmt.end())]
        if "<fig " not in re.sub(r"<(proof|repair)\b.*?</\1>", "", after, flags=re.S):
            print(f"warning: {where(slug, source, stmt.start())}: a liveness claim without a timeline "
                  f"figure after it")
            count += 1
    return count


# The verbs that make the first sentence of a caption a sentence. CAPTION_VERBS
# in project.py adds the verbs of the domain, as a regular expression.
CAPTION_VERBS = (r"\b(?:is|are|was|were|be|been|has|have|had|can|cannot|must|does|do|did|will|shows?|gives?|goes"
                 r"|go|comes?|makes?|takes?|uses?|holds?|gets?|keeps?|sets?|sends?|receives?|reaches?|enters?"
                 r"|decides?|leads?|moves?|starts?|stays?|occurs?|needs?|maps?|adds?|drops?|refines?|changes?"
                 r"|contains?|follows?|fails?|passes?|stops?|carries|carry|marks?|names?|lists?|proves?|says?"
                 r"|reads?|writes?|runs?|locks?|proposes?|prevotes?|precommits?|skips?|expires?|waits?)\b")
if setting("CAPTION_VERBS"):
    CAPTION_VERBS = rf"{CAPTION_VERBS}|{setting('CAPTION_VERBS')}"


def lint_tips(slug, source):
    """A document with no tip (RULES.md, Tips)."""
    if "<tip " in source:
        return 0
    print(f"warning: {slug}: the document has no tip")
    return 1


def lint_captions(slug, source):
    """A caption whose first sentence has no verb, for example "The lock-shift
    run." (RULES.md, Captions)."""
    count = 0
    for fig in re.finditer(r'<fig name="([^"]+)">(.*?)</fig>', source, re.S):
        text = re.sub(r"<m>.*?</m>", "X", fig.group(2), flags=re.S)
        text = re.sub(r"<[^>]+>|\s+", " ", text).strip()
        first = re.split(r"(?<=[.!?])\s", text, maxsplit=1)[0]
        if not re.search(CAPTION_VERBS, first, re.I):
            print(f"warning: {where(slug, source, fig.start())}: figure {fig.group(1)}: the first sentence "
                  f"of the caption has no verb | {first[:60]}")
            count += 1
    return count


def section_citations(source):
    """The claims that each claim section cites: {"C3": {"C1", "C2"}}. The notes
    about the formal source, the notes, Insights, paper blocks, figures, and
    repairs do not count."""
    cites = {}
    for name, start, end in claim_sections(source):
        body = re.sub(r'<p class="spec">.*?</p>|<(note|insight|fig|repair)\b.*?</\1>|<div class="paper">.*?</div>',
                      "", source[start:end], flags=re.S)
        body = re.sub(r"<h[23]\b.*?</h[23]>", "", body, flags=re.S)  # the heading names the claim itself
        cites[name] = set(re.findall(rf"\b({CLAIM})\b", body)) - {name}
    return cites


def lint_claim_graphs(slug, source):
    """Compare the arrows of each claim figure (diagrams.CLAIM_GRAPHS) with the
    claims that each proof cites. An arrow (u, c) needs a citation of u in the
    section of c. A citation between two claims of the figure needs an arrow,
    except for a claim in "implied"."""
    count = 0
    cites = section_citations(source)
    for name, graph in diagrams.CLAIM_GRAPHS.items():
        if f'<fig name="{name}">' not in source:
            continue
        edges = set(graph["edges"])
        nodes = {node for edge in edges for node in edge}
        for used, user in sorted(edges):
            if used not in cites.get(user, set()):
                print(f"warning: figure {name} of {slug}: the arrow {used} → {user}, but {user} does not cite {used}")
                count += 1
        for user in sorted(nodes):
            for used in sorted(cites.get(user, set()) & nodes - set(graph.get("implied", ()))):
                if (used, user) not in edges:
                    print(f"warning: figure {name} of {slug}: {user} cites {used}, but the figure has no arrow")
                    count += 1
    return count


def proof_sections(source):
    """Each proof of a source file: the id of the heading above it, its text,
    and the position of its text in the source."""
    sec, proofs = "", []
    for match in re.finditer(r'<(?:h[23]|stmt)\b[^>]*?\bid="([^"]+)"|<proof>(.*?)</proof>', source, re.S):
        if match.group(1):
            sec = match.group(1)
        else:
            proofs.append((sec, match.group(2), match.start(2)))
    return proofs


# A sketch and a figure caption can name any step, so the reference rule skips them.
PROOF_TOKEN = re.compile(r'<step n="([^"]*)">|</step>|<hyp n="([^"]+)">|<sr>(.*?)</sr>|<pf>'
                         r'|<sketch>.*?</sketch>|<fig\s.*?</fig>', re.S)
MAX_LEVEL = 10      # steps in one level (RULES.md, Level size)
MAX_PARAGRAPH = 3   # sentences in a proof without steps (RULES.md, Numbered steps)


def lint_steps(slug, source):
    """A proof that breaks a rule of RULES.md (Structured proofs): the reference
    rule, the scope of an assumption, Q.E.D. as the last step of each level,
    the level size, a step without a proof, and a long proof without steps.
    The build already stops on a wrong step number."""
    count = 0

    def warn(pos, message):
        nonlocal count
        print(f"warning: {where(slug, source, pos)}: {message}")
        count += 1

    for sec, text, offset in proof_sections(source):
        if "<step " not in text:
            sentences = len(re.findall(r"[.?!](?=\s|$)", prose(text)))
            if sentences > MAX_PARAGRAPH:
                warn(offset, f"#{sec}: a proof of {sentences} sentences without steps: use numbered steps")
            continue
        stack, kids, claims, has_pf, hyps = [], [[]], {}, {}, {}

        def close_level(children, pos):
            if children and claims[children[-1]] != "Q.E.D.":
                warn(pos, f"#{sec}: the last step of a level must be Q.E.D. | {'.'.join(map(str, children[-1]))}")
            if len(children) > MAX_LEVEL:
                warn(pos, f"#{sec}: a level with {len(children)} steps (at most {MAX_LEVEL})")

        for match in PROOF_TOKEN.finditer(text):
            pos = offset + match.start()
            token = match.group(0)
            if match.group(1) is not None:
                name = tuple(int(k) for k in match.group(1).split(".") if k.isdigit())
                rest = text[match.end():]
                cut = CLAIM_END.search(rest)
                claims[name] = re.sub(r"\s+", " ", rest[:cut.start() if cut else len(rest)]).strip()
                has_pf[name] = False
                kids[-1].append(name)
                kids.append([])
                stack.append(name)
            elif token == "</step>":
                name = stack.pop()
                children = kids.pop()
                close_level(children, pos)
                if children and has_pf[name]:
                    warn(pos, f"#{sec}: step {'.'.join(map(str, name))} has a proof and sub-steps")
                if not children and not has_pf[name] and not claims[name].startswith("Let ") \
                        and not claims[name].endswith("prove a contradiction."):
                    warn(pos, f"#{sec}: step {'.'.join(map(str, name))} has no proof")
            elif token == "<pf>":
                if stack:
                    has_pf[stack[-1]] = True
            elif match.group(2):
                hyp = match.group(2)
                if not stack:
                    warn(pos, f"#{sec}: the assumption {hyp} is outside a step")
                elif hyp in hyps:
                    warn(pos, f"#{sec}: two assumptions have the name {hyp}")
                else:
                    hyps[hyp] = (stack[-1], claims[stack[-1]].startswith("It suffices"))
            elif match.group(3) is not None and stack:
                ref, at = match.group(3).strip(), stack[-1]
                step = ".".join(map(str, at))
                if HYP_NAME.fullmatch(ref):
                    if ref not in hyps:
                        warn(pos, f"#{sec}: step {step} cites {ref} before its declaration")
                    elif not hyp_visible(*hyps[ref], at):
                        warn(pos, f"#{sec}: step {step} cites {ref}, which does not hold there")
                elif re.fullmatch(r"\d+(?:\.\d+)*", ref):
                    if not ref_visible(tuple(int(k) for k in ref.split(".")), at):
                        warn(pos, f"#{sec}: step {step} cites step {ref}, which the reference rule excludes")
        close_level(kids[0], offset + len(text))
    return count


# -- colors -----------------------------------------------------------------

# The tokens that give a kind of item its color in the figures and the formulas.
# Two of them must be at least MIN_DISTANCE apart (CIE76 delta E) in each
# theme, so that the reader can tell the kinds apart. A token of the document
# (a link, a block) must be at least MIN_DOC_DISTANCE from each of them.
# Both numbers are parameters worth varying.
DATA_TOKENS = list(dict.fromkeys(["time"] + [k["token"] for k in KINDS] + list(setting("FIGURE_TOKENS", []))))
DOC_TOKENS = ["link", "reminder", "repair", "paper", "src-ref", "goal"]
TEXT_TOKENS = ["fg", "muted", "link", "insight", "reminder", "repair", "paper", "src-ref", "goal",
               "math-word"] + DATA_TOKENS
MIN_CONTRAST = 4.5   # WCAG AA for normal text
MIN_DISTANCE = 20
MIN_DOC_DISTANCE = 12


def contrast(a, b):
    """The WCAG contrast ratio of two colors #rrggbb."""
    def luminance(color):
        channels = [int(color[i:i + 2], 16) / 255 for i in (1, 3, 5)]
        r, g, b = (c / 12.92 if c <= 0.03928 else ((c + 0.055) / 1.055) ** 2.4 for c in channels)
        return 0.2126 * r + 0.7152 * g + 0.0722 * b
    high, low = sorted((luminance(a), luminance(b)), reverse=True)
    return (high + 0.05) / (low + 0.05)


def theme_tokens():
    """The color tokens #rrggbb of style.css, for the light and the dark theme."""
    css = (HERE / "style.css").read_text()
    light = re.search(r":root\s*\{(.*?)\}", css, re.S).group(1)
    dark = re.search(r"prefers-color-scheme: dark\)\s*\{\s*:root\s*\{(.*?)\}", css, re.S).group(1)
    return {theme: dict(re.findall(r"--([\w-]+):\s*(#[0-9a-fA-F]{6})\s*;", block))
            for theme, block in (("light", light), ("dark", dark))}


def lab(color):
    """The CIELAB coordinates of a color #rrggbb (D65)."""
    channels = [int(color[i:i + 2], 16) / 255 for i in (1, 3, 5)]
    r, g, b = (c / 12.92 if c <= 0.04045 else ((c + 0.055) / 1.055) ** 2.4 for c in channels)
    xyz = ((0.4124 * r + 0.3576 * g + 0.1805 * b) / 0.95047, 0.2126 * r + 0.7152 * g + 0.0722 * b,
           (0.0193 * r + 0.1192 * g + 0.9505 * b) / 1.08883)
    fx, fy, fz = (v ** (1 / 3) if v > 0.008856 else 7.787 * v + 16 / 116 for v in xyz)
    return 116 * fy - 16, 500 * (fx - fy), 200 * (fy - fz)


def distance(a, b):
    """The CIE76 delta E of two colors: about 2 is just visible, and 20 is clear."""
    return sum((x - y) ** 2 for x, y in zip(lab(a), lab(b))) ** 0.5


def hue(color):
    _, a, b = lab(color)
    return round(math.degrees(math.atan2(b, a)) % 360)


def lint_colors():
    """A text color with too little contrast on the background, two kinds of
    items with colors that are too close, and a token without a color, in each theme."""
    count = 0
    for theme, tokens in theme_tokens().items():
        for name in diagrams.TOKENS + ["math-word"]:
            if name not in tokens:
                print(f"warning: style.css: no color --{name} in the {theme} theme")
                count += 1
        for name in TEXT_TOKENS:
            if name in tokens:
                ratio = contrast(tokens[name], tokens["bg"])
                if ratio < MIN_CONTRAST:
                    print(f"warning: style.css: --{name} {tokens[name]} has contrast {ratio:.1f} on the {theme}"
                          f" background (at least {MIN_CONTRAST})")
                    count += 1
        data = [n for n in DATA_TOKENS if n in tokens]
        pairs = [(a, b, MIN_DISTANCE) for i, a in enumerate(data) for b in data[i + 1:]]
        pairs += [(a, b, MIN_DOC_DISTANCE) for a in data for b in DOC_TOKENS if b in tokens]
        for a, b, least in pairs:
            gap = distance(tokens[a], tokens[b])
            if gap < least:
                print(f"warning: style.css: --{a} and --{b} are {gap:.0f} apart in the {theme} theme"
                      f" (at least {least})")
                count += 1
    return count


def palette(candidates):
    """Print each color token, or each candidate color, with its contrast, its
    hue, and the nearest kind of item, in each theme."""
    for theme, tokens in theme_tokens().items():
        print(f"{theme} theme (background {tokens['bg']})")
        known = [n for n in DATA_TOKENS + DOC_TOKENS if n in tokens]
        rows = [(f"--{n}", tokens[n], n) for n in known] if not candidates else [(c, c, None) for c in candidates]
        for label, color, name in rows:
            others = [(distance(color, tokens[o]), o) for o in known if o != name]
            gap, near = min(others) if others else (0, "none")
            print(f"  {label:<12} {color}  contrast {contrast(color, tokens['bg']):4.1f}  hue {hue(color):3d}"
                  f"  nearest --{near} ({gap:.0f})")


def broken_links(slugs):
    """The internal links of the built documents that have no target."""
    # A link can go to a document that this run did not build, so read each built document.
    ids = {path.stem: set(re.findall(r'\bid="([^"]+)"', path.read_text()))
           for path in OUT.glob("*.html") if path.stem in {slug for slug, _, _ in DOCUMENTS}}
    broken = []
    for slug in slugs:
        for href in re.findall(r'\bhref="([^"]*#[^"]*)"', (OUT / f"{slug}.html").read_text()):
            doc, _, anchor = href.partition("#")
            target = doc[:-5] if doc.endswith(".html") else (slug if not doc else None)
            if target in ids and anchor not in ids[target]:
                broken.append(f"{slug}.html: {href}")
    return broken


# The last line of --check repeats the warning about the commit of the links.
LINK_COMMIT_NOTE = "not checked"


def run_checks(slugs, fast=False):
    """Check the built documents. Return 1 on an STE problem or a broken link.
    With fast, skip the figure labels, which need Chrome."""
    failed, ste_bad = False, 0
    sources = {slug: (SRC / f"{slug}.html").read_text() for slug in slugs}
    ste_summary = "STE skipped"
    if STE_CHECK.is_file():
        def ste(text, place):
            result = subprocess.run([sys.executable, str(STE_CHECK), "-"], capture_output=True, text=True,
                                    input=text)
            if result.returncode != 0:
                print(result.stdout.replace("stdin:", f"{place}: line ").rstrip())
            nonlocal ste_bad
            ste_bad += result.returncode != 0
            return result.returncode != 0
        for slug, source in sources.items():
            failed |= ste(prose(source), f"prose of {slug}")
            for name, _, texts in figure_texts(source):
                failed |= ste("\n\n".join(texts) + "\n", f"figure {name} of {slug}")
        for doc in ("STYLE.md", "README.md"):  # the checker skips the code in a Markdown file
            failed |= ste((HERE / doc).read_text(), doc)
        print("STE: " + ("problems above" if failed else "0 problems") + " (prose, figures, STYLE.md, README.md)")
        ste_summary = f"STE problems in {ste_bad} texts"
    else:
        print(f"STE: no checker at {STE_CHECK} (set STE_CHECK in project.py or in the environment)")
        failed = True
    broken = broken_links(slugs)
    for link in broken:
        print(f"broken link: {link}")
    print(f"internal links: {len(broken)} broken")
    counts = {}
    for label, lint in (("words", lambda s, t: lint_words(s, t) + lint_figures(s, t)), ("paper", lint_paper),
                        ("definitions", lint_definitions), ("math", lint_math), ("notes", lint_spec),
                        ("proof steps", lint_steps), ("qualifiers", lint_qualifiers), ("repeats", lint_repeats),
                        ("claim figures", lint_claim_graphs), ("reminders", lint_reminders),
                        ("timelines", lint_timelines), ("captions", lint_captions),
                        ("tips", lint_tips)):
        counts[label] = sum(lint(slug, source) for slug, source in sources.items())
    counts["colors"] = lint_colors()
    counts["figure labels"] = "skipped (--fast)" if fast else check_labels(slugs)
    print(f"{ste_summary}; broken links: {len(broken)}; link commit: {LINK_COMMIT_NOTE}; warnings: "
          + ", ".join(f"{label} {n}" for label, n in counts.items()) + " (see RULES.md and STYLE.md)")
    return 1 if failed or broken else 0


def check_labels(slugs):
    """The labels of the figures that a line, a mark, or another label crosses.
    A cold start of Chrome can take minutes, so the check prints its time."""
    import figcheck  # here, because only this check needs Chrome
    begin = time.monotonic()
    labels = 0
    for slug in slugs:
        rows = figcheck.overlaps(slug)
        if rows is None:
            print(f"figure labels: skipped, no Chrome at {figcheck.CHROME} (set CHROME)")
            labels = "skipped"
            break
        for fig, label, other in rows:
            print(f'warning: {slug}: {fig}: "{label}" crosses {other}')
        labels += len(rows)
    took = time.monotonic() - begin
    if took > 30:
        print(f"figure labels: the check took {took:.0f} s; use --fast while you edit")
    return labels


def changed_lines(rev, path):
    """The line numbers of the current file that differ from the file at rev."""
    diff = git(HERE, "diff", "-U0", rev, "--", str(path))
    lines = set()
    for start, count in re.findall(r"^@@ -\S+ \+(\d+)(?:,(\d+))? @@", diff, re.M):
        first, count = int(start), int(count or 1)
        lines.update(range(first, first + max(count, 1)))
    return lines


def changed_sections(rev):
    """For each document, the ids of the sections whose text or figures differ
    from rev. A change in a function of diagrams.py marks each section with its
    figure. A document that is new since rev gets each of its sections."""
    if subprocess.run(["git", "rev-parse"], cwd=HERE, capture_output=True, env=GIT_ENV).returncode != 0:
        raise BuildError("the documents are not in a git repository; give the reviewer each section")
    prefix = git(HERE, "rev-parse", "--show-prefix").strip()
    # A change in a figure function marks the sections with that figure. Each other change of
    # diagrams.py, for example in Svg, a helper, or CLAIM_GRAPHS, can change any figure.
    changed_figures, all_figures = set(), False
    code = (HERE / "diagrams.py").read_text().splitlines()
    for number in changed_lines(rev, HERE / "diagrams.py"):
        name = None
        for line in reversed(code[:number]):
            match = re.match(r"(?:def|class) (\w+)\b", line)
            if match:
                name = match.group(1)
                break
            if line and not line[0].isspace() and not line.startswith(("#", ")", "]", "}")):
                break  # a top-level statement, for example CLAIM_GRAPHS = {
        if name in diagrams.DIAGRAMS:
            changed_figures.add(name)
        else:
            all_figures = True
    result = {}
    for slug, _, _ in DOCUMENTS:
        path = SRC / f"{slug}.html"
        if not path.exists():
            continue
        source = path.read_text()
        heads = [(source.count("\n", 0, m.start()) + 1, m.group(1))
                 for m in re.finditer(r'<h[23] id="([^"]+)"', source)]
        known = subprocess.run(["git", "cat-file", "-e", f"{rev}:{prefix}src/{slug}.html"],
                               cwd=HERE, capture_output=True, env=GIT_ENV).returncode == 0
        if not known:
            result[slug] = ["top"] + [ident for _, ident in heads]
            continue

        def section(line):
            ids = [ident for first, ident in heads if first <= line]
            return ids[-1] if ids else "top"
        found = {section(line) for line in changed_lines(rev, path)}
        for match in re.finditer(r'<fig name="([^"]+)"', source):
            if all_figures or match.group(1) in changed_figures:
                found.add(section(source.count("\n", 0, match.start()) + 1))
        if found:
            result[slug] = sorted(found)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--commit", default=setting("COMMIT", "HEAD"),
                        help="git revision of the formal source, or worktree (default: COMMIT of project.py)")
    parser.add_argument("--prose", metavar="DOC", help="print the prose of DOC and stop")
    parser.add_argument("--where", metavar="NAME", nargs="+",
                        help="print the file and line of each formal NAME at the commit, and stop")
    parser.add_argument("--check", action="store_true",
                        help="after the build, check the prose (STE), the links, the proofs, and the colors")
    parser.add_argument("--fast", action="store_true",
                        help="with --check, skip the figure labels, which need Chrome")
    parser.add_argument("--outline", metavar="FILE",
                        help="print each definition of the formal FILE (a path, or the end of one) at the "
                             "commit, with the comment above it, and stop")
    parser.add_argument("docs", nargs="*", metavar="DOC",
                        help="documents to build (default: all with a source)")
    parser.add_argument("--palette", metavar="COLOR", nargs="*",
                        help="print the color tokens, or each #rrggbb COLOR, with contrast, hue, "
                             "and the nearest token, and stop")
    parser.add_argument("--sections", metavar="REV", nargs="?", const="HEAD",
                        help="print the sections that changed since REV (default HEAD), and stop")
    args = parser.parse_args()

    if args.palette is not None:
        palette(args.palette)
        return 0
    if args.sections:
        for slug, ids in changed_sections(args.sections).items():
            print(f"{slug}: {' '.join(ids)}")
        return 0
    if args.prose:
        sys.stdout.write(prose((SRC / f"{args.prose}.html").read_text()))
        return 0

    if args.commit == "worktree":
        sha, prefix, date = None, "", datetime.date.today().isoformat()
    else:
        sha = git(SOURCE_DIR, "rev-parse", "--verify", args.commit + "^{commit}").strip()
        prefix = git(SOURCE_DIR, "rev-parse", "--show-prefix").strip()
        date = git(SOURCE_DIR, "show", "-s", "--format=%cs", sha).strip()
        global LINK_COMMIT_NOTE
        upstream = setting("UPSTREAM")
        if upstream:
            LINK_COMMIT_NOTE = f"in {upstream}"
            check = subprocess.run(["git", "merge-base", "--is-ancestor", sha, upstream],
                                   cwd=SOURCE_DIR, capture_output=True, env=GIT_ENV)
            if check.returncode != 0:
                print(f"warning: {sha[:7]} is not in {upstream}; the links can fail", file=sys.stderr)
                LINK_COMMIT_NOTE = f"{sha[:7]} NOT in {upstream}"
    index = index_source(source_files(sha, prefix))
    if not index:
        raise BuildError(f"no {LANG['name']} files in {SOURCE_DIR}")
    if args.outline:
        outline(source_files(sha, prefix), args.outline)
        return 0
    if args.where:
        for name in args.where:
            places = index.get(name, [])
            for file, line in places:
                print(f"{name}: {file}:{line}")
            if not places:
                print(f"{name}: not defined at {sha[:7] if sha else 'the files on disk'}")
        return 0
    ctx = {
        "sha": sha,
        "prefix": prefix,
        "date": date,
        "index": index,
        "css": (HERE / "style.css").read_text().strip() + "\n" + kind_css(),
        "pseudo_lines": pseudo_lines(),
    }
    titles = {slug: title for slug, title, _ in DOCUMENTS}
    wanted = args.docs or [slug for slug in titles if (SRC / f"{slug}.html").exists()]
    # A first pass finds the ids of each document, so that a claim of another document gets a link.
    ctx["doc_ids"] = {}
    for slug in titles:
        if (SRC / f"{slug}.html").exists():
            try:
                text = Document(slug, titles[slug], ctx).render((SRC / f"{slug}.html").read_text())
            except BuildError:
                continue  # A draft with an error gets no links from the other documents.
            ctx["doc_ids"][slug] = set(re.findall(r'\bid="([^"]+)"', text))
    for slug in wanted:
        if slug not in titles:
            raise BuildError(f"unknown document {slug}; add it to DOCUMENTS in project.py")
        doc = Document(slug, titles[slug], ctx)
        out = OUT / f"{slug}.html"
        out.write_text(doc.render((SRC / f"{slug}.html").read_text()))
        print(f"wrote {out} ({len(doc.refs)} references, {doc.figures} figures)")
    return run_checks(wanted, args.fast) if args.check else 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except BuildError as error:
        print(f"error: {error}", file=sys.stderr)
        sys.exit(1)
