#!/usr/bin/env python3
"""Build the documents that explain the machine-checked proofs of Tendermint.

The script reads each source file in src/, expands its markers, and writes
the HTML document into the parent folder. It reads the TLA+ files from one
git commit, so the line number in each link agrees with that commit.

    python3 build.py                 build each document that has a source file
    python3 build.py --commit REV    link to commit REV of the submodule (default: its HEAD)
    python3 build.py --prose DOC     print the prose of DOC for the STE check
    python3 build.py --check         build, then check the prose, the links, and the words
    python3 build.py --where NAME    print the file and line of the TLA+ name NAME

The script uses only the Python standard library. README.md describes the
markers of the source files.
"""

import argparse
import bisect
import html
import os
import math
import re
import subprocess
import sys
from html.parser import HTMLParser
from pathlib import Path

sys.dont_write_bytecode = True  # keep the folder free of __pycache__
import diagrams  # noqa: E402

HERE = Path(__file__).resolve().parent
SRC = HERE / "src"
OUT = HERE.parent
TLA_PATH = "tendermint/tla"
REPO_URL = "https://github.com/circlefin/formal-tendermint"
# The clone of REPO_URL: the submodule external/formal-tendermint.
SOURCE_REPO = HERE.parents[4] / "external" / "formal-tendermint"

PSEUDO_PAGE = "protocol-and-model"   # the page with the pseudo-code
PAGES = [
    ("protocol-and-model", "Protocol and model"),
    ("agreement-proof", "Agreement proof"),
    ("termination-proof", "Termination proof"),
]


class BuildError(Exception):
    pass


def git(*args, cwd=HERE):
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}  # git uses cwd, not an inherited GIT_DIR
    result = subprocess.run(["git", *args], cwd=cwd, capture_output=True, text=True, env=env)
    if result.returncode != 0:
        raise BuildError(f"git {' '.join(args)}: {result.stderr.strip()}")
    return result.stdout


# --------------------------------------------------------------------------
# Index of the names that the TLA+ files define
# --------------------------------------------------------------------------

THM_RE = re.compile(r"^(?:THEOREM|LEMMA|COROLLARY|PROPOSITION)\s+([A-Za-z]\w*)\s*==")
ASM_RE = re.compile(r"^(?:ASSUME|ASSUMPTION|AXIOM)\s+([A-Za-z]\w*)\s*==")
DEF_RE = re.compile(r"^(?:LOCAL\s+)?([A-Za-z]\w*)\s*(?:\([^)]*\))?\s*==")
DECL_RE = re.compile(r"^(?:CONSTANTS?|VARIABLES?)\b(.*)$")


def index_tla(commit):
    """Map each defined name to the list of (file, line) where it is defined."""
    listing = git("ls-tree", "--full-tree", "--name-only", commit, TLA_PATH + "/", cwd=SOURCE_REPO).split()
    files = [path for path in listing if path.endswith(".tla")]
    if not files:
        raise BuildError(f"no .tla files in {TLA_PATH} at {commit}")
    index = {}
    for path in files:
        name = path.rsplit("/", 1)[1]
        in_decl = False
        for number, line in enumerate(git("show", f"{commit}:{path}", cwd=SOURCE_REPO).splitlines(), 1):
            match = THM_RE.match(line) or ASM_RE.match(line) or DEF_RE.match(line)
            if match:
                in_decl = False
                index.setdefault(match.group(1), []).append((name, number))
                continue
            decl = DECL_RE.match(line)
            if decl:
                in_decl, rest = True, decl.group(1)
            elif in_decl and line.strip() and line[0] in " \t":
                rest = line
            else:
                in_decl = False
                continue
            rest = re.sub(r"\\\*.*$", "", rest)
            rest = re.sub(r"\(\*.*?\*\)", "", rest)
            for ident in re.findall(r"[A-Za-z]\w*", rest):
                index.setdefault(ident, []).append((name, number))
    return index


# --------------------------------------------------------------------------
# Math and pseudo-code typography
# --------------------------------------------------------------------------

MSG_TYPES = {"PROPOSAL", "PREVOTE", "PRECOMMIT"}
KEYWORDS = {"upon", "if", "then", "else", "while", "broadcast", "schedule",
            "after", "function", "Initialization"}
VARIABLES = {"vr", "now", "sent"}
STEP_NAMES = {"propose", "prevote", "precommit", "decided"}  # the values of step_p
TOKEN = re.compile(r"<[^>]+>|&#?\w+;|([^\W\d_][^\W_]*)(?:_(\{[^{}]*(?:\{[^{}]*\}[^{}]*)*\}|[^\W_]+))?|.", re.S)


def style_word(word, pseudo, has_sub):
    if word in MSG_TYPES:
        return f'<span class="msg">{word}</span>'
    if pseudo and word in KEYWORDS:
        return f"<b>{word}</b>"
    if word in STEP_NAMES:
        return f'<span class="stepname">{word}</span>'
    if len(word) == 1:
        if word.isupper() and not word.isascii():
            return word  # capital Greek letters stay upright
        return f"<var>{word}</var>"
    if has_sub or word in VARIABLES:
        return f"<var>{word}</var>"
    return word


TEMPORAL = {"□", "◇", "↝"}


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


# The colors of the pseudo-code: the kinds of items that the figures color.
PSEUDO_KINDS = [
    ("prop", r'<span class="msg">PROPOSAL</span>'),
    ("pv", r'<span class="msg">PREVOTE</span>'),
    ("pc", r'<span class="msg">PRECOMMIT</span>'),
    ("lock", r"<var>locked(?:Value|Round)</var>(?:<sub>.*?</sub>)?"),
    ("valid", r"<var>valid(?:Value|Round)</var>(?:<sub>.*?</sub>)?"),
    ("state", r"<var>(?:round|step|decision)</var>(?:<sub>.*?</sub>)?"),
    ("model", r"<var>(?:now|sent|rcvd|entry|entered|sendTime)</var>(?:<sub>.*?</sub>)?"),
    ("time", r"\b(?:OnTimeout|timeout)(?:Propose|Prevote|Precommit)\b"),
]
PSEUDO_LEGEND = [("prop", "proposal"), ("pv", "prevote"), ("pc", "precommit"),
                 ("state", "round, step, decision"), ("lock", "lock"), ("valid", "valid"),
                 ("time", "timeout")]


def color_pseudo(html):
    """Put the name of each message, and each round, step, decision, lock
    variable, valid variable, and timeout of a row of pseudo-code in a span
    with the class of its kind. Only the name of a message gets a color, so
    each variable in a message keeps its own color."""
    for kind, pattern in PSEUDO_KINDS:
        html = re.sub(pattern, lambda m, k=kind: f'<span class="k-{k}">{m.group(0)}</span>', html)
    return html


def color_messages(html):
    """Give each message name and each variable of a process (round, step,
    decision, lock, valid) the color of its kind, as in the pseudo-code. The
    variables of the model (now, sent, rcvd, entry, entered, sendTime) get
    their own color."""
    for kind, pattern in PSEUDO_KINDS:
        if kind != "time":
            html = re.sub(pattern, lambda m, k=kind: f'<span class="k-{k}">{m.group(0)}</span>', html)
    return html


def colored_list(match):
    """A list with the class "colored": its math gets the colors of the
    pseudo-code, so the Notation list uses the colors of the pseudo-code."""
    body = re.sub(r"<m>(.*?)</m>",
                  lambda m: f'<span class="m">{color_pseudo(mathify(m.group(1)))}</span>',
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


def display_math(label, body, color=False, refs=""):
    """Display math. A line can break only where the source has three spaces.
    With color, each message name gets the color of the pseudo-code. The <tla>
    markers in refs go to the right of the formula."""
    paint = color_messages if color else (lambda html: html)
    parts = [part for part in re.split(r" {3,}", body.strip()) if part]
    inner = " ".join(f'<span class="mpart">{paint(mathify(part))}</span>' for part in parts)
    head = f'<span class="mb-label">{label}</span>' if label else ""
    tail = f'<span class="mb-ref">{refs.strip()}</span>' if refs.strip() else ""
    return f'<div class="mb">{head}<span class="mbody">{inner}</span>{tail}</div>'


# --------------------------------------------------------------------------
# Expansion of the markers
# --------------------------------------------------------------------------

def attrs(text):
    return {k: (v if v is not None else True)
            for k, v in re.findall(r'(\w+)(?:="([^"]*)")?', text)}


# -- structured proofs (STYLE.md, Structured proofs) ------------------------

STEP_TAG = re.compile(r'<step n="([^"]*)">|</step>')
# The claim of a step ends at its proof, its sketch, its first sub-step, or a block.
CLAIM_END = re.compile(r'<pf>|<div class="pf"|<sketch>|<step |</step>|<p[ >]|<fig\s|<figure|<ul|<ol')
KEYWORD = re.compile(r"^(Case|Assume|It suffices|Pick|Let)\b")
HYP_NAME = re.compile(r"H[1-9]\d*")
SR = re.compile(r'<sr(?: sec="([^"]*)")?>(.*?)</sr>', re.S)
# The name of a claim in a proof, for example T1 or A6. A link or a tag matches first, so it stays.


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


class Page:
    def __init__(self, slug, title, ctx):
        self.slug, self.title, self.ctx = slug, title, ctx
        self.refs = []          # (anchor, name, file, line) of each <tla> marker
        self.figures = 0
        self.figure_ids = []
        self.anchor = ""        # id of the latest heading or claim
        self.step_refs = []     # the targets of the <sr> markers

    # -- TLA+ links ---------------------------------------------------------

    def resolve(self, attr_text):
        """The name, the file, and the line of a <tla> marker, and whether it is hidden."""
        a = attrs(attr_text)
        name = a.get("name")
        if not name:
            raise BuildError(f"{self.slug}: <tla> marker without a name")
        found = self.ctx["index"].get(name, [])
        if "file" in a:
            found = [hit for hit in found if hit[0] == a["file"]]
        files = sorted({hit[0] for hit in found})
        if not found:
            where = f" in {a['file']}" if "file" in a else ""
            raise BuildError(f"{self.slug}: no definition of {name}{where}")
        if len(files) > 1:
            raise BuildError(f"{self.slug}: {name} is defined in {', '.join(files)}; add file=")
        file, line = found[0]
        return name, file, line, "hide" in a

    def number_specs(self, text):
        """Number the entries of the appendix: tla:1, tla:2, and so on. A
        generated appendix (<appendix/>) has each TLA+ name of the document once,
        in the order of its first use. A written appendix (a section with the id
        "appendix") has the names of its own <tla> markers, in their order."""
        start = text.find('<h2 id="appendix">')
        self.written_appendix = start >= 0 and "<appendix/>" not in text
        self.tla_rows, self.tla_shown = {}, set()
        for match in re.finditer(r"<tla\s+([^>]*?)/>", text[start:] if self.written_appendix else text):
            name, file, line, _ = self.resolve(match.group(1))
            self.tla_rows.setdefault((name, file, line), len(self.tla_rows) + 1)

    def tla_link(self, attr_text):
        name, file, line, hide = self.resolve(attr_text)
        self.refs.append((self.anchor, name, file, line))
        if hide:
            return ""
        number = self.tla_rows.get((name, file, line))
        if number is None:
            raise BuildError(f"{self.slug}: {name} ({file}) is not in the appendix; add a row for it")
        if self.written_appendix and self.anchor == "appendix":
            target = "" if number in self.tla_shown else f' id="tla-{number}"'
            self.tla_shown.add(number)
            return (f'<span class="tla-ref"{target}><span class="tla-n">tla:{number}</span> '
                    f'[{self.link(file, line)}]</span>')
        return (f'<span class="tla-ref">[<a class="tla-row" href="#tla-{number}" '
                f'title="{name}, {file}:{line}">tla:{number}</a>]</span>')

    def link(self, file, line):
        url = f"{REPO_URL}/blob/{self.ctx['sha']}/{TLA_PATH}/{file}#L{line}"
        return f'<a class="tla" href="{url}">{file}:{line}</a>'

    def appendix(self, text):
        """A table of the TLA+ names of the page, numbered, and grouped by the
        heading of their first use."""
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
                number = self.tla_rows[(name, file, line)]
                group = f'<td class="grp" rowspan="{len(items)}">{label}</td>' if k == 0 else ""
                rows.append(f'<tr id="tla-{number}"><td class="tla-n">tla:{number}</td>{group}'
                            f'<td><code>{name}</code></td>'
                            f'<td><span class="tla-ref">[{self.link(file, line)}]</span></td></tr>')
        return ('<div class="table-wrap"><table class="appx"><thead><tr><th>Reference</th>'
                '<th>Part of this document</th><th>TLA+ name</th><th>Definition</th></tr></thead>'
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
                line = re.fullmatch(rf"(?:{PSEUDO_PAGE}\.html)?#L(\w+)", a["ref"])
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
        # One formula: its TLA+ references go to the label line, on the right.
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
                groups.append([])   # each rule of the paper gets its own tbody
                ids = "".join(f'<span class="anchor" id="L{name}"></span>' for name in next(anchors))
            groups[-1].append(f'<tr><td class="pl">{ids}{lines}</td>'
                              f'<td class="pc d{depth}">{color_pseudo(mathify(code, pseudo=True))}</td></tr>')
        body = "".join(f"<tbody>{''.join(group)}</tbody>" for group in groups if group)
        legend = "".join(f'<span class="k-{kind}">{label}</span>' for kind, label in PSEUDO_LEGEND)
        return (f'<p class="pseudo-legend">{legend}</p>'
                '<div class="pseudo-wrap"><table class="pseudo">'
                '<thead><tr><th>Paper</th><th>Rule of process <var>p</var></th></tr></thead>'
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
        # An assumption shows "H1:", and a fact that the step proves shows "(P)".
        inner = re.sub(r'<(hyp|fact) n="([^"]+)">(.*?)</\1>',
                       lambda m: (f'<span class="hyp {m.group(1)}" id="{step_id(sec, m.group(2))}">'
                                  f'<span class="hyp-name">'
                                  f'{m.group(2) + ":" if m.group(1) == "hyp" else "(" + m.group(2) + ")"}'
                                  f'</span> {m.group(3).strip()}</span>'),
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

    # Text that keeps its words: links, headings, figures, tables of TLA+ names,
    # the table of contents, the label of a figure, and each tag.
    NAV_SKIP = (r'<a\b.*?</a>|<(h[23])\b.*?</\2>|<svg\b.*?</svg>|<nav\b.*?</nav>'
                r'|<table class="appx".*?</table>|<b>Figure \d+\.</b>|<[^>]+>')
    NAV_NAME = (r'\b([ATR](?:10|[1-9]))(?: \(([a-z])\))?(?![\w(])'
                r'|\b(Part ([A-E]))\b|\b(Figure (\d+))\b|\b([Tt]he appendix)\b'
                r'|\b([Tt]he (agreement|termination) proof)\b')

    def nav_links(self, text):
        """Link each name of a claim (T1, or T1 (b) to its part), of a part, of a
        figure, the appendix, and the other proof documents. A name in its own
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
                if target not in ids or target == here:
                    return whole
                if part and target + part in ids:
                    return link(f"#{target}{part}", whole)
                return link(f"#{target}", claim) + whole[len(claim):]
            if match.group(5):
                target = "part" + match.group(6)
                return link(f"#{target}", whole) if target in ids and target != here else whole
            if match.group(7):
                k = int(match.group(8))
                return link(f"#{self.figure_ids[k - 1]}", whole) if k <= len(self.figure_ids) else whole
            if match.group(9):
                return link("#appendix", whole) if here != "appendix" else whole
            slug = f"{match.group(11)}-proof"
            return whole if slug == self.slug else link(f"{slug}.html", whole)

        return re.sub(f"({self.NAV_SKIP})|{self.NAV_NAME}", name, text, flags=re.S)

    # Text where a term stays as it is: the name linker's list, and also the
    # definitions, the display formulas, the pseudo-code, and code.
    TERM_SKIP = (NAV_SKIP.replace(r"|<[^>]+>", "") + r'|<dfn\b.*?</dfn>|<div class="mb".*?</div>'
                 r'|<table class="pseudo".*?</table>|<code>.*?</code>|<[^>]+>')

    def term_links(self, text):
        """Link the first use of each defined term in each section to its <dfn>,
        when the definition is in an earlier section or in PSEUDO_PAGE. A section
        that already links to the definition gets no second link."""
        terms = {}
        for match in re.finditer(r'<dfn id="([^"]+)">(.*?)</dfn>', text, re.S):
            term = re.sub(r"<[^>]+>", "", match.group(2)).strip().lower()
            if term:
                terms.setdefault(term, ("#" + match.group(1), match.start()))
        if self.slug != PSEUDO_PAGE:
            for match in re.finditer(r"<dfn>(.*?)</dfn>", (SRC / f"{PSEUDO_PAGE}.html").read_text(), re.S):
                term = re.sub(r"<[^>]+>", "", match.group(1)).strip().lower()
                ident = "def-" + re.sub(r"[^a-z0-9]+", "-", term).strip("-")
                if term:
                    terms.setdefault(term, (f"{PSEUDO_PAGE}.html#{ident}", -1))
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

    # -- links to lines of the pseudo-code ----------------------------------

    def line_target(self, name):
        if name not in self.ctx["pseudo_lines"]:
            raise BuildError(f"{self.slug}: the pseudo-code has no line {name or '?'}")
        page = "" if self.slug == PSEUDO_PAGE else f"{PSEUDO_PAGE}.html"
        return f"{page}#L{name}"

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

    # -- the whole page -------------------------------------------------------

    def expand(self, source):
        self.sections = set(re.findall(r'<h[23] id="([^"]+)"', source))
        text = self.tag_sections(source)
        text = re.sub(r'<tip text="([^"]*)">(.*?)</tip>',
                      lambda m: (f'<label class="tip"><input type="checkbox" class="tip-box">{m.group(2)}'
                                 f'<span class="tip-icon" aria-hidden="true"></span>'
                                 f'<span class="tip-text" role="note">{m.group(1)}</span></label>'),
                      text, flags=re.S)
        text = re.sub(r"<pseudo>(.*?)</pseudo>", self.pseudo, text, flags=re.S)
        text = re.sub(r"<pl(\s[^>]*)?>(.*?)</pl>", self.pl_link, text, flags=re.S)
        text = self.dfn_ids(text)
        color, paint = True, color_messages
        text = re.sub(r'<mb(?: label="([^"]*)")?>(.*?)</mb>((?:[ \t]*<tla\s[^>]*/>)*)',
                      lambda m: display_math(m.group(1), m.group(2), color, m.group(3)), text, flags=re.S)
        text = re.sub(r'(<ul class="defs colored">)(.*?)(</ul>)', colored_list, text, flags=re.S)
        text = re.sub(r"<m>(.*?)</m>",
                      lambda m: f'<span class="m">{paint(mathify(m.group(1)))}</span>', text, flags=re.S)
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
        # Links to the TLA+ files, in document order, with the nearest anchor.
        self.number_specs(text)
        pieces, last = [], 0
        for match in re.finditer(r'<h[23] id="([^"]+)"|<tla\s+([^>]*?)/>', text):
            pieces.append(text[last:match.start()])
            if match.group(1):
                self.anchor = match.group(1)
                pieces.append(match.group(0))
            else:
                pieces.append(self.tla_link(match.group(2)))
            last = match.end()
        pieces.append(text[last:])
        text = "".join(pieces)
        if "<toc/>" in text:
            text = text.replace("<toc/>", self.toc(text))
        if "<appendix/>" in text:
            text = text.replace("<appendix/>", self.appendix(text))
        text = self.nav_links(text)
        text = self.term_links(text)
        leftover = re.findall(r"</?(?:tla|m|mb|fig|insight|reminder|note|stmt|pseudo|proof|appendix|pl|repair|tip"
                              r"|step|pf|sketch|hyp|fact|sr)\b[^>]*>", text)
        if leftover:
            raise BuildError(f"{self.slug}: markers left after expansion: {leftover[:5]}")
        return text

    def render(self, source):
        body = self.expand(source)
        nav = []
        for slug, title in PAGES:
            if slug == self.slug:
                nav.append(f'<span class="here">{title}</span>')
            elif (SRC / f"{slug}.html").exists():
                nav.append(f'<a href="{slug}.html">{title}</a>')
            else:
                nav.append(f'<span class="todo" title="This document is not written yet">{title}</span>')
        ctx = self.ctx
        return TEMPLATE.format(
            title=html.escape(self.title),
            css=ctx["css"],
            defs=diagrams.DEFS,
            nav=" · ".join(nav),
            body=body,
            short=ctx["sha"][:7],
            commit_url=f"{REPO_URL}/tree/{ctx['sha']}/{TLA_PATH}",
            date=ctx["date"],
        )


TEMPLATE = """<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{title} (Tendermint proofs explained)</title>
<style>
{css}
</style>
</head>
<body>
{defs}
<header class="top"><span class="site">Tendermint proofs explained</span><nav aria-label="Documents">{nav}</nav></header>
<main>
<h1>{title}</h1>
{body}
</main>
<footer>The links go to the TLA+ files at commit <a href="{commit_url}">{short}</a> ({date}) of the repository circlefin/formal-tendermint. A script made this document from its source file in <code>docs/explain/gen/src/</code>.</footer>
</body>
</html>
"""


# --------------------------------------------------------------------------
# Prose for the STE check
# --------------------------------------------------------------------------

class ProseExtractor(HTMLParser):
    BLOCK = {"p", "li", "h1", "h2", "h3", "td", "th", "figcaption", "div", "aside", "dd", "dt", "repair",
             "proof", "stmt", "note", "step", "pf", "sketch", "hyp", "fact"}
    SKIP = {"pseudo", "code", "mb", "svg", "style", "toc"}

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.out, self.skip, self.tips = [], 0, []

    def handle_starttag(self, tag, attributes):
        if tag == "tip":
            self.tips.append(dict(attributes)["text"])  # checked after the text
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
        pass  # <tla .../> and <toc/> carry no prose

    def handle_data(self, data):
        if not self.skip:
            self.out.append(data.replace("\n", " "))


def prose(source):
    parser = ProseExtractor()
    parser.feed(source)
    text = "".join(parser.out + ["\n\n" + tip for tip in parser.tips])
    paragraphs = [re.sub(r"\s+", " ", p).strip() for p in text.split("\n\n")]
    return "\n\n".join(p for p in paragraphs if p) + "\n"


# --------------------------------------------------------------------------

def pseudo_lines():
    """The anchor names of the lines in the pseudo-code of PSEUDO_PAGE."""
    block = re.search(r"<pseudo>(.*?)</pseudo>", (SRC / f"{PSEUDO_PAGE}.html").read_text(), re.S)
    if not block:
        raise BuildError(f"{PSEUDO_PAGE}: no pseudo-code")
    cells = [lines for lines, _ in pseudo_rows(block.group(1)) if lines]
    return {name for names in line_anchors(cells) for name in names}


# -- checks after the build ------------------------------------------------

# The STE checker: set the environment variable STE_CHECK to its path.
STE_CHECK = Path(os.environ.get("STE_CHECK", "/nonexistent"))

# Words that a reader without TLA+ must decode. Each one is a warning; STYLE.md
# gives the rules. Not checked: a sentence that names TLA+ (a note about the
# TLA+ claim), the display formulas, the pseudo-code, and the tables. A model
# term (the third field) is also not checked in PSEUDO_PAGE, which defines it.
WORD_LINTS = [
    (r"<m>now</m>", "the variable now: write \"the current time\" if the sentence does not compare with the clock", True),
    (r"\bticks?\b", "the TLA+ step tick: write what the clock does", True),
    (r"\bagain and again\b", "write \"an infinite number of times\" or \"of rounds\"", False),
    (r"\bin <m>sent(?:_\w+)?</m>", "\"in sent\" reads as \"in transit\": write \"was sent\"", True),
    (r"\b(?:the deliveries|Deliver)\b", "a TLA+ action name: make a process the subject", True),
    (r"<m>[^<]*\b[rsbℓL](?: − 1)?\s*(?:&gt;|≥|&lt;|≤)\s*(?:B \+ )?GST\b[^<]*</m>",
     "a round compared with a time: use start(r)", False),
    (r"<m>[^<]*(?:\b[rsbℓL]\s*\+\s*GST\b|\bGST\s*\+\s*[rsbℓL]\b)[^<]*</m>",
     "a round added to a time: use start(r)", False),
    # The words of the paper.
    (r"(?<![\w\"])[Vv]alidators?\b", "write \"process\", as the paper does", False),
    (r"(?<![\w\"])[Hh]onest\b", "write \"correct\", as the paper does", False),
    (r"\bcorrect (?:locks?|rounds?|entry|entries|steps?|parts?|prevotes|precommits|votes)\b",
     "\"correct\" can read as \"right\": write \"of a correct process\"", False),
]

# Prose only: a figure marks a step name with steps() in diagrams.py.
PROSE_LINTS = [
    (r"\b([ATR])\d+ to \1\d+\b", "a range of claims: write each name, so that each one is a link", False),
    (r"\bsteps?(?: are)? (?:propose|prevote|precommit|decided)\b|\b(?:propose|prevote|precommit|decided) steps?\b",
     "a step name: write it as math, for example <m>propose</m>", False),
]

# A figure has no <m>: these lints read its plain text.
FIGURE_LINTS = [lint for lint in WORD_LINTS if "<m>" not in lint[0]] + [
    (r"\bround\b.*\bnow\b|\bnow\b.*\bround\b", "a round and the clock in one text: compare a round only with a round", False),
]


def mask_markup(text):
    """Blank the attributes of each tag, except the text of a tip, so that a lint
    reads only the words that the reader sees. The line numbers stay."""
    def tag(match):
        if match.group(1) == "tip":
            return match.group(0)
        return "<" + match.group(1) + re.sub(r"[^\n]", " ", match.group(2)) + ">"
    return re.sub(r"<(/?\w+)([^>]*)>", tag, text)


def lint_words(slug, source):
    """Print a warning for each word of WORD_LINTS in the prose of a source file."""
    masked = mask_markup(re.sub(r"<(pseudo|mb|table)\b.*?</\1>",
                                lambda m: re.sub(r"[^\n]", " ", m.group(0)), source, flags=re.S))
    count = 0
    for pattern, message, model_term in WORD_LINTS + PROSE_LINTS:
        if model_term and slug == PSEUDO_PAGE:
            continue
        for match in re.finditer(pattern, masked):
            sentence = sentence_at(masked, match)
            if "TLA+" in sentence:
                continue
            line = masked.count("\n", 0, match.start()) + 1
            print(f"warning: src/{slug}.html:{line}: {message} | {match.group(0)[:60]}")
            count += 1
    return count


def sentence_at(text, match):
    """The sentence of text around a regex match."""
    start = max(text.rfind(". ", 0, match.start()), text.rfind(">", 0, match.start() - 1))
    end = text.find(". ", match.end())
    return text[start:end if end != -1 else len(text)]


def blank(text, pattern):
    """Replace each match of pattern with spaces, and keep the line numbers."""
    return re.sub(pattern, lambda m: re.sub(r"[^\n]", " ", m.group(0)), text, flags=re.S)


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
    """Print a warning for each word of FIGURE_LINTS in the texts of the figures."""
    count = 0
    for name, line, texts in figure_texts(source):
        for text in dict.fromkeys(texts):  # a label can repeat in a figure
            for pattern, message, model_term in FIGURE_LINTS:
                if model_term and slug == PSEUDO_PAGE:
                    continue
                for match in re.finditer(pattern, text):
                    if "TLA+" in text:
                        continue
                    print(f"warning: src/{slug}.html:{line}: figure {name}: {message} | {text[:60]}")
                    count += 1
    return count


# Blocks that may compare the proof with the paper.
PAPER_BLOCKS = r'<div class="paper">.*?</div>|<(repair|note|fig|table|insight|h2|h3)\b.*?</\1>'


def lint_paper(slug, source):
    """Warn about a sentence that names the paper outside a block for it (STYLE.md, Proof only)."""
    if slug == PSEUDO_PAGE:  # the protocol document compares the model, not the proof
        return 0
    masked = mask_markup(blank(source, PAPER_BLOCKS))
    seen = set()
    for match in re.finditer(r"\bpaper\b", masked):
        sentence = sentence_at(masked, match)
        if sentence in seen:
            continue
        seen.add(sentence)
        line = masked.count("\n", 0, match.start()) + 1
        print(f"warning: src/{slug}.html:{line}: a comparison with the paper: put it in "
              f"<div class=\"paper\"> | {re.sub(r'<[^>]+>|\s+', ' ', sentence).strip(' .>')[:60]}")
    return len(seen)


def lint_definitions(slug, source):
    """Warn about a term that the document uses before its <dfn> (STYLE.md, Define once)."""
    # Not uses: the formulas, the headings, the plan of a document (it names the terms
    # ahead on purpose), and a sentence that says "defined below".
    text = blank(source, r"<h2 id=\"(?:plan|what)\">.*?(?=<h2)|<(mb|pseudo|h[1-3])\b.*?</\1>"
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


def lint_set_names(slug, source):
    """Warn about H or F as the name of a set of processes in a formula (STYLE.md, Names show their kind)."""
    count = 0
    for block in re.finditer(r"<(m|mb|pseudo)\b[^>]*>(.*?)</\1>", source, re.S):
        for match in re.finditer(r"(?<!\w)[HF](?!\w)", block.group(2)):
            line = source.count("\n", 0, block.start(2) + match.start()) + 1
            print(f"warning: src/{slug}.html:{line}: write CP and FP for the sets of correct and faulty processes"
                  f" | {match.group(0)}")
            count += 1
    return count


# The start of a paragraph that only gives TLA+ locations.
TLA_PARAGRAPH = r"^<p>(?:The (?:\w+ )?(?:claims?|theorems?|invariants?|lemmas?|definitions?) (?:is|are) at|Part \(a\) is at)"


def lint_spec(slug, source):
    """Warn about a paragraph about the TLA+ files without class="spec" (STYLE.md, TLA+ notes)."""
    count = 0
    for match in re.finditer(TLA_PARAGRAPH, source, re.M):
        line = source.count("\n", 0, match.start()) + 1
        print(f"warning: src/{slug}.html:{line}: a paragraph about the TLA+ files: use <p class=\"spec\">"
              f" | {source[match.start():match.start() + 50]}")
        count += 1
    return count


def claim_words(source):
    """The words of each claim: {"A1 (b)": words, "A3": words}. The words of a
    part are the <p> after its formula. Each value is (formula, words)."""
    claims = {}
    heads = list(re.finditer(r'<h[23] id="([^"]+)"', source))
    for i, head in enumerate(heads):
        name = head.group(1).upper()
        if not re.fullmatch(r"[ATR](?:10|[1-9])", name):
            continue
        end = heads[i + 1].start() if i + 1 < len(heads) else len(source)
        section = source[head.start():end]
        for split in re.finditer(r'<stmt label="Claim \((\w)\)"[^>]*>(.*?)</stmt>', section, re.S):
            formulas = " ".join(re.findall(r"<mb\b[^>]*>(.*?)</mb>", split.group(2), re.S))
            claims[f"{name} ({split.group(1)})"] = (formulas, re.sub(r"<mb\b.*?</mb>", "", split.group(2), flags=re.S))
        stmt = re.search(r'<stmt label="Claim">(.*?)</stmt>', section, re.S)
        if not stmt:
            continue
        parts = re.findall(r'<mb label="\((\w)\)">(.*?)</mb>\s*<p>(.*?)</p>', stmt.group(1), re.S)
        for part, formula, words in parts:
            claims[f"{name} ({part})"] = (formula, words)
        if not parts:
            formulas = " ".join(re.findall(r"<mb\b[^>]*>(.*?)</mb>", stmt.group(1), re.S))
            claims[name] = (formulas, re.sub(r"<mb\b.*?</mb>", "", stmt.group(1), flags=re.S))
    return claims


def lint_non_nil(slug, source):
    """Warn about the words of a claim that say "value" for a variable in V, without
    "non-nil", and about a Reminder of such a claim without "non-nil" (STYLE.md, Non-nil values)."""
    count = 0
    claims = claim_words(source)
    def warn(pos, message):
        nonlocal count
        print(f"warning: src/{slug}.html:{source.count(chr(10), 0, pos) + 1}: {message}")
        count += 1
    for stmt in re.finditer(r"<stmt\b[^>]*>(.*?)</stmt>", source, re.S):
        for part in re.finditer(r"<mb\b[^>]*>(.*?)</mb>\s*<p>(.*?)</p>", stmt.group(1), re.S):
            formula, words = part.group(1), part.group(2)
            if "∈ V" in formula and re.search(r"\bvalues?\b", words) and "non-nil" not in words:
                warn(stmt.start(1) + part.start(2), 'the formula has "∈ V": write "non-nil value"'
                     f" | {re.sub(r'<[^>]+>', '', words)[:60]}")
    for item in re.finditer(r"<li[^>]*>([ATR](?:10|[1-9])(?: \(\w\))?): (.*?)</li>", source, re.S):
        claim = claims.get(item.group(1))
        if claim and "non-nil" in claim[1] and "non-nil" not in item.group(2):
            warn(item.start(2), f'the Reminder of {item.group(1)} lacks "non-nil", which its claim has')
    return count


def lint_repeats(slug, source):
    """Warn about a word written twice in a row, for example "decided decided"."""
    count = 0
    for match in re.finditer(r"(?i)\b([a-z]{2,})\s+\1\b", prose(source)):
        print(f"warning: prose of {slug}: the word is written twice | {match.group(0)}")
        count += 1
    return count


def section_citations(source):
    """The claims that each claim section cites: {"A5": {"A2", "A3", "A4"}}. The
    TLA+ notes, notes, Insights, paper blocks, figures, and repairs do not count."""
    cites = {}
    heads = list(re.finditer(r'<h[23] id="([^"]+)"', source))
    for i, head in enumerate(heads):
        name = head.group(1).upper() if head.group(1) != "theorem" else "Theorem"
        if not re.fullmatch(r"[ATR](?:10|[1-9])|Theorem", name):
            continue
        end = heads[i + 1].start() if i + 1 < len(heads) else len(source)
        body = re.sub(r'<p class="spec">.*?</p>|<(note|insight|fig|repair)\b.*?</\1>|<div class="paper">.*?</div>',
                      "", source[head.start():end], flags=re.S)
        cites[name] = set(re.findall(r"\b([ATR](?:10|[1-9]))\b", body)) - {name}
    return cites


def lint_tips(slug, source):
    """A document with no tip (RULES.md, Tips)."""
    if "<tip " in source:
        return 0
    print(f"warning: {slug}: the document has no tip")
    return 1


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
            for used in sorted(cites.get(user, set()) & nodes - graph["implied"]):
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
PROOF_TOKEN = re.compile(r'<step n="([^"]*)">|</step>|<(?:hyp|fact) n="([^"]+)">|<sr>(.*?)</sr>|<pf>'
                         r'|<sketch>.*?</sketch>|<fig\s.*?</fig>', re.S)
MAX_LEVEL = 10      # steps in one level (STYLE.md, Level size)
MAX_PARAGRAPH = 3   # sentences in a proof without steps


def lint_steps(slug, source):
    """Warn about a proof that breaks a rule of STYLE.md (Structured proofs):
    the reference rule, the scope of an assumption, Q.E.D. as the last step of
    each level, the level size, a step without a proof, and a long proof
    without steps. The build already stops on a wrong step number."""
    count = 0

    def warn(pos, message):
        nonlocal count
        print(f"warning: src/{slug}.html:{source.count(chr(10), 0, pos) + 1}: {message}")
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
                where = ".".join(map(str, at))
                if HYP_NAME.fullmatch(ref):
                    if ref not in hyps:
                        warn(pos, f"#{sec}: step {where} cites {ref} before its declaration")
                    elif not hyp_visible(*hyps[ref], at):
                        warn(pos, f"#{sec}: step {where} cites {ref}, which does not hold there")
                elif re.fullmatch(r"\d+(?:\.\d+)*", ref):
                    if not ref_visible(tuple(int(k) for k in ref.split(".")), at):
                        warn(pos, f"#{sec}: step {where} cites step {ref}, which the reference rule excludes")
        close_level(kids[0], offset + len(text))
    return count


# The tokens of style.css that color text, and the lowest contrast for text (WCAG AA).
TEXT_TOKENS = ["fg", "muted", "link", "prop", "pv", "pc", "time", "lock", "valid", "state", "model", "stepname",
              
               "correct", "faulty", "repair", "paper", "tla-ref"]
MIN_CONTRAST = 4.5


def contrast(a, b):
    """The WCAG contrast ratio of two colors #rrggbb."""
    def luminance(color):
        channels = [int(color[i:i + 2], 16) / 255 for i in (1, 3, 5)]
        r, g, b = (c / 12.92 if c <= 0.03928 else ((c + 0.055) / 1.055) ** 2.4 for c in channels)
        return 0.2126 * r + 0.7152 * g + 0.0722 * b
    high, low = sorted((luminance(a), luminance(b)), reverse=True)
    return (high + 0.05) / (low + 0.05)


# The tokens that give a kind of item its color in the figures and the formulas.
# Two of them must be at least MIN_DISTANCE apart (CIE76 delta E) in each
# theme, so that the reader can tell the kinds apart. A token of the page
# (a link, a block) must be at least MIN_PAGE_DISTANCE from each of them.
# Both numbers are parameters worth varying.
DATA_TOKENS = ["prop", "pv", "pc", "state", "lock", "valid", "model", "time",
               "correct", "faulty"]
PAGE_TOKENS = ["link", "reminder", "repair", "paper", "tla-ref"]
MIN_DISTANCE = 20
MIN_PAGE_DISTANCE = 12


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
    """Warn about a text color with too little contrast on the background, and
    about two kinds of items with colors that are too close, in each theme."""
    count = 0
    for theme, tokens in theme_tokens().items():
        for name in TEXT_TOKENS:
            if name in tokens:
                ratio = contrast(tokens[name], tokens["bg"])
                if ratio < MIN_CONTRAST:
                    print(f"warning: style.css: --{name} {tokens[name]} has contrast {ratio:.1f} on the {theme}"
                          f" background (at least {MIN_CONTRAST})")
                    count += 1
        data = [n for n in DATA_TOKENS if n in tokens]
        pairs = [(a, b, MIN_DISTANCE) for i, a in enumerate(data) for b in data[i + 1:]]
        pairs += [(a, b, MIN_PAGE_DISTANCE) for a in data for b in PAGE_TOKENS if b in tokens]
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
        known = [n for n in DATA_TOKENS + PAGE_TOKENS if n in tokens]
        rows = [(f"--{n}", tokens[n], n) for n in known] if not candidates else [(c, c, None) for c in candidates]
        for label, color, name in rows:
            others = [(distance(color, tokens[o]), o) for o in known if o != name]
            gap, near = min(others)
            print(f"  {label:<12} {color}  contrast {contrast(color, tokens['bg']):4.1f}  hue {hue(color):3d}"
                  f"  nearest --{near} ({gap:.0f})")


def broken_links(slugs):
    """Return the internal links of the built documents that have no target."""
    ids = {slug: set(re.findall(r'\bid="([^"]+)"', (OUT / f"{slug}.html").read_text())) for slug in slugs}
    broken = []
    for slug in slugs:
        for href in re.findall(r'\bhref="([^"]*#[^"]*)"', (OUT / f"{slug}.html").read_text()):
            doc, _, anchor = href.partition("#")
            target = doc[:-5] if doc.endswith(".html") else (slug if not doc else None)
            if target in ids and anchor not in ids[target]:
                broken.append(f"{slug}.html: {href}")
    return broken


# The last line of --check repeats the warning about the commit of the links.
LINK_COMMIT_NOTE = "in origin/master"


def run_checks(slugs):
    """Check the built documents. Return 1 on an STE problem or a broken link."""
    failed, ste_bad = False, 0
    sources = {slug: (SRC / f"{slug}.html").read_text() for slug in slugs}
    ste_summary = "STE skipped"
    if STE_CHECK.exists():
        def ste(text, where):
            result = subprocess.run([sys.executable, str(STE_CHECK), "-"], capture_output=True, text=True,
                                    input=text)
            if result.returncode != 0:
                print(result.stdout.replace("stdin:", f"{where}: line ").rstrip())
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
        print(f"STE: skipped, no checker at {STE_CHECK} (set STE_CHECK)")
    broken = broken_links(slugs)
    for link in broken:
        print(f"broken link: {link}")
    print(f"internal links: {len(broken)} broken")
    words = sum(lint_words(slug, source) + lint_figures(slug, source) for slug, source in sources.items())
    paper = sum(lint_paper(slug, source) for slug, source in sources.items())
    terms = sum(lint_definitions(slug, source) for slug, source in sources.items())
    names = sum(lint_set_names(slug, source) for slug, source in sources.items())
    spec = sum(lint_spec(slug, source) for slug, source in sources.items())
    steps = sum(lint_steps(slug, source) for slug, source in sources.items())
    nonnil = sum(lint_non_nil(slug, source) + lint_repeats(slug, source) for slug, source in sources.items())
    graphs = sum(lint_claim_graphs(slug, source) for slug, source in sources.items())
    tips = sum(lint_tips(slug, source) for slug, source in sources.items())
    colors = lint_colors()
    import figcheck  # here, because it needs Chrome only for the check
    labels = 0
    for slug in slugs:
        rows = figcheck.overlaps(slug)
        if rows is None:
            print(f"figure labels: skipped, no Chrome at {figcheck.CHROME} (set CHROME)")
            break
        for fig, label, other in rows:
            print(f'warning: {slug}: {fig}: "{label}" crosses {other}')
        labels += len(rows)
    print(f"{ste_summary}; broken links: {len(broken)}; link commit: {LINK_COMMIT_NOTE}; "
          f"words: {words} warnings; paper: {paper} warnings; definitions: {terms} warnings; "
          f"set names: {names}; TLA+ paragraphs: {spec}; proof steps: {steps}; non-nil and repeats: {nonnil}; "
          f"claim figures: {graphs}; tips: {tips}; colors: {colors}; figure labels: {labels} (see STYLE.md)")
    return 1 if failed or broken else 0


def changed_lines(rev, path):
    """The line numbers of the current file that differ from the file at rev."""
    diff = git("diff", "-U0", rev, "--", str(path))
    lines = set()
    for start, count in re.findall(r"^@@ -\S+ \+(\d+)(?:,(\d+))? @@", diff, re.M):
        first, count = int(start), int(count or 1)
        lines.update(range(first, first + max(count, 1)))
    return lines


def changed_sections(rev):
    """For each document, the ids of the sections whose text or figures differ
    from rev. A change in a figure function of diagrams.py marks each section with
    that figure. Each other change of diagrams.py, for example in Svg, a helper, or
    CLAIM_GRAPHS, can change any figure, so it marks each section with a figure."""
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
    for slug, _ in PAGES:
        path = SRC / f"{slug}.html"
        source = path.read_text()
        heads = [(source.count("\n", 0, m.start()) + 1, m.group(1))
                 for m in re.finditer(r'<h[23] id="([^"]+)"', source)]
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
    parser.add_argument("--commit", help="git revision of the submodule external/formal-tendermint "
                        "for the links (default: its HEAD)")
    parser.add_argument("--prose", metavar="DOC", help="print the prose of DOC and stop")
    parser.add_argument("--where", metavar="NAME", nargs="+",
                        help="print the file and line of each TLA+ NAME at the commit, and stop")
    parser.add_argument("--check", action="store_true",
                        help="after the build, check the prose (STE), the internal links, and the words")
    parser.add_argument("pages", nargs="*", metavar="DOC",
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

    global LINK_COMMIT_NOTE
    # The submodule is a clone of REPO_URL, so its remote "origin" is the upstream.
    if args.commit is None:
        args.commit = "HEAD"
    sha = git("rev-parse", "--verify", args.commit + "^{commit}", cwd=SOURCE_REPO).strip()
    check = subprocess.run(["git", "merge-base", "--is-ancestor", sha, "origin/master"], cwd=SOURCE_REPO,
                           capture_output=True, env={k: v for k, v in os.environ.items() if not k.startswith("GIT_")})
    if check.returncode != 0:
        print(f"warning: {sha[:7]} is not in origin/master; links can fail", file=sys.stderr)
        LINK_COMMIT_NOTE = f"{sha[:7]} NOT in origin/master"
    if args.where:
        index = index_tla(sha)
        for name in args.where:
            places = index.get(name, [])
            for file, line in places:
                print(f"{name}: {file}:{line}")
            if not places:
                print(f"{name}: not defined at {sha[:7]}")
        return 0
    ctx = {
        "sha": sha,
        "date": git("show", "-s", "--format=%cs", sha, cwd=SOURCE_REPO).strip(),
        "index": index_tla(sha),
        "css": (HERE / "style.css").read_text().strip(),
        "pseudo_lines": pseudo_lines(),
    }
    wanted = args.pages or [slug for slug, _ in PAGES if (SRC / f"{slug}.html").exists()]
    titles = dict(PAGES)
    for slug in wanted:
        if slug not in titles:
            raise BuildError(f"unknown page {slug}")
        page = Page(slug, titles[slug], ctx)
        out = OUT / f"{slug}.html"
        out.write_text(page.render((SRC / f"{slug}.html").read_text()))
        print(f"wrote {out.relative_to(OUT.parent)} ({len(page.refs)} links, {page.figures} figures)")
    return run_checks(wanted) if args.check else 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except BuildError as error:
        print(f"error: {error}", file=sys.stderr)
        sys.exit(1)
