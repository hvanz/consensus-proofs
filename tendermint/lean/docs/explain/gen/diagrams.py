"""SVG diagrams of the documents.

Each diagram is a function that returns one inline <svg> element. The
elements use CSS classes, not colors, so style.css gives the colors of the
light and the dark theme. build.py makes these classes for each color token
of TOKENS: s-<token> (stroke), f-<token> (fill), t-<token> (text),
tint-<token> (a light area), and qfill-<token> (a light area with a border).
DEFS holds the arrow heads, and each document includes it one time.
DIAGRAMS maps the name of a <fig> marker to its function.

Run build.py --check after a change: it finds the labels that a line, a mark,
or another label crosses. shot.py makes a screenshot of one figure.
"""

import html
import re

import project

KINDS = getattr(project, "KINDS", [])
# The color tokens of the figures: the text color, the time, the goal of a
# claim figure, the kinds of project.py, and the other tokens of the figures.
TOKENS = list(dict.fromkeys(["fg", "time", "goal"] + [k["token"] for k in KINDS]
                            + list(getattr(project, "FIGURE_TOKENS", []))))
MESSAGE_TOKEN = {name: k["token"] for k in KINDS for name in k.get("messages", [])}

DEFS = (
    '<svg class="dg defs" aria-hidden="true" focusable="false"><defs>'
    + "".join(
        f'<marker id="ah-{k}" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" '
        f'markerHeight="7" orient="auto-start-reverse"><path d="M0,0 L10,5 L0,10 z" class="f-{k}"/></marker>'
        for k in TOKENS)
    + "</defs></svg>"
)


def esc(text):
    return html.escape(text, quote=True)


def ts(text, cls=""):
    """A <tspan> with a class, for text of mixed colors."""
    c = f' class="{cls}"' if cls else ""
    return f"<tspan{c}>{esc(text)}</tspan>"


def msg(text):
    """A message ⟨NAME, ...⟩ as tspans: only the name has the color of its
    kind, as in the pseudo-code."""
    m = re.fullmatch(r"⟨([A-Z][A-Z_]*)(.*)⟩", text)
    if not m or m.group(1) not in MESSAGE_TOKEN:
        raise ValueError(f"not a message of project.KINDS: {text!r}")
    return ts("⟨") + ts(m.group(1), f"t-{MESSAGE_TOKEN[m.group(1)]}") + ts(m.group(2) + "⟩")


def math_words(text):
    """Tspans for a text in which *word* marks a math word of project.py, for
    example "is in the *propose* step"."""
    return "".join(ts(part, "t-math-word") if k % 2 else ts(part)
                   for k, part in enumerate(text.split("*")) if part)


def rich(pairs):
    """Tspans for (text, class) pairs. A message gets msg() and no class."""
    return "".join(msg(t) if t.startswith("⟨") else ts(t, c) for t, c in pairs)


class Svg:
    def __init__(self, width, height, label):
        """label is the text that a screen reader reads: say what the figure shows."""
        self.width, self.height, self.label = width, height, label
        self.parts = []

    def add(self, part):
        self.parts.append(part)

    def text(self, x, y, content, cls="", anchor="start", raw=False):
        """raw=True takes tspans, for example from msg() or rich()."""
        body = content if raw else esc(content)
        a = f' text-anchor="{anchor}"' if anchor != "start" else ""
        c = f' class="{cls}"' if cls else ""
        self.add(f'<text x="{x}" y="{y}"{a}{c}>{body}</text>')

    def line(self, x1, y1, x2, y2, cls, arrow=None):
        """arrow is a token: the arrow head has the color of that token."""
        m = f' marker-end="url(#ah-{arrow})"' if arrow else ""
        self.add(f'<line x1="{x1}" y1="{y1}" x2="{x2}" y2="{y2}" class="{cls}"{m}/>')

    def path(self, d, cls, arrow=None):
        m = f' marker-end="url(#ah-{arrow})"' if arrow else ""
        self.add(f'<path d="{d}" class="{cls}"{m}/>')

    def rect(self, x, y, w, h, cls, rx=0):
        r = f' rx="{rx}"' if rx else ""
        self.add(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" class="{cls}"{r}/>')

    def circle(self, cx, cy, r, cls):
        self.add(f'<circle cx="{cx}" cy="{cy}" r="{r}" class="{cls}"/>')

    def ellipse(self, cx, cy, rx, ry, cls):
        self.add(f'<ellipse cx="{cx}" cy="{cy}" rx="{rx}" ry="{ry}" class="{cls}"/>')

    def diamond(self, cx, cy, r, cls):
        pts = f"{cx},{cy - r} {cx + r},{cy} {cx},{cy + r} {cx - r},{cy}"
        self.add(f'<polygon points="{pts}" class="{cls}"/>')

    def square(self, cx, cy, r, cls):
        self.rect(cx - r, cy - r, 2 * r, 2 * r, cls)

    def legend(self, items, x, y):
        """A row of legend items (shape:token, label). The shapes are arrow,
        dash (a dashed line), dot, square, diamond, mark (a vertical dashed
        line), bar (an entry into a round), timer, badge (a numbered event), and msg (a message from its
        send time to its deadline)."""
        start = x
        for kind, label in items:
            width = 40 + int(sum(7.6 if ch.isupper() else 6.2 for ch in label))  # capitals are wider
            if x + width > self.width - 10 and x > start:
                x, y = start, y + 18
            shape, _, token = kind.partition(":")
            token = token or "fg"
            if shape == "arrow":
                self.line(x, y - 4, x + 22, y - 4, f"msgline s-{token}", token)
            elif shape == "dash":
                self.line(x, y - 4, x + 22, y - 4, f"msgline s-{token} dash")
            elif shape == "dot":
                self.circle(x + 11, y - 4, 5, f"f-{token}")
            elif shape == "square":
                self.square(x + 11, y - 4, 5, f"f-{token}")
            elif shape == "diamond":
                self.diamond(x + 11, y - 4, 6, f"f-{token}")
            elif shape == "mark":
                self.line(x + 11, y - 12, x + 11, y + 4, f"s-{token} dash")
            elif shape == "bar":
                self.rect(x + 9.5, y - 13, 3, 18, f"f-{token}")
            elif shape == "timer":
                self.line(x, y - 4, x + 22, y - 4, "msgline s-time")
                self.line(x, y - 8, x, y, "msgline s-time")
                self.line(x + 22, y - 8, x + 22, y, "msgline s-time")
            elif shape == "badge":
                self.circle(x + 11, y - 4, 7.5, "f-fg")
                self.text(x + 11, y - 0.4, "1", "badge", anchor="middle")
            elif shape == "msg":
                self.circle(x + 3, y - 4, 3, "f-fg")
                self.line(x + 3, y - 4, x + 22, y - 4, "msgline s-fg")
                self.line(x + 22, y - 9, x + 22, y + 1, "msgline s-fg")
            else:
                raise ValueError(f"unknown legend shape {kind!r}")
            self.text(x + 28, y, label, "small")
            x += width

    def render(self):
        return (f'<svg class="dg" viewBox="0 0 {self.width} {self.height}" width="{self.width}" '
                f'height="{self.height}" role="img" aria-label="{esc(self.label)}">'
                + "".join(self.parts) + "</svg>")


# --------------------------------------------------------------------------
# Helpers
# --------------------------------------------------------------------------

def badge(s, x, y, n):
    """A numbered mark for an event. The text of the document uses the same numbers."""
    s.circle(x, y, 8.5, "f-fg")
    s.text(x, y + 3.8, str(n), "badge", anchor="middle")


def lanes(s, rows, x0, x1, label_x):
    """One lane for each process or actor: rows = [(y, name)] or [(y, name, token,
    dashed)]. A token colors the lane and its name, for example "faulty"."""
    for row in rows:
        y, name = row[0], row[1]
        token = row[2] if len(row) > 2 else ""
        dashed = row[3] if len(row) > 3 else False
        s.line(x0, y, x1, y, "lane" + (f" s-{token}" if token else "") + (" dash" if dashed else ""))
        s.text(label_x, y + 4, name, "bold" + (f" t-{token}" if token else ""), anchor="end")


def axis(s, x0, x1, y, ticks, label="time"):
    """A time axis with ticks [(x, text)]."""
    s.line(x0, y, x1, y, "s-time msgline", "time")
    for x, text in ticks:
        s.line(x, y - 5, x, y + 5, "s-time msgline")
        if text:
            s.text(x, y + 19, text, "small t-time", anchor="middle")
    s.text(x1, y - 9, label, "small muted", anchor="end")


def dot(s, x, y, token, label="", dy=-11):
    s.circle(x, y, 5, f"f-{token}")
    if label:
        s.text(x, y + dy, label, f"small t-{token}", anchor="middle")


def timer(s, x0, x1, y, label):
    """A timer from x0 to x1. A duration that is not a timer needs another shape."""
    s.line(x0, y, x1, y, "msgline s-time")
    s.line(x0, y - 4, x0, y + 4, "msgline s-time")
    s.line(x1, y - 4, x1, y + 4, "msgline s-time")
    s.text((x0 + x1) / 2, y - 6, label, "small t-time", anchor="middle")


# --------------------------------------------------------------------------
# Claim figures
# --------------------------------------------------------------------------

# The arrows of the claim figures: (used, user) pairs, from the citations in
# the formal proof. build.py --check compares them with the claims that each
# proof of the document cites. "implied" holds the claims that the caption
# covers instead of arrows.
CLAIM_GRAPHS = {}


def claim_figure(name, label, boxes, goal=None, width=720):
    """A figure of the claims of CLAIM_GRAPHS[name]: one box for each claim,
    and an arrow from a claim to each claim whose proof cites it. A claim stands
    in the column after the last claim that it uses. In a column, the claims
    stand in the order of the mean height of the claims that they use, so that
    few arrows cross. An arrow over more than one column goes above the boxes
    or below them, on the side of its source. boxes maps each claim to one or
    two lines of at most 22 characters, and an optional third text for the top
    right corner, for example the part of the document. goal is the claim of
    the main theorem. For a large graph, draw the arrows by hand."""
    edges = list(CLAIM_GRAPHS[name]["edges"])
    order = list(boxes)
    depth = {claim: 0 for claim in boxes}
    for _ in boxes:
        for used, user in edges:
            depth[user] = max(depth[user], depth[used] + 1)
    ncol = max(depth.values()) + 1
    columns = [[c for c in order if depth[c] == col] for col in range(ncol)]
    w, h, vgap = 150, 62, 26
    width = max(width, 32 + ncol * w + (ncol - 1) * 70)
    gap = (width - 32 - ncol * w) / max(ncol - 1, 1)
    nrow = max(len(col) for col in columns)
    body = nrow * h + (nrow - 1) * vgap
    pos = {}   # the top left corner of each box, first without the lanes above the boxes
    for col, claims in enumerate(columns):
        if col:
            def center(claim):
                ys = [pos[u][1] for u, v in edges if v == claim and u in pos]
                return sum(ys) / len(ys) if ys else body / 2
            claims.sort(key=lambda c: (center(c), order.index(c)))
        span = len(claims) * h + (len(claims) - 1) * vgap
        for k, claim in enumerate(claims):
            pos[claim] = (16 + col * (w + gap), (body - span) / 2 + k * (h + vgap))
    long_edges = [e for e in edges if depth[e[1]] - depth[e[0]] > 1]
    above = [e for e in long_edges if pos[e[0]][1] + h / 2 < body / 2]
    below = [e for e in long_edges if e not in above]
    top = 14 + 10 * len(above)
    pos = {c: (x, y + top) for c, (x, y) in pos.items()}
    height = top + body + 10 * len(below) + 44
    s = Svg(round(width), round(height), label)
    for claim, lines in boxes.items():
        x, y = pos[claim]
        kind = "goal" if claim == goal else "fg"
        s.rect(x, y, w, h, f"box s-{kind}", rx=6)
        s.text(x + 10, y + 19, claim, "bold" + (" t-goal" if claim == goal else ""))
        if len(lines) > 2:
            s.text(x + w - 10, y + 18, lines[2], "small muted", anchor="end")
        for k, text in enumerate(lines[:2]):
            s.text(x + 10, y + 37 + 16 * k, text, "small")

    def offset(edge, group):
        k, n = group.index(edge), len(group)
        return (k - (n - 1) / 2) * min(12, (h - 20) / n)
    lane = {e: 10 + 10 * above.index(e) for e in above}
    lane.update({e: top + body + 10 + 10 * below.index(e) for e in below})
    # The arrows leave a box in the order of the height that they go to first,
    # and they enter a box in the order of the height that they come from.
    into = {c: sorted((e for e in edges if e[1] == c), key=lambda e: lane.get(e, pos[e[0]][1])) for c in boxes}
    out = {c: sorted((e for e in edges if e[0] == c), key=lambda e: lane.get(e, pos[e[1]][1])) for c in boxes}
    verticals = {}   # gap k is between column k and column k + 1
    for edge in edges:
        verticals.setdefault(depth[edge[0]], []).append((edge, 0))
        if edge in long_edges:
            verticals.setdefault(depth[edge[1]] - 1, []).append((edge, 1))

    def bend(edge, end):
        k = depth[edge[0]] if end == 0 else depth[edge[1]] - 1
        group = verticals[k]
        return 16 + k * (w + gap) + w + gap / 2 + (group.index((edge, end)) - (len(group) - 1) / 2) * 8
    for edge in edges:
        used, user = edge
        x1, y1 = pos[used][0] + w + 1, pos[used][1] + h / 2 + offset(edge, out[used])
        x2, y2 = pos[user][0] - 2, pos[user][1] + h / 2 + offset(edge, into[user])
        kind = "goal" if user == goal else "fg"
        if edge not in long_edges:
            d = f"M{x1},{y1} H{x2}" if abs(y1 - y2) < 0.5 else f"M{x1},{y1} H{bend(edge, 0)} V{y2} H{x2}"
        else:
            d = f"M{x1},{y1} H{bend(edge, 0)} V{lane[edge]} H{bend(edge, 1)} V{y2} H{x2}"
        s.path(d, f"msgline s-{kind}", kind)
    s.legend([("arrow:fg", "the claim at the head of the arrow uses the other claim")], 20, height - 10)
    return s.render()


# --------------------------------------------------------------------------
# The model document
# --------------------------------------------------------------------------

def good_round():
    s = Svg(720, 284, "One round in the good case. The proposer p1 proposes v. "
                      "Each process prevotes v, locks v, precommits v, and decides v.")
    rows = [62, 107, 152, 197]
    x0, x1, x2, x3, xe = 100, 252, 412, 572, 704
    s.rect(x0, 22, x1 - x0, 198, "band")
    s.rect(x2, 22, x3 - x2, 198, "band")
    for x, label in ((x0, "propose"), (x1, "prevote"), (x2, "precommit"), (x3, "decided")):
        s.text(x + 8, 38, label, "small bold t-math-word")
    for y, name in zip(rows, ["p₁", "p₂", "p₃", "p₄"]):
        s.line(x0 - 6, y, xe, y, "lane")
        s.text(84, y + 4, name, "t-correct bold", anchor="end")
    s.text(84, rows[0] + 18, "proposer", "small muted", anchor="end")
    for y in rows[1:]:
        s.line(x0 + 14, rows[0], x1 - 10, y, "msgline s-prop", "prop")
    s.circle(x0 + 14, rows[0], 3.5, "f-prop")
    for start, end, kind in ((x1 + 16, x2 - 10, "pv"), (x2 + 16, x3 - 10, "pc")):
        for yi in rows:
            for yj in rows:
                if yi != yj:
                    s.line(start, yi, end, yj, f"msgline s-{kind}", kind)
            s.circle(start, yi, 3, f"f-{kind}")
    for y in rows:
        s.square(x2 + 4, y, 5, "f-lock")
        s.diamond(x3 + 14, y, 6.5, "f-state")
    s.text(x2 + 4, 215, "lock (v, 0)", "small t-lock", anchor="middle")
    s.text(x3 + 14, 215, "decide v", "small t-state", anchor="middle")
    s.text((x0 + x1) // 2, 238, msg("⟨PROPOSAL, 0, v, −1⟩"), "small", anchor="middle", raw=True)
    s.text((x1 + x2) // 2, 238, msg("⟨PREVOTE, 0, v⟩"), "small", anchor="middle", raw=True)
    s.text((x2 + x3) // 2, 238, msg("⟨PRECOMMIT, 0, v⟩"), "small", anchor="middle", raw=True)
    s.legend([("arrow:prop", "proposal"), ("arrow:pv", "prevote"), ("arrow:pc", "precommit"),
              ("square:lock", "lock"), ("diamond:state", "decision"), ("dot:correct", "correct process")],
             20, 272)
    return s.render()


def lock_release():
    width, col0, colw = 780, 112, 222
    cols = [col0 + i * colw for i in range(3)]
    rows = [74, 128, 182, 236]
    s = Svg(width, 380, "A lock and its release in three rounds. p1 locks v in round 0, "
                        "prevotes nil in round 1, and prevotes w in round 2 because the "
                        "proposal carries the valid round 1.")
    s.rect(0, rows[0], width, 54, "band")
    for x in cols + [col0 + 3 * colw]:
        s.line(x, 12, x, 336, "grid")
    for y in rows + [290]:
        s.line(0, y, width, y, "grid")
    headers = [
        ("round 0", "p₁ proposes v, valid round −1"),
        ("round 1", "p₂ proposes w, valid round −1"),
        ("round 2", "p₃ proposes w, valid round 1"),
    ]
    for x, (title, prop) in zip(cols, headers):
        s.text(x + 10, 34, title, "bold")
        s.text(x + 10, 56, prop, "small t-prop")
    names = [("p₁", "t-correct"), ("p₂", "t-correct"), ("p₃", "t-correct"), ("p₄", "t-faulty")]
    for y, (name, cls) in zip(rows, names):
        s.text(98, y + 32, name, f"bold {cls}", anchor="end")
    s.text(98, rows[3] + 47, "faulty", "small t-faulty", anchor="end")
    cells = {
        (0, 0): [[("prevote v", "t-pv")],
                 [("lock (v, 0)", "t-lock"), (", ", ""), ("precommit v", "t-pc")]],
        (1, 0): [[("prevote v", "t-pv")],
                 [("timeout: ", "muted"), ("precommit nil", "t-pc")]],
        (2, 0): [[("prevote v", "t-pv")],
                 [("timeout: ", "muted"), ("precommit nil", "t-pc")]],
        (3, 0): [[("prevote nil", "t-pv")], []],
        (0, 1): [[("locked on v: ", "muted"), ("prevote nil", "t-pv")],
                 [("timeout: ", "muted"), ("precommit nil", "t-pc")]],
        (1, 1): [[("prevote w", "t-pv")],
                 [("lock (w, 1)", "t-lock"), (", ", ""), ("precommit w", "t-pc")]],
        (2, 1): [[("prevote w", "t-pv")],
                 [("lock (w, 1)", "t-lock"), (", ", ""), ("precommit w", "t-pc")]],
        (3, 1): [[("prevote w", "t-pv"), (", late to p₁", "muted")],
                 [("no precommit", "muted")]],
        (0, 2): [[("lockedRound", "t-lock"), (" 0 ≤ vr = 1:", "muted")],
                 [("prevote w", "t-pv")]],
        (1, 2): [[("prevote w", "t-pv")], []],
        (2, 2): [[("prevote w", "t-pv")], []],
        (3, 2): [[], []],
    }
    for (row, col), lines in cells.items():
        for k, spans in enumerate(lines):
            if spans:
                body = "".join(ts(text, cls) for text, cls in spans)
                s.text(cols[col] + 10, rows[row] + 22 + 19 * k, body, "cell", raw=True)
    footers = [
        ("only p₁ gets the prevote", "quorum for v in time"),
        ("a prevote quorum for w,", "but no precommit quorum"),
        ("p₁ prevotes w: its lock", "is older than round 1"),
    ]
    for x, (first, second) in zip(cols, footers):
        s.text(x + 10, 309, first, "small muted")
        s.text(x + 10, 325, second, "small muted")
    s.text(98, 317, "result", "small muted bold", anchor="end")
    s.legend([("arrow:prop", "proposal"), ("arrow:pv", "prevote"), ("arrow:pc", "precommit"),
              ("square:lock", "lock"), ("dot:correct", "correct process"), ("dot:faulty", "faulty process")],
             20, 364)
    return s.render().replace('class="cell"', 'class="cell" font-size="12"')


def delivery():
    s = Svg(720, 230, "The delivery deadline. A message with a send time before GST arrives by "
                      "GST plus Delta. A message with a send time after GST arrives within Delta.")
    base, gst, delta = 178, 330, 110
    s.rect(40, 26, gst - 40, base - 26, "band")
    s.text(48, 44, "before GST: delays of unknown length", "small muted")
    s.text(gst + 10, 44, "after GST: delays of at most Δ", "small muted")
    s.line(30, base, 700, base, "s-time msgline", "time")
    s.text(700, base + 34, "time", "small muted", anchor="end")
    s.line(gst, 26, gst, base, "s-time dash")
    ticks = [(150, "t₁"), (gst, "GST"), (gst + delta, "GST + Δ"), (500, "t₂"), (610, "t₂ + Δ")]
    for x, label in ticks:
        s.line(x, base - 5, x, base + 5, "s-time msgline")
        s.text(x, base + 20, label, "small t-time", anchor="middle")
    for (x_start, x_end, y, label, anchor, lx) in (
            (150, gst + delta, 92, "m₁, send time t₁: it arrives by GST + Δ", "end", gst - 8),
            (500, 610, 132, "m₂, send time t₂: it arrives by t₂ + Δ", "end", 610)):
        s.circle(x_start, y, 4, "f-fg")
        s.line(x_start, y, x_end, y, "msgline s-fg")
        s.line(x_end, y - 8, x_end, y + 8, "msgline s-fg")
        s.text(lx, y - 12, label, "small", anchor=anchor)
    for (a, b) in ((gst, gst + delta), (500, 610)):
        s.line(a + 3, base - 16, b - 3, base - 16, "s-time msgline", "time")
        s.line(b - 3, base - 16, a + 3, base - 16, "s-time msgline", "time")
        s.text((a + b) // 2, base - 22, "Δ", "small t-time", anchor="middle")
    s.legend([("mark:time", "time marks"), ("msg", "a message: from its send time to its deadline")], 20, 222)
    return s.render()


def delta_zero():
    s = Svg(720, 250, "With Delta equal to 0, a faulty process sends a new message "
                      "after each delivery. Thus the clock stays at t, and no timer expires.")
    labels = [("m₁ sent", "faulty"), ("m₁ delivered", "correct"), ("m₂ sent", "faulty"),
              ("m₂ delivered", "correct"), ("m₃ sent", "faulty"), ("and so on", "time")]
    s.line(20, 38, 690, 38, "s-time msgline", "time")
    s.text(20, 28, "order of the steps", "small muted")
    for i, (label, kind) in enumerate(labels):
        x = 20 + i * 116
        s.rect(x, 62, 100, 44, f"box s-{kind}", rx=5)
        s.text(x + 50, 89, label, f"small t-{kind}" if kind != "time" else "small muted", anchor="middle")
        if i < len(labels) - 1:
            s.line(x + 102, 84, x + 112, 84, "msgline s-fg", "fg")
        if kind != "time":
            s.text(x + 50, 128, "now = t", "small t-time", anchor="middle")
        if kind == "faulty":
            s.text(x + 50, 146, "clock stops", "small t-faulty", anchor="middle")
        elif kind == "correct":
            s.text(x + 50, 146, "clock can move", "small muted", anchor="middle")
    s.text(20, 182, "The deadline of each new message is t + Δ = t. The faulty process sends before the clock moves.",
           "small")
    s.text(20, 200, "A timer that a process sets at time t expires at t + T, with T > 0, so it never expires.", "small")
    s.legend([("dot:faulty", "faulty process"), ("dot:correct", "correct processes"), ("mark:time", "time marks")],
             20, 238)
    return s.render()


def termination_timeline():
    s = Svg(760, 286, "Termination on a timeline. Before GST, rounds can end without a decision. "
                      "After GST, a later round decides, and each correct process decides.")
    base, gst, left = 234, 330, 76
    s.rect(left, 22, gst - left, base - 22, "band")
    s.text(left + 8, 40, "before GST: messages can wait", "small muted")
    s.text(gst + 10, 40, "after GST: delays of at most Δ", "small muted")
    s.line(gst, 22, gst, base, "s-time dash")
    rounds = [(76, 132, "0", "p₁"), (132, 186, "1", "p₄"), (186, 248, "2", "p₂"),
              (248, 352, "3", "p₃"), (352, 482, "4", "p₄"), (482, 670, "5", "p₁")]
    for x_start, x_end, number, proposer in rounds:
        s.rect(x_start + 2, 54, x_end - x_start - 4, 26, "box s-time", rx=4)
        s.text((x_start + x_end) // 2, 71, f"round {number}", "small", anchor="middle")
        cls = "t-faulty" if proposer == "p₄" else "t-correct"
        s.text((x_start + x_end) // 2, 96, proposer, f"small bold {cls}", anchor="middle")
    s.text(left - 8, 96, "proposer", "small muted", anchor="end")
    rows = [(128, "p₁"), (156, "p₂"), (184, "p₃")]
    for (y, name), x in zip(rows, (618, 630, 642)):
        s.line(left, y, 744, y, "lane")
        s.text(left - 8, y + 4, name, "small bold t-correct", anchor="end")
        s.diamond(x, y, 6.5, "f-state")
    s.text(654, 212, "each correct process decides", "small t-state", anchor="end")
    s.line(left - 10, base, 744, base, "s-time msgline", "time")
    s.text(gst, base + 18, "GST", "small t-time", anchor="middle")
    s.text(744, base + 18, "time", "small muted", anchor="end")
    s.text(left + 8, 212, "rounds can end without a decision", "small muted")
    s.legend([("dot:correct", "correct process"), ("dot:faulty", "faulty process"),
              ("diamond:state", "decision"), ("mark:time", "time marks")], 20, 276)
    return s.render()


DIAGRAMS = {
    "good_round": good_round,
    "lock_release": lock_release,
    "delivery": delivery,
    "delta_zero": delta_zero,
    "termination_timeline": termination_timeline,
}


# --------------------------------------------------------------------------
# The agreement document
# --------------------------------------------------------------------------

CLAIM_GRAPHS["agreement_claims"] = {
    "edges": [("A1", "A4"), ("A1", "A3"), ("A2", "A3"), ("A4", "A5"), ("A3", "A5"),
              ("A2", "A5"), ("A4", "A6"), ("A5", "A6")],
    "implied": set(),
}


def agreement_claims():
    return claim_figure("agreement_claims",
                        "The claims of the agreement proof. A3 uses A1 and A2. A4 uses A1. "
                        "A5 uses A2, A3, and A4. A6 uses A4 and A5, and it gives agreement.",
                        {"A1": ("evidence for", "precommits and locks"),
                         "A2": ("one vote in", "each round"),
                         "A3": ("prevotes after", "a lock"),
                         "A4": ("decisions and", "precommit quorums"),
                         "A5": ("prevote quorums after", "a precommit quorum"),
                         "A6": ("two precommit", "quorums agree")},
                        goal="A6")


def model_chain():
    s = Svg(720, 572, "The five models of the agreement proof. The voting model is at the top, "
                      "and the model with a clock is at the bottom. Each model refines "
                      "the model above it.")
    x, w, h = 40, 430, 66
    tops = [20, 132, 244, 356, 468]
    boxes = [
        ("Voting model", "sent messages, locks, and decisions",
         "all processes are correct; two voting quorums intersect"),
        ("Operational model", "adds the round, the step, and the valid value",
         "all processes are correct; no timers"),
        ("Byzantine model", "adds faulty processes and the proposer of each round",
         "two quorums share a correct process"),
        ("Model without a clock (model document)", "adds the received messages of each process",
         "and the delivery of messages"),
        ("Model with a clock (model document)", "adds the clock, the timers, and the send times",
         "the termination proof uses it"),
    ]
    for y, (title, first, second) in zip(tops, boxes):
        s.rect(x, y, w, h, "box s-fg", rx=6)
        s.text(x + 14, y + 22, title, "bold")
        s.text(x + 14, y + 41, first, "small")
        s.text(x + 14, y + 57, second, "small")
    labels = [("R1", "the map drops rounds, steps, and valid values"),
              ("R2", "the map drops faulty processes and their votes"),
              ("R3", "the map drops the received messages"),
              ("R4", "the map drops the clock, the timers, and the send times")]
    for k, (claim, text) in enumerate(labels):
        low, high = tops[k + 1], tops[k] + h
        s.line(100, low - 1, 100, high + 3, "msgline s-fg", "fg")
        s.text(114, (low + high) // 2 + 4, ts(claim, "bold") + ts("   " + text), "small", raw=True)
    mid_top, mid_bottom = tops[0] + h // 2, tops[4] + h // 2
    s.line(470, mid_top, 512, mid_top, "msgline s-state")
    s.line(470, mid_bottom, 512, mid_bottom, "msgline s-state")
    s.line(512, mid_top, 512, mid_bottom - 2, "msgline s-state", "state")
    s.text(528, mid_top - 4, "A1, A2, A3, A4, A5, A6:", "small bold t-state")
    s.text(528, mid_top + 12, "agreement in the voting model", "small")
    s.text(528, 280, "each map keeps", "small")
    s.text(528, 296, "the decisions", "small")
    s.text(528, mid_bottom - 4, "agreement in the model", "small bold t-state")
    s.text(528, mid_bottom + 12, "with a clock", "small bold t-state")
    s.legend([("arrow:fg", "the lower model refines the upper model"),
              ("arrow:state", "agreement holds in each model")], 20, 562)
    return s.render()


def refinement_map():
    s = Svg(720, 232, "One execution of a model L, below, and its image under the map φ, above. "
                      "Each step of L gives a step of U. The step from state 2 to state 3 "
                      "changes only dropped variables, so its image is no change.")
    xs, top, low = [170, 290, 410, 530, 650], 58, 168
    s.text(16, top + 4, "execution of U", "small bold")
    s.text(16, low + 4, "execution of L", "small bold")
    for k, x in enumerate(xs):
        sub = "₀₁₂₃₄"[k]
        s.line(x, low - 9, x, top + 10, "msgline s-fg dash", "fg")
        s.text(x + 6, (top + low) / 2 + 4, "φ", "small muted")
        s.circle(x, top, 6, "f-fg")
        s.circle(x, low, 6, "f-fg")
        s.text(x, top - 14, f"φ(σ{sub})", "small", anchor="middle")
        s.text(x, low + 24, f"σ{sub}", "small", anchor="middle")
    for k in range(4):
        x1, x2 = xs[k] + 8, xs[k + 1] - 9
        s.line(x1, low, x2, low, "msgline s-fg", "fg")
        if k == 2:
            s.line(x1, top - 2, x2 + 1, top - 2, "msgline s-fg")
            s.line(x1, top + 2, x2 + 1, top + 2, "msgline s-fg")
            s.text((x1 + x2) / 2, top + 18, "no change", "small muted", anchor="middle")
        else:
            s.line(x1, top, x2, top, "msgline s-fg", "fg")
    s.text(xs[0], low + 42, "initial", "small muted", anchor="middle")
    s.text(xs[0], top - 30, "initial", "small muted", anchor="middle")
    s.legend([("arrow:fg", "a step"), ("dash:fg", "the map φ")], 20, 226)
    return s.render()


def quorum_overlap():
    s = Svg(720, 268, "Two prevote quorums in one round, with four processes and "
                      "voting quorums of three. The processes p2 and p3 are in both quorums.")
    s.ellipse(292, 126, 172, 84, "qfill-pv")
    s.ellipse(428, 126, 172, 84, "qfill-pv dash")
    s.text(196, 28, "prevotes for v in round r", "small bold t-pv", anchor="middle")
    s.text(524, 28, "prevotes for u in round r", "small bold t-pv", anchor="middle")
    for x, y, name in ((190, 126, "p₁"), (360, 94, "p₂"), (360, 146, "p₃"), (530, 126, "p₄")):
        s.circle(x, y, 7, "f-correct")
        s.text(x, y - 13, name, "small bold t-correct", anchor="middle")
    s.text(360, 178, "in both quorums", "small muted", anchor="middle")
    s.text(360, 236, "p₂ and p₃ each send at most one prevote in round r. Thus v = u.",
           "small", anchor="middle")
    s.legend([("dot:correct", "process"), ("dash:pv", "set of processes that sent the same prevote")], 20, 262)
    return s.render()


def lock_rule():
    s = Svg(720, 344, "Prevotes after a lock. A process p precommits v in round r and prevotes u in a "
                      "later round s. A prevote quorum for u exists in a round from r to s minus 1.")
    xr, xl, xv, xs, end = 170, 330, 450, 610, 700
    rows = [(84, "p"), (164, "case 5.3"), (244, "case 6")]
    s.rect(xr - 8, 30, xs - xr - 6, 240, "tint-pv")
    s.text(xr - 2, 46, "rounds r to s − 1: a prevote quorum for u is in this range", "small t-pv")
    for y, name in rows:
        s.line(110, y, end, y, "lane")
        s.text(100, y + 4, name, "small bold" + (" t-correct" if name == "p" else " muted"), anchor="end")
    s.circle(xr, 84, 5.5, "f-pc")
    s.square(xr + 16, 84, 5, "f-lock")
    s.text(xr - 2, 70, "precommit v, lock (v, r)", "small t-pc")
    s.circle(xs, 84, 5.5, "f-pv")
    s.text(xs, 70, "prevote u", "small t-pv", anchor="middle")
    s.square(xl, 164, 5.5, "f-lock")
    s.text(xl, 150, "lock (u, ℓ), with r < ℓ < s", "small t-lock", anchor="middle")
    s.text(xl, 186, "A1: prevote quorum for u in round ℓ", "small t-pv", anchor="middle")
    s.circle(xs, 244, 5, "f-prop")
    s.line(xs - 8, 244, xv + 9, 244, "msgline s-prop", "prop")
    s.text((xv + xs) // 2, 236, "the rule uses a round vr", "small t-prop", anchor="middle")
    s.circle(xv, 244, 5, "f-pv")
    s.text(xv, 264, ts("prevote quorum for u in round vr ≥ ")
           + '<tspan class="t-lock">lockedRound<tspan baseline-shift="sub" font-size="8">p</tspan></tspan>',
           "small t-pv", anchor="middle", raw=True)
    axis = 300
    s.line(110, axis, end, axis, "s-time msgline", "time")
    for x, label in ((xr, "r"), (xl, "ℓ"), (xv, "vr"), (xs, "s")):
        s.line(x, axis - 5, x, axis + 5, "s-time msgline")
        s.text(x, axis + 19, label, "small t-time", anchor="middle")
    s.text(end, axis - 9, "round", "small muted", anchor="end")
    s.legend([("dot:pc", "precommit"), ("dot:pv", "prevote or prevote quorum"),
              ("square:lock", "lock")], 20, 338)
    return s.render()


def descent_step():
    s = Svg(720, 322, "The step of the induction in A5. A precommit quorum for v in round r and a "
                      "prevote quorum for u in round s share a process c.")
    xr, xv, xs, axis = 140, 380, 610, 262
    s.rect(xr - 64, 50, 128, 150, "qfill-pc", rx=12)
    s.text(xr, 38, "precommit quorum for v", "small bold t-pc", anchor="middle")
    s.rect(xs - 64, 50, 128, 150, "qfill-pv", rx=12)
    s.text(xs, 38, "prevote quorum for u", "small bold t-pv", anchor="middle")
    for y in (80, 120):
        s.circle(xr, y, 6.5, "f-correct")
        s.circle(xs, y, 6.5, "f-correct")
    ye = 168
    for x, dx, anchor in ((xr, 14, "start"), (xs, -14, "end")):
        s.circle(x, ye, 7.5, "f-correct")
        s.text(x + dx, ye + 5, "c", "bold t-correct", anchor=anchor)
    s.line(xr + 34, ye, xs - 34, ye, "msgline s-correct dash")
    s.text((xr + xs) // 2, ye + 20, "the same process c: precommit v in r, prevote u in s",
           "small t-correct", anchor="middle")
    s.rect(xv - 70, 62, 140, 62, "qfill-pv dash", rx=12)
    s.text(xv, 88, "prevote quorum for u", "small t-pv", anchor="middle")
    s.text(xv, 106, "in round vr", "small t-pv", anchor="middle")
    s.line(xs - 66, 93, xv + 74, 93, "msgline s-fg", "fg")
    s.text((xv + xs) // 2 + 6, 84, "A3", "small bold", anchor="middle")
    s.text(xv, 144, "the claim for vr gives u = v", "small bold t-state", anchor="middle")
    s.line(40, axis, 700, axis, "s-time msgline", "time")
    for x, label in ((xr, "r"), (xv, "vr, with r ≤ vr < s"), (xs, "s")):
        s.line(x, axis - 5, x, axis + 5, "s-time msgline")
        s.text(x, axis + 19, label, "small t-time", anchor="middle")
    s.text(700, axis - 9, "round", "small muted", anchor="end")
    s.legend([("square:pc", "precommit quorum"), ("square:pv", "prevote quorum"), ("dot:correct", "process")],
             20, 314)
    return s.render()


def byz_map():
    s = Svg(720, 384, "The map of R2 for one round. The map drops the two prevotes of the faulty "
                      "process p4 and keeps its two proposals without the sender.")
    xl, xr, arrow_from, arrow_to = 24, 404, 318, 392
    s.text(xl, 28, "Byzantine model: messages of round r", "bold")
    s.text(xr, 28, "image in the operational model", "bold")
    rows = [
        ("p₄", "t-faulty", [("⟨PROPOSAL, r, v, −1⟩", "")],
         None, [("⟨PROPOSAL, r, v, −1⟩", ""), (", no sender", "muted")]),
        ("p₄", "t-faulty", [("⟨PROPOSAL, r, u, −1⟩", "")],
         None, [("⟨PROPOSAL, r, u, −1⟩", ""), (", no sender", "muted")]),
        ("p₁", "t-correct", [("⟨PREVOTE, r, v⟩", "")], "p₁", [("⟨PREVOTE, r, v⟩", "")]),
        ("p₂", "t-correct", [("⟨PREVOTE, r, v⟩", "")], "p₂", [("⟨PREVOTE, r, v⟩", "")]),
        ("p₃", "t-correct", [("⟨PREVOTE, r, u⟩", "")], "p₃", [("⟨PREVOTE, r, u⟩", "")]),
        ("p₄", "t-faulty", [("⟨PREVOTE, r, v⟩", ""), (" and ", "muted"), ("⟨PREVOTE, r, u⟩", "")],
         None, [("dropped", "muted")]),
    ]
    for k, (name, cls, left, rname, right) in enumerate(rows):
        y = 66 + 32 * k
        s.text(xl, y, name, f"bold {cls}")
        s.text(xl + 34, y, rich(left), raw=True)
        s.line(arrow_from, y - 4, arrow_to, y - 4, "msgline s-fg", "fg")
        if rname:
            s.text(xr, y, rname, "bold t-correct")
        s.text(xr + (34 if rname else 0), y, rich(right), raw=True)
    s.line(xl, 254, 700, 254, "grid")
    s.text(xl, 282, ts("{p₁, p₂, p₄}", "bold") + ts(": a quorum, 3 prevotes for v", "t-pv"), raw=True)
    s.text(xr, 282, ts("{p₁, p₂}", "bold") + ts(": a quorum of the image", "t-pv"), raw=True)
    s.line(arrow_from, 278, arrow_to, 278, "msgline s-fg", "fg")
    s.text(xl, 312, ts("{p₃, p₄}", "bold") + ts(": 2 prevotes for u, no quorum", "muted"), raw=True)
    s.text(xr, 312, ts("{p₃}", "bold") + ts(": no quorum", "muted"), raw=True)
    s.line(arrow_from, 308, arrow_to, 308, "msgline s-fg", "fg")
    s.legend([("dot:correct", "correct process"), ("dot:faulty", "faulty process")], 20, 368)
    return s.render()


DIAGRAMS.update({
    "agreement_claims": agreement_claims,
    "model_chain": model_chain,
    "refinement_map": refinement_map,
    "quorum_overlap": quorum_overlap,
    "lock_rule": lock_rule,
    "descent_step": descent_step,
    "byz_map": byz_map,
})


# --------------------------------------------------------------------------
# The termination document
# --------------------------------------------------------------------------

def enter(s, x, y, label="", dy=-16):
    """An entry into a round: a bar across the lane."""
    s.rect(x - 1.5, y - 11, 3, 22, "f-time")
    if label:
        s.text(x, y + dy, label, "small t-time", anchor="middle")


CLAIM_GRAPHS["termination_claims"] = {
    "edges": [("T4", "T5"), ("T5", "T6"), ("T3", "T7"), ("T3", "T8"), ("T6", "T8"), ("T7", "T8")],
    "implied": {"T1", "T2"},
}


def termination_claims():
    return claim_figure("termination_claims",
                        "The claims of the termination proof. T1 and T2 are basic facts, and many claims "
                        "use them. T5 uses T4, T6 uses T5, and T7 uses T3. T8 uses T3, T6, and T7. "
                        "The theorem uses T8 and T9.",
                        {"T1": ("time and the rounds", "continue", "A"),
                         "T2": ("long timeouts", "", "B"),
                         "T3": ("Lemma 5, repaired", "", "B"),
                         "T4": ("Lemma 6, repaired", "", "C"),
                         "T9": ("all correct", "processes decide", "E"),
                         "T5": ("a dominator", "", "C"),
                         "T7": ("lock retry", "", "D"),
                         "T6": ("good rounds", "recur", "C"),
                         "T8": ("a first decision", "", "D")})


def t1_progress():
    s = Svg(720, 286, "If no correct process decides, the highest round of a correct process "
                      "passes each bound b, after GST.")
    left, right, base = 92, 690, 196
    s.line(left, base, right, base, "s-time msgline", "time")
    s.line(left, base, left, 30, "s-time msgline", "time")
    s.text(right, base + 20, "time", "small muted", anchor="end")
    s.text(left + 8, 36, "highest round of a correct process", "small muted")
    gst = 240
    s.line(gst, 44, gst, base, "s-time dash")
    s.text(gst, base + 20, "GST", "small t-time", anchor="middle")
    s.line(left, 100, right, 100, "s-time dash")
    s.text(left - 8, 104, "b", "small t-time bold", anchor="end")
    steps = [(left, 186), (150, 174), (205, 162), (290, 148), (350, 134), (420, 118),
             (480, 96), (560, 76), (630, 58)]
    d = f"M{steps[0][0]},{steps[0][1]}"
    for (_, y), (nx, ny) in zip(steps, steps[1:]):
        d += f" L{nx},{y} L{nx},{ny}"
    d += f" L{right - 10},{steps[-1][1]}"
    s.path(d, "msgline s-correct")
    s.circle(480, 96, 5.5, "f-correct")
    s.text(488, 118, "a round above b, after GST", "small t-correct")
    s.text(left, 244, "If no correct process decides, this happens for each bound b.", "small")
    s.text(left, 260, "The proof moves a round of a correct process above b + GST. Each round", "small")
    s.text(left, 276, "is at or below the current time, so then the time is after GST.", "small")
    return s.render()


def late_entry():
    s = Svg(720, 330, "The first entry and the late entry on a timeline, in two executions. In execution 1, "
                      "q enters round r first, before GST plus timeoutPrecommit of r minus 1. Its entry is "
                      "not late, and p enters later. In execution 2, p enters round r first, after this time, "
                      "so its entry is both first and late.")
    xg, xgt = 160, 470
    for y in (54, 164):  # the times before GST + timeoutPrecommit(r - 1), in each execution
        s.rect(70, y, xgt - 70, 72, "band")
    for x in (xg, xgt):  # a gap for the title of execution 2
        s.line(x, 54, x, 140, "s-time dash")
        s.line(x, 162, x, 282, "s-time dash")
    s.text(70, 46, "Execution 1: no entry is both first and late", "small muted")
    s.text(70, 156, "Execution 2: the entry of p is both first and late", "small muted")
    lanes(s, [(76, "q", "correct"), (110, "p", "correct"), (186, "q", "correct"), (220, "p", "correct")], 70, 700, 58)
    enter(s, 320, 76)
    s.text(314, 64, "q: first, not late", "small t-time", anchor="end")
    enter(s, 610, 110)
    s.text(604, 98, "p: late, not first", "small t-time", anchor="end")
    enter(s, 660, 186)
    s.text(654, 174, "q: late, not first", "small t-time", anchor="end")
    enter(s, 520, 220)
    s.text(528, 208, "p: first and late", "small bold t-time")
    s.text(xgt - 6, 252, "not a late entry", "small muted", anchor="end")
    s.text(xgt + 6, 252, "late entry", "small muted")
    # A dimension line, not a timer: arrows at both ends.
    s.add(f'<line x1="{xg + 1}" y1="276" x2="{xgt - 1}" y2="276" class="msgline s-time" '
          'marker-start="url(#ah-time)" marker-end="url(#ah-time)"/>')
    s.text((xg + xgt) / 2, 270, "duration timeoutPrecommit(r − 1)", "small t-time", anchor="middle")
    axis(s, 70, 700, 304, [(xg, "GST"), (xgt, "GST + timeoutPrecommit(r − 1)")])
    return s.render()


def good_round_clauses():
    s = Svg(720, 412, "A good round for p and round r, at the entry of p. Clause 1: p enters round r first, "
                      "after GST plus the precommit timeout of round r minus 1. Clause 2: the proposer q is correct. "
                      "Clause 3: each lock round of a correct process is at or below the valid round of q. "
                      "Clause 4: each timeout of round r is longer than 2 Delta.")
    end = 700
    # clause (1) on the clock
    s.text(16, 22, "(1) On the clock", "small bold")
    xg, xl, xe = 200, 380, 480
    s.rect(xg, 34, xl - xg, 98, "tint-time")
    s.text((xg + xl) / 2, 50, "an entry here is not late", "small t-time", anchor="middle")
    for y, name in ((76, "p"), (112, "other c")):
        s.line(110, y, end, y, "lane")
        s.text(100, y + 4, name, "small bold t-correct", anchor="end")
    enter(s, xe, 76)
    s.text(xe + 10, 72, "p enters round r: a first entry", "small t-time")
    s.text(xe + 10, 104, "in round r − 1 or lower", "small muted")
    axis(s, 110, end, 148, [(xg, "GST"), (xl, "GST + timeoutPrecommit(r − 1)"), (xe, "")])
    s.line(xe, 87, xe, 148, "s-time dash")
    s.text(xe + 6, 140, "now", "small t-time")
    # clauses (2) and (3) on the rounds, in the state at the entry
    s.text(16, 196, "(2) and (3) On the rounds, at the entry", "small bold")
    xv, xr = 470, 620
    s.rect(110, 206, xv - 110, 64, "tint-time")
    s.text(120, 222, "lock rounds of the correct processes", "small t-lock")
    for x in (180, 300, 410):
        s.square(x, 248, 5, "f-lock")
    s.line(xv, 206, xv, 286, "s-valid msgline dash")
    s.text(xv + 6, 222, "validRound of q, the proposer of round r", "small t-valid")
    s.text(xv + 6, 238, "q is correct", "small t-correct")
    s.line(110, 286, end, 286, "s-time msgline", "time")
    for x, label, cls in ((xv, "validRound_q", "t-valid"), (xr, "r", "t-time")):
        s.line(x, 281, x, 291, "s-time msgline")
        s.text(x, 305, label, f"small {cls}", anchor="middle")
    s.text(end, 277, "round", "small muted", anchor="end")
    # clause (4): the timeouts of round r
    s.text(16, 334, "(4) The timeouts of round r", "small bold")
    x0, two = 130, 90
    timer(s, x0, x0 + two, 362, "2Δ")
    for k, name in enumerate(("propose", "prevote", "precommit")):
        x = 300 + 135 * k
        timer(s, x, x + two + 30, 362, name)
    s.text(300, 384, "each timeout of round r is longer than 2Δ", "small muted")
    s.legend([("bar:time", "entry into a round"), ("square:lock", "lock round"), ("timer", "timer")], 20, 408)
    return s.render()


def late_spread():
    s = Svg(720, 250, "The late entry gives an entry spread of at most Delta. The precommit quorum "
                      "of round r minus 1 is sent by T, which is after GST.")
    rows = [(76, "p", "correct"), (150, "c", "correct")]
    lanes(s, rows, 70, 700, 58)
    xg, xt, xtd, xe, xed = 128, 200, 290, 470, 560
    s.circle(xt, 76, 6, "f-pc")
    s.text(xt, 56, "precommits of round r − 1 from a quorum, sent by T", "small t-pc", anchor="start")
    s.line(xt + 4, 82, xtd - 3, 146, "msgline s-pc", "pc")
    s.text(xtd + 6, 128, "they reach c by T + Δ", "small t-pc")
    timer(s, xt, xe, 100, "precommit timer: timeoutPrecommit(r − 1)")
    timer(s, xtd, xed, 174, "precommit timer: timeoutPrecommit(r − 1)")
    enter(s, xe, 76, "")
    s.text(xe + 8, 66, "p enters round r at e", "small t-time")
    enter(s, xed, 150, "")
    s.text(xed + 8, 140, "c enters by e + Δ", "small t-time")
    axis(s, 70, 700, 210, [(xg, "GST"), (xt, "T"), (xtd, "T + Δ"), (xe, "e"), (xed, "e + Δ")])
    s.text(xg, 244, "GST ≤ T, by the late entry", "small muted", anchor="start")
    s.legend([("dot:pc", "precommits"), ("timer", "timer"), ("bar:time", "entry into round r")], 380, 244)
    return s.render()


def es_run():
    s = Svg(760, 352, "The entry-spread run. p1 and p3 enter round 1 at time 7. The proposer p2 "
                      "receives the messages of round 0 only at time 7. It enters round 1 at time 12, "
                      "after the propose timers of p1 and p3 expire. All correct processes precommit nil.")

    def x(t):
        return 104 + 44 * t
    rows = [(84, "p₁", "correct"), (144, "p₂", "correct"), (204, "p₃", "correct"), (264, "p₄", "faulty", True)]
    s.rect(x(0) - 12, 40, x(6) - x(0) + 12, 248, "band")
    s.text(x(0) - 6, 282, "before GST", "small muted")
    s.text(x(6) + 6, 282, "after GST", "small muted")
    for t, label in ((6, "GST"), (8, "GST + Δ")):
        s.line(x(t), 40, x(t), 288, "s-time dash")
        s.text(x(t), 34, label, "small t-time", anchor="middle")
    lanes(s, rows, x(0) - 12, 736, 80)
    # 1: round 0 ends for p1, p3, and p4 at time 1
    for y, *_ in rows:
        dot(s, x(1) - 7, y, "pv")
    for y in (84, 204, 264):
        dot(s, x(1) + 7, y, "pc")
    badge(s, x(1), 112 - 2, 1)
    timer(s, x(1) + 7, x(7), 62, "precommit timer: 6")
    # 2: the messages of round 0 wait for p2
    s.line(x(1) + 10, 198, x(7) - 4, 150, "msgline s-pc late", "pc")
    badge(s, x(4), 170, 2)
    # 3: p1 and p3 enter round 1 at time 7
    enter(s, x(7), 84)
    enter(s, x(7), 204)
    s.text(x(7) + 6, 228, "round 1", "small t-time")
    badge(s, x(7) - 16, 112 - 2, 3)
    timer(s, x(7), x(12), 62, "propose timer: 5")
    # 4: p2 precommits nil in round 0 at time 7
    dot(s, x(7) + 10, 144, "pc", "nil", dy=20)
    badge(s, x(7) + 30, 144, 4)
    # 5: time 12, p1 and p3 prevote and precommit nil in round 1
    for y in (84, 204):
        dot(s, x(12) - 8, y, "pv")
        dot(s, x(12) + 6, y, "pc")
    dot(s, x(12) - 8, 264, "pv")
    badge(s, x(12) - 2, 112 - 2, 5)
    # 6: p2 skips to round 1 and proposes, prevotes, precommits nil
    enter(s, x(12) - 14, 144)
    dot(s, x(12) - 2, 144, "prop")
    dot(s, x(12) + 10, 144, "pv")
    dot(s, x(12) + 22, 144, "pc", "nil", dy=20)
    badge(s, x(12) + 44, 144, 6)
    axis(s, x(0) - 12, 740, 308, [(x(t), str(t)) for t in range(14)])
    s.legend([("dot:prop", "proposal"), ("dot:pv", "prevote"), ("dot:pc", "precommit"),
              ("bar:time", "entry into round 1"), ("timer", "timer"), ("badge", "event of the text")], 20, 346)
    return s.render()


def st_run():
    s = Svg(720, 344, "The short-timeout run. p1 proposes a at time 0. The proposal reaches p2 and p3 "
                      "at time 3, but their propose timers expire at time 3 first, so they prevote nil.")

    def x(t):
        return 150 + 120 * t
    rows = [(70, "p₁", "correct"), (130, "p₂", "correct"), (190, "p₃", "correct"), (250, "p₄", "faulty", True)]
    lanes(s, rows, x(0) - 30, 690, 96)
    dot(s, x(0) - 8, 70, "prop", "a")
    dot(s, x(0) + 8, 70, "pv", "a")
    badge(s, x(0), 96, 1)
    for y in (130, 190):
        s.line(x(0) - 4, 74, x(3) + 18, y - 4, "msgline s-prop late", "prop")
    s.text(x(1) + 70, 82, "the proposal takes 3 time units", "small t-prop")
    badge(s, x(2), 112, 2)
    for y in (130, 190):
        dot(s, x(3) - 6, y, "pv", "nil", dy=20)
    timer(s, x(0), x(3) - 6, 222, "propose timer of p₂ and p₃: 3")
    badge(s, x(3) - 30, 160, 3)
    badge(s, 30, 311, 4)
    s.text(46, 315, "Prevotes for a: only p₁, and at most p₄. Round 0 has no prevote quorum for a.", "small")
    s.line(x(4), 44, x(4), 262, "s-time dash")
    s.text(x(4) - 6, 40, "the run ends", "small muted", anchor="end")
    axis(s, x(0) - 30, 700, 270, [(x(t), str(t)) for t in range(5)])
    s.legend([("dot:prop", "proposal"), ("dot:pv", "prevote"), ("timer", "timer"),
              ("badge", "event of the text")], 20, 340)
    return s.render()


def blocking_lock():
    s = Svg(720, 352, "A blocking lock for p and round r. The proposal of round r has the value v and "
                      "the valid round vr. A correct process c precommits another value w in a round "
                      "between vr and r. It sends this precommit at or after the entry of p into round r.")
    xvr, xl, xr, end = 230, 400, 580, 700
    # part 1: the rounds
    s.text(16, 22, "On the rounds", "small bold")
    s.rect(xvr + 12, 34, xr - xvr - 24, 106, "tint-time")
    s.text((xvr + xr) / 2, 50, "vr < ℓ < r", "small t-time", anchor="middle")
    for y, name in ((76, "proposer(r)"), (116, "c")):
        s.line(110, y, end, y, "lane")
        s.text(100, y + 4, name, "small bold t-correct" if name == "c" else "small bold", anchor="end")
    s.circle(xr, 76, 5, "f-prop")
    # Not a message: the proposal names an earlier round as its valid round.
    s.line(xr - 8, 76, xvr, 76, "msgline s-prop dash")
    s.line(xvr, 70, xvr, 82, "msgline s-prop")
    s.text(xr + 10, 72, "proposal of v", "small t-prop")
    s.text(xr + 10, 88, "in round r", "small t-prop")
    s.text(xvr - 8, 72, "its valid round vr", "small t-prop", anchor="end")
    s.circle(xl, 116, 5.5, "f-pc")
    s.square(xl + 16, 116, 5, "f-lock")
    s.text(xl, 134, "precommit w ≠ v, lock (w, ℓ)", "small t-pc", anchor="middle")
    s.line(110, 160, end, 160, "s-time msgline", "time")
    for x, label in ((xvr, "vr"), (xl, "ℓ"), (xr, "r")):
        s.line(x, 155, x, 165, "s-time msgline")
        s.text(x, 179, label, "small t-time", anchor="middle")
    s.text(end, 151, "round", "small muted", anchor="end")
    # part 2: the time
    xe, xs = 300, 470
    s.text(16, 206, "On the clock", "small bold")
    for y, name in ((236, "p"), (276, "c")):
        s.line(110, y, end, y, "lane")
        s.text(100, y + 4, name, "small bold t-correct", anchor="end")
    enter(s, xe, 236, "p enters round r")
    s.line(xe, 247, xe, 300, "s-time dash")
    s.circle(xs, 276, 5.5, "f-pc")
    s.text(xs, 264, "c sends its precommit of round ℓ", "small t-pc", anchor="middle")
    s.text(xe + 6, 292, "at or after the entry", "small muted")
    axis(s, 110, end, 310, [(xe, "entry_p(r)"), (xs, "")])
    s.legend([("dot:prop", "proposal"), ("dot:pc", "precommit"), ("square:lock", "lock"),
              ("bar:time", "entry into a round")], 20, 346)
    return s.render()


def t3_stages():
    s = Svg(760, 268, "The stages of case 4 of the proof of T3, from the entry time e of p. Each stage "
                      "is true, or an early outcome is true.")
    ticks = [(90, "e"), (250, "e + Δ"), (410, "e + 2Δ"), (570, "e + 3Δ")]
    s.rect(170, 26, 160, 178, "band")
    s.rect(490, 26, 160, 178, "band")
    stages = [
        (250, ["each correct process", "is in round r or above;", "the proposal of round r", "is sent"]),
        (410, ["no correct process is in", "the *propose* step of round r;", "each correct process", "prevoted v"]),
        (570, ["after this time, each", "correct process", "precommitted v"]),
        (700, ["then a correct", "process decides"]),
    ]
    for xc, lines in stages:
        for k, line in enumerate(lines):
            s.text(xc, 112 + 16 * k, math_words(line), "small", anchor="middle", raw=True)
        s.line(xc, 186, xc, 204, "s-time dash")
    s.text(90, 48, "p enters round r: a good round", "small t-correct bold")
    axis(s, 60, 744, 216, ticks)
    s.text(60, 256, "Early outcome: a correct process decided, a blocking lock exists, "
                    "or a precommit quorum for v exists in round r.", "small muted")
    return s.render()


def ls_run():
    s = Svg(760, 348, "The lock-shift run. Round 1 is a good round for p1 at time 3. At the same "
                      "time, a late prevote of the faulty p4 completes a prevote quorum for a in round 0. "
                      "p3 locks a, and it then prevotes nil in round 1.")
    xs = {0: 130, 1: 230, 2: 330}
    steps = [430, 498, 566, 634]
    rows = [(80, "p₁", "correct"), (140, "p₂", "correct"), (200, "p₃", "correct"), (260, "p₄", "faulty", True)]
    lanes(s, rows, 100, 736, 86)
    s.rect(steps[0] - 18, 30, steps[3] - steps[0] + 56, 250, "tint-time")
    s.text(steps[0] - 12, 46, "time 3: the steps in this order", "small muted")
    # 1: round 0 proposal of p1
    dot(s, xs[0] - 8, 80, "prop", "a")
    dot(s, xs[0] + 8, 80, "pv", "a")
    badge(s, xs[0], 108, 1)
    # 2: time 1
    dot(s, xs[1], 200, "pv", "a")
    dot(s, xs[1], 140, "pv", "nil")
    dot(s, xs[1], 260, "pv", "b")
    badge(s, xs[1] - 22, 170, 2)
    # 3: time 2
    for y in (80, 140, 260):
        dot(s, xs[2], y, "pc", "nil" if y != 260 else "")
    badge(s, xs[2] + 22, 110, 3)
    # 4: p1 enters round 1, a good round
    enter(s, steps[0], 80, "round 1")
    badge(s, steps[0], 110, 4)
    # 5: p1 proposes b and prevotes b
    dot(s, steps[1] - 8, 80, "prop", "b")
    dot(s, steps[1] + 8, 80, "pv", "b")
    badge(s, steps[1], 110, 5)
    # 6: the late prevote of p4 for a in round 0; p3 locks a and precommits a
    dot(s, steps[2] - 14, 260, "pv", "a, round 0", dy=20)
    s.line(steps[2] - 12, 254, steps[2] - 2, 208, "msgline s-pv", "pv")
    s.square(steps[2] + 2, 200, 5, "f-lock")
    dot(s, steps[2] + 16, 200, "pc", "a")
    s.text(steps[2] + 8, 228, "lock (a, 0)", "small t-lock")
    badge(s, steps[2] + 2, 170, 6)
    # 7: p3 enters round 1 and prevotes nil
    enter(s, steps[3], 200)
    dot(s, steps[3] + 14, 200, "pv", "nil")
    badge(s, steps[3] + 6, 170, 7)
    axis(s, 100, 740, 300, [(xs[0], "0"), (xs[1], "1"), (xs[2], "2"), (steps[0], "3")])
    s.legend([("dot:prop", "proposal"), ("dot:pv", "prevote"), ("dot:pc", "precommit"), ("square:lock", "lock"),
              ("bar:time", "entry into round 1"), ("badge", "event of the text")], 20, 342)
    return s.render()


def t4_catchup():
    s = Svg(720, 236, "A high lock reaches each correct process. Process p precommits w in round s "
                      "at time t. By time t plus Delta, each correct process c has a valid round at or "
                      "above s.")
    rows = [(76, "p", "correct"), (150, "c", "correct")]
    lanes(s, rows, 70, 700, 58)
    xt, xd = 200, 430
    s.square(xt - 8, 76, 5, "f-lock")
    dot(s, xt + 8, 76, "pc")
    s.text(xt, 58, "p locks w and precommits w in round s", "small t-pc", anchor="middle")
    s.line(xt + 4, 82, xd - 4, 146, "msgline s-pv", "pv")
    s.text(290, 126, "the proposal and the prevote", "small t-pv", anchor="end")
    s.text(290, 140, "quorum of round s", "small t-pv", anchor="end")
    dot(s, xd, 150, "pv")
    s.text(xd + 10, 140, "c has a valid round at or above s, or c has decided", "small t-pv")
    s.rect(xt, 160, xd - xt, 14, "tint-time")
    s.text((xt + xd) / 2, 188, "no correct process is above round s until this time", "small muted", anchor="middle")
    axis(s, 70, 700, 206, [(xt, "t"), (xd, "t + Δ")])
    s.text(700, 34, "The lock is high: s > 2Δ + GST, so round s starts after GST.", "small muted", anchor="end")
    return s.render()


def fr_run():
    s = Svg(760, 348, "The frontier run. p2 enters round 1 at time 7. At the same time, p1 receives "
                      "the late prevotes of p4 and locks a in round 0, after GST. p2 cannot update its "
                      "valid value for round 0.")

    def x(t):
        return 120 + 52 * t
    steps = [x(7), x(7) + 64, x(7) + 128]
    rows = [(84, "p₁", "correct"), (144, "p₂", "correct"), (204, "p₃", "correct"), (264, "p₄", "faulty", True)]
    s.rect(x(0) - 12, 40, x(6) - x(0) + 12, 248, "band")
    s.text(x(0) - 6, 282, "before GST", "small muted")
    s.line(x(6), 40, x(6), 288, "s-time dash")
    s.text(x(6), 34, "GST", "small t-time", anchor="middle")
    s.rect(steps[0] - 16, 40, steps[2] - steps[0] + 48, 248, "tint-time")
    s.text(steps[0] - 10, 56, "time 7: the steps in this order", "small muted")
    lanes(s, rows, x(0) - 12, 736, 86)
    # 1: time 0
    dot(s, x(0) - 6, 84, "prop", "a")
    dot(s, x(0) + 8, 84, "pv", "a")
    dot(s, x(0) + 8, 204, "pv", "a")
    badge(s, x(0), 112, 1)
    # 2: time 1, p2 prevotes nil
    dot(s, x(1), 144, "pv", "nil")
    badge(s, x(1), 116, 2)
    # 3: time 2, p2 and p3 precommit nil, p4 too
    for y in (144, 204, 264):
        dot(s, x(2), y, "pc", "nil" if y != 264 else "")
    badge(s, x(2), 232, 3)
    timer(s, x(2), x(7), 172, "precommit timer of p₂: 5")
    # 4: p2 enters round 1
    enter(s, steps[0], 144, "round 1")
    badge(s, steps[0], 104, 4)
    # 5: p4 prevotes a and b in round 0; p1 receives the round-0 messages
    dot(s, steps[1] - 7, 264, "pv")
    dot(s, steps[1] + 7, 264, "pv")
    s.text(steps[1], 288, "a and b", "small t-pv", anchor="middle")
    s.line(steps[1], 258, steps[1], 92, "msgline s-pv", "pv")
    badge(s, steps[1] + 16, 176, 5)
    # 6: p1 locks a in round 0 and precommits a
    s.square(steps[2] - 7, 84, 5, "f-lock")
    dot(s, steps[2] + 8, 84, "pc", "a")
    s.text(steps[2], 112, "lock (a, 0)", "small t-lock", anchor="middle")
    badge(s, steps[2] + 30, 84, 6)
    axis(s, x(0) - 12, 740, 308, [(x(t), str(t)) for t in range(8)])
    s.legend([("dot:prop", "proposal"), ("dot:pv", "prevote"), ("dot:pc", "precommit"), ("square:lock", "lock"),
              ("bar:time", "entry into round 1"), ("badge", "event of the text")], 20, 342)
    return s.render()


def dominator():
    s = Svg(720, 352, "A dominator d after GST. At each fresh entry into a round r, the locks of the correct "
                      "processes are below r. They are also at or below the valid round of d. An entry with a lock at or above "
                      "its round is not fresh, and the definition says nothing about it.")
    x0, end, base = 110, 700, 280

    def y(round_):
        return base - 24 * round_
    s.line(x0, base, end, base, "s-time msgline", "time")
    s.text(end, base - 9, "time", "small muted", anchor="end")
    s.line(x0, base, x0, 40, "s-time msgline", "time")
    s.text(x0 - 8, 48, "round", "small muted", anchor="end")
    for k in (2, 4, 6, 8):
        s.text(x0 - 8, y(k) + 4, str(k), "small t-time", anchor="end")
    xg = 160
    s.line(xg, base - 5, xg, base + 5, "s-time msgline")
    s.text(xg, base + 19, "GST", "small t-time", anchor="middle")
    # the valid round of d, a step line
    steps = [(xg, 330, 2), (330, 500, 4), (500, end - 10, 6)]
    for a, b, k in steps:
        s.line(a, y(k), b, y(k), "s-valid msgline dash")
    for (a, b, k), (_, _, k2) in zip(steps, steps[1:]):
        s.line(b, y(k), b, y(k2), "s-valid msgline dash")
    s.text(end - 10, y(6) - 8, "validRound_d", "small t-valid", anchor="end")
    # fresh entries and one entry that is not fresh
    entries = [(260, 3, [1, 2], True), (420, 5, [3, 5], False), (600, 8, [4, 6], True)]
    for x, r, locks, fresh in entries:
        s.rect(x - 1.5, y(r) - 11, 3, 22, "f-time")
        for k in locks:
            s.square(x, y(k), 5, "f-lock")
        s.line(x, y(r) + 12, x, base, "s-time dash")
        label = f"fresh entry into round {r}" if fresh else f"entry into round {r}: not fresh"
        s.text(x, y(r) - 16, label, "small t-time" if fresh else "small muted", anchor="middle")
    s.text(408, y(5) + 4, "a lock at round 5", "small muted", anchor="end")
    s.legend([("bar:time", "entry into a round"), ("square:lock", "lock round of a correct process"),
              ("dash:valid", "valid round of d")], 20, 344)
    return s.render()


def t5_staircase():
    s = Svg(720, 262, "Case 3 of the proof of T5. Each time that the holder of a lock fails to "
                      "dominate, a lock in a higher round exists. The lock rounds never reach a high lock.")
    left, right, base, ceiling = 92, 690, 200, 64
    s.line(left, base, right, base, "s-time msgline", "time")
    s.line(left, base, left, 30, "s-time msgline", "time")
    s.text(right, base + 20, "fresh entries after GST", "small muted", anchor="end")
    s.text(left + 8, 36, "a lock round of a correct process", "small muted")
    s.line(left, ceiling, right, ceiling, "s-faulty dash")
    s.text(right, ceiling - 8, "2Δ + GST: a lock above this round is high, so case 3 cannot pass it", "small t-faulty", anchor="end")
    points = [(left, 184), (170, 166), (260, 146), (340, 128), (430, 108), (520, 88), (610, 70)]
    for (xa, ya), (xb, yb) in zip(points, points[1:]):
        s.line(xa, ya, xb, ya, "msgline s-lock")
        s.line(xb, ya, xb, yb, "msgline s-lock")
        s.square(xb, yb, 4.5, "f-lock")
    s.line(points[-1][0], points[-1][1], right - 10, points[-1][1], "msgline s-lock dash")
    s.text(176, 182, "at each increase: a later fresh entry at which the holder", "small")
    s.text(176, 196, "of the last lock does not dominate", "small")
    s.legend([("square:lock", "a lock at least one round higher")], 20, 252)
    return s.render()


def t6_selection():
    s = Svg(720, 218, "The selection of a good round. The proposer of round b is the dominator d, "
                      "and b is above the bound B. The first entry of a correct "
                      "process into round b is a good round.")
    xb0, xb = 110, 470
    s.rect(xb - 34, 40, 68, 44, "box s-correct", rx=5)
    s.text(xb, 58, "round b", "small bold", anchor="middle")
    s.text(xb, 76, "proposer d", "small t-correct", anchor="middle")
    s.text(60, 52, "The first entry of a correct process into round b", "small")
    s.text(60, 68, "is a fresh entry. Its state is a good round: (1) by the late", "small")
    s.text(60, 84, "entry, (2) d is correct, (3) by T5, and (4) by T2.", "small")
    s.line(60, 120, xb + 120, 120, "msgline s-correct", "correct")
    s.text(76, 112, "T1: the rounds of the correct processes pass b", "small t-correct")
    axis(s, 60, 700, 160, [(xb0, "B"), (xb, "b")], label="round")
    s.text(60, 204, "This is true for each bound B, so good rounds occur in an infinite number of rounds.", "small muted")
    return s.render()


def pr_run():
    s = Svg(720, 178, "The proposer run. p1 is the proposer of each round. The weaker premise is "
                      "true, but p2 and p3 are never proposers.")
    for k in range(8):
        x = 24 + 86 * k
        s.rect(x, 24, 76, 46, "box s-fg", rx=5)
        s.text(x + 38, 42, f"round {k}", "small", anchor="middle")
        s.text(x + 38, 60, "p₁", "small bold t-correct", anchor="middle")
    s.text(24, 104, ts("✓ ", "t-pv") + ts("Weaker premise: an infinite number of times, a correct process is in a round "
                                         "with a correct proposer."), "small", raw=True)
    s.text(24, 126, ts("✗ ", "t-faulty") + ts("Premise of the theorem: each correct process is a proposer "
                                             "after each bound. False for p₂ and p₃."), "small", raw=True)
    s.text(24, 156, "The model checker TLC tests the premise on the rounds 0 to 7.", "small muted")
    return s.render()


def t7_retry():
    s = Svg(720, 250, "The lock retry. Good rounds occur an infinite number of times. A blocking lock stops a "
                      "good round, and each blocking lock uses a new pair of a process and a round "
                      "that is low. Thus a good round without a blocking lock occurs, "
                      "and it decides.")
    xs = [170, 300, 430, 560]
    pairs = ["(p₂, 0)", "(p₃, 0)", "(p₁, 2)"]
    for k, x in enumerate(xs):
        s.rect(x - 44, 40, 88, 30, "box s-correct", rx=5)
        s.text(x, 60, "good round", "small t-correct", anchor="middle")
        if k < 3:
            s.square(x, 104, 5, "f-lock")
            s.text(x, 128, f"blocking lock {pairs[k]}", "small t-lock", anchor="middle")
        else:
            s.diamond(x, 104, 6.5, "f-state")
            s.text(x, 128, "no blocking lock:", "small t-state", anchor="middle")
            s.text(x, 142, "a decision", "small t-state", anchor="middle")
        s.line(x, 72, x, 96, "msgline s-fg", "fg")
    axis(s, 60, 700, 170, [(90, "GST")] + [(x, "") for x in xs])
    s.text(60, 206, "Each pair is a process and a low round. A pair has at most one lock, and each",
           "small muted")
    s.text(60, 222, "blocking lock is new. There are only a finite number of such pairs.",
           "small muted")
    s.legend([("square:lock", "blocking lock"), ("diamond:state", "decision")], 20, 246)
    return s.render()


def t9_propagation():
    s = Svg(720, 226, "Propagation. Process c decides with a certificate. The certificate is in "
                      "the sent messages, one delivery gives it to each other correct process, and "
                      "each one decides.")
    rows = [(70, "c", "correct"), (130, "c₁", "correct"), (190, "c₂", "correct")]
    lanes(s, rows, 70, 700, 58)
    s.diamond(150, 70, 6.5, "f-state")
    s.text(150, 52, "c decides v in round r", "small t-state", anchor="middle")
    s.rect(230, 80, 220, 66, "box s-fg", rx=5)
    s.text(340, 98, "the proposal of v, and", "small", anchor="middle")
    s.text(340, 114, "precommits for v of round r", "small", anchor="middle")
    s.text(340, 130, "from a quorum", "small", anchor="middle")
    s.line(156, 74, 236, 104, "msgline s-fg", "fg")
    for y, xd in ((130, 520), (190, 590)):
        s.line(442, 112, xd - 6, y - 3, "msgline s-fg", "fg")
        s.diamond(xd + 6, y, 6.5, "f-state")
    s.text(452, 96, "one delivery each", "small muted")
    s.text(600, 214, "each one decides", "small t-state", anchor="end")
    s.text(70, 214, "No condition on the clock or on the round.", "small muted")
    return s.render()

DIAGRAMS.update({
    "termination_claims": termination_claims,
    "t1_progress": t1_progress,
    "late_entry": late_entry,
    "good_round_clauses": good_round_clauses,
    "late_spread": late_spread,
    "es_run": es_run,
    "st_run": st_run,
    "blocking_lock": blocking_lock,
    "t3_stages": t3_stages,
    "ls_run": ls_run,
    "t4_catchup": t4_catchup,
    "fr_run": fr_run,
    "dominator": dominator,
    "t5_staircase": t5_staircase,
    "t6_selection": t6_selection,
    "pr_run": pr_run,
    "t7_retry": t7_retry,
    "t9_propagation": t9_propagation,
})


# --------------------------------------------------------------------------
# Timeline figures of the liveness claims of the termination document
# --------------------------------------------------------------------------

def t1b_clock():
    s = Svg(720, 262, "If no correct process decides, the clock passes each time t at some position "
                      "of the execution. From that position on, it stays above t.")
    left, right, base, level = 92, 690, 196, 112
    cross = 470
    s.rect(cross, 40, right - cross, base - 40, "band")
    s.line(left, base, right, base, "s-time msgline", "time")
    s.line(left, base, left, 30, "s-time msgline", "time")
    s.text(right, base + 20, "positions of the execution", "small muted", anchor="end")
    s.text(left + 8, 36, "the clock", "small muted")
    s.line(left, level, right, level, "s-time dash")
    s.text(left - 8, level + 4, "t", "small t-time bold", anchor="end")
    steps = [(left, 186), (160, 172), (230, 158), (300, 142), (360, 128), (420, 116),
             (cross, 100), (560, 84), (630, 68)]
    d = f"M{steps[0][0]},{steps[0][1]}"
    for (_, y), (nx, ny) in zip(steps, steps[1:]):
        d += f" L{nx},{y} L{nx},{ny}"
    d += f" L{right - 10},{steps[-1][1]}"
    s.path(d, "msgline s-time")
    s.circle(cross, 100, 5, "f-time")
    s.line(cross, 100, cross, base, "s-time dash")
    s.text(cross + 8, 56, "from this position on,", "small t-time")
    s.text(cross + 8, 72, "the clock is above t", "small t-time")
    s.text(left, 232, "Each step of the clock adds one time unit. Many steps of the processes can", "small")
    s.text(left, 248, "occur at one value of the clock. If no correct process decides, this is true for each t.",
           "small")
    return s.render()


def t3a_outcome():
    s = Svg(760, 300, "A good round for p and r occurs at the time e. At a later time, a correct process "
                      "has decided, or a correct process c sent a blocking lock at or after e.")
    xe, xt, base = 170, 520, 236
    s.rect(xe - 110, 54, 220, 46, "box s-correct", rx=5)
    s.text(xe, 74, "a good round for p and r", "small t-correct", anchor="middle")
    s.text(xe, 90, "p enters round r at e", "small muted", anchor="middle")
    s.line(xe, 102, xe, base, "s-time dash")
    s.rect(xt - 30, 30, 250, 46, "box s-state", rx=5)
    s.diamond(xt - 12, 53, 6.5, "f-state")
    s.text(xt + 4, 57, "a correct process has decided", "small t-state")
    s.text(xt + 95, 98, "or", "small bold", anchor="middle")
    s.rect(xt - 30, 112, 250, 78, "box s-lock", rx=5)
    s.square(xt - 12, 133, 5, "f-lock")
    s.text(xt + 4, 137, "a blocking lock for p and r:", "small t-lock")
    s.text(xt + 4, 153, "a correct process c precommits a", "small")
    s.text(xt + 4, 167, "non-nil w ≠ v in a round between", "small")
    s.text(xt + 4, 181, "vr and r, at or after e", "small")
    s.line(xe + 112, 77, xt - 36, 77, "msgline s-fg", "fg")
    s.line(xe + 112, 92, xt - 36, 138, "msgline s-fg", "fg")
    s.line(xt, 192, xt, base, "s-time dash")
    axis(s, 60, 744, base, [(xe, "e"), (xt, "t′ ≥ e")])
    s.text(60, 18, "The proposal of round r has the non-nil value v and the valid round vr.", "small muted")
    s.text(60, 286, "The claim gives no bound on t′.", "small muted")
    return s.render()


def t3b_resolution():
    s = Svg(760, 282, "Good rounds occur after each time. At some time t′, a correct process has decided, "
                      "or a correct process has sent a lock after GST.")
    base, gst = 200, 100
    s.rect(60, 40, gst - 60, base - 40, "band")
    s.line(gst, 40, gst, base, "s-time dash")
    goods = [170, 260, 350, 440, 530, 620]
    for k, x in enumerate(goods):
        enter(s, x, 150)
        s.text(x, 128 if k % 2 == 0 else 176, "good round", "small t-correct", anchor="middle")
    s.text(700, 154, "and so on", "small muted", anchor="middle")
    xt = 395
    s.diamond(xt - 70, 62, 6.5, "f-state")
    s.text(xt - 58, 66, "a correct process has decided", "small t-state")
    s.square(xt - 70, 92, 5, "f-lock")
    s.text(xt - 58, 96, "or a lock after GST exists", "small t-lock")
    s.line(xt, 104, xt, base, "s-time dash")
    axis(s, 60, 744, base, [(gst, "GST"), (xt, "t′")])
    s.text(60, 246, "The premise: after each time, a good round occurs at a later time.", "small muted")
    s.text(60, 262, "Each good round is after GST. A decision can also occur earlier, also before GST.", "small muted")
    s.legend([("bar:time", "entry of a good round")], 560, 246)
    return s.render()


def t8_decision():
    s = Svg(760, 300, "On the rounds, each correct process is the proposer of a round after each bound. "
                      "On the clock, a correct process decides at some time.")
    s.text(16, 22, "On the rounds", "small bold")
    names = ["p₁", "p₂", "p₃", "p₄"]
    for k in range(8):
        x = 24 + 88 * k
        name = names[k % 4]
        s.rect(x, 34, 78, 46, "box s-fg", rx=5)
        s.text(x + 39, 52, f"round {k}", "small", anchor="middle")
        s.text(x + 39, 70, name, "small bold " + ("t-faulty" if name == "p₄" else "t-correct"), anchor="middle")
    s.text(735, 62, "…", "small muted", anchor="middle")
    s.text(24, 104, "Premise: each correct process is the proposer of a round after each bound.", "small")
    s.text(24, 122, "In this example, the proposers take turns, and p₄ is faulty.", "small muted")
    s.text(16, 150, "On the clock", "small bold")
    base, xd = 230, 520
    s.diamond(xd, 190, 6.5, "f-state")
    s.text(xd, 172, "a correct process decides at some time t", "small t-state", anchor="middle")
    s.line(xd, 198, xd, base, "s-time dash")
    axis(s, 60, 744, base, [(xd, "t")])
    s.text(60, 286, "The claim gives no bound on t.", "small muted")
    s.legend([("diamond:state", "decision")], 560, 286)
    return s.render()


DIAGRAMS.update({
    "t1b_clock": t1b_clock,
    "t3a_outcome": t3a_outcome,
    "t3b_resolution": t3b_resolution,
    "t8_decision": t8_decision,
})
