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
        line), timer, and badge (a numbered event)."""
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
            elif shape == "timer":
                self.line(x, y - 4, x + 22, y - 4, "msgline s-time")
                self.line(x, y - 8, x, y, "msgline s-time")
                self.line(x + 22, y - 8, x + 22, y, "msgline s-time")
            elif shape == "badge":
                self.circle(x + 11, y - 4, 7.5, "f-fg")
                self.text(x + 11, y - 0.4, "1", "badge", anchor="middle")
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
    s = Svg(720, 352, "One round in the good case, with six processes and one faulty process. "
                      "The proposer p1 proposes v. The five correct processes precommit v and decide v.")
    names = ["p₁", "p₂", "p₃", "p₄", "p₅", "p₆"]
    rows = [62 + 38 * k for k in range(6)]
    x0, x1, x2, xe = 100, 300, 520, 704
    bottom = rows[-1] + 22
    s.rect(x0, 22, x1 - x0, bottom - 22, "band")
    for x, label in ((x0, "propose"), (x1, "precommit")):
        s.text(x + 8, 38, label, "small bold t-math-word")
    for k, (y, name) in enumerate(zip(rows, names)):
        faulty = k == 5
        s.line(x0 - 6, y, xe, y, "lane" + (" s-faulty dash" if faulty else ""))
        s.text(84, y + 4, name, ("t-faulty" if faulty else "t-correct") + " bold", anchor="end")
    s.text(84, rows[0] + 18, "proposer", "small muted", anchor="end")
    s.text(84, rows[5] + 18, "faulty", "small t-faulty", anchor="end")
    for y in rows[1:]:
        s.line(x0 + 14, rows[0], x1 - 10, y, "msgline s-prop", "prop")
    s.circle(x0 + 14, rows[0], 3.5, "f-prop")
    for yi in rows[:5]:
        for yj in rows:
            if yi != yj:
                s.line(x1 + 16, yi, x2 - 10, yj, "msgline s-pc", "pc")
        s.circle(x1 + 16, yi, 3, "f-pc")
    for y in rows[:5]:
        s.diamond(x2 + 14, y, 6.5, "f-state")
    s.text(x2 + 14, rows[4] + 22, "decide v", "small t-state", anchor="middle")
    s.text((x0 + x1) // 2, bottom + 18, msg("⟨PROPOSAL, 0, v, −1⟩"), "small", anchor="middle", raw=True)
    s.text((x1 + x2) // 2, bottom + 18, msg("⟨PRECOMMIT, 0, v⟩"), "small", anchor="middle", raw=True)
    s.legend([("arrow:prop", "proposal"), ("arrow:pc", "precommit"), ("diamond:state", "decision"),
              ("dot:correct", "correct process"), ("dot:faulty", "faulty process")],
             20, bottom + 44)
    return s.render()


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
    s.legend([("mark:time", "time marks"), ("arrow:fg", "a message: from its send time to its deadline")], 20, 222)
    return s.render()


def delta_zero():
    s = Svg(720, 250, "With Delta equal to 0, a faulty process can send a new message "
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
            s.text(x + 50, 146, "clock could move", "small muted", anchor="middle")
    s.text(20, 182, "The deadline of each new message is t + Δ = t. The faulty process sends before the clock moves.",
           "small")
    s.text(20, 200, "A timer that a process sets at time t expires at t + T, with T > 0, so it never expires.", "small")
    s.legend([("dot:faulty", "faulty process"), ("dot:correct", "correct processes"), ("mark:time", "time marks")],
             20, 238)
    return s.render()


def termination_timeline():
    s = Svg(760, 342, "Termination on a timeline, with six processes and the faulty process p6. "
                      "Before GST, rounds can end without a decision. "
                      "After GST, a later round decides, and each correct process decides.")
    base, gst, left = 290, 330, 76
    s.rect(left, 22, gst - left, base - 22, "band")
    s.text(left + 8, 40, "before GST: messages can wait", "small muted")
    s.text(gst + 10, 40, "after GST: delays of at most Δ", "small muted")
    s.line(gst, 22, gst, base, "s-time dash")
    rounds = [(76, 132, "0", "p₁"), (132, 186, "1", "p₆"), (186, 248, "2", "p₂"),
              (248, 352, "3", "p₃"), (352, 482, "4", "p₆"), (482, 670, "5", "p₄")]
    for x_start, x_end, number, proposer in rounds:
        s.rect(x_start + 2, 54, x_end - x_start - 4, 26, "box s-time", rx=4)
        s.text((x_start + x_end) // 2, 71, f"round {number}", "small", anchor="middle")
        cls = "t-faulty" if proposer == "p₆" else "t-correct"
        s.text((x_start + x_end) // 2, 96, proposer, f"small bold {cls}", anchor="middle")
    s.text(left - 8, 96, "proposer", "small muted", anchor="end")
    rows = [(128 + 28 * k, f"p{chr(0x2081 + k)}") for k in range(5)]
    for (y, name), x in zip(rows, (606, 618, 630, 642, 654)):
        s.line(left, y, 744, y, "lane")
        s.text(left - 8, y + 4, name, "small bold t-correct", anchor="end")
        s.diamond(x, y, 6.5, "f-state")
    s.text(654, 268, "each correct process decides", "small t-state", anchor="end")
    s.line(left - 10, base, 744, base, "s-time msgline", "time")
    s.text(gst, base + 18, "GST", "small t-time", anchor="middle")
    s.text(744, base + 18, "time", "small muted", anchor="end")
    s.text(left + 8, 268, "rounds can end without a decision", "small muted")
    s.legend([("dot:correct", "correct process"), ("dot:faulty", "faulty process"),
              ("diamond:state", "decision"), ("mark:time", "time marks")], 20, 332)
    return s.render()


# --------------------------------------------------------------------------
# The agreement document
# --------------------------------------------------------------------------

CLAIM_GRAPHS["agreement_claims"] = {
    "edges": [("A1", "A2"), ("A1", "A3"), ("A1", "A4"), ("A2", "A4"), ("A3", "A4"),
              ("A2", "A5"), ("A3", "A5"), ("A4", "A5"),
              ("A1", "A6"), ("A2", "A6"), ("A3", "A6"), ("A4", "A6"),
              ("A1", "A8"), ("A2", "A8"), ("A4", "A8"), ("A6", "A8"),
              ("R1", "R2"), ("A8", "R2")],
    "implied": set(),
}


def agreement_claims():
    return claim_figure("agreement_claims",
                        "The claims of the agreement proof. A2 and A3 use A1. A4 uses A1, A2, and A3. "
                        "A5 uses A2, A3, and A4. A6 uses A1, A2, A3, and A4. A8 uses A1, A2, A4, and A6. "
                        "R2 uses R1 and A8, and it gives agreement in the timed model.",
                        {"A1": ("six facts about", "correct processes", "Part A"),
                         "A2": ("counts of", "precommits", "Part A"),
                         "A3": ("no conflict while", "a value can commit", "Part A"),
                         "A4": ("the escape bound", "is an invariant", "Part A"),
                         "A5": ("no conflicting", "precommits", "Part A"),
                         "A6": ("agreement in the", "untimed model", "Part A"),
                         "A8": ("agreement in the", "asynchronous model", "Part B"),
                         "R1": ("timed model refines", "asynchronous model", "Part C"),
                         "R2": ("agreement in the", "timed model", "Part C")},
                        goal="R2")


# --------------------------------------------------------------------------
# The termination document
# --------------------------------------------------------------------------

CLAIM_GRAPHS["termination_claims"] = {
    "edges": [("T1", "T2"), ("T1", "T3"), ("T2", "T3"), ("T1", "T5"), ("T5", "T6"),
              ("T1", "T7"), ("T2", "T7"), ("T3", "T7"), ("T4", "T7"), ("T5", "T7"), ("T6", "T7"),
              ("T1", "T8"), ("T7", "T9"), ("T8", "T9")],
    "implied": set(),
}


def termination_claims():
    return claim_figure("termination_claims",
                        "The claims of the termination proof. T2, T3, T5, and T8 use T1. T3 also uses T2. "
                        "T6 uses T5. T7 uses T1, T2, T3, T4, T5, and T6. T9 uses T7 and T8, and it gives termination.",
                        {"T1": ("invariants of the", "timed model", "Part A"),
                         "T4": ("a good round", "exists", "Part B"),
                         "T2": ("the clock", "continues", "Part A"),
                         "T5": ("the invariant of", "a good round", "Part B"),
                         "T8": ("a decision", "spreads", "Part C"),
                         "T3": ("the rounds", "continue", "Part A"),
                         "T6": ("a time bound in", "a good round", "Part B"),
                         "T7": ("some correct", "process decides", "Part C"),
                         "T9": ("each correct", "process decides", "Part C")},
                        goal="T9")


def clock_reaches():
    s = Svg(720, 250, "While no correct process decides, the clock does not stop. At each value of the clock, "
                      "the correct processes finish their steps, and then the clock advances by one time unit. "
                      "Thus the clock reaches each time X.")
    base = 180
    xs = [70 + 110 * k for k in range(6)]
    labels = ["t", "t + 1", "t + 2", "…", "X − 1", "X"]
    axis(s, 40, 700, base, [(x, t) for x, t in zip(xs, labels)], "clock")
    for k, x in enumerate(xs[:-1]):
        if k == 3:
            continue
        s.rect(x - 34, 58, 68, 34, "box s-correct", rx=5)
        s.text(x, 79, "steps", "small t-correct", anchor="middle")
        nxt = xs[k + 1]
        s.path(f"M{x + 6},{base - 18} Q{(x + nxt) / 2},{base - 52} {nxt - 6},{base - 18}", "msgline s-time", "time")
        s.text((x + nxt) / 2, base - 46, "+1", "small t-time", anchor="middle")
    s.text(40, 44, "the correct processes finish their steps, then the clock advances", "small muted")
    dot(s, xs[-1], base, "time", "")
    s.legend([("arrow:time", "a step of the clock: one time unit")], 20, 236)
    return s.render()


def round_step():
    s = Svg(760, 300, "The three steps from round r to round r + 1. Each correct process gets to round r or above. "
                      "Each also precommits in round r, or one is above round r. The precommits arrive, the "
                      "precommit timers of round r expire, and each correct process leaves round r.")
    names = ["c₁", "c₂", "c₃"]
    rows = [92, 132, 172]
    lanes(s, [(y, n, "correct") for y, n in zip(rows, names)], 70, 740, 58)
    base = 232
    x_e, x_pc, x_d, x_out = 190, 430, 470, 690
    axis(s, 60, 740, base, [(x_e, "e"), (x_d, ""), (x_out, "")], "time")
    entries = [130, 160, 190]
    precommits = [330, 380, 430]
    for y, xe, xp in zip(rows, entries, precommits):
        dot(s, xe, y, "state")
        s.circle(xp, y, 3.5, "f-pc")
        s.diamond(x_out - 10 + rows.index(y) * 10, y, 6, "f-state")
    timer(s, x_e, x_d, 54, "timeoutPropose(r) + timeoutPrecommit(r)")
    timer(s, x_d, x_out, 54, "delivery, then timeoutPrecommit(r)")
    for x, label in ((150, "proof step 2"), (330, "proof step 3"), (600, "proof step 4")):
        s.text(x, 26, label, "small bold muted", anchor="middle")
    s.text(x_out + 2, 200, "above round r", "small t-state", anchor="middle")
    s.legend([("dot:state", "enters round r"), ("dot:pc", "precommit of round r"),
              ("diamond:state", "leaves round r"), ("timer", "a time bound")], 20, 284)
    return s.render()


def good_round_bound():
    s = Svg(760, 350, "The times of a round with the conditions of Lemma 6. The first entry is at e, and "
                      "each correct process enters by e plus Delta plus 1. The proposer waits, then proposes "
                      "at t. Each correct process precommits by due(e, t). If no process decided, each can decide before "
                      "the clock passes due(e, t) plus Delta.")
    rows = [(84, "proposer"), (124, "c₂"), (164, "c₃")]
    lanes(s, [(y, n, "correct") for y, n in rows], 92, 744, 82)
    base = 236
    F, FE, T, D, DD = 120, 220, 430, 540, 640
    axis(s, 90, 744, base, [(F, "e"), (FE, "e + Δ + 1"), (T, "t"), (D, "due(e, t)"), (DD, "due + Δ")], "time")
    for (y, _), xe in zip(rows, (160, F, FE)):
        dot(s, xe, y, "state")
    timer(s, 160, T, 60, "wait: timeoutPrecommit(r)")
    s.circle(T, 84, 3.5, "f-prop")
    for y, _ in rows[1:]:
        s.line(T + 4, 84, T + 60, y, "msgline s-prop", "prop")
    for (y, _), xp in zip(rows, (T + 50, T + 80, D)):
        s.circle(xp, y, 3.5, "f-pc")
        s.diamond(DD, y, 6, "f-state")
    s.rect(DD + 10, 70, 90, 110, "band")
    s.text(DD + 55, 196, "no decision:", "small muted", anchor="middle")
    s.text(DD + 55, 210, "clock stops", "small muted", anchor="middle")
    timer(s, F, D, 292, "due(e, t) is before e + timeoutPropose(r)")
    s.legend([("dot:state", "enters round r"), ("arrow:prop", "proposal"), ("dot:pc", "precommit of v"),
              ("diamond:state", "can decide"), ("timer", "a timer or a bound")], 20, 336)
    return s.render()


def no_decision():
    s = Svg(720, 220, "The contradiction of T7. If no correct process decides, then the clock stays at or "
                      "before e plus B by T6, and the clock passes e + B by T2.")
    base = 150
    F, FB = 180, 470
    axis(s, 40, 690, base, [(F, "e = first(r)"), (FB, "e + B")], "clock")
    s.rect(F, 60, FB - F, 44, "band")
    s.text((F + FB) / 2, 86, "T6: the clock stays here", "small", anchor="middle")
    s.line(FB, 50, FB, base, "s-faulty dash")
    s.line(FB - 40, 124, FB + 120, 124, "msgline s-time", "time")
    s.text(FB - 46, 128, "T2: the clock passes e + B", "small t-time", anchor="end")
    dot(s, F, base, "state", "")
    s.text(F, 46, "a correct process enters round r", "small t-state", anchor="middle")
    s.legend([("dot:state", "first entry into the good round r"), ("arrow:time", "the clock")], 20, 206)
    return s.render()


def decision_spreads():
    s = Svg(720, 250, "A decision spreads. The process p decided with a proposal and n minus f precommits. "
                      "These messages reach q, and then q decides.")
    rows = [(80, "senders"), (130, "p"), (180, "q")]
    lanes(s, [(y, n, "correct") for y, n in rows], 90, 700, 80)
    s.circle(140, 80, 3.5, "f-prop")
    s.circle(170, 80, 3.5, "f-pc")
    for x, cls in ((140, "prop"), (170, "pc")):
        s.line(x + 4, 80, 280, 130, f"msgline s-{cls}", cls)
        s.line(x + 4, 80, 520, 180, f"msgline s-{cls}", cls)
    s.diamond(300, 130, 6.5, "f-state")
    s.text(300, 152, "p decides v", "small t-state", anchor="middle")
    s.diamond(550, 180, 6.5, "f-state")
    s.text(550, 202, "q decides v", "small t-state", anchor="middle")
    s.text(400, 40, "no time bound: the delivery and the rule are fair", "small muted", anchor="middle")
    s.legend([("arrow:prop", "proposal with valid round −1"), ("arrow:pc", "n − f precommits for v"),
              ("diamond:state", "decision")], 20, 236)
    return s.render()


DIAGRAMS = {
    "agreement_claims": agreement_claims,
    "good_round": good_round,
    "delivery": delivery,
    "delta_zero": delta_zero,
    "termination_timeline": termination_timeline,
    "termination_claims": termination_claims,
    "clock_reaches": clock_reaches,
    "round_step": round_step,
    "good_round_bound": good_round_bound,
    "no_decision": no_decision,
    "decision_spreads": decision_spreads,
}
