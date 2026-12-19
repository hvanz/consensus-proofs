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
CLAIM_GRAPHS = {
    "consistency_claims": {
        "edges": [("C1", "C3"), ("C2", "C3"), ("C1", "C4"), ("C2", "C4"),
                  ("C3", "C5"), ("C4", "C5"), ("C5", "C7"), ("C6", "C7")],
        "implied": set(),
    },
    "liveness_claims": {
        "edges": [("P1", "P2"), ("P2", "P3"), ("P1", "P4"), ("P3", "P5"),
                  ("P5", "P6"), ("P4", "P7"), ("P5", "P7"), ("P4", "P8"), ("P5", "P8"),
                  ("P6", "P9"), ("P7", "P9"), ("P8", "P9")],
        "implied": {"P1", "P2"},
    },
    "counting_claims": {
        "edges": [("K1", "K2"), ("K1", "K3"), ("K3", "K4"), ("K4", "K5"), ("K4", "K6"), ("K5", "K6"),
                  ("K6", "K7")],
        "implied": set(),
    },
}


def consistency_claims():
    return claim_figure("consistency_claims",
                        "The claims of the consistency proof. C3 and C4 use C1 and C2. "
                        "C5 uses C3 and C4. C7 uses C5 and C6.",
                        {"C1": ("no forgery", "(Lemma 1 of the paper)"),
                         "C2": ("the votes of", "an honest process"),
                         "C6": ("the refinement",),
                         "C3": ("one notarized block", "(Lemma 2 of the paper)"),
                         "C4": ("no notarized dummy", "(Lemma 3 of the paper)"),
                         "C5": ("consistency", "(Theorem 2 of the paper)"),
                         "C7": ("consistency with", "a clock")},
                        goal="C7")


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
# Helpers of the Simplex figures
# --------------------------------------------------------------------------

# The token of each kind of message, and its shape in the execution figures.
MSG_SHAPE = {"propose": ("square", "prop"), "vote": ("dot", "vote"),
             "finalize": ("diamond", "fin"), "notarized": ("square", "ntz")}


def smsg(kind, rest):
    """A message ⟨kind, rest⟩ as tspans, with the color of its kind on the kind only."""
    return ts("⟨") + ts(kind, f"t-{MSG_SHAPE[kind][1]}") + ts(", " + rest + "⟩")


def mark(s, x, y, kind):
    """The mark of a message that a process multicasts."""
    shape, token = MSG_SHAPE[kind]
    if shape == "square":
        s.square(x, y, 5, f"f-{token}")
    elif shape == "dot":
        s.circle(x, y, 5, f"f-{token}")
    else:
        s.diamond(x, y, 6, f"f-{token}")


def receive(s, x, y):
    """The mark of a process that receives messages of the pool."""
    s.circle(x, y, 4, "f-fg")


# --------------------------------------------------------------------------
# The figures of the model document
# --------------------------------------------------------------------------

def chain_fig():
    s = Svg(720, 190, "A blockchain of height 3: the genesis block, a block of height 1, the dummy "
                      "block of height 2, and a block of height 3. A bracket under the first blocks "
                      "shows the parent chain of each block that is not a dummy block.")
    w, h, y = 120, 48, 30
    xs = [40, 210, 380, 550]
    names = [("b₀", "genesis block", "fg"), ("b₁ = (1, b₀, txs₁)", "block of height 1", "fg"),
             ("⊥₂", "dummy block", "fg"), ("b₃ = (3, b₀ b₁ ⊥₂, txs₃)", "block of height 3", "fg")]
    for k, (x, (name, label, token)) in enumerate(zip(xs, names)):
        cls = "box s-fg" + (" dash" if k == 2 else "")
        bw = w + (40 if k in (1, 3) else 0)
        bx = x - (20 if k in (1, 3) else 0)
        s.rect(bx, y, bw, h, cls, rx=6)
        s.text(bx + bw / 2, y + 21, name, "bold", anchor="middle")
        s.text(bx + bw / 2, y + 38, label, "small muted", anchor="middle")
    # The parent chain of b₁ is b₀, and the parent chain of b₃ is b₀ b₁ ⊥₂.
    s.path(f"M{xs[0] + 10},{y + h + 8} V{y + h + 18} H{xs[0] + w - 10} V{y + h + 8}", "msgline s-fg")
    s.text(xs[0] + w / 2, y + h + 34, "parent chain of b₁", "small", anchor="middle")
    s.path(f"M{xs[0] + 10},{y + h + 50} V{y + h + 60} H{xs[2] + w - 10} V{y + h + 50}", "msgline s-fg")
    s.text((xs[0] + xs[2] + w) / 2, y + h + 76, "parent chain of b₃", "small", anchor="middle")
    s.legend([("dash", "dummy block: no parent and no transactions")], 20, 182)
    return s.render()


def deadline_fig():
    s = Svg(720, 250, "Three messages of honest processes on a time axis with GST. The message sent at t₁ has the "
                      "deadline GST. The messages sent at t₂ and t₃ have the deadline δ after their "
                      "send time.")
    x0, x1 = 60, 700
    gst = 330
    unit = 70                      # the length of δ
    s.line(gst, 18, gst, 200, "s-time dash")
    s.text(gst, 14, "GST", "small t-time", anchor="middle")
    rows = [(60, 150, "t₁", "deadline = GST", gst),
            (115, 290, "t₂", "deadline = t₂ + δ", 290 + unit),
            (170, 470, "t₃", "deadline = t₃ + δ", 470 + unit)]
    for y, x, name, label, end in rows:
        dot(s, x, y, "honest")
        s.text(x, y - 12, "sent at " + name, "small", anchor="middle")
        s.line(x + 7, y, end - 3, y, "msgline s-fg dash", "fg")
        s.text(end + 12, y + 4, label, "small")
    axis(s, x0, x1, 212, [(150, "t₁"), (290, "t₂"), (gst, "GST"), (470, "t₃"), (470 + unit, "t₃ + δ")])
    s.legend([("dot:honest", "an honest process sends"), ("dash", "until the deadline")], 20, 246)
    return s.render()


def async_run():
    s = Svg(780, 300, "The example execution of the asynchronous model, with nine numbered events. "
                      "Processes 0, 1, and 2 vote for b₁, enter iteration 2, and process 0 sees the "
                      "finalized blockchain b₀, b₁.")
    x0, x1, label_x = 120, 770, 108
    ys = {0: 60, 1: 110, 2: 160, 3: 210}
    lanes(s, [(ys[0], "0 = L₁"), (ys[1], "1 = L₂"), (ys[2], "2"), (ys[3], "3", "faulty", True)],
          x0, x1, label_x)
    xs = [150, 215, 280, 345, 410, 475, 560, 650, 720]
    for n, x in enumerate(xs, 1):
        badge(s, x, 26, n)
    # 1: L₁ = 0 multicasts its proposal in the initial state.
    mark(s, xs[0], ys[0], "propose")
    # 2: the environment gives the transaction 0 to process 1.
    s.text(xs[1], ys[1] - 9, "tx", "small t-pend bold", anchor="middle")
    # 3: processes 0, 1, and 2 receive the proposal. L₁ = 0 receives its own copy.
    receive(s, xs[2], ys[0])
    for p in (1, 2):
        s.line(xs[0] + 6, ys[0] + 4, xs[2] - 7, ys[p] - 3, "msgline s-prop", "prop")
        receive(s, xs[2], ys[p])
    # 4: processes 0, 1, and 2 check the proposal and vote for b₁.
    for p in (0, 1, 2):
        mark(s, xs[3], ys[p], "vote")
    # 5: the faulty process 3 sends its vote for b₁ to process 0 only.
    s.line(xs[4], ys[3], xs[4] + 2, ys[0] + 8, "msgline s-vote dash", "vote")
    # 6: processes 0, 1, and 2 receive the votes.
    for p in (0, 1, 2):
        receive(s, xs[5], ys[p])
    # 7: each enters iteration 2: a notarized message and a finalize vote. Process 1 also proposes.
    for p in (0, 1, 2):
        mark(s, xs[6] - 12, ys[p], "notarized")
        mark(s, xs[6] + 6, ys[p], "finalize")
    mark(s, xs[6] + 24, ys[1], "propose")
    # 8: the timer of process 2 for iteration 2 fires, and it votes for ⊥₂.
    mark(s, xs[7], ys[2], "vote")
    s.text(xs[7] + 10, ys[2] - 9, "⊥₂", "small t-vote")
    # 9: process 0 receives the finalize votes and sees the finalized blockchain b₀, b₁.
    receive(s, xs[8], ys[0])
    s.line(xs[6] - 20, 236, xs[6] - 20, 40, "s-time dash")
    s.text(xs[6] - 24, 248, "iteration 1", "small muted", anchor="end")
    s.text(xs[6] - 16, 248, "iteration 2", "small muted")
    s.legend([("square:prop", "propose"), ("dot:vote", "vote"), ("diamond:fin", "finalize"),
              ("square:ntz", "notarized"), ("dot:fg", "receives messages"),
              ("badge", "event")], 20, 276)
    return s.render()


def psync_run():
    s = Svg(780, 350, "The example execution of the partially synchronous model. The clock goes from "
                      "0 to 6. At time 6 the timers of iteration 1 fire, and the honest processes vote "
                      "for the dummy block and enter iteration 2.")
    x0, x1, label_x = 120, 770, 108
    ys = {0: 70, 1: 120, 2: 170, 3: 220}
    lanes(s, [(ys[0], "0 = L₂"), (ys[1], "1"), (ys[2], "2"), (ys[3], "3 = L₁", "faulty", True)],
          x0, x1, label_x)
    t0, unit = 140, 45             # the clock value k is at t0 + k·unit, up to 6
    six = t0 + 6 * unit
    timer(s, t0, six, 36, "timers of iteration 1: 3Δ = 6")
    # The events at time 6, in the order of the execution, to the right of the clock value 6.
    xs = [six + 40, six + 95, six + 150, six + 205, six + 260, six + 330]
    for n, x in enumerate(xs, 1):
        badge(s, x, 36, n)
    s.path(f"M{six + 20},{240} V{248} H{xs[-1] + 20} V{240}", "msgline s-time")
    s.text((six + xs[-1]) / 2 + 20, 264, "all at time 6, in this order", "small t-time", anchor="middle")
    # 1: the faulty L₁ sends its proposal to process 0 only. 2: process 0 votes for it.
    s.line(xs[0], ys[3], xs[0] + 2, ys[0] + 8, "msgline s-prop dash", "prop")
    mark(s, xs[1], ys[0], "vote")
    s.text(xs[1] + 9, ys[0] - 9, "b₁", "small t-vote")
    # 3: the environment gives the transaction 0 to process 0.
    s.text(xs[2], ys[0] - 9, "tx", "small t-pend bold", anchor="middle")
    # 4: the timers fire, and each honest process votes for ⊥₁.
    for p in (0, 1, 2):
        mark(s, xs[3], ys[p], "vote")
    s.text(xs[3] + 9, ys[2] - 9, "⊥₁", "small t-vote")
    # 5: each honest process receives the votes for ⊥₁.
    for p in (0, 1, 2):
        receive(s, xs[4], ys[p])
    # 6: each enters iteration 2 at time 6. L₂ = 0 also proposes.
    for p in (0, 1, 2):
        mark(s, xs[5] - 10, ys[p], "notarized")
    mark(s, xs[5] + 10, ys[0], "propose")
    axis(s, x0, six + 20, 296, [(t0 + k * unit, str(k)) for k in range(7)], label="")
    s.text(x0, 300, "clock", "small muted", anchor="end")
    s.legend([("square:prop", "propose"), ("dot:vote", "vote"), ("square:ntz", "notarized"),
              ("dot:fg", "receives"), ("timer", "timer"), ("badge", "event")], 20, 344)
    return s.render()



# --------------------------------------------------------------------------
# The figures of the liveness document
# --------------------------------------------------------------------------

def bound_fig(label, ticks, rows, legend, marks=(), width=720, top=30):
    """A timeline of a time bound. ticks = [(x, text)] on the time axis.
    rows = [(name, items)], one lane for each row, and items are
    ("dot", x, token, text), ("goal", x, text): the conclusion, a diamond in
    the goal color, ("arrow", x0, x1, text, token): a delay, and
    ("timer", x0, x1, text). marks = [(x, text)] are dashed vertical lines,
    for example GST."""
    gap = 62
    height = top + 24 + gap * len(rows) + 70
    s = Svg(width, height, label)
    x0, x1, label_x = 150, width - 20, 138
    ys = [top + 24 + gap * k for k in range(len(rows))]
    axis_y = ys[-1] + 44
    for x, text in marks:
        s.line(x, top + 2, x, axis_y - 6, "s-time dash")
        s.text(x, top - 4, text, "small t-time", anchor="middle")
    for y, (name, items) in zip(ys, rows):
        s.line(x0, y, x1, y, "lane")
        s.text(label_x, y + 4, name, "bold", anchor="end")
        for item in items:
            kind = item[0]
            if kind == "dot":
                _, x, token, text = item
                dot(s, x, y, token, text, dy=-12)
            elif kind == "goal":
                _, x, text = item
                s.diamond(x, y, 8, "f-goal")
                s.text(x, y - 14, text, "small t-goal bold", anchor="middle")
            elif kind == "arrow":
                _, xa, xb, text, token = item
                s.line(xa + 7, y + 16, xb - 4, y + 16, f"msgline s-{token}", token)
                s.text((xa + xb) / 2, y + 30, text, f"small t-{token}", anchor="middle")
            elif kind == "timer":
                _, xa, xb, text = item
                timer(s, xa, xb, y + 18, "")
                s.text((xa + xb) / 2, y + 34, text, "small t-time", anchor="middle")
            else:
                raise ValueError(kind)
    axis(s, x0, x1, axis_y, ticks)
    s.legend(legend, 20, height - 8)
    return s.render()


def lemma4_fig():
    xg, xe, xt, xd = 200, 270, 400, 560
    return bound_fig(
        "P1 on a time axis. A process p enters h at e, by t. It forwards a notarized "
        "blockchain of height h − 1. Each honest process q has it by max(GST, t + δ), and q "
        "entered h by then.",
        [(xg, "GST"), (xe, "e"), (xt, "t"), (xd, "t + δ")],
        [("p", [("dot", xe, "fg", "enters h"), ("arrow", xe, xd, "notarized blockchain, deadline ≤ max(GST, t + δ)", "ntz")]),
         ("each honest q", [("goal", xd, "entered h")])],
        [("dot:fg", "event"), ("arrow:ntz", "message until its deadline"), ("diamond:goal", "the claim")],
        marks=[(xg, "GST")])


def lemma5a_fig():
    xg, xe, xt, x1, x2 = 190, 260, 330, 450, 570
    return bound_fig(
        "P2 on a time axis. The honest leader enters h at e, by t, after GST. Its proposal "
        "arrives by t + δ, the honest processes vote for its block, and each honest process "
        "entered h + 1 by t + 2δ.",
        [(xg, "GST"), (xe, "e"), (xt, "t"), (x1, "t + δ"), (x2, "t + 2δ")],
        [("Lₕ, honest", [("dot", xe, "prop", "enters h, proposes"), ("arrow", xe, x1, "proposal, by t + δ", "prop")]),
         ("each honest q", [("dot", x1, "vote", "votes, or is in h + 1"), ("arrow", x1, x2, "votes, by t + 2δ", "vote"),
                            ("goal", x2, "entered h + 1")])],
        [("dot:prop", "proposal"), ("dot:vote", "vote"), ("diamond:goal", "the claim")],
        marks=[(xg, "GST")])


def lemma5b_fig():
    xg, xf, xt, x1, x2, x3 = 170, 230, 330, 430, 530, 630
    return bound_fig(
        "P3 on a time axis. The honest leader enters h at t, after GST. Each honest "
        "process entered h at t − δ or later, so its timer cannot fire before t + 2δ. Each honest "
        "process sends a finalize vote by t + 2δ and has the finalized blockchain by t + 3δ.",
        [(xg, "GST"), (xf, "t − δ"), (xt, "t"), (x1, "t + δ"), (x2, "t + 2δ"), (x3, "t + 3δ")],
        [("Lₕ, honest", [("dot", xt, "prop", "enters h at t")]),
         ("each honest q", [("timer", xf, 700, "timer of h: expires at t − δ + 3Δ or later"),
                            ("dot", x2, "fin", "finalize vote"), ("goal", x3, "finalized")])],
        [("dot:prop", "proposal"), ("dot:fin", "finalize vote"), ("timer", "timer"),
         ("diamond:goal", "the claim")],
        marks=[(xg, "GST")])


def lemma6_fig():
    xg, xt, xT, xd = 200, 280, 520, 620
    return bound_fig(
        "P4 on a time axis. Each honest process entered h by t, after GST. Its timer fires "
        "by t + 3Δ, and it votes for the dummy block. Each honest process entered h + 1 by "
        "t + 3Δ + δ.",
        [(xg, "GST"), (xt, "t"), (xT, "t + 3Δ"), (xd, "t + 3Δ + δ")],
        [("each honest q", [("dot", xt, "fg", "entered h"), ("timer", xt, xT, "timer of h: 3Δ"),
                            ("dot", xT, "vote", "votes ⊥ₕ"), ("goal", xd, "entered h + 1")])],
        [("dot:vote", "vote"), ("timer", "timer"), ("diamond:goal", "the claim")],
        marks=[(xg, "GST")])


def theorem3_fig():
    xg, xt, x1, x2, x4, x5 = 170, 240, 340, 440, 540, 640
    return bound_fig(
        "Theorem 3 on a time axis, with its two cases. The transaction is pending at each "
        "process by t. In case 1, the leader of h + 1 enters h + 1 after t and by t + 2δ. In case "
        "2, the leader of h enters h after t and by t + δ. The leader finalizes its blockchain "
        "3δ later.",
        [(xg, "GST"), (xt, "t"), (x1, "t + δ"), (x2, "t + 2δ"), (x4, "t + 4δ"), (x5, "t + 5δ")],
        [("each process", [("dot", xt, "pend", "tx pending")]),
         ("case 1", [("dot", x2, "prop", "Lₕ₊₁ enters h + 1"), ("arrow", x2, x5, "3δ", "fin"),
                     ("goal", x5, "output with tx")]),
         ("case 2", [("dot", x1, "prop", "Lₕ enters h"), ("arrow", x1, x4, "3δ", "fin"),
                     ("goal", x4, "output with tx")])],
        [("dot:pend", "pending"), ("dot:prop", "the leader enters"), ("arrow:fin", "P5: the output 3δ later"),
         ("diamond:goal", "the claim")],
        marks=[(xg, "GST")])


def steps_fig(label, start, first, last, goal, legend_first):
    """The entries into the next iterations by Lemma 6, in steps of 3Δ + δ."""
    xs, xa, xb, xc, xd = 200, 290, 400, 560, 660
    return bound_fig(
        label,
        [(xs, start[1]), (xa, first[1]), (xb, ""), (xc, last[1]), (xd, goal[1])],
        [("each honest q", [("dot", xa, "fg", first[0]), ("arrow", xa, xb, "3Δ + δ", "time"),
                            ("dot", xb, "fg", "+1"), ("arrow", xb, xc, "…  3Δ + δ each", "time"),
                            ("dot", xc, "fg", last[0])]),
         ("Lₕ₊ⱼ, honest", [("dot", xc, "prop", "enters, proposes"), ("arrow", xc, xd, "3δ", "fin"),
                           ("goal", xd, "output with tx")])],
        [("dot:fg", "entered"), ("arrow:time", legend_first), ("arrow:fin", "P5: the output 3δ later"),
         ("diamond:goal", "the claim")],
        marks=[(xs, start[0])])


def theorem4a_fig():
    return steps_fig(
        "P7 on a time axis. Each honest process entered h by t + δ. P4 adds one "
        "iteration in each 3Δ + δ, up to the honest leader of h + j. The leader finalizes its "
        "blockchain 3δ later, by t + 4δ + k(3Δ + δ).",
        ("tx pending", "t"), ("entered h", "t + δ"), ("entered h + j", "t + δ + j(3Δ + δ)"),
        ("", "t + 4δ + k(3Δ + δ)"), "P4: the next iteration")


def theorem5_fig():
    return steps_fig(
        "Theorem 5 for one schedule on a time axis. Each honest process entered v by tᵥ, after "
        "GST. P4 adds one iteration in each 3Δ + δ, up to the honest leader of v + X. The "
        "leader finalizes its blockchain 3δ later.",
        ("GST", "GST"), ("entered v", "tᵥ"), ("entered v + X", "tᵥ + X(3Δ + δ)"),
        ("", "tᵥ + 3δ + X(3Δ + δ)"), "P4: the next iteration")


def lemma5_cex():
    s = Svg(800, 330, "The counterexample of TLC to the second claim of Lemma 5. Four honest "
                      "processes, with δ = 1, Δ = 2, and GST = 6. The proposal of L₁ at time 0 "
                      "arrives at time 6, when the timers fire. The processes enter iteration 2 at "
                      "time 7 with no finalize vote, and no blockchain is finalized at height 1 by "
                      "time 10.")
    x0, x1, label_x = 110, 790, 98
    ys = {1: 70, 2: 120, 3: 170, 4: 220}
    lanes(s, [(ys[1], "p1 = L₁"), (ys[2], "p2 = L₂"), (ys[3], "p3 = L₃"), (ys[4], "p4")],
          x0, x1, label_x)
    t0, unit = 130, 54

    def X(k):
        return t0 + k * unit
    timer(s, X(0), X(6), 36, "timers of iteration 1: 3Δ = 6")
    s.line(X(6), 44, X(6), 270, "s-time dash")
    for k, text in ((7, "t = 7"), (10, "t + 3δ = 10")):
        s.line(X(k), 44, X(k), 270, "s-goal dash")
        s.text(X(k) + 4, 54, text, "small t-goal")
    # Time 0: p1 = L₁ proposes b₁ and votes for it.
    mark(s, X(0) - 8, ys[1], "propose")
    mark(s, X(0) + 8, ys[1], "vote")
    # Time 6: the others receive them and vote for b₁, and each timer fires: votes for ⊥₁.
    for p in (2, 3, 4):
        s.line(X(0) + 12, ys[1] + 4, X(6) - 30, ys[p] - 3, "msgline s-prop dash", "prop")
        receive(s, X(6) - 24, ys[p])
        mark(s, X(6) - 10, ys[p], "vote")
    for p in (1, 2, 3, 4):
        mark(s, X(6) + 8, ys[p], "vote")
    s.text(X(6) + 16, ys[4] + 20, "⊥₁", "small t-vote")
    s.text(X(6) - 12, ys[4] + 20, "b₁", "small t-vote", anchor="middle")
    # Time 7: each enters iteration 2 and forwards b₀ b₁, with no finalize vote. L₂ proposes.
    for p in (1, 2, 3, 4):
        mark(s, X(7) + 10, ys[p], "notarized")
    mark(s, X(7) + 24, ys[2], "propose")
    mark(s, X(7) + 38, ys[2], "vote")
    # Time 8: the other votes of iteration 2. Time 9: finalize votes of 2, entry into 3,
    # and L₃ proposes and votes. Time 10: the other votes of iteration 3.
    for p in (1, 2, 3, 4):
        if p != 2:
            mark(s, X(8), ys[p], "vote")
        mark(s, X(9) - 6, ys[p], "finalize")
        mark(s, X(9) + 8, ys[p], "notarized")
        if p != 3:
            mark(s, X(10), ys[p], "vote")
    mark(s, X(9) + 22, ys[3], "propose")
    mark(s, X(9) + 36, ys[3], "vote")
    axis(s, x0, x1, 282, [(X(k), str(k)) for k in range(12)], label="")
    s.text(x0 - 6, 286, "clock", "small muted", anchor="end")
    s.legend([("square:prop", "propose"), ("dot:vote", "vote"), ("diamond:fin", "finalize"),
              ("square:ntz", "notarized"), ("dot:fg", "receives"), ("timer", "timer")], 20, 322)
    return s.render()


def by_fig():
    x0, xt, xe = 180, 400, 690
    return bound_fig(
        "A property that holds by the time τ. Before the clock passes τ, the property can be "
        "false. In each state with a clock above τ, the property is true.",
        [(x0, "0"), (xt, "τ")],
        [("property P", [("dot", 280, "fg", "can be false"), ("arrow", xt, xe, "true in each state with now > τ", "goal")])],
        [("arrow:goal", "the property holds")],
        marks=[(xt, "τ")])


def confirm_fig():
    xg, xe, x1, x2, x3 = 200, 280, 390, 500, 610
    return bound_fig(
        "P5 on a time axis. The honest leader enters h at e, after GST, with tx pending. Each "
        "honest process sends a finalize vote by e + 2δ and has an output with tx by e + 3δ.",
        [(xg, "GST"), (xe, "e"), (x1, "e + δ"), (x2, "e + 2δ"), (x3, "e + 3δ")],
        [("Lₕ, honest", [("dot", xe, "prop", "enters h, tx pending")]),
         ("each honest q", [("dot", x2, "fin", "finalize vote"), ("goal", x3, "output with tx")])],
        [("dot:prop", "the leader enters"), ("dot:fin", "finalize vote"), ("diamond:goal", "the claim")],
        marks=[(xg, "GST")])


def eventually_fig():
    x0, xt, xi = 180, 290, 600
    return bound_fig(
        "From a time bound to eventually. The execution is non-Zeno, so some state ρᵢ has a clock "
        "above the bound τ. The property holds by τ, so it holds in ρᵢ.",
        [(x0, "0"), (xt, "τ"), (xi, "now[ρᵢ]")],
        [("clock", [("arrow", x0, xi, "the clock passes τ", "time")]),
         ("property", [("goal", xi, "holds in ρᵢ")])],
        [("arrow:time", "the clock"), ("diamond:goal", "the claim")],
        marks=[(xt, "τ")])


def liveness_claims():
    return claim_figure("liveness_claims",
                        "The claims of the liveness proof. P2 and P4 use P1, P3 uses P2, and "
                        "P5 uses P3. The three theorems use P5, and P7 and P8 use P4. P9 uses "
                        "the three theorems. The figure has no arrow for the other uses of P1 "
                        "and P2.",
                        {"P1": ("synchronized", "iterations (Lemma 4)"),
                         "P2": ("honest leader:", "next iteration"),
                         "P4": ("faulty leader", "(Lemma 6)"),
                         "P3": ("honest leader:", "finalized block"),
                         "P5": ("the output", "has the transaction"),
                         "P6": ("Theorem 3",),
                         "P7": ("Theorem 4,", "one schedule"),
                         "P8": ("Theorem 5,", "one schedule"),
                         "P9": ("the ◇ forms",)},
                        goal="P9")

# The figures of the counting document

def counting_claims():
    return claim_figure("counting_claims",
                        "The claims of the counting proofs. K2 and K3 use K1, and K4 uses K3. "
                        "K5 uses K4, K6 uses K4 and K5, and K7 uses K6.",
                        {"K1": ("faulty leaders", "from a position"),
                         "K2": ("Theorem 4,", "the count"),
                         "K3": ("faulty leaders", "from the start"),
                         "K4": ("the sum of X",),
                         "K5": ("the mean of X", "is at most 1/2"),
                         "K6": ("the sum of", "the delays"),
                         "K7": ("Theorem 5,", "the mean delay")},
                        goal="K7")


def theorem5_bound_fig():
    xv, xe, xd = 230, 480, 600
    return bound_fig(
        "The delay of one schedule on a time axis. Each honest process entered v by tᵥ. P4 "
        "adds one iteration in each 3Δ + δ, up to the honest leader of v + X. P5 gives the "
        "output 3δ later, so T is at most tᵥ + 3δ + X(3Δ + δ).",
        [(xv, "tᵥ"), (xe, "tᵥ + X(3Δ + δ)"), (xd, "tᵥ + 3δ + X(3Δ + δ)")],
        [("each honest q", [("dot", xv, "fg", "entered v"), ("arrow", xv, xe, "X(3Δ + δ)", "time"),
                            ("dot", xe, "fg", "entered v + X")]),
         ("Lᵥ₊ₓ, honest", [("dot", xe, "prop", "enters, proposes"), ("arrow", xe, xd, "3δ", "fin"),
                           ("goal", xd, "T ≤ this time")])],
        [("dot:fg", "entered"), ("arrow:time", "P4: the next iteration"),
         ("arrow:fin", "P5: the output 3δ later"), ("diamond:goal", "the bound of T")])


def theorem5_cex():
    x0, x30, x60, xg, xa, x131, xb = 170, 250, 330, 450, 515, 620, 690
    return bound_fig(
        "The counterexample to Theorem 5 of the paper, with δ = 1, Δ = 10, GST = 100, and "
        "honest leaders after L₂. In case A, L₂ is honest, the processes enter 2 by time 30, "
        "and the timers of 2 fire by 60. They enter 3 at GST with no finalize vote for 2. In "
        "case B, L₂ is faulty, the processes enter 2 at GST, and they enter 3 at 131.",
        [(x0, "0"), (x30, "30"), (x60, "60"), (xg, "GST = 100"), (xa, "103"), (x131, "131"), (xb, "134")],
        [("case A: L₂ honest", [("dot", x30, "fg", "enter 2"), ("timer", x30, x60, "timers of 2"),
                                ("dot", xg, "fg", "enter 3"), ("arrow", xg, xa, "3δ", "fin"),
                                ("goal", xa, "output")]),
         ("case B: L₂ faulty", [("dot", xg, "fg", "enter 2"), ("timer", xg, x131, "timers of 2: 3Δ"),
                                ("dot", x131, "fg", "enter 3"), ("arrow", x131, xb, "3δ", "fin"),
                                ("goal", xb, "output")])],
        [("dot:fg", "the honest processes enter"), ("arrow:fin", "the output 3δ later"),
         ("diamond:goal", "each honest output has tx")])

DIAGRAMS = {
    "chain_fig": chain_fig,
    "deadline_fig": deadline_fig,
    "async_run": async_run,
    "psync_run": psync_run,
    "consistency_claims": consistency_claims,
    "lemma4_fig": lemma4_fig,
    "lemma5a_fig": lemma5a_fig,
    "lemma5b_fig": lemma5b_fig,
    "lemma5_cex": lemma5_cex,
    "lemma6_fig": lemma6_fig,
    "theorem3_fig": theorem3_fig,
    "theorem4a_fig": theorem4a_fig,
    "theorem5_fig": theorem5_fig,
    "liveness_claims": liveness_claims,
    "by_fig": by_fig,
    "confirm_fig": confirm_fig,
    "eventually_fig": eventually_fig,
    "counting_claims": counting_claims,
    "theorem5_bound_fig": theorem5_bound_fig,
    "theorem5_cex": theorem5_cex,
}
