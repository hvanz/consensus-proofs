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
    "proof_claims": {
        "edges": [("C1", "C3"), ("C2", "C3")],
        "implied": set(),
    },
}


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
# The figures of the example documents. Replace them with the figures of the project.
# --------------------------------------------------------------------------

def proof_claims():
    return claim_figure("proof_claims", "The claims of the proof. C3 uses C1 and C2.",
                        {"C1": ("received DATA", "was sent"),
                         "C2": ("ACK was for", "received DATA"),
                         "C3": ("ACK was for", "sent DATA")},
                        goal="C3")


def channel_run():
    s = Svg(720, 236, "One run of the model, with four numbered events. The sender sends two DATA "
                      "messages, and the receiver receives the first one and acknowledges it.")
    x0, x1, label_x = 120, 700, 104
    snd, rcv = 52, 142
    lanes(s, [(snd, "sender"), (rcv, "receiver")], x0, x1, label_x)
    e1, e2, e3, e4 = 180, 330, 450, 560
    s.line(e1, snd, e2 - 3, rcv - 5, "msgline s-data", "data")
    s.text(e1 + 26, snd + 50, rich([("⟨DATA, 1⟩", "")]), "small", raw=True)
    s.line(e2, rcv, e4 - 3, snd + 5, "msgline s-ack", "ack")
    s.text(e2 + 150, rcv - 14, rich([("⟨ACK, 1⟩", "")]), "small", raw=True)
    s.line(e3, snd, e3 + 160, snd + 52, "msgline s-data dash", "data")
    s.text(e3 + 120, snd + 22, rich([("⟨DATA, 2⟩", "")]), "small", raw=True)
    for n, (x, y) in enumerate([(e1, snd), (e2, rcv), (e3, snd), (e4, snd)], 1):
        badge(s, x, y - 20 if y == snd else y + 20, n)
    axis(s, x0, x1, 192, [])
    s.legend([("arrow:data", "DATA message"), ("arrow:ack", "ACK message"),
              ("dash:data", "in transit"), ("badge", "event")], 20, 228)
    return s.render()


DIAGRAMS = {
    "proof_claims": proof_claims,
    "channel_run": channel_run,
}
