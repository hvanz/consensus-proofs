"""Helpers for self-contained dark-mode HTML pages with inline SVG diagrams.

Copy this file next to the generator script, then:

    import diagram_lib as D
    D.NAMES.update(var={"phase", "wal"}, act={"Restart"}, con={"MaxCrashes"})
    s = D.Svg(1200, 400, "Architecture")
    s.box(20, 20, 300, 120, "node", "Node", ["phase", "wal"])
    D.write_page("out.html", "Title of the page", body_html)   # body uses {fig(s)}
    D.check("out.html")                                        # parse + screenshot each SVG

Names in diagram text and in <code> are colored by kind. Only the names in
NAMES are colored, so English words stay plain.
"""
import html
import os
import re
import subprocess
import xml.dom.minidom

# Kinds of names. Fill the sets for the project. Order sets the priority.
NAMES = {"var": set(), "con": set(), "act": set(), "op": set(), "val": set(),
         "mod": set(), "par": set(), "code": set()}
# Regexes of English uses of words that are also names (e.g. r"height(?= \d)").
EXCL = []
# Names that are never colored (for example configuration names).
PLAIN = set()
# Text classes that are never highlighted (status text).
SKIP = {"ok", "bad", "bd"}
TOK = re.compile(r"<<>>|[A-Za-z_]\w*\.\w+|[A-Za-z_]\w*(?:::[A-Za-z_]\w*)*")
warn = []


def esc(s):
    return html.escape(s, quote=False)


def tw(s, size=12):
    """Width of monospace text."""
    return len(s) * 0.6 * size


def kind(w):
    if w in PLAIN:
        return None
    for k, names in NAMES.items():
        if w in names:
            return k
    if "::" in w or re.fullmatch(r"[a-z][a-z0-9]*(_[a-z0-9]+)+", w):
        return "code"
    return None


def hl(t, mode="svg"):
    """Escape t and wrap each known name in a <tspan> (SVG) or <span> (HTML)."""
    ex = [m.span() for p in EXCL for m in re.finditer(p, t)]
    tag = "tspan" if mode == "svg" else "span"
    out, i = [], 0
    for m in TOK.finditer(t):
        a, b = m.span()
        k = kind(m.group())
        # A name after "." is a record field. A name between two "/" is a directory.
        if (k is None or (a > 0 and t[a - 1] == ".")
                or (a > 0 and t[a - 1] == "/" and b < len(t) and t[b] == "/")
                or any(x <= a < y for x, y in ex)):
            continue
        out += [esc(t[i:a]), f'<{tag} class="n-{k}">{esc(m.group())}</{tag}>']
        i = b
    out.append(esc(t[i:]))
    return "".join(out)


COLS = {"g": "#b1bac4", "r": "#ff7b72", "b": "#58a6ff", "o": "#f0883e", "k": "#56d364",
        "y": "#e3b341", "p": "#bc8cff", "c": "#39c5cf"}
DEFS = "<defs>" + "".join(
    f'<marker id="m{k}" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="8" markerHeight="8" orient="auto">'
    f'<path d="M0,0 L10,5 L0,10 z" fill="{v}"/></marker>'
    f'<marker id="m{k}s" viewBox="0 0 10 10" refX="1" refY="5" markerWidth="8" markerHeight="8" '
    f'orient="auto-start-reverse"><path d="M0,0 L10,5 L0,10 z" fill="{v}"/></marker>'
    for k, v in COLS.items()) + "</defs>"


class Svg:
    """An SVG canvas. Box classes and arrow colors are in CSS below."""

    def __init__(s, w, h, name):
        s.w, s.h, s.name, s.o = w, h, name, []

    def add(s, x):
        s.o.append(x)

    def text(s, x, y, t, cls="t", anchor="start", size=None):
        st = f' style="font-size:{size}px"' if size else ""
        body = esc(t) if SKIP & set(cls.split()) else hl(t)
        s.add(f'<text x="{x}" y="{y}" class="{cls}" text-anchor="{anchor}"{st}>{body}</text>')

    def box(s, x, y, w, h, cls, title, lines=(), dashed=False, lh=17):
        """A titled box. A line can be (text_class, text)."""
        d = ' stroke-dasharray="6 4"' if dashed else ""
        s.add(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="8" class="b {cls}"{d}/>')
        s.text(x + 10, y + 20, title, "ttl")
        if tw(title) + 20 > w:
            warn.append((s.name, "title too wide", title))
        yy = y + 26
        for ln in lines:
            yy += lh
            c, ln = ln if isinstance(ln, tuple) else ("t", ln)
            s.text(x + 10, yy, ln, c)
            if tw(ln) + 20 > w:
                warn.append((s.name, "line too wide", ln))
        if yy + 8 > y + h:
            warn.append((s.name, "box too short", title))

    def label(s, x, y, t, anchor="middle", cls="lb"):
        """Text on a dark background, for arrow labels."""
        w = tw(t) + 8
        x0 = x - w / 2 if anchor == "middle" else (x - 4 if anchor == "start" else x - w + 4)
        s.add(f'<rect x="{x0:.0f}" y="{y - 12}" width="{w:.0f}" height="17" rx="3" class="lbbg"/>')
        s.text(x, y, t, cls, anchor)

    def arrow(s, pts, col="g", dashed=False, both=False):
        d = "M" + " L".join(f"{a},{b}" for a, b in pts)
        da = ' stroke-dasharray="6 4"' if dashed else ""
        ms = f' marker-start="url(#m{col}s)"' if both else ""
        s.add(f'<path d="{d}" class="ar c{col}"{da} marker-end="url(#m{col})"{ms}/>')

    def render(s):
        return (f'<svg viewBox="0 0 {s.w} {s.h}" xmlns="http://www.w3.org/2000/svg" role="img" '
                f'aria-label="{esc(s.name)}">' + DEFS + "".join(s.o) + "</svg>")


class Seq:
    """A sequence diagram: lanes, numbered bands, messages, notes and cell rows.

    lanes: [(x, title, box_class)]. cells_x: left edge of the cell rows (or None).
    Call band(), then msg()/note()/cells() for one row, then nl() to go down.
    """

    def __init__(s, name, lanes, width=1540, cells_x=None, cell_w=54, note_x=None):
        s.name, s.lanes, s.W, s.FX, s.CW = name, lanes, width, cells_x, cell_w
        s.NX = note_x or lanes[len(lanes) // 2][0]
        s.y, s.ops, s.bands = 76, [], []

    def band(s, t):
        if s.bands:
            s.bands[-1][1] = s.y - 10
        s.bands.append([s.y, None, t])
        s.y += 54

    def nl(s, dy=45):
        s.y += dy

    def msg(s, x1, x2, t, col="g", sub=None):
        y = s.y
        def f(v):
            v.arrow([(x1, y), (x2, y)], col)
            v.label((x1 + x2) / 2, y - 6, t)
            if sub:
                v.label((x1 + x2) / 2, y + 16, sub, "middle", "mu")
        s.ops.append(f)

    def note(s, t, cls="mach", w=330):
        y, x = s.y, s.NX
        s.ops.append(lambda v: (v.add(f'<rect x="{x - w // 2}" y="{y - 18}" width="{w}" height="28" '
                                      f'rx="6" class="b {cls}"/>'), v.text(x, y + 1, t, "t", "middle")))

    def cells(s, items, note=None):
        """items: [(text, cell_class)]. Cell classes: s, u, l, x, h, n (see CSS)."""
        y = s.y
        def f(v):
            x = s.FX
            for t, c in items:
                v.add(f'<rect x="{x}" y="{y - 13}" width="{s.CW}" height="24" rx="4" class="c {c}"/>')
                v.text(x + s.CW // 2, y + 3, t, "t", "middle", 10)
                if tw(t, 10) + 4 > s.CW:
                    warn.append((s.name, "cell text too wide", t))
                x += s.CW + 4
            if note:
                v.text(x + 6, y + 3, note, "mu")
        s.ops.append(f)

    def render(s, header=None):
        """header: optional (x, w, title, cls) box at the top for the cell column."""
        s.bands[-1][1] = s.y - 10
        h = s.y + 10
        v = Svg(s.W, h, s.name)
        for x, title, cls in s.lanes:
            bw = max(170, int(tw(title, 13)) + 24)
            v.box(x - bw // 2, 20, bw, 38, cls, title)
        if header:
            v.box(header[0], 20, header[1], 38, header[3], header[2])
        # Order: bands, then lifelines, then band titles on a background, so
        # that the lifelines are visible and do not cross the titles.
        for y0, y1, t in s.bands:
            v.add(f'<rect x="10" y="{y0}" width="{s.W - 20}" height="{y1 - y0}" rx="8" class="band"/>')
        for x, _, _ in s.lanes:
            v.add(f'<path d="M{x},58 L{x},{s.bands[-1][1]}" class="life"/>')
        for y0, y1, t in s.bands:
            v.add(f'<rect x="20" y="{y0 + 8}" width="{int(tw(t, 14)) + 8}" height="20" style="fill:#11161d;stroke:none"/>')
            v.text(24, y0 + 22, t, "hd")
        for f in s.ops:
            f(v)
        return v


CSS = """
:root{color-scheme:dark}
body{background:#0d1117;color:#e6edf3;font-family:-apple-system,"Segoe UI",Helvetica,Arial,sans-serif;margin:0;padding:24px 32px;line-height:1.5}
h1{font-size:28px;margin:0 0 8px}h2{font-size:21px;margin:44px 0 8px;border-bottom:1px solid #30363d;padding-bottom:6px}h3{font-size:17px;margin:28px 0 6px}
p,li{max-width:1100px;font-size:15px}code{font-family:ui-monospace,Menlo,Consolas,monospace;background:#161b22;padding:1px 5px;border-radius:4px;font-size:13px}
.fig{border:1px solid #30363d;border-radius:10px;padding:8px;margin:12px 0}
svg{width:100%;height:auto;display:block}
svg text{font-family:ui-monospace,Menlo,Consolas,"DejaVu Sans Mono",monospace;font-size:12px;fill:#e6edf3}
.t{fill:#e6edf3}.mu{fill:#9aa7b4}.ttl{font-weight:700;font-size:13px}.hd{font-weight:700;font-size:14px;fill:#9aa7b4}
svg text.ok{fill:#56d364}svg text.bad{fill:#ff7b72}svg text.bd{font-size:11px}
.lbbg{fill:#0d1117;opacity:.92}.band{fill:#11161d;stroke:#30363d}.sep{stroke:#30363d}.life{stroke:#6e7681;stroke-width:1.5;stroke-dasharray:6 4}
.b{stroke-width:1.6}
.disk{fill:#2b1d12;stroke:#f0883e}.node{fill:#0f2238;stroke:#58a6ff}.mach{fill:#22183a;stroke:#bc8cff}
.sig{fill:#2a2410;stroke:#e3b341}.net{fill:#0e2628;stroke:#39c5cf}.app{fill:#10260f;stroke:#56d364}
.ext{fill:#2a1423;stroke:#db61a2}.fail{fill:#2d1315;stroke:#ff7b72}.gh{fill:#1b1f24;stroke:#8b949e}.q{fill:#1c2128;stroke:#8b949e}
.ar{fill:none;stroke-width:1.8}.cg{stroke:#b1bac4}.cb{stroke:#58a6ff}.co{stroke:#f0883e}.cy{stroke:#e3b341}.cr{stroke:#ff7b72}
.ck{stroke:#56d364}.cp{stroke:#bc8cff}.cc{stroke:#39c5cf}
.c{stroke-width:1.4}.c.s{fill:#1a4d2a;stroke:#56d364}.c.u{fill:#5a3a12;stroke:#f0883e}.c.l{fill:none;stroke:#ff7b72;stroke-dasharray:5 3}
.c.n{fill:#12396b;stroke:#58a6ff}.c.h{fill:#2b1d12;stroke:#f0883e}.c.x{fill:#4a1d20;stroke:#ff7b72}
.legend{display:flex;flex-wrap:wrap;gap:8px 22px;margin:10px 0 18px}.legend span{font-size:13px;display:inline-flex;align-items:center;gap:6px}
.sw{width:16px;height:16px;border-radius:3px;border:2px solid;display:inline-block}.ln{width:26px;height:0;border-top:3px solid;display:inline-block}
.n-var{color:#ffa657;fill:#ffa657}.n-con{color:#79c0ff;fill:#79c0ff;font-style:italic}.n-act{color:#d2a8ff;fill:#d2a8ff}
.n-op{color:#39c5cf;fill:#39c5cf}.n-val{color:#f778ba;fill:#f778ba}.n-code{color:#e3b341;fill:#e3b341}.n-par{font-style:italic}.n-mod{font-weight:700}
table{border-collapse:collapse;margin:10px 0;font-size:14px}td,th{border:1px solid #30363d;padding:6px 10px;text-align:left;vertical-align:top}th{background:#161b22}
"""


def swatch(stroke, fill, t):
    return f'<span><i class="sw" style="background:{fill};border-color:{stroke}"></i>{t}</span>'


def line(color, t):
    return f'<span><i class="ln" style="border-color:{color}"></i>{t}</span>'


def legend(items):
    """items: HTML from swatch() and line()."""
    return '<div class="legend">' + "".join(items) + "</div>"


def names_legend(examples):
    """examples: [(kind, example_name, description)], e.g. ("var", "phase", "variable")."""
    return legend(f'<span><code class="nm"><span class="n-{k}">{esc(n)}</span></code> {d}</span>'
                  for k, n, d in examples)


def fig(s):
    """s: an Svg, a Seq, or SVG text."""
    while hasattr(s, "render"):
        s = s.render()
    return f'<div class="fig">{s}</div>'


def write_page(path, title, body):
    """Highlight the names in each plain <code>, then write a self-contained page."""
    body = re.sub(r"<code>(.*?)</code>",
                  lambda m: "<code>" + hl(html.unescape(m.group(1)), "html") + "</code>", body, flags=re.S)
    with open(path, "w") as f:
        f.write(f'<!DOCTYPE html><html lang="en"><head><meta charset="utf-8"><title>{esc(title)}</title>'
                f"<style>{CSS}</style></head><body>{body}</body></html>")
    for w in warn:
        print("WARN", *w)


CHROME = "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"


def check(path, outdir="/tmp/diagram-check", zoom=None):
    """Parse each SVG of the page, and write one PNG for each SVG. Returns the PNG paths.

    zoom=(svg_index, x, y, w, h) also writes zoom.png: that region at scale 2.
    A full screenshot is scaled down when you read it, and it hides small overlaps.
    Old PNGs are deleted first, so a stale image cannot look like a new one.
    """
    os.makedirs(outdir, exist_ok=True)
    for f in os.listdir(outdir):
        if f.endswith(".png"):
            os.remove(os.path.join(outdir, f))
    page = open(path).read()
    svgs = re.findall(r"<svg.*?</svg>", page, re.S)
    pngs = []
    for i, svg in enumerate(svgs):
        xml.dom.minidom.parseString(svg)
        w, h = map(float, re.search(r'viewBox="0 0 ([\d.]+) ([\d.]+)"', svg).groups())
        one = os.path.join(outdir, f"svg{i}.html")
        with open(one, "w") as f:
            f.write(f"<html><head><style>{CSS} body{{margin:0;padding:0}}</style></head><body>{svg}</body></html>")
        png = os.path.join(outdir, f"svg{i}.png")
        subprocess.run([CHROME, "--headless", "--disable-gpu", "--hide-scrollbars",
                        f"--window-size={int(w)},{int(h) + 10}", f"--screenshot={png}", "file://" + one],
                       capture_output=True)
        pngs.append(png)
    if zoom:
        i, x, y, w, h = zoom
        one = os.path.join(outdir, "zoom.html")
        with open(one, "w") as f:
            f.write(f"<html><head><style>{CSS} body{{margin:0;padding:0}}</style></head><body>"
                    f'<div style="width:{w}px;height:{h}px;overflow:hidden">'
                    f'<div style="margin:-{y}px 0 0 -{x}px;width:{re.search(r"viewBox=.0 0 ([\d.]+)", svgs[i]).group(1)}px">'
                    f"{svgs[i]}</div></div></body></html>")
        png = os.path.join(outdir, "zoom.png")
        subprocess.run([CHROME, "--headless", "--disable-gpu", "--hide-scrollbars", "--force-device-scale-factor=2",
                        f"--window-size={w},{h}", f"--screenshot={png}", "file://" + one], capture_output=True)
        pngs.append(png)
    print(f"{len(svgs)} SVGs parse; PNGs in {outdir}")
    return pngs
