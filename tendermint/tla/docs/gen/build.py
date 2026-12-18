"""Build the interactive dependency graph of the root theorem of a page (see pages.py).

Run extract.py first (it writes data-<page>.json). Then: python3 build.py [page].
Without a page, the script builds all pages. Then ste.py checks the prose of the pages.
Graphviz dot computes every layout here. The page only draws them.
"""
import html
import importlib
import json
import math
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import diagram_lib as DL  # noqa: E402
from pages import PAGES  # noqa: E402

# Without a page, build each page in its own process, then check the prose once (ste.py).
if len(sys.argv) < 2:
    for name in PAGES:
        if subprocess.run([sys.executable, os.path.abspath(__file__), name],
                          env=dict(os.environ, BUILD_CHILD="1")).returncode:
            sys.exit(1)
    import ste  # noqa: E402
    sys.exit(ste.main())
PAGE = sys.argv[1]
CFG = PAGES[PAGE]
C = importlib.import_module(CFG["content"])
PARTS, ROLE, MODDESC, PARTTAG = C.PARTS, C.ROLE, C.MODDESC, C.PARTTAG
# The ASSUME statements of these modules are leaves of the backbone (None: all modules).
LEAF_MODS = getattr(C, "LEAF_MODS", ("TendermintPartialSync",))
AXLABEL = getattr(C, "AXLABEL", "Assumptions of TendermintPartialSync and the TLAPS library")

# The TLA+ files are in the submodule external/formal-tendermint.
TLA = os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(HERE)))),
                   "external", "formal-tendermint", "tendermint", "tla")
OUT = os.path.join(os.path.dirname(HERE), CFG["out"])
D = json.load(open(os.path.join(HERE, f"data-{PAGE}.json")))
NODES, ROOT, MODINFO = D["nodes"], D["root"], D["mods"]
# git reads the submodule TLA, not a GIT_DIR from the environment (for example of a hook).
GIT_ENV = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
COMMIT = subprocess.run(["git", "-C", TLA, "log", "-1", "--format=%h %cs"],
                        capture_output=True, text=True, check=True, env=GIT_ENV).stdout.strip()

# ---- Module order (from the top of the argument to the bottom) ------------
TP = "TendermintPartialSyncTermination"
MOD_ORDER = [TP] + [TP + x for x in [
    "LockRetry", "Dominator", "Selection", "CrossRound", "Cascade", "CascadeCore", "CascadeRegion",
    "CascadeInvariants", "WithinRound", "RoundProgress", "NonZeno", "Base"]] + [
    "TendermintPartialSyncRefinement", "TendermintPartialSync", "TendermintByzantineRefinement",
    "TendermintByzantine", "TendermintOperationalRefinement", "TendermintOperational",
    "TendermintVotingProofs", "TendermintVoting", "FiniteSetTheorems", "NaturalsInduction"]
used_mods = {v["mod"] for v in NODES.values()}
assert used_mods <= set(MOD_ORDER), used_mods - set(MOD_ORDER)
MODS = [m for m in MOD_ORDER if m in used_mods]
MIDX = {m: i for i, m in enumerate(MODS)}


def short(m):
    return "..." + m[len(TP):] if m.startswith(TP) and m != TP else m


def mgroup(m):
    if m.startswith(TP):
        return "term"
    if m in ("FiniteSetTheorems", "NaturalsInduction"):
        return "lib"
    if m in ("TendermintPartialSync", "TendermintByzantine", "TendermintOperational", "TendermintVoting"):
        return "spec"
    return "safe"


KEYS = sorted(NODES, key=lambda k: (MIDX[NODES[k]["mod"]], NODES[k]["line"]))
IDX = {k: i for i, k in enumerate(KEYS)}
BYNAME = {}
for k in KEYS:
    BYNAME.setdefault(NODES[k]["name"], []).append(k)


def lookup(q):
    if "::" in q:
        assert q in NODES, q
        return q
    c = BYNAME.get(q, [])
    assert len(c) == 1, (q, c)
    return c[0]


# ---- Names by kind, for the colors ----------------------------------------
SPEC = open(os.path.join(TLA, "TendermintPartialSync.tla")).read()
VARS = set(re.findall(r"^\s+(\w+),?\s*\\\*", SPEC.split("VARIABLES", 1)[1].split("vars ==", 1)[0], re.M))
CONS = set(re.findall(r"^\s+(\w+)(?:\(_\))?,?\s*\\\*", SPEC.split("CONSTANTS", 1)[1].split("Honest ==", 1)[0], re.M))
ACTS = {"Tick", "Deliver", "FaultyStep", "Propose", "OnProposalNoPOL", "OnProposalWithPOL",
        "OnPrevoteQuorumValueFirstTime", "OnPrevoteQuorumValueLateUpdate", "OnPrevoteQuorumNil",
        "OnPrecommitQuorumValue", "OnTimeoutPropose", "OnTimeoutPrevote", "OnTimeoutPrecommit",
        "ScheduleTimeoutPrevote", "ScheduleTimeoutPrecommit", "SkipRound", "Next", "HonestNext",
        "HonestStep", "HonestAct", "Init", "Broadcast"}
VALS = {"nil", "OFF", "TRUE", "FALSE"}
DEFS = set()
for m in MODS:
    p = os.path.join(TLA, m + ".tla")
    if os.path.exists(p):
        DEFS |= set(re.findall(r"^([A-Za-z_]\w*)(?:\(.*?\))?\s*==", open(p).read(), re.M))
RESULTS = {v["name"] for v in NODES.values()}
OPS = (DEFS | RESULTS) - VARS - CONS - ACTS - VALS
MODNAMES = set(MODS) | {m[len(TP):] for m in MODS if m.startswith(TP) and m != TP}
assert {"now", "sentTime", "enteredAt"} <= VARS and {"Delta", "GST", "TDelta"} <= CONS, (VARS, CONS)
DL.NAMES.update(var=VARS, con=CONS, act=ACTS, op=OPS, val=VALS, mod=MODNAMES)
# English words that are also names: keep them plain in prose.
DL.EXCL += [r"\b(?:valid|round|step|locked|decision|timer|now)(?= (?:round|value|step|record))"]

PROSE_OK = {"GST", "Delta", "nil", "OFF"}


def hl_code(t):
    return DL.hl(t, "html")


def hl_comment(t):
    """Color only names that cannot be English words (CamelCase, digits, underscores)."""
    out, i = [], 0
    for m in DL.TOK.finditer(t):
        w = m.group()
        k = DL.kind(w)
        a, b = m.span()
        if k is None or k == "code" or (a > 0 and t[a - 1] == "."):
            continue
        if not (w in PROSE_OK or re.search(r"[a-z][A-Z]|[A-Z].*[A-Z]|\d|_", w)):
            continue
        out += [html.escape(t[i:a], quote=False), f'<span class="n-{k}">{html.escape(w, quote=False)}</span>']
        i = b
    out.append(html.escape(t[i:], quote=False))
    return "".join(out)


# ---- TLA+ symbols ----------------------------------------------------------
SYM = {"\\in": "∈", "\\notin": "∉", "\\A": "∀", "\\E": "∃", "\\X": "×", "\\times": "×",
       "\\subseteq": "⊆", "\\subset": "⊂", "\\supseteq": "⊇", "\\supset": "⊃",
       "\\cup": "∪", "\\union": "∪", "\\cap": "∩", "\\intersect": "∩",
       "\\leq": "≤", "\\geq": "≥", "\\lor": "∨", "\\land": "∧", "\\lnot": "¬", "\\neg": "¬",
       "\\equiv": "≡", "\\o": "∘", "\\circ": "∘", "\\cdot": "·", "\\/": "∨", "/\\": "∧"}
# Operators without a backslash. The lookarounds keep <=>, ~>, <<>> and >>= as they are.
SYMOPS = [(r"\[\]", "□"), (r"(?<!<)<>(?!>)", "◇"), (r"~(?!>)", "¬"), (r"(?<!>)>=", "≥"),
          (r"<=(?!>)", "≤"), (r"==", "≜")]
PATS = [(re.escape(k) + (r"\b" if k[-1].isalpha() else ""), v)
        for k, v in sorted(SYM.items(), key=lambda kv: -len(kv[0]))] + SYMOPS
SYMRE = re.compile("|".join(f"({p})" for p, _ in PATS))
SYMOF = [v for _, v in PATS]
SYMCH = re.compile("[" + "".join(sorted(set(SYMOF))) + "]")


def sym(m):
    return SYMOF[m.lastindex - 1]


def sym_plain(t):
    return SYMRE.sub(sym, t)


def sym_aligned(t):
    """Replace the operators with symbols. Each line starts below the same token as in the source."""
    src, out, maps = t.split("\n"), [], []
    for ln in src:
        k = len(ln) - len(ln.lstrip(" "))
        ind = next((m[k] for pl, m in zip(reversed(src[:len(out)]), reversed(maps))
                    if len(pl) > k and len(pl) - len(pl.lstrip(" ")) <= k), k)
        m, d, col, pos = [min(c, ind) for c in range(k)], [" " * ind], ind, k
        for x in SYMRE.finditer(ln, k):
            seg = ln[pos:x.start()]
            m += range(col, col + len(seg))
            m += [col + len(seg)] * len(x.group())
            d += [seg, sym(x)]
            col += len(seg) + 1
            pos = x.end()
        seg = ln[pos:]
        m += range(col, col + len(seg))
        d.append(seg)
        maps.append(m)
        out.append("".join(d))
    return "\n".join(out)


def code_html(t):
    """A statement: each symbol is one character wide, so that the columns stay aligned."""
    return SYMCH.sub(lambda m: f'<span class="sy">{m.group()}</span>', hl_code(sym_aligned(t)))


# ---- Definitions ------------------------------------------------------------
# A name in a statement or a definition links to its definition. Private-use characters mark the
# links before hl_code colors the names, because hl_code escapes the text.
CHAIN = re.compile(r"(?<![\w.!\\])[A-Za-z_]\w*(?:![A-Za-z_]\w*)*")
CMT = re.compile(r"\\\*.*|\(\*.*?\*\)", re.S)
LA, LB, LC = "\ue000", "\ue001", "\ue002"
DEFS_IN = D["defs"]
DKEYS = sorted(DEFS_IN, key=lambda k: (DEFS_IN[k]["mod"], DEFS_IN[k]["line"]))
DIDX = {k: i for i, k in enumerate(DKEYS)}
DMODS = sorted({d["mod"] for d in DEFS_IN.values()})


def linked_code(t, refs):
    """A statement or a definition, as code_html, with a link on each name that has a definition."""
    t = sym_aligned(t)
    cm = [m.span() for m in CMT.finditer(t)]
    out, i = [], 0
    for m in CHAIN.finditer(t):
        keys = refs.get(m.group())
        if not keys or any(a <= m.start() < b for a, b in cm):
            continue
        parts = [f"{LA}{DIDX[k]}{LB}{p}{LC}" if k else p for p, k in zip(m.group().split("!"), keys)]
        out += [t[i:m.start()], "!".join(parts)]
        i = m.end()
    out.append(t[i:])
    h = re.sub(LA + r"(\d+)" + LB, r'<a class="dl" data-def="\1">', hl_code("".join(out))).replace(LC, "</a>")
    assert LA not in h and LB not in h and LC not in h, t
    return SYMCH.sub(lambda m: f'<span class="sy">{m.group()}</span>', h)


def uses(refs):
    """The definitions of a text, in the order of first occurrence: [index, name as written]."""
    out, seen = [], set()
    for t, keys in refs.items():
        parts = t.split("!")
        for n, k in enumerate(keys):
            if k and k not in seen:
                seen.add(k)
                out.append([DIDX[k], "!".join(parts[:n + 1])])
    return out


def prose(t):
    """Backticks to colored <code>."""
    parts = re.split(r"`([^`]*)`", sym_plain(t))
    return "".join(html.escape(p, quote=False) if i % 2 == 0 else f"<code>{hl_code(p)}</code>"
                   for i, p in enumerate(parts))


# ---- Backbone ---------------------------------------------------------------
PART_OF = {}
for key, label, names in PARTS:
    for n in names:
        PART_OF[lookup(n)] = key
BB = set(PART_OF)


def contract(keep):
    """Edges A -> B between kept nodes: the proof of B reaches A through nodes not kept."""
    E = {}
    for b in keep:
        seen, st = set(), list(NODES[b]["deps"])
        while st:
            n = st.pop()
            if n in seen:
                continue
            seen.add(n)
            if n in keep:
                E[(n, b)] = n in NODES[b]["deps"]
            else:
                st += NODES[n]["deps"]
    return E


# The axioms and library leaves that the backbone reaches.
def leaf(k):
    v = NODES[k]
    return (v["kind"] == "ASSUME" and (LEAF_MODS is None or v["mod"] in LEAF_MODS)) or v["lib"]


reach_leaves = set()
for b in BB:
    seen, st = set(), list(NODES[b]["deps"])
    while st:
        n = st.pop()
        if n in seen:
            continue
        seen.add(n)
        if leaf(n):
            reach_leaves.add(n)
        elif n not in BB:
            st += NODES[n]["deps"]
for k in reach_leaves:
    PART_OF[k] = "ax"
BBKEEP = BB | reach_leaves
# Auxiliary lemmas: THEOREM or LEMMA whose proof has no steps (one BY or OBVIOUS).
# The backbone results and TerminationThm are never auxiliary.
AUX = {k for k, v in NODES.items() if v.get("pk") and v["steps"] == 0 and k not in BB and k != ROOT}
BBE = contract(BBKEEP)


def reduce_leaf_edges(E, keep):
    """Drop an edge from an axiom or library leaf when a longer backbone path gives the same order."""
    succ = {}
    for (a, b) in E:
        succ.setdefault(a, set()).add(b)

    def reach(a, skip):
        seen, st = set(), [x for x in succ.get(a, ()) if (a, x) != skip]
        while st:
            n = st.pop()
            if n in seen:
                continue
            seen.add(n)
            st += succ.get(n, ())
        return seen
    out = {}
    for (a, b), direct in E.items():
        if leaf(a) and b in reach(a, (a, b)):
            continue
        out[(a, b)] = direct
    return out


BBE = reduce_leaf_edges(BBE, BBKEEP)


def ptag(k):
    p = PART_OF[k]
    return "lib" if p == "ax" and NODES[k]["lib"] else p
PARTS_ALL = PARTS + [("ax", AXLABEL, [])]

# ---- Proof obligations -----------------------------------------------------
KINDCODE = {"THEOREM": "T", "LEMMA": "L", "COROLLARY": "L", "PROPOSITION": "L", "ASSUME": "A",
            "ASSUMPTION": "A", "AXIOM": "A"}
POF = os.path.join(HERE, "po.json")
PO = json.load(open(POF)) if os.path.exists(POF) else None


def o_of(k):
    """Count of a result. None for an ASSUME, a library theorem, or without po.json."""
    v = NODES[k]
    if not PO or v["lib"] or KINDCODE[v["kind"]] == "A":
        return None
    return PO["results"].get(k, 0)


def mo_of(m):
    """Count of a module: the total of its results in the graph."""
    if not PO or m not in PO["modules"]:
        return None
    return sum(o_of(k) or 0 for k in KEYS if NODES[k]["mod"] == m)


def cnt(nid):
    return mo_of(MODS[int(nid[1:])]) if nid[0] == "m" else o_of(KEYS[int(nid[1:])])


# ---- Graphviz ---------------------------------------------------------------
RANKDIR = os.environ.get("RANKDIR", "LR")
UNFLAT = os.environ.get("UNFLAT", "")
HUBFREE = os.environ.get("HUBFREE", "1") == "1"
CW, TW = 7.3, 6.1   # px per character: name at 12px, tag at 10px


SK = 15     # side of the square of one proof obligation: the area is proportional to the count
MINF = 9    # smallest font size of a name in its square
GAP = 3


def box(name, tag):
    w = max(len(name) * CW, len(tag) * TW if tag else 0) + 20
    return w, (38 if tag else 24)


def half(o):
    """Half side of the square of a count. 0 means a small circle (no count)."""
    return round(SK * math.sqrt(o) / 2, 1) if o else 0


def inside(name, o):
    """The name fits in the square with a font size of MINF or more. The page then draws it in the square."""
    return 2 * half(o) >= len(name) * CW * MINF / 12 + 8


def sized_box(name, tag, o):
    """Square at the center. All sized layouts go left to right. If the name does not fit in the square,
    the label is below the square, with free space of the same height above."""
    lw = max(len(name) * CW, len(tag) * TW if tag else 0)
    lh = 26 if tag else 14
    s = max(half(o), 3)
    if inside(name, o):
        return 2 * s + 6, 2 * s + 6
    return max(2 * s, lw) + 8, 2 * (lh + GAP) + 2 * s


def clip(p, c, s):
    """The point on the square with center c and half side s, on the line from c to p."""
    dx, dy = p[0] - c[0], p[1] - c[1]
    m = max(abs(dx), abs(dy))
    if m <= s:
        return p
    return (round(c[0] + dx * s / m, 1), round(c[1] + dy * s / m, 1))


def q(s):
    return '"' + s.replace('"', '\\"') + '"'


def layout(nodes, edges, clusters=(), ranksep=0.6, nodesep=0.1, rankdir=None, unflat=None, minrank=(),
           sizes=None, halfs=None, hubfree=HUBFREE):
    """nodes: [(id, name, tag, cluster)], edges: [(a, b, attrs)], clusters: [(cid, label)].
    Returns (W, H, {id: (x, y, w, h)}, [(a, b, d)], [(x, y, w, h, label)])."""
    size = {}
    lines = [f"digraph G {{ rankdir={rankdir or RANKDIR}; newrank=true; nodesep={nodesep}; ranksep={ranksep};",
             'graph [fontname="Courier", fontsize=13];',
             'node [shape=box, fixedsize=true, label="", fontname="Courier"]; edge [arrowsize=0.6];']
    bycl = {}
    for nid, name, tag, cl in nodes:
        w, h = sizes[nid] if sizes else box(name, tag)
        size[nid] = (w, h)
        bycl.setdefault(cl, []).append(f"{q(nid)} [width={w / 72:.3f}, height={h / 72:.3f}];")
    for cid, label in clusters:
        if cid in bycl:
            lines.append(f'subgraph {q("cluster_" + cid)} {{ label={q(label)}; labeljust=l; margin=12;')
            lines += bycl.pop(cid)
            lines.append("}")
    for rest in bycl.values():
        lines += rest
    if minrank:
        lines.append("{ rank=min; " + " ".join(q(x) for x in minrank) + " }")
    outdeg = {}
    for a, b, attrs in edges:
        outdeg[a] = outdeg.get(a, 0) + 1
    for a, b, attrs in edges:
        if hubfree and outdeg[a] >= 10:
            attrs = "[" + ", ".join(x for x in [attrs.strip("[]"), "constraint=false"] if x) + "]"
        lines.append(f"{q(a)} -> {q(b)} {attrs};")
    lines.append("}")
    src = "\n".join(lines)
    if unflat or UNFLAT:
        src = subprocess.run(["unflatten"] + (unflat or UNFLAT).split(), input=src, capture_output=True, text=True).stdout
    r = subprocess.run(["dot", "-Tjson"], input=src, capture_output=True, text=True)
    if r.returncode:
        raise SystemExit(r.stderr)
    g = json.loads(r.stdout)
    x0, y0, x1, y1 = map(float, g["bb"].split(","))
    P = 10
    W, H = x1 - x0 + 2 * P, y1 - y0 + 2 * P
    tx = lambda x: round(float(x) - x0 + P, 1)  # noqa: E731
    ty = lambda y: round(y1 - float(y) + P, 1)  # noqa: E731
    gv = {o["_gvid"]: o for o in g.get("objects", [])}
    pos, cls = {}, []
    for o in g.get("objects", []):
        if o.get("name", "").startswith("cluster_"):
            bx0, by0, bx1, by1 = map(float, o["bb"].split(","))
            lx, ly = o["lp"].split(",") if "lp" in o else (bx0, by1)
            cls.append((tx(bx0), ty(by1), round(bx1 - bx0, 1), round(by1 - by0, 1), o["name"][8:], tx(lx), ty(ly)))
        elif "pos" in o:
            x, y = o["pos"].split(",")
            w, h = size[o["name"]]
            pos[o["name"]] = (tx(x), ty(y), w, h)
    out = []
    for e in g.get("edges", []):
        pts, end = [], None
        for tok in e["pos"].split():
            if tok.startswith("e,"):
                _, x, y = tok.split(",")
                end = (tx(x), ty(y))
            elif tok.startswith("s,"):
                continue
            else:
                x, y = tok.split(",")
                pts.append((tx(x), ty(y)))
        d = f"M{pts[0][0]},{pts[0][1]}"
        for i in range(1, len(pts) - 2, 3):
            d += "C" + " ".join(f"{p[0]},{p[1]}" for p in pts[i:i + 3])
        if end:
            d += f"L{end[0]},{end[1]}"
        a, b = gv[e["tail"]]["name"], gv[e["head"]]["name"]
        if halfs is not None:  # continue the edge from the node box to the square
            q0 = clip(pts[0], pos[a][:2], max(halfs[a], 3))
            q1 = clip(end or pts[-1], pos[b][:2], max(halfs[b], 3))
            d = f"M{q0[0]},{q0[1]}L" + d[1:] + f"L{q1[0]},{q1[1]}"
        out.append((a, b, d))
    return round(W, 1), round(H, 1), pos, out, cls


def rid(k):
    return f"r{IDX[k]}"


VIEWS = {}


def pack(W, H, pos, edges, cls, stubs=(), extra=None, halfs=None, ins=None):
    v = {"w": W, "h": H,
         "nodes": [[nid, x, y, w, h, 1 if nid in stubs else 0] + ([halfs[nid], int(ins[nid])] if halfs else [])
                   for nid, (x, y, w, h) in pos.items()],
         "edges": [[a, b, d] + ([extra[(a, b)]] if extra else []) for a, b, d in sorted(edges)],
         "clusters": [list(c) for c in cls]}
    return v


MCOUNT = {}
for k, v in NODES.items():
    for dkey in v["deps"]:
        a, b = NODES[dkey]["mod"], v["mod"]
        if a != b:
            MCOUNT[(a, b)] = MCOUNT.get((a, b), 0) + 1
MGROUPS = [("term", "Termination proof"), ("safe", "Safety: the refinement chain"),
           ("spec", "Specifications"), ("lib", "TLAPS library")]

# Space between the levels and between the nodes of a level in the modules view, in inches.
# The sized layout goes left to right: the long chain of termination modules becomes a row.
MSEP = {False: (0.8, 0.4), True: (1.1, 0.6)}
# Backbone. The sized nodes are tall, so the sized layout uses less space in a column and more between columns.
BBSEP = {False: dict(ranksep=0.7, nodesep=0.12), True: dict(ranksep=1.2, nodesep=0.05, hubfree=False)}

# Each view has a normal layout, and a layout with the sizes of the proof obligations ("@s").
for sized in ((False, True) if PO else (False,)):
    suf = "@s" if sized else ""

    def lay(nodes, edges, clusters=(), **kw):
        if not sized:
            return (*layout(nodes, edges, clusters, **kw), None, None)
        halfs = {nid: half(cnt(nid)) for nid, *_ in nodes}
        ins = {nid: inside(name, cnt(nid)) for nid, name, *_ in nodes}
        sizes = {nid: sized_box(name, tag, cnt(nid)) for nid, name, tag, _ in nodes}
        return (*layout(nodes, edges, clusters, sizes=sizes, halfs=halfs, **kw), halfs, ins)

    # 1. Modules view.
    nodes = [(f"m{MIDX[m]}", short(m), "0000 results", mgroup(m)) for m in MODS]
    edges = [(f"m{MIDX[a]}", f"m{MIDX[b]}", f"[penwidth={1 + math.log2(c):.1f}]") for (a, b), c in MCOUNT.items()]
    W, H, pos, E, cls, hv, hi = lay(nodes, edges, MGROUPS, rankdir="LR" if sized else "BT", hubfree=False,
                                ranksep=MSEP[sized][0], nodesep=MSEP[sized][1])
    VIEWS["modules" + suf] = pack(W, H, pos, E, cls, halfs=hv, ins=hi,
                                  extra={(f"m{MIDX[a]}", f"m{MIDX[b]}"): c for (a, b), c in MCOUNT.items()})

    # 2. Backbone view.
    nodes = [(rid(k), NODES[k]["name"], PARTTAG[ptag(k)], "") for k in sorted(BBKEEP, key=IDX.get)]
    edges = [(rid(a), rid(b), "" if direct else "[style=dashed]") for (a, b), direct in BBE.items()]
    W, H, pos, E, cls, hv, hi = lay(nodes, edges, (), **BBSEP[sized],
                                    minrank=[rid(k) for k in sorted(reach_leaves, key=IDX.get)])
    VIEWS["backbone" + suf] = pack(W, H, pos, E, cls, halfs=hv, ins=hi,
                                   extra={(rid(a), rid(b)): int(d) for (a, b), d in BBE.items()})

    # 3. Module views, without and with the premises from other modules.
    for m in MODS:
        inner = [k for k in KEYS if NODES[k]["mod"] == m]
        iset = set(inner)
        for ext in (0, 1):
            nodes = [(rid(k), NODES[k]["name"], "", "") for k in inner]
            edges = [(rid(dk), rid(k), "") for k in inner for dk in NODES[k]["deps"] if dk in iset]
            stubs = set()
            if ext:
                ex = sorted({dk for k in inner for dk in NODES[k]["deps"] if dk not in iset}, key=IDX.get)
                nodes += [(rid(dk), NODES[dk]["name"], short(NODES[dk]["mod"]), f"x{MIDX[NODES[dk]['mod']]}") for dk in ex]
                stubs = {rid(dk) for dk in ex}
                edges += [(rid(dk), rid(k), "[style=dashed]") for k in inner for dk in NODES[k]["deps"] if dk not in iset]
            clusters = [(f"x{MIDX[x]}", short(x)) for x in MODS if x != m]
            W, H, pos, E, cls, hv, hi = lay(nodes, edges, clusters if ext else ())
            VIEWS[f"{MIDX[m]}" + (":x" if ext else "") + suf] = pack(W, H, pos, E, cls, stubs=stubs, halfs=hv, ins=hi)
            if not iset & AUX:
                continue
            # The same view without the auxiliary lemmas ("-h"). If A reaches B only through hidden
            # lemmas, the edge from A to B is indirect (extra 0, dashed).
            keep = [k for k in inner if k not in AUX]
            kset, direct, stubs = set(keep), {}, set()
            for b in keep:
                seen, stack = set(), [(d, 1) for d in NODES[b]["deps"]]
                while stack:
                    d, dr = stack.pop()
                    if (d, dr) in seen:
                        continue
                    seen.add((d, dr))
                    if d in kset or (d not in iset and ext and d not in AUX):
                        direct[(d, b)] = max(direct.get((d, b), 0), dr)
                        if d not in iset:
                            stubs.add(d)
                    elif d in iset:
                        stack += [(x, 0) for x in NODES[d]["deps"]]
            nodes = [(rid(k), NODES[k]["name"], "", "") for k in keep]
            nodes += [(rid(dk), NODES[dk]["name"], short(NODES[dk]["mod"]), f"x{MIDX[NODES[dk]['mod']]}")
                      for dk in sorted(stubs, key=IDX.get)]
            edges = [(rid(a), rid(b), "" if dr else "[style=dashed]") for (a, b), dr in direct.items()]
            W, H, pos, E, cls, hv, hi = lay(nodes, edges, clusters if ext else ())
            VIEWS[f"{MIDX[m]}" + (":x" if ext else "") + "-h" + suf] = pack(
                W, H, pos, E, cls, stubs={rid(d) for d in stubs}, halfs=hv, ins=hi,
                extra={(rid(a), rid(b)): dr for (a, b), dr in direct.items()})
        print("layout", short(m) + suf, len(inner), file=sys.stderr)

# ---- Data for the page -----------------------------------------------------
def role(k):
    """The role of a backbone result: keyed by "Module::Name", or by the name alone."""
    return ROLE.get(k) or ROLE.get(NODES[k]["name"])


nodes_out = []
for k in KEYS:
    v = NODES[k]
    nodes_out.append({
        "n": v["name"], "k": "lib" if v["lib"] else KINDCODE[v["kind"]], "kw": v["kind"], "m": MIDX[v["mod"]],
        "l": v["line"], "s": linked_code(v["stmt"], v["refs"]), "c": hl_comment(sym_plain(v["comment"])),
        "d": [IDX[x] for x in v["deps"]],
        "r": prose(role(k)) if (k in BB and role(k)) else "",
        "p": PART_OF.get(k, ""),
        "pk": v.get("pk", ""), "ns": v["steps"], "aux": int(k in AUX),
    })
    if v["refs"]:
        nodes_out[-1]["u"] = uses(v["refs"])
    if o_of(k) is not None:
        nodes_out[-1]["o"] = o_of(k)
    if v.get("ind"):
        nodes_out[-1]["i"] = v["ind"]
        if "inv" in v["ind"]:  # the step lemmas: premises that assume [Next]_vars
            nodes_out[-1]["st"] = [IDX[d] for d in v["deps"] if re.search(r"\[Next\]_vars", NODES[d]["stmt"])]
defs_out = []
for k in DKEYS:
    d = DEFS_IN[k]
    defs_out.append({"n": d["name"], "m": DMODS.index(d["mod"]), "l": d["line"],
                     "s": linked_code(d["text"], d["refs"]), "c": hl_comment(sym_plain(d["comment"]))})
    if d["refs"]:
        defs_out[-1]["u"] = uses(d["refs"])
dmods_out = [[short(m) if m in MIDX else m, (m + ".tla") if os.path.exists(os.path.join(TLA, m + ".tla")) else ""]
             for m in DMODS]
missing = [k for k in BB if not role(k)]
assert not missing, missing
mods_out = [{"name": m, "short": short(m), "g": mgroup(m), "desc": prose(MODDESC.get(m, "")),
             "lib": MODINFO.get(m, {}).get("lib", False),
             "ext": MODINFO.get(m, {}).get("extends", []),
             "file": (m + ".tla") if os.path.exists(os.path.join(TLA, m + ".tla")) else ""} for m in MODS]
if PO:
    for mi, mo in enumerate(mods_out):
        if mo["name"] in PO["modules"]:
            mo["o"] = mo_of(mo["name"])
            mo["ot"] = PO["modules"][mo["name"]]["toolbox"]
assert all(MODDESC.get(m) for m in MODS), [m for m in MODS if not MODDESC.get(m)]
parts_out = {k: lab for k, lab, _ in PARTS_ALL}
ptag_out = {str(IDX[k]): ptag(k) for k in BBKEEP}
counts = {"nodes": len(KEYS), "edges": sum(len(v["deps"]) for v in NODES.values()),
          "mods": len(MODS), "bb": len(BB), "ax": len(reach_leaves),
          "thm": sum(1 for v in NODES.values() if v["kind"] == "THEOREM"),
          "lem": sum(1 for v in NODES.values() if v["kind"] in ("LEMMA", "COROLLARY", "PROPOSITION")),
          "asm": sum(1 for v in NODES.values() if v["kind"] == "ASSUME")}
counts["aux"] = len(AUX)
for kind in ("inv", "nat", "set"):
    counts["ind_" + kind] = sum(1 for v in NODES.values() if kind in v.get("ind", []))
if PO:
    pm = [PO["modules"][m] for m in MODS if m in PO["modules"]]
    counts.update({f"po_{k}": sum(m[k] or 0 for m in pm) for k in ("toolbox", "summary")})
    counts["po_assigned"] = sum(o_of(k) or 0 for k in KEYS)
    counts["po_mods"] = len(pm)
DATA = {"nodes": nodes_out, "mods": mods_out, "views": VIEWS, "root": IDX[ROOT], "parts": parts_out, "ptag": dict(sorted(ptag_out.items(), key=lambda kv: int(kv[0]))), "tags": PARTTAG,
        "counts": counts, "commit": COMMIT, "po": bool(PO), "page": PAGE, "defs": defs_out, "dmods": dmods_out}

# ---- Page ------------------------------------------------------------------
tpl = open(os.path.join(HERE, "template.html")).read()
body_text = open(os.path.join(HERE, "notes.html")).read()
for key, val in counts.items():
    body_text = body_text.replace("{{" + key + "}}", str(val))
    tpl = tpl.replace("{{" + key + "}}", str(val))
body_text = body_text.replace("{{commit}}", html.escape(COMMIT))
# The links to the TLA+ files use the full commit of the submodule.
SHA = subprocess.run(["git", "-C", TLA, "rev-parse", "HEAD"], capture_output=True, text=True, check=True,
                     env=GIT_ENV).stdout.strip()
tpl = tpl.replace("{{sha}}", html.escape(SHA))
# Page texts: the root, and examples from the graph. A note whose example does not exist is left out.
ROOTNAME, ROOTMOD = NODES[ROOT]["name"], NODES[ROOT]["mod"]
LATCH = re.compile(r"\[\]\s*\(.*=>\s*\[\]", re.S)
pref = sorted(KEYS, key=lambda k: (k not in BB, IDX[k]))
EX = {
    "ex_latch": next((NODES[k]["name"] for k in pref if "inv" in NODES[k].get("ind", [])
                      and LATCH.search(NODES[k]["stmt"].split("PROVE")[-1])), None),
    "ex_derived": next((NODES[k]["name"] for k in pref if NODES[k].get("pk") == "inv-derived"), None),
    "part_ex": " or ".join(f'"{PARTTAG[p]}"' for p, _, _ in PARTS[1:3]),
}
for name, val in EX.items():
    if val is None:
        body_text = re.sub(r"<li>(?:(?!</li>).)*\{\{" + name + r"\}\}.*?</li>\n?", "", body_text, flags=re.S)
    else:
        body_text = body_text.replace("{{" + name + "}}", val)
for a, b in (("{{title}}", CFG["title"]), ("{{root}}", ROOTNAME), ("{{rootmod}}", ROOTMOD)):
    body_text = body_text.replace(a, b)
    tpl = tpl.replace(a, b)
body_text = re.sub(r"<!--PO-->(.*?)<!--/PO-->", (lambda m: m.group(1)) if PO else "", body_text, flags=re.S)
if PO:
    body_text = body_text.replace("{{tlapm}}", html.escape(PO["tlapm"]))
body_text = re.sub(r"<code>(.*?)</code>", lambda m: "<code>" + hl_code(html.unescape(m.group(1))) + "</code>",
                   body_text, flags=re.S)
head, sep, tail = tpl.partition("<script")
head = re.sub(r"<code>(.*?)</code>", lambda m: "<code>" + hl_code(html.unescape(m.group(1))) + "</code>",
              head, flags=re.S)
tpl = head + sep + tail
page = (tpl.replace("/*BASECSS*/", DL.CSS)
        .replace("<!--NOTES-->", body_text)
        .replace("/*DATA*/", json.dumps(DATA, separators=(",", ":")).replace("</", "<\\/")))
os.makedirs(os.path.dirname(OUT), exist_ok=True)
open(OUT, "w").write(page)
print("wrote", OUT, f"{len(page) / 1e6:.2f} MB", counts, file=sys.stderr)
if os.environ.get("BUILD_CHILD") != "1":
    import ste  # noqa: E402
    sys.exit(ste.main())
