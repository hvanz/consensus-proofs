"""Extract the citation graph of named THEOREM/LEMMA/ASSUME units, scoped by EXTENDS and INSTANCE.

Output: gen/data-<page>.json for each page of pages.py, with all units that its root reaches.
An edge A -> B means: the name of A occurs in the proof of B.
"""
import re, os, sys, json, glob
import subprocess
HERE = os.path.dirname(os.path.abspath(__file__))
# The TLA+ files are in the submodule external/formal-tendermint.
TLA = os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(HERE)))),
                   "external", "formal-tendermint", "tendermint", "tla")
STD = os.environ.get("TLAPS_STDLIB") or subprocess.run(["tlapm", "--where"], capture_output=True, text=True).stdout.strip()
LIBMODS = ["FiniteSetTheorems", "NaturalsInduction", "WellFoundedInduction", "TLAPS",
           "FunctionTheorems", "SequenceTheorems", "Functions", "FiniteSets", "Naturals", "Integers"]

def strip_comments(s):
    out, i, depth = [], 0, 0
    while i < len(s):
        if s.startswith("(*", i):
            depth += 1; out.append("  "); i += 2; continue
        if depth and s.startswith("*)", i):
            depth -= 1; out.append("  "); i += 2; continue
        if depth:
            out.append("\n" if s[i] == "\n" else " "); i += 1; continue
        if s.startswith("\\*", i):
            j = s.find("\n", i); j = len(s) if j < 0 else j
            out.append(" " * (j - i)); i = j; continue
        out.append(s[i]); i += 1
    return "".join(out)

HEAD = re.compile(r"^(THEOREM|LEMMA|COROLLARY|PROPOSITION|AXIOM|ASSUME|ASSUMPTION)\b\s*(\w+)?\s*(==)?", re.M)
STOP = re.compile(r"^(THEOREM|LEMMA|COROLLARY|PROPOSITION|AXIOM|ASSUME|ASSUMPTION|LOCAL|INSTANCE|RECURSIVE|CONSTANTS?|VARIABLES?)\b|^[A-Za-z_]\w*(\(.*?\))?\s*==|^[A-Za-z_]\w*\s*\[.*?\]\s*==|^-{4,}|^={4,}", re.M)
PROOFSTART = re.compile(r"^\s*(<\d+>|BY\b|OBVIOUS\b|OMITTED\b|PROOF\b)", re.M)
# A top-level definition: an operator, a function or an instance. Its parameters are in group 2.
DEFHEAD = re.compile(r"^(?:LOCAL\s+)?([A-Za-z_]\w*)\s*(\([^)]*\)|\[[^\]]*\])?\s*==", re.M)

def comment_above(lines, i):
    """Raw comment lines directly above line index i (0-based)."""
    j = i - 1
    out = []
    while j >= 0:
        l = lines[j].rstrip()
        s = l.strip()
        if s.startswith("\\*") or s.startswith("(*") or s.endswith("*)"):
            out.append(l); j -= 1; continue
        break
    out.reverse()
    txt = []
    for l in out:
        s = l.strip()
        if s.startswith("\\*"):
            s = s[2:]
        elif re.fullmatch(r"\(\*+\)", s):  # a rule of a box comment
            s = ""
        else:
            s = re.sub(r"^\(\*+|\*+\)$", "", s)
        s = s.rstrip()
        if re.fullmatch(r"[-=*\s]*", s):
            s = ""
        # A section rule with a title, for example "---- Title ----", is its own paragraph.
        m = re.match(r"^\s*-{2,}\s*(.*?)\s*-*$", s)
        if m:
            txt += [m.group(1), ""]
            continue
        txt.append(s)
    # Paragraphs: remove the common indentation, then join the lines, unless a
    # line starts a list item or is indented more than the paragraph.
    paras, cur = [], []
    for s in txt + [""]:
        if s.strip():
            cur.append(s)
        elif cur:
            paras.append(cur); cur = []
    res = []
    for p in paras:
        ind = min(len(x) - len(x.lstrip()) for x in p)
        lines = []
        for x in (y[ind:] for y in p):
            if (lines and not x[0].isspace() and not lines[-1][:1].isspace()
                    and not re.match(r"([-*|]|\d+[.)]|[A-Z]\w*\s*==)\s", x)):
                lines[-1] += " " + x
            else:
                lines.append(x)
        res.append("\n".join(lines))
    return "\n\n".join(res).strip()

MODS = {}
def trim_trailing_comments(text):
    """Delete the blank lines, the \\* comments and the (* *) comments at the end of a statement."""
    while True:
        text = text.rstrip()
        last = text.rsplit("\n", 1)[-1]
        if last.strip().startswith("\\*"):
            text = text[:len(text) - len(last)]
            continue
        if text.endswith("*)"):
            start = text.rfind("(*")
            line_start = text.rfind("\n", 0, start) + 1
            if start >= 0 and not text[line_start:start].strip():
                text = text[:line_start]
                continue
        return text


def load(path, lib=False):
    mod = os.path.basename(path)[:-4]
    raw = open(path).read()
    src = strip_comments(raw)
    rawlines = raw.split("\n")
    ext = re.search(r"^EXTENDS\s+([\w\s,]+?)\n\s*\n", src + "\n\n", re.M)
    extends = [x.strip() for x in ext.group(1).split(",")] if ext else []
    inst = dict(re.findall(r"^(\w+)\s*==\s*INSTANCE\s+(\w+)", src, re.M))
    units = []
    for m in HEAD.finditer(src):
        kind, name, eq = m.groups()
        if not name or not eq:
            continue
        start = m.end()
        nxt = next((s.start() for s in STOP.finditer(src, src.find("\n", start) + 1)), len(src))
        body = src[start:nxt]
        ps = PROOFSTART.search(body)
        line0 = src.count("\n", 0, m.start())
        stmt_end_line = src.count("\n", 0, start + (ps.start() if ps else len(body)))
        if ps is None:
            stmt_end_line = src.count("\n", 0, nxt)
        stmt = "\n".join(rawlines[line0:max(stmt_end_line, line0 + 1)]).rstrip()
        stmt = trim_trailing_comments(stmt)
        units.append(dict(name=name, kind=kind, mod=mod, line=line0 + 1, end=src.count("\n", 0, nxt), body=body, stmt=stmt,
                          comment=comment_above(rawlines, line0), lib=lib,
                          omitted=bool(re.search(r"\bOMITTED\b", body))))
    defs = {}
    srclines = src.split("\n")
    for m in DEFHEAD.finditer(src):
        name = m.group(1)
        j = src.find("\n", m.end())
        nxt = len(src) if j < 0 else next((x.start() for x in STOP.finditer(src, j + 1)), len(src))
        a, b = src.count("\n", 0, m.start()), src.count("\n", 0, nxt)
        while b > a + 1 and not srclines[b - 1].strip():  # trailing blank lines and comments
            b -= 1
        params = set(re.findall(r"[A-Za-z_]\w*", m.group(2) or "")) - {"in"}
        defs[name] = dict(name=name, mod=mod, line=a + 1, text="\n".join(rawlines[a:b]).rstrip(),
                          body="\n".join(srclines[a:b]), params=params,
                          comment=comment_above(rawlines, a))
    MODS[mod] = dict(extends=extends, inst=inst, units=units, lib=lib, defs=defs)

for f in sorted(glob.glob(f"{TLA}/*.tla")):
    if not f.endswith("MC.tla"):
        load(f)
# SANY has these modules, and the TLAPS library does not have them.
BUILTIN = {"Naturals", "Integers"}
if not os.path.isdir(STD):
    sys.exit(f"extract.py: the TLAPS standard library {STD!r} is not a directory. Set TLAPS_STDLIB.")
for m in LIBMODS:
    p = f"{STD}/{m}.tla"
    if os.path.exists(p):
        load(p, lib=True)
    elif m not in BUILTIN:
        sys.exit(f"extract.py: {p} does not exist. Set TLAPS_STDLIB to the TLAPS standard library.")

def scope(mod, seen=None):
    seen = set() if seen is None else seen
    if mod in seen or mod not in MODS:
        return {}
    seen.add(mod)
    sc = {}
    for e in MODS[mod]["extends"]:
        sc.update(scope(e, seen))
    for u in MODS[mod]["units"]:
        sc[u["name"]] = (mod, u["name"])
    return sc

def induction(u):
    """How the proof of u uses induction. "nat": NatInduction or GeneralNatInduction.
    "set": FS_Induction. "inv": induction on the steps of a behavior, that is, a proof of []P
    with PTL and a base case on Init. A proof of []P that only combines other invariants is not one."""
    b, s = u["body"], u["stmt"]
    kinds = []
    if re.search(r"\b(?:General)?NatInduction\b", b):
        kinds.append("nat")
    if re.search(r"\bFS_\w*Induction\b", b):
        kinds.append("set")
    prove = s.split("PROVE")[-1] if "PROVE" in s else s.split("==", 1)[-1]
    if re.search(r"\bPTL\b", b) and re.search(r"\bInit\b", b) and "[]" in prove:
        kinds.append("inv")
    return kinds


def conclusion(stmt):
    """The conclusion of a statement, without comments: the part after PROVE, or after ==."""
    s = re.sub(r"\(\*.*?\*\)", "", re.sub(r"\\\*.*", "", stmt), flags=re.S)
    return s.split("PROVE")[-1] if "PROVE" in s else s.split("==", 1)[-1]


def step_under_box(prove):
    """[] of a formula about steps: a primed variable, or [][A]_vars."""
    return bool(re.search(r"'|\[\]\s*\[", prove))


def unfold(mod, text, depth=3):
    """text, and the bodies of the definitions that text names, to depth levels.
    Spec is not unfolded, because its fairness would make each theorem look like liveness."""
    defs, seen = {}, set()
    def collect(m):
        if m in seen or m not in MODS:
            return
        seen.add(m)
        for e in MODS[m]["extends"]:
            collect(e)
        defs.update(MODS[m]["defs"])
    collect(mod)
    parts, todo = [text], [text]
    for _ in range(depth):
        todo = [defs[n]["body"] for t in todo for n in set(re.findall(r"[A-Za-z_]\w*", t))
                if n in defs and n != "Spec"]
        parts += todo
    return " ".join(parts)


def proof_kind(u, ind, mod):
    """The kind of the result, from the form of its statement, and for []P and liveness also from its proof.
    state: a fact about one state. step: a fact about one step ([Next]_vars or primes).
    inv-ind: []P by induction on steps. inv-derived: []P from other []-facts with PTL.
    inv-step: [] of a formula about steps, from a step lemma with PTL.
    live-fair: <>P or P ~> Q with a fairness rule (WF, SF, ENABLED). live-contra: by contradiction.
    live-chain: from other liveness facts with PTL. enabled: ENABLED A. refine: Spec => B!Spec.
    ind-nat and ind-set: induction on the natural numbers or on the finite sets, before all other kinds."""
    if "nat" in ind:
        return "ind-nat"
    if "set" in ind:
        return "ind-set"
    s = re.sub(r"\(\*.*?\*\)", "", re.sub(r"\\\*.*", "", u["stmt"]), flags=re.S)
    b = u["body"]
    prove = conclusion(u["stmt"])
    if re.search(r"!Spec\b", prove):
        return "refine"
    if re.search(r"\bSpec\b", prove) and not re.search(r"~>|<>|\[\]|ENABLED", prove):
        prove = unfold(mod, prove)  # Spec => Termination: Termination contains <>
    if "~>" in prove or "<>" in prove:
        if re.search(r"\b(?:WF|SF)_|\bFairness\b|\bENABLED\b", b):
            return "live-fair"
        if re.search(r"PROVE\s+FALSE|SUFFICES\s+ASSUME\s+~|\[\]\s*~", b):
            return "live-contra"
        return "live-chain" if re.search(r"\bPTL\b", b) else "other"
    if "ENABLED" in prove:
        return "enabled"
    if "[]" in prove:
        if step_under_box(prove):
            return "inv-step"
        if "inv" in ind:
            return "inv-ind"
        return "inv-derived" if re.search(r"\bPTL\b", b) else "other"
    if re.search(r"\[Next\]_vars|'", s):
        return "step"
    return "state"


TOKEN = re.compile(r"[A-Za-z_]\w*(?:!\w+)*")
G = {}
key = lambda mod, name: f"{mod}::{name}"
for mod, M in MODS.items():
    sc = scope(mod)
    for u in M["units"]:
        deps = set()
        if not M["lib"]:
            for t in set(TOKEN.findall(u["body"])):
                parts = t.split("!")
                if len(parts) == 1:
                    if t in sc and sc[t] != (mod, u["name"]):
                        deps.add(key(*sc[t]))
                else:
                    im = M["inst"].get(parts[0])
                    if im and parts[-1] in scope(im):
                        deps.add(key(*scope(im)[parts[-1]]))
        G[key(mod, u["name"])] = dict(name=u["name"], mod=mod, kind=u["kind"], line=u["line"], end=u["end"],
                                      stmt=u["stmt"], comment=u["comment"], lib=u["lib"],
                                      omitted=u["omitted"], deps=sorted(deps),
                                      ind=[] if u["lib"] else induction(u),
                                      steps=len(re.findall(r"^\s*<\d+>", u["body"], re.M)))
        if not u["lib"] and u["kind"] not in ("ASSUME", "ASSUMPTION", "AXIOM"):
            G[key(mod, u["name"])]["pk"] = proof_kind(u, G[key(mod, u["name"])]["ind"], mod)
# Second pass: a proof of [](P => []Q) or []P with PTL and a step lemma (a premise that assumes
# [Next]_vars) is also an induction on steps. Its base case is a hypothesis, not Init.
for mod, M in MODS.items():
    for u in M["units"]:
        v = G[key(mod, u["name"])]
        if "pk" not in v or "inv" in v["ind"]:
            continue
        c = conclusion(u["stmt"])
        if ("[]" in c and not step_under_box(c) and not re.search(r"~>|<>|ENABLED|!Spec", c)
                and re.search(r"\bPTL\b", u["body"])
                and any(re.search(r"\[Next\]_vars", G[d]["stmt"]) for d in v["deps"])):
            v["ind"].append("inv")
            v["pk"] = proof_kind(u, v["ind"], mod)

# ---- Definitions ------------------------------------------------------------
def dscope(mod, seen=None):
    """The definitions that a text of mod can use: its own and those of the modules that it extends."""
    seen = set() if seen is None else seen
    if mod in seen or mod not in MODS:
        return {}
    seen.add(mod)
    sc = {}
    for e in MODS[mod]["extends"]:
        sc.update(dscope(e, seen))
    sc.update({n: f"{mod}::{n}" for n in MODS[mod]["defs"]})
    return sc


def iscope(mod, seen=None):
    """The instances that a text of mod can use, also through EXTENDS."""
    seen = set() if seen is None else seen
    if mod in seen or mod not in MODS:
        return {}
    seen.add(mod)
    sc = {}
    for e in MODS[mod]["extends"]:
        sc.update(iscope(e, seen))
    sc.update(MODS[mod]["inst"])
    return sc


CHAIN = re.compile(r"(?<![\w.!\\])[A-Za-z_]\w*(?:![A-Za-z_]\w*)*")
DS = {m: dscope(m) for m in MODS}
IS = {m: iscope(m) for m in MODS}
DEFTAB = {f"{m}::{n}": d for m, M in MODS.items() for n, d in M["defs"].items()}


BINDER = re.compile(r"\\[AE]E?\s+(.*?):", re.S)


def bound(text):
    """The names that a text binds: NEW, \\A, \\E, CHOOSE, set and function constructors, LET.
    A bound name hides a definition of the same name in all of the text."""
    b = set(re.findall(r"\bNEW\s+(?:(?:CONSTANT|VARIABLE|STATE|ACTION|TEMPORAL)\s+)?([A-Za-z_]\w*)", text))
    b |= set(re.findall(r"\bCHOOSE\s+([A-Za-z_]\w*)", text))
    b |= set(re.findall(r"[{\[]\s*([A-Za-z_]\w*)\s*\\in\b", text))
    b |= set(re.findall(r"^\s+([A-Za-z_]\w*)\s*(?:\([^)]*\))?\s*==", text, re.M))  # LET
    for m in BINDER.finditer(text):
        for piece in m.group(1).split(","):
            x = re.match(r"\s*(?:<<)?\s*([A-Za-z_]\w*)", piece)  # x, or a part of <<x, y>>
            if x:
                b.add(x.group(1))
    return b


def refs(mod, text, skip=(), self_key=None):
    """The definitions that the names of a comment-free text refer to, in the order of first occurrence.
    The result maps each name, for example "B!Spec", to one key or None for each part of the name."""
    out, skip = {}, set(skip) | bound(text)
    for t in CHAIN.findall(text):
        if t in out or t in skip:
            continue
        parts, m, keys = t.split("!"), mod, []
        for i, p in enumerate(parts):
            k = DS.get(m, {}).get(p)
            keys.append(k if k != self_key else None)
            if i < len(parts) - 1:
                m = IS.get(m, {}).get(p)
                if m is None:
                    keys += [None] * (len(parts) - i - 1)
                    break
        if any(keys):
            out[t] = keys
    return out


for k, d in DEFTAB.items():
    d["refs"] = refs(d["mod"], d["body"], d["params"], k)
for k, v in G.items():
    v["refs"] = refs(v["mod"], strip_comments(v["stmt"]), {v["name"]})


def def_closure(nodes):
    seen, st = set(), [x for n in nodes for ks in G[n]["refs"].values() for x in ks if x]
    while st:
        x = st.pop()
        if x not in seen:
            seen.add(x)
            st += [y for ks in DEFTAB[x]["refs"].values() for y in ks if y]
    return {x: {f: DEFTAB[x][f] for f in ("name", "mod", "line", "text", "comment", "refs")} for x in sorted(seen)}


sys.path.insert(0, HERE)
from pages import PAGES  # noqa: E402
from collections import Counter  # noqa: E402
for page, cfg in PAGES.items():
    root = cfg["root"]
    R, st = set(), [root]
    while st:
        n = st.pop()
        if n in R: continue
        R.add(n); st += G[n]["deps"]
    data = {n: G[n] for n in sorted(R)}
    defs = def_closure(R)
    json.dump(dict(root=root, nodes=data, defs=defs,
                   mods={m: dict(extends=MODS[m]["extends"], inst=MODS[m]["inst"], lib=MODS[m]["lib"]) for m in MODS}),
              open(os.path.join(HERE, f"data-{page}.json"), "w"), indent=1)
    print(page, "reachable", len(R), "edges", sum(len(G[n]["deps"]) for n in R), "definitions", len(defs))
    print("  ", Counter(G[n]["kind"] for n in R), "omitted:", [n for n in R if G[n]["omitted"]])
