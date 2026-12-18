"""Count the proof obligations of each named result of all pages. Run extract.py first.

The script copies the .tla files to a temporary directory and runs tlapm there,
so the fingerprints in tendermint/tla/.tlacache do not change.
`tlapm --toolbox 0 0 -N` makes the obligations and runs no backend. It reports
the line of each obligation. The count of a result is the count of the
obligations in the lines of its proof. Output: po.json.
"""
import glob
import json
import os
import re
import shutil
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
# The TLA+ files are in the submodule external/formal-tendermint.
TLA = os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(HERE)))),
                   "external", "formal-tendermint", "tendermint", "tla")
NODES = {}
for f in sorted(glob.glob(os.path.join(HERE, "data-*.json"))):
    NODES.update(json.load(open(f))["nodes"])
MODS = sorted({v["mod"] for v in NODES.values() if not v["lib"]})


def run(tmp, mod):
    tb = subprocess.run(["tlapm", "--toolbox", "0", "0", "-N", mod + ".tla"],
                        cwd=tmp, capture_output=True, text=True)
    if tb.returncode != 0:
        raise SystemExit(f"po.py: tlapm -N failed on {mod}.tla with exit code {tb.returncode}:\n"
                         + (tb.stderr or tb.stdout)[-2000:])
    lines = {}
    for msg in (tb.stdout + tb.stderr).split("@!!BEGIN"):
        f = dict(re.findall(r"@!!(\w+):(.*)", msg))
        if f.get("type") == "obligation":
            lines[f["id"]] = int(f["loc"].split(":")[0])
    sm = subprocess.run(["tlapm", "--summary", mod + ".tla"], cwd=tmp, capture_output=True, text=True)
    m = re.search(r"obligations_count = (\d+)", sm.stdout + sm.stderr)
    if sm.returncode != 0 or not m:
        raise SystemExit(f"po.py: tlapm --summary failed on {mod}.tla with exit code {sm.returncode}:\n"
                         + (sm.stderr or sm.stdout)[-2000:])
    print(f"{mod}: {len(lines)} obligations with a line, summary {m.group(1) if m else '?'}", flush=True)
    return mod, list(lines.values()), int(m.group(1)) if m else None


tmp = tempfile.mkdtemp(prefix="po-")
try:
    for f in glob.glob(os.path.join(TLA, "*.tla")):
        shutil.copy(f, tmp)
    with ThreadPoolExecutor(4) as ex:
        results = list(ex.map(lambda m: run(tmp, m), MODS))
finally:
    shutil.rmtree(tmp)

ranges = {}
for k, v in NODES.items():
    ranges.setdefault(v["mod"], []).append((v["line"], v["end"], k))
po, mods = {}, {}
for mod, lines, summary in results:
    assigned = 0
    for ln in lines:
        k = next((k for a, b, k in ranges[mod] if a <= ln <= b), None)
        if k:
            po[k] = po.get(k, 0) + 1
            assigned += 1
    mods[mod] = {"toolbox": len(lines), "summary": summary, "assigned": assigned}
version = subprocess.run(["tlapm", "--version"], capture_output=True, text=True).stdout.strip()
json.dump({"tlapm": version, "results": po, "modules": mods},
          open(os.path.join(HERE, "po.json"), "w"), indent=1, sort_keys=True)
print("total", {k: sum(m[k] or 0 for m in mods.values()) for k in ("toolbox", "summary", "assigned")})
