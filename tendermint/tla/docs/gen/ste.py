"""Check the prose of the pages with the STE check of the hvanz plugin. build.py runs it.

The prose is in notes.html, in the help strings of template.html, and in ROLE, MODDESC and
PARTS of each content module. The script sends one prose item per line to check.py, and it
prints each problem with the file and the item. Set STE_CHECK to the path of check.py.
Without check.py, the script prints a note and does nothing.
Exit code 1 when check.py finds a problem.
"""
import html
import importlib
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
CHECK = os.environ.get("STE_CHECK", "")
sys.path.insert(0, HERE)
from pages import PAGES  # noqa: E402

TAGS = re.compile(r"<(p|li|h[1-6]|summary|label|div class=meta)\b[^>]*>(.*?)</(?:p|li|h[1-6]|summary|label|div)>", re.S)


def plain(t):
    """HTML to one line of text: <code> to backticks, ${...} to X, no other tags."""
    t = re.sub(r"<code>(.*?)</code>", lambda m: "`" + m.group(1) + "`", t, flags=re.S)
    t = re.sub(r"\$\{[^}]*\}", "X", t)
    t = re.sub(r"\{\{\w+\}\}", "X", t)
    t = re.sub(r"<[^>]+>", " ", t)
    return " ".join(html.unescape(t).split())


def items():
    """(label, text) for each prose item."""
    for f in ("notes.html", "template.html"):
        src = open(os.path.join(HERE, f)).read()
        for m in TAGS.finditer(src):
            text = plain(m.group(2))
            if len(text.split()) > 2:
                yield f"{f}:{src.count(chr(10), 0, m.start()) + 1}", text
    for cfg in PAGES.values():
        c = importlib.import_module(cfg["content"])
        f = cfg["content"] + ".py"
        for table in ("ROLE", "MODDESC"):
            for k, v in getattr(c, table).items():
                yield f"{f}:{table}[{k}]", v
        for key, label, _ in c.PARTS:
            yield f"{f}:PARTS[{key}]", label


def main():
    if CHECK and not os.path.isfile(CHECK):
        print(f"ste.py: STE_CHECK={CHECK} is not a file.", file=sys.stderr)
        return 2
    if not CHECK:
        print("ste.py: STE_CHECK is not set. The prose was not checked.", file=sys.stderr)
        return 0
    its = list(items())
    r = subprocess.run([sys.executable, CHECK, "-"], input="\n\n".join(t for _, t in its) + "\n",
                       capture_output=True, text=True)
    if r.returncode not in (0, 1) or (r.returncode == 1 and not r.stdout.strip()):
        print(f"ste.py: the checker failed: {r.stderr.strip()}", file=sys.stderr)
        return 2
    found = 0
    for ln in r.stdout.splitlines():
        m = re.match(r"stdin:(\d+):\s*(.*)", ln)
        if m:
            found += 1
            print(f"STE {its[(int(m.group(1)) - 1) // 2][0]}: {m.group(2)}", file=sys.stderr)
    print(f"STE check: {len(its)} prose items, {found} problem(s)", file=sys.stderr)
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main())
