#!/usr/bin/env python3
"""Check the documents and the copies of this repository.

1. Each HTML document in */docs/explain/ has a tip. The script prints the number of tips of each document.
2. The generators that are copies of the skill template (each */docs/explain/gen/build.py,
   except the one of tendermint/tla) are the same file.
3. Each source commit in the table of README.md exists in its source repository.
   This check needs local clones. Give them with --formal-tendermint and --skills,
   or with the environment variables FORMAL_TENDERMINT and SKILLS. Without a clone, the script skips its rows.

Run it from any directory: python3 tools/check.py
The exit code is 1 when a check fails.
"""
import argparse
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
# This generator is not a copy of the skill template. It has its own code.
OWN_GENERATOR = Path("tendermint/tla/docs/explain/gen/build.py")


def documents():
    return sorted(p for p in ROOT.glob("*/*/docs/explain/*.html"))


def check_tips():
    failed = 0
    for doc in documents():
        n = doc.read_text().count('class="tip-box"')
        mark = "" if n else "  <- no tip"
        print(f"  {n:3d}  {doc.relative_to(ROOT)}{mark}")
        failed += n == 0
    return failed


def check_generators():
    copies = [p for p in sorted(ROOT.glob("*/*/docs/explain/gen/build.py"))
              if p.relative_to(ROOT) != OWN_GENERATOR]
    first = copies[0].read_bytes()
    failed = 0
    for p in copies:
        same = p.read_bytes() == first
        print(f"  {'same' if same else 'DIFFERENT':9s}  {p.relative_to(ROOT)}")
        failed += not same
    return failed


def check_sources(formal, skills):
    rows = re.findall(r"^\| `([^`]+)` \| `([0-9a-f]{7,40})` \|$", (ROOT / "README.md").read_text(), re.M)
    if not rows:
        print("  the table of source commits is missing in README.md")
        return 1
    failed = 0
    for directory, sha in rows:
        repo = skills if directory.startswith("skill/") else formal
        if not repo:
            print(f"  skipped    {directory} {sha} (no local clone)")
            continue
        ok = subprocess.run(["git", "-C", repo, "cat-file", "-e", f"{sha}^{{commit}}"],
                            capture_output=True).returncode == 0
        print(f"  {'found' if ok else 'NOT FOUND':9s}  {directory} {sha}")
        failed += not ok
    return failed


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--formal-tendermint", default=os.environ.get("FORMAL_TENDERMINT"),
                    help="a local clone of formal-tendermint")
    ap.add_argument("--skills", default=os.environ.get("SKILLS"),
                    help="a local clone of the skill repository")
    args = ap.parse_args()

    failed = 0
    print("Tips in each document:")
    failed += check_tips()
    print("Copies of the template generator:")
    failed += check_generators()
    print("Source commits in README.md:")
    failed += check_sources(args.formal_tendermint, args.skills)
    print("ok" if not failed else f"{failed} problems")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
