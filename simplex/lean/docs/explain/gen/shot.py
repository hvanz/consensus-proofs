#!/usr/bin/env python3
"""Make a screenshot or a PDF of one part of a built document, for a visual check.

    python3 shot.py DOC OUT.png [--select CSS] [--width PX] [--height PX] [--theme light|dark|both]
    python3 shot.py DOC OUT.pdf [--select CSS]
    python3 shot.py DOC DIR --each [--theme light|dark|both]

DOC is a document name, for example proof. The script reads the
built HTML in the parent folder, so run build.py first. With --select, the
page shows only the elements that match the CSS selector, with their
ancestors, for example '#fig-channel_run' or '#c1 ~ .proof'. A figure in a
proof then shows at the top, without the rest of the proof. --theme both
writes OUT-light.png and OUT-dark.png in one run. A name that ends in .pdf
gives the print layout. --each writes one screenshot for each figure of the
document into the folder DIR, for example DIR/fig-good_round.png. The script
needs Google Chrome; the environment variable CHROME gives its path.
"""

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

OUT = Path(__file__).resolve().parent.parent
MAC_CHROME = "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"
CHROME = (os.environ.get("CHROME") or (MAC_CHROME if Path(MAC_CHROME).exists() else None)
          or shutil.which("google-chrome") or shutil.which("chromium") or MAC_CHROME)


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("doc", help="document name, for example proof")
    parser.add_argument("out", type=Path, help="output file, .png or .pdf, or a folder with --each")
    parser.add_argument("--select", metavar="CSS", help="show only the parts of <main> that match")
    parser.add_argument("--width", type=int, default=900, help="window width in pixels (default 900)")
    parser.add_argument("--height", type=int, default=1200, help="window height in pixels (default 1200)")
    parser.add_argument("--theme", choices=["light", "dark", "both"], default="light")
    parser.add_argument("--each", action="store_true", help="one screenshot for each figure, in the folder OUT")
    args = parser.parse_args()
    if args.each:
        return each_figure(args)
    if args.out.suffix not in (".png", ".pdf"):
        sys.exit("error: the name of the output file must end in .png or .pdf")
    args.out = args.out.resolve()  # Chrome needs an absolute file URI

    page = select(built(args.doc), args.select)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    temp = args.out.with_name(args.out.stem + ".shot.html")
    temp.write_text(page)

    themes = ["light", "dark"] if args.theme == "both" else [args.theme]
    try:
        for theme in themes:
            out = args.out if len(themes) == 1 else args.out.with_name(f"{args.out.stem}-{theme}{args.out.suffix}")
            shoot(temp, out, theme, args.width, args.height)
    finally:
        temp.unlink()
    return 0


def each_figure(args):
    """One screenshot for each figure of the document, in the folder args.out."""
    page = built(args.doc)
    folder = args.out.resolve()
    folder.mkdir(parents=True, exist_ok=True)
    themes = ["light", "dark"] if args.theme == "both" else [args.theme]
    for ident in dict.fromkeys(re.findall(r'\bid="(fig-[^"]+)"', page)):
        temp = folder / f"{ident}.shot.html"
        temp.write_text(select(page, f"#{ident}"))
        try:
            for theme in themes:
                suffix = "" if len(themes) == 1 else f"-{theme}"
                shoot(temp, folder / f"{ident}{suffix}.png", theme, args.width, args.height)
        finally:
            temp.unlink()
    return 0


def built(doc):
    """The text of the built document doc."""
    source = OUT / f"{doc}.html"
    if not source.exists():
        sys.exit(f"error: {source} does not exist; run build.py first")
    return source.read_text()


def select(page, css):
    """The page, with each part of <main> hidden that does not match css."""
    if css:
        # A script in the temporary copy only: below <main>, it hides each
        # element that is not a match and not an ancestor of a match. The
        # documents themselves have no script.
        script = ("<script>addEventListener('DOMContentLoaded', () => {"
                  "const main = document.querySelector('main');"
                  f"const hits = [...document.querySelectorAll({json.dumps(css)})]"
                  ".filter(e => main.contains(e) && e !== main);"
                  "const path = new Set();"
                  "for (let e of hits) for (; e && e !== main; e = e.parentElement) path.add(e);"
                  "const hide = parent => { for (const c of parent.children) {"
                  "if (!path.has(c)) c.style.display = 'none'; else if (!hits.includes(c)) hide(c); } };"
                  "hide(main);"
                  "});</script>")
        page = page.replace("</head>", script + "</head>", 1)
    return page


def shoot(page, out, theme, width, height):
    """Run Chrome once. Chrome can fail at its exit after it wrote the file,
    so the file decides the result, not the exit code."""
    out.unlink(missing_ok=True)
    command = [CHROME, "--headless=new", "--disable-gpu", "--hide-scrollbars",
               f"--blink-settings=preferredColorScheme={0 if theme == 'dark' else 1}"]
    if out.suffix == ".pdf":
        command += ["--no-pdf-header-footer", f"--print-to-pdf={out}"]
    else:
        command += [f"--window-size={width},{height}", f"--screenshot={out}"]
    result = subprocess.run(command + [page.as_uri()], capture_output=True, text=True)
    if not out.exists():
        sys.exit(f"error: Chrome wrote no file\n{result.stderr[-500:]}")
    if result.returncode != 0:
        print(f"note: Chrome stopped with exit code {result.returncode}, but it wrote {out}", file=sys.stderr)
    print(f"wrote {out}")


if __name__ == "__main__":
    sys.exit(main())
