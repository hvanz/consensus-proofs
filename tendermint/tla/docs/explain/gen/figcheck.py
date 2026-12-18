#!/usr/bin/env python3
"""Find the labels of the figures that a line, a mark, or another label crosses.

    python3 figcheck.py [DOC...]

DOC is a document name, for example termination-proof; the default is all
built documents. The script opens a copy of each built document in headless
Chrome, measures each <text> of each figure, and prints each overlap:

    termination-proof: fig-dominator: "a lock at round 5" crosses a line

build.py --check runs it. It needs Google Chrome; the environment variable
CHROME gives its path. Without Chrome, it prints a note and finds nothing.
"""

import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

from shot import CHROME, OUT

# The script measures in the coordinates of each <svg>. A text box shrinks by
# INSET pixels on each side, so that a line that only touches the edge of the
# glyph box does not count.
SCRIPT = r"""
<script>
addEventListener('load', async () => {
  await document.fonts.ready;
  const INSET = 1.5, STEP = 1.5, found = [];
  const shrink = b => ({x: b.x + INSET, y: b.y + INSET + 1, w: b.width - 2 * INSET, h: b.height - 2 * INSET - 2});
  const inside = (p, r) => p.x > r.x && p.x < r.x + r.w && p.y > r.y && p.y < r.y + r.h;
  const meet = (a, b) => a.x < b.x + b.w && b.x < a.x + a.w && a.y < b.y + b.h && b.y < a.y + a.h;
  const box = b => ({x: b.x, y: b.y, w: b.width, h: b.height});  // getBBox gives width and height
  for (const svg of document.querySelectorAll('figure svg.dg')) {
    const fig = svg.closest('figure').id;
    // A badge number sits on a line on purpose.
    const texts = [...svg.querySelectorAll('text:not(.badge)')].map(t => ({t, r: shrink(t.getBBox())}));
    const strokes = [...svg.querySelectorAll('line, path, rect')].filter(e => {
      const s = getComputedStyle(e);
      return s.stroke !== 'none' && s.strokeOpacity !== '0' && s.visibility !== 'hidden';
    });
    const marks = [...svg.querySelectorAll('circle, polygon, rect, ellipse')].filter(e => {
      const s = getComputedStyle(e);
      if (s.fill === 'none' || s.fillOpacity === '0' || Number(s.fillOpacity) < 0.5) return false;
      const b = e.getBBox();
      return b.width <= 24 && b.height <= 24;
    });
    const name = t => t.textContent.trim().slice(0, 60);
    for (const a of texts) {
      for (const e of strokes) {
        const len = e.getTotalLength();
        for (let d = 0; d <= len; d += STEP) {
          if (inside(e.getPointAtLength(d), a.r)) {
            found.push([fig, name(a.t), 'a ' + (e.tagName === 'rect' ? 'box edge' : 'line')]);
            break;
          }
        }
      }
      for (const e of marks) if (meet(a.r, box(e.getBBox()))) found.push([fig, name(a.t), 'a mark']);
    }
    for (let i = 0; i < texts.length; i++)
      for (let j = i + 1; j < texts.length; j++)
        if (meet(texts[i].r, texts[j].r)) found.push([fig, name(texts[i].t), 'the label "' + name(texts[j].t) + '"']);
  }
  const out = document.createElement('pre');
  out.id = 'figcheck';
  out.textContent = JSON.stringify(found);
  document.body.append(out);
});
</script>
"""


def overlaps(doc):
    """The overlaps of one built document, as (figure id, label, other) rows,
    or None if Chrome is missing."""
    if not Path(CHROME).exists():
        return None
    page = (OUT / f"{doc}.html").read_text().replace("</head>", SCRIPT + "</head>", 1)
    with tempfile.TemporaryDirectory() as folder:
        temp = Path(folder) / f"{doc}.html"
        temp.write_text(page)
        result = subprocess.run([CHROME, "--headless=new", "--disable-gpu", "--virtual-time-budget=5000",
                                 "--window-size=1200,900", "--dump-dom", temp.as_uri()],
                                capture_output=True, text=True)
    match = re.search(r'<pre id="figcheck">(.*?)</pre>', result.stdout, re.S)
    if not match:
        raise RuntimeError(f"{doc}: Chrome gave no result\n{result.stderr[-500:]}")
    rows = json.loads(match.group(1).replace("&quot;", '"').replace("&lt;", "<")
                      .replace("&gt;", ">").replace("&amp;", "&"))
    seen, unique = set(), []
    for row in rows:
        if tuple(row) not in seen:
            seen.add(tuple(row))
            unique.append(row)
    return unique


def main():
    docs = sys.argv[1:] or sorted(p.stem for p in OUT.glob("*.html"))
    total = 0
    for doc in docs:
        rows = overlaps(doc)
        if rows is None:
            print(f"figure labels: skipped, no Chrome at {CHROME} (set CHROME)")
            return 0
        for fig, label, other in rows:
            print(f'warning: {doc}: {fig}: "{label}" crosses {other}')
        total += len(rows)
    print(f"figure labels: {total} overlaps")
    return 0


if __name__ == "__main__":
    sys.exit(main())
