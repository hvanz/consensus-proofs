"""Check a built page in headless Chrome, and print one result line for each page.

Usage: python3 probe.py [page...]   (default: all pages of pages.py)

The script adds a test script to a copy of the page, in a temporary directory. The test script:
- selects each node of each view, with each combination of the options "Size by proof
  obligations", "Hide auxiliary lemmas" and "Premises from other modules";
- opens each definition link of each statement and of each definition, and makes sure that the
  link opens a definition of the list below its text;
- opens definitions, changes an option, and makes sure that the definitions stay open.
It calls the functions of the page. It does not send mouse events.
Set CHROME to the path of Chrome. Exit code 1 when a page has an error.
"""
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
DOCS = os.path.dirname(HERE)
CHROME = os.environ.get("CHROME", "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome")
sys.path.insert(0, HERE)
from pages import PAGES  # noqa: E402

TEST = r"""<script>
const ERR = [];
window.addEventListener("error", e => ERR.push(String(e.message)));
setTimeout(() => {
 let sel = 0, links = 0;
 const miss = [];
 try {
  st.po = true; st.pk = true;
  const views = ["modules", "backbone"].concat(M.map((m, i) => String(i)));
  for (const hide of [false, true]) for (const size of [false, true]) for (const ext of [true, false]) {
    st.hide = hide; st.size = size; st.ext = ext;
    for (const v of views) { openView(v); for (const k of Object.keys(ELEMS.nodes)) { select(k); sel++; } }
  }
  N.forEach((n, i) => {
    st.sel = rkey(i); showPanel();
    panel.querySelectorAll(":scope > pre a.dl").forEach(a => {
      links++; openDef(a);
      if (!panel.querySelector(`:scope > .defs > details[data-def="${a.dataset.def}"][open]`)) miss.push(n.n + ":" + a.textContent);
    });
  });
  const box = document.createElement("div"); box.className = "defs"; panel.innerHTML = ""; panel.appendChild(box);
  DEFS.forEach((d, j) => {
    box.innerHTML = `<details data-def="${j}"><summary>x</summary></details>`;
    const det = box.firstChild; fillDef(det);
    det.querySelectorAll(":scope > div > pre a.dl").forEach(a => {
      links++; openDef(a);
      if (!det.querySelector(`:scope > div > .defs > details[data-def="${a.dataset.def}"][open]`)) miss.push(d.n + ":" + a.textContent);
    });
  });
  goTo(ROOT);
  const a = panel.querySelector(":scope > pre a.dl");
  if (a) {
    openDef(a);
    const before = openPaths().join(",");
    st.size = !st.size; redraw(); st.size = !st.size; redraw();
    if (openPaths().join(",") !== before) ERR.push("open definitions closed after redraw");
  }
 } catch (e) { ERR.push(String(e) + " " + e.stack); }
 document.title = `PROBE selections=${sel} links=${links} missing=${miss.length} ${JSON.stringify(miss.slice(0, 5))} errors=${ERR.length} ${JSON.stringify(ERR).slice(0, 400)}`;
}, 300);
</script>
"""


def probe(page, tmp):
    src = open(os.path.join(DOCS, PAGES[page]["out"])).read()
    i = src.rindex("</body>")
    path = os.path.join(tmp, page + ".html")
    open(path, "w").write(src[:i] + TEST + src[i:])
    out = subprocess.run([CHROME, "--headless", "--disable-gpu", "--window-size=1700,1100",
                          "--virtual-time-budget=120000", "--dump-dom", "file://" + path],
                         capture_output=True, text=True).stdout
    m = re.search(r"<title>PROBE ([^<]*)</title>", out)
    line = m.group(1) if m else "no result (the test script did not finish)"
    ok = bool(m) and " missing=0 " in line and " errors=0 " in line
    print(f"{page}: {'ok' if ok else 'FAIL'} {line}")
    return ok


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        ok = [probe(p, tmp) for p in (sys.argv[1:] or PAGES)]
    sys.exit(0 if all(ok) else 1)
