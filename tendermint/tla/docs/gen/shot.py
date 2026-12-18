"""Take a screenshot of a built page in headless Chrome.

Usage: python3 shot.py PAGE OUT.png [HASH] [WIDTH HEIGHT]
HASH is the address state of the page, for example "v=backbone&s=TendermintVotingProofs::PolkaDescentInv".
The page writes this state to the address when you use it. Set CHROME to the path of Chrome.
"""
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
CHROME = os.environ.get("CHROME", "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome")
sys.path.insert(0, HERE)
from pages import PAGES  # noqa: E402

page, out = sys.argv[1], os.path.abspath(sys.argv[2])
h = sys.argv[3] if len(sys.argv) > 3 else ""
w, ht = (sys.argv[4], sys.argv[5]) if len(sys.argv) > 5 else ("1700", "1100")
path = os.path.join(os.path.dirname(HERE), PAGES[page]["out"])
os.makedirs(os.path.dirname(out), exist_ok=True)
subprocess.run([CHROME, "--headless", "--disable-gpu", "--hide-scrollbars", f"--window-size={w},{ht}",
                "--virtual-time-budget=4000", f"--screenshot={out}", f"file://{path}#{h}"], capture_output=True)
print(out if os.path.exists(out) else "no screenshot")
