# Generator of the proof graphs

These scripts make the dependency graphs of two proofs:

- `../termination-dag.html`: the results that `TerminationThm` uses.
- `../agreement-dag.html`: the results that `AgreementInv` of `TendermintPartialSyncRefinement` uses.

`pages.py` defines the pages: the root theorem, the output file, the title and the content module.

## Requirements

- Python 3.
- Graphviz `dot`.
- `tlapm`. The script uses `tlapm --where` to find the TLAPS standard library. To use a different library directory, set `TLAPS_STDLIB`.
- Google Chrome, for `probe.py` and `shot.py`. To use a different path, set `CHROME`.
- The TLA+ files in the submodule `external/formal-tendermint`. Run `git submodule update --init` first.
- An STE checker, for `ste.py`. Set `STE_CHECK` to its path. Without it, `build.py` does not check the prose.

## How to run

```bash
python3 extract.py
python3 po.py
python3 build.py              # all pages
python3 build.py agreement    # one page
python3 probe.py              # check all pages in headless Chrome
python3 shot.py agreement out.png "v=backbone"   # a screenshot
```

You can run the commands from any directory.
`po.py` counts the proof obligations. If `po.json` does not exist, the page does not show the proof obligations.
`build.py` also runs `ste.py`, which checks the prose of the pages with the STE rules.
`probe.py` selects each node of each view, and opens each definition link. It prints one line for each page.
`probe.py` calls the functions of the page. Thus it does not find a problem in the mouse events.
`po.py` runs `tlapm` on a copy of the `.tla` files in a temporary directory. Thus the fingerprints in `tendermint/tla/.tlacache` do not change.

## Files

| File | Content |
|---|---|
| `pages.py` | The pages: root theorem, output file, title and content module. |
| `extract.py` | Reads the `.tla` files and writes the citation graph of each page to `data-<page>.json`. The file also has the definitions that the statements use, and the definitions that these definitions use. |
| `po.py` | Runs `tlapm -N` on each module and writes the count of proof obligations of each result to `po.json`. |
| `build.py` | Computes the layouts with `dot` and writes the page. |
| `content.py` | Termination page: the parts of the backbone, the role of each backbone result, and the description of each module. |
| `content_agreement.py` | Agreement page: the same content. |
| `template.html` | The page: CSS and JavaScript. |
| `notes.html` | The notes at the end of the page. |
| `diagram_lib.py` | The CSS base and the code that colors the names. |
| `ste.py` | Sends the prose of the pages to the STE check. `build.py` runs it. |
| `probe.py` | Checks each built page in headless Chrome. |
| `shot.py` | Takes a screenshot of a built page. |

When the proofs change, run the three commands again. Then read the roles in `content.py` and `content_agreement.py`, because they are written by hand.
