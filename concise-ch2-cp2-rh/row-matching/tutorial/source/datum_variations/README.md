# What must survive?

The report is a self-contained investigation of relational reproduction. The companion archive lets a reader regenerate the finite checks and inspect the cited source statements. Its paths are relative to the working directory called concise-ch2-cp2-rh.

## Reproduce the numbers

From the extracted folder use Python 3.10 or later.

```
cd row-matching/tutorial/source/datum_variations
python3 -B check_variations.py
python3 -B verify_all.py
```

Only the Python standard library is required for the checks. The verifier compares SHA-256 digests of the source snapshot and the recorded outputs of seven experiments. It runs the supplied Python checks with assertions enabled. The evidence file preserves exact output and results.json contains the new finite counts. The two-name orbit calculation uses the possible fixed sets and multiplies the independent choices of images of orbits. The three-name count enumerates the symmetry criterion on pairs, with a possibly different map per pair.

The archive includes selected Lean sources and explanatory notes for reading. These are a snapshot, not a complete import closure. Some local links in the original research notes point outside the included subset. There is no new Lean formalization or kernel replay here. The initial Lean premises are unchanged.

## Page guide

- Pages 1 to 3 introduce the question and classify the implications of rule equality.
- Pages 4 to 7 explore the four-state square, conditional joint flips, countermodels, and uniform flips.
- Pages 8 to 12 explore answers as states, name independence, indistinguishability, closure and growth.
- Pages 13 to 15 trace the comparison with the Lean results and the single-yes experiment.
- Page 16 is a linked summary. Pages 17 and 18 contain proofs, verification scope and the source map.

## Optional PDF rebuild

The PDF generator is included for convenience. It uses ReportLab 4 and the Avenir Next, Menlo and Georgia fonts at their macOS system paths. Run `python3 -B make_report.py` from this folder to build it. Set REPORT_OUT to override the destination. A fresh build may have a different timestamp.
