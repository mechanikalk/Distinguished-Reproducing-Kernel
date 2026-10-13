Exact Closure in an Intrinsic-Pair Kernel Construction
Version 1.0 -- October 7, 2026

This is a separate selection manuscript synchronized to the verified v2 Lean
development. The imported published paper and its source are unchanged.

Editable standalone source: main.tex
Verified PDF (relative to the v2 root):
  output/pdf/constructed-selection-v1/constructed-selection-v1.pdf

Lean source freeze:
  output/lean-freeze/2026-10-07-constructed-selection-v1/source.tar.gz
Archive SHA-256:
  947697576e72f87bbcdb256ac0ae57934058dd0707024452b61adb09e24b768d
The freeze includes its own manifest, pinned dependency revisions, source
assets, verification record, and restore instructions. It preserves the
checked working tree, including uncommitted files, without claiming a new
Git commit or an archived binary build cache.

Central result:
For either signed canonical chart kernel and n=m+2 >= 2, the specified
trace-corrected intrinsic-pair construction has a nonempty reproductive
branch if and only if n=2. The return formula defines the family being
classified. Exact kernel return derives the quadratic; covariance does not
independently force that formula. Rule/history uniqueness is relative to
the complete implemented generating specification and an initial state.
Universal classification of arbitrary DRK realizations remains open.

Verification:
115 Lean check files, 1,272 dependency reports, 3,182 build jobs, and four
exact-calculation suites passed in the associated verification record.
The counts are dependency reports, not 1,272 new independent theorems.
Only Classical.choice, Quot.sound and propext are permitted by that audit.

The source was requested in the built-in LaTeX editor. Its native compiler
request did not return a result during this task. The delivered PDF was
instead exported with installed pdfLaTeX, compiled twice and visually
inspected page by page; see the PDF verification JSON for the checked hashes.

Re-export from the v2 root using an existing TeX installation:
  mkdir -p tmp/pdfs/constructed-selection-v1
  pdflatex -interaction=nonstopmode -halt-on-error -output-directory=tmp/pdfs/constructed-selection-v1 papers/no-free-parameters/revisions/2026-10-07-constructed-selection/main.tex
  pdflatex -interaction=nonstopmode -halt-on-error -output-directory=tmp/pdfs/constructed-selection-v1 papers/no-free-parameters/revisions/2026-10-07-constructed-selection/main.tex
Inspect the PDF and log before replacing the verified exported copy.
