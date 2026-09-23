# Verification — September 17, 2026

The first full reading draft has **11 pages**, including its bibliography.

## Introduction preservation

The approved `tex/introduction.tex` is unchanged byte-for-byte. Its SHA-256 is:

`a824492e7f212a3549892a0ac4f3e804441279dafe8fe083b6ab562e1f99bce3`

The complete approved introduction fits on the opening page.

## Mathematical checks

`verification/check_algebra.py` passed **44 exact checks** using SymPy. The saved output is in `verification/algebra-results.txt`.

The checks cover both signed metric determinants, the primitive determinant weights, the six-element covering kernel, all five representation-table hypercharges and descent conditions, the internal component count, electric-charge examples, the exterior-square dimension, the Hermitian determinant, an explicit boost, the rank-one null product, canonical/twisted bundle dimensions, the higher-multiplicity periodic-return example, and preservation of the introduction.

These are algebraic consistency checks. They do not prove physical mode selection, generation count, whole-state DRK admission, or unconditional geometric uniqueness. Those distinctions are stated in the manuscript and tracked in `claims.md` and `review.md`.

## Build and document checks

- Built with `make pdf`, using `latexmk` and pdfLaTeX (TeX Live 2023).
- Final LaTeX log contains no warnings, unresolved references/citations, or overfull/underfull boxes.
- All 35 source labels are unique; all 11 bibliography entries resolve.
- PDF has 11 sequentially numbered pages and no extracted unresolved-reference markers.
- All bibliography entries appear together on the final page.
- Final source hashes, output hash, page text lengths, and build results are recorded in `verification/build-results.json`.
- Local reference-source hashes are recorded in `verification/source-manifest.json`.

## Visual review

All 11 pages of the final PDF were rendered with Poppler at 120 dpi and inspected. The title and introduction, section transitions, carrier/frame diagram, representation table, equation alignment, long formulas, footers, and complete bibliography were checked. No clipping, overlap, missing glyphs, or unreadable labels were found. The Dirac identity was split into aligned lines to give its equation number adequate space.

Renderings and transient build files remain in the ignored `.build/` directory. The delivered reading copy is `pdf/symmetries-explanatory-note.pdf`.
