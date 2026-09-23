# Symmetries of the CH2/CP2 compact dual

Working folder for **The CH2/CP2 Compact Dual: Quantum States, Symmetries, and Lorentzian Geometry**, a focused, prose-led explanatory note.

The current [reading PDF](pdf/symmetries-explanatory-note.pdf) and [main TeX source](tex/main.tex) are dated September 18, 2026. The [introduction](tex/introduction.tex) retains the author's accepted prose, with only the requested changes from “compact-dual object/space” to “CH2/CP2 compact dual.” The first full draft is preserved in [the archive](archive/2026-09-17-first-full-draft/README.md).

The exposition introduces the object, places it alongside Witten's Kaluza–Klein program, Dolan–Nash projective-space models, and Penrose's twistor construction, and develops its carrier, local frames, and shared determinant structure. A section explains Killing vectors, holomorphic functions and sections, and kernel-induced transport. The physical representation table, Spin-c construction, Lorentzian examples, and the cited closure classification and its dimension count follow.

The intended starting point requires no independently postulated matter fields or gauge potentials. The text distinguishes the exact induced-connection construction from the outstanding task of reconstructing all physical dynamics.

Sections 1--9 present the geometric arguments directly, retaining supporting numbered citations without naming FPL or DRK in the prose. Those names and the joint closure context are introduced in the closing section. The isometry discussion also distinguishes the Z3 scalar centres of the three-component carriers from the Z2 quotient in the two-component frame decomposition.

An interactive common-tangent illustration is maintained in `visualizations/`, with its mathematical scope in [the visualization notes](visualizations/README.md). The author's selected screenshot is included as Figure 1 in the geometry section, with a caption explaining the lower-dimensional CH1/CP1 analogy. The original screenshot is preserved in `figures/compact-dual-lower-dimensional-analogue.png`; only blank margins are trimmed when typesetting it at the text width.

## Sources and review

- [Claim and dependency record](claims.md)
- [Source and editorial notes](review.md)
- [Verification record](VERIFICATION.md)
- [Exact algebra checker](verification/check_algebra.py)

Existing FPL papers and Lean files are unchanged. Kreder references in the manuscript now use publicly released arXiv or Zenodo versions with DOIs. The closing section summarizes the published non-projective reproductive closure argument, then gives the rank-one dimension count directly.

## Build

Run `make pdf` in this folder. It requires a LaTeX installation with `latexmk` and the packages used in `tex/main.tex`. Build intermediates are kept in `.build/`; the reading copy is placed in `pdf/`.

Run `python3 verification/check_algebra.py` with SymPy available to reproduce the algebra checks. The script also recognizes a local dependency installation under `.build/python-deps/`.

## Single-file source

[`standalone/symmetries-explanatory-note.tex`](standalone/symmetries-explanatory-note.tex) contains the full manuscript, bibliography, TikZ diagram and losslessly embedded illustration. It needs no separate project files. Compile with `latexmk -pdf symmetries-explanatory-note.tex`, or run pdfLaTeX twice. LaTeX automatically writes the embedded illustration as a helper PDF during compilation; no shell escape is required.

Regenerate this distribution after editing the modular manuscript with `python3 verification/build_single_tex.py` (Pillow required). The generated single-file source can also be edited directly. The isolated build and comparison with the reading PDF are recorded in `verification/standalone-build-results.json`.
