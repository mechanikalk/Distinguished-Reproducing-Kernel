# Symmetries Explanatory Note

Working folder for **Symmetry from Geometry: The Compact-Dual Object and Its Physical Representations**, a focused, prose-led explanatory note.

The [introduction](tex/introduction.tex) preserves the wording supplied and approved by the author on September 17, 2026, byte-for-byte. The first full draft is now available as an [11-page PDF](pdf/symmetries-explanatory-note.pdf), with [main TeX source](tex/main.tex).

The exposition begins with the object and its symmetries, develops the carrier, local frames, and shared determinant structure, connects these to physical representations and spinor/Lorentzian structures, and returns to the geometry-selection question. The prose is intended to be approachable across experimental physics, particle physics, string theory, differential geometry, and group theory.

The draft includes a diagram of the carrier/frame construction, a derivation of the Z6 quotient, a one-generation representation table, electric-charge examples, a precise Spin-c construction, and an explicit Lorentz boost. Its closing discussion distinguishes uniqueness of the automorphism group of the specified finite datum from conditional geometric recognition and the open selection problem.

## Sources and review

- [Claim and dependency record](claims.md)
- [Source and editorial notes](review.md)
- [Verification record](VERIFICATION.md)
- [Exact algebra checker](verification/check_algebra.py)

This note is a new explanatory manuscript. Existing FPL papers and Lean files have not been revised. The body uses the September 16 derived-closure correction when discussing geometric selection, while preserving the approved introduction verbatim.

## Build

Run `make pdf` in this folder. It requires a LaTeX installation with `latexmk` and the packages used in `tex/main.tex`. Build intermediates are kept in `.build/`; the reading copy is placed in `pdf/`.

Run `python3 verification/check_algebra.py` with SymPy available to reproduce the algebra checks. The script also recognizes a local dependency installation under `.build/python-deps/`.
