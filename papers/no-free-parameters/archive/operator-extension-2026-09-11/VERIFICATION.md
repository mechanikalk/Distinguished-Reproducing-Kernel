# Verification of the extended FPL manuscript

September 11, 2026.

## Build and visual review

- Compiled successfully with TeX Live 2023, pdflatex and latexmk: 25 pages.
- Final LaTeX log has no warnings, undefined references/citations, or overfull/underfull boxes.
- All 25 pages were rendered at 110 dpi and visually inspected. Additional full-page inspection covered the local derivative formulas, phase connection, measure transport and predecessor proof. No clipping, overlap, missing glyphs, damaged equations or table defects were found.
- Title, author, section numbering, bibliography and PDF metadata match the extended version.

## New exact checks

| Script | Result | Scope |
| --- | --- | --- |
| `verification/local-response-check.py` | 114 exact identities passed | Both signed gradients and Hessians, intrinsic origin scale, endpoint phase derivative, curvature normalization and geodesic Taylor coefficients |
| `verification/operator-thermodynamic-check.py` | 39 exact checks passed | Gibbs partition derivatives and first law, parameter shift, reference transition, compact moments and off-center half-mode, exact two-step overlap and contraction constants, logarithmic divergence |

The corresponding `.txt` files contain the captured successful outputs. The scripts use SymPy 1.14.0, recorded in `verification/requirements.txt`.

## Retained baseline verification

The unchanged verification scripts and their successful results from the preserved manuscript are included:

- `fpl-curvature-check.py`: all 256 exact curvature components agree with holomorphic sectional curvature -1.
- `fpl-kernel-normalization-check.py`: 546 exact monomial/coefficient checks, comprising 455 compact comparisons through weight 12 and 91 ball monomials through degree 12.
- `fpl-determinant-kernel-check.py`: 15 exact identities for metric determinants, kernel Hessians, isometry covariance and projective coordinate Jacobians.

These are inherited baseline results. The first two use the Python standard library; the determinant script uses SymPy. Their source and saved outputs remain unchanged.

## Mathematical review

Independent reviews checked the integrated scope, signed local response, connection conventions, density normalization, thermodynamic conjugation and entropy correction, and the compact-history proof. A separate check confirmed the stationary-density argument for arbitrary `L^1` probability densities, without entropy assumptions.

The stationary-density and predecessor-history conclusions are proved analytically in the manuscript. Finite symbolic checks corroborate the explicit formulas; they do not replace those proofs or establish global coverage, determinant selection, carried-weight selection or full admissible closure.

## Reproduction

From this source folder, using a Python environment with the recorded requirement installed:

```sh
python3 -m pip install -r verification/requirements.txt
python3 verification/fpl-curvature-check.py
python3 verification/fpl-kernel-normalization-check.py
python3 verification/fpl-determinant-kernel-check.py
python3 verification/local-response-check.py
python3 verification/operator-thermodynamic-check.py
make pdf
```

## Preservation

All 21 original files were verified byte-for-byte against the pre-edit SHA-256 manifest. The 14 non-build files in the separate snapshot and archive also match. The earlier delivery PDF and the copied `compact-dual-kernel.tex` remain unchanged. The workspace record is `../output/fpl-operator-extension-2026-09-11/preservation-verification.json`, alongside `original-sha256.json`.

The delivered PDF is a copy of the visually reviewed build. The source archive excludes build intermediates and includes these notes, the six TeX files, Makefile, five verification scripts, saved results and dependency requirement. See `REVISION_NOTES.md` for the precise scope and outstanding questions.
