# Verification of the extended FPL manuscript

September 12, 2026.

## Build and visual review

- Compiled successfully with TeX Live 2023, pdflatex and latexmk: 30 pages.
- Final LaTeX log has no warnings, undefined references/citations, or overfull/underfull boxes.
- All 30 pages were rendered at 110 dpi and visually inspected. Additional full-page inspection covered the local derivative formulas, phase connection, measure transport and predecessor proof. No clipping, overlap, missing glyphs, damaged equations or table defects were found.
- Title, author, section numbering, bibliography and PDF metadata match the extended version.

## Exact checks for the current and preceding extensions

| Script | Result | Scope |
| --- | --- | --- |
| `verification/section-state-response-check.py` | 137 new exact identities passed | Independent two-point coherent overlap derivatives, metric and curvature signs, general coherent curve jets, polar monomial norms, pointed contrast gradient, contact form, Reeb normalization and period |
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

Independent reviews of the new section checked the projection-domain classification, the distinction between constant histories and nonzero response, the coherent metric and Hilbert-norm expansion, pointed contact/Reeb formulas, and the distinction between section phase and geometric boundary phase. The older reviews checked the integrated scope, signed local response, connection conventions, density normalization, thermodynamic conjugation and entropy correction, and the compact-history proof. A separate check confirmed the stationary-density argument for arbitrary `L^1` probability densities, without entropy assumptions.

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
python3 verification/section-state-response-check.py
make pdf
```

## Preservation

Before this edit, all 22 source, PDF, documentation, build-recipe and verification files of the current 25-page version were copied into `archive/operator-extension-2026-09-11/`. Its `preserved-sha256.json` records their hashes. The earlier 14-page source snapshot and working-folder manuscript remain separately preserved.

The current source has seven TeX files and six verification scripts. Prior verification scripts and saved results are unchanged; only the 137 new section-state identities were run for this mathematical addition. The predecessor and response conclusions have analytic proofs; the symbolic checks corroborate their explicit formulas and do not establish full admissible closure.
