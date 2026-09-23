# Verification of the extended FPL manuscript

September 12, 2026.

## Current build and visual review

- Compiled successfully with TeX Live 2023, pdflatex and latexmk: 45 pages.
- Final LaTeX log has no warnings, undefined references/citations, or overfull/underfull boxes.
- All pages were rendered at 110 dpi and reviewed for layout. Additional full-page review covered Section 16 on pages 36-41 and the bibliography. The final reference now fits on the bibliography page. No clipping, overlap, missing glyphs or damaged equations were found.
- Title, author, date, section numbering and bibliography are consistent with the extended manuscript.

## New exact checks

`verification/dual-restricted-response-check.py` passed **358 exact identities and rank checks** with SymPy 1.14.0. Its captured output is `verification/dual-restricted-response-check.txt`.

| Check group | Count |
| --- | ---: |
| Frame reconstruction, determinant character and covariance | 62 |
| Curvature trace from the signed metric | 8 |
| Compact-dual isotropy orbit ranks | 8 |
| Mixed kernel metric, curvature and product polar moments | 114 |
| Relative generator and complete direct-sum generator | 45 |
| Restricted leaf from actual pair overlap and section metric | 108 |
| Local transport-saturation identities | 13 |

The frame calculation checks both determinant signs under general orthonormal complex-frame transformations. The curvature trace is differentiated directly from the signed metric. The mixed kernel has four complex metric directions, separate branch metric blocks and additive phase curvature; factored monomial norms agree with kernel coefficients. The compact-dual isotropy orbits have ranks three, zero and two at the specified strata.

At equal contrast the relative complex Hom generator has square `-I/9`. The whole direct sum retains two distinct weights and has a quartic minimal polynomial. Exact examples distinguish their returns: at `q = 5/2` the whole generator returns after `18 pi`, but not after the relative period `6 pi`.

The actual pair-overlap differential shows that fixing the anchor section and overlap phase imposes rank six, leaving four independent tangent directions. The restricted full section metric has rank four and is the coherent phase square plus `3g/4`. The saturation checks verify complex-scalar invertibility and derivatives of projected horizontal fields used in the analytic bracket proof.

These finite calculations corroborate formulas and ranks. The manuscript supplies the global bundle, kernel reproduction, relative return, leaf, curve and bracket arguments. Neither the checks nor those constructions establish admission, geometric coverage, or identification of the full operator `T_K`.

## Independent mathematical review

Two independent reviews checked frame reconstruction, Riesz and determinant phases, metric and curvature normalization, exact product reproduction, relative versus complete return, restricted leaf geometry, curve integrability, bracket saturation and the joint scope. Their precision edits are incorporated: explicit product metric normalization, fiberwise projective completion over a noncompact base, canonical projective metric without a phase-gauge assertion, and pointwise frame extensions in the bracket proof.

Both alternatives remain subject to the conjunction on the same state, operator and response. The eight-dimensional bound applies when its transport condition is met; it is not asserted as a requirement already established by C1-C7.

## Retained verification

The following scripts and successful saved outputs are unchanged from the preserved 40-page manuscript:

| Script | Retained result | Scope |
| --- | --- | --- |
| `anchor-response-check.py` | 880 exact checks | Complete packet, connection, Jacobi reconstruction, section generator, metric-derived curvature and domain rank |
| `paired-section-response-check.py` | 334 exact checks | Full pair differential, readout ranks, contact fiber, relative connection, geometric and section return |
| `section-state-response-check.py` | 137 exact identities | Coherent metric, phase curvature, curve jets, monomial norms and pointed Reeb response |
| `local-response-check.py` | 114 exact identities | Signed gradients/Hessians, intrinsic scale, endpoint connection and curvature |
| `operator-thermodynamic-check.py` | 39 exact checks | Gibbs formulas, measure transport, compact composition, contraction and divergence |
| `fpl-curvature-check.py` | 256 exact components | Negative-branch curvature normalization |
| `fpl-kernel-normalization-check.py` | 546 exact checks | Compact coefficients and ball monomial norms |
| `fpl-determinant-kernel-check.py` | 15 exact identities | Determinants, kernel Hessians and covariance |

These are inherited results, not additional runs for this revision. The curvature and normalization baseline scripts use the Python standard library; the other scripts use the SymPy version in `verification/requirements.txt`.

## Reproduction

From this source folder, with the recorded dependency installed:

```sh
python3 -m pip install -r verification/requirements.txt
python3 verification/dual-restricted-response-check.py
make pdf
```

The retained scripts can also be run individually to reproduce their earlier results.

## Preservation and scope

The preceding 40-page archive has 31/31 exact manifest matches. The 35-, 30- and 25-page archives have 28/28, 25/25 and 22/22 respectively: 106 verified files in total. All eight inherited checker scripts, eight captured outputs and requirements match the 40-page snapshot (17/17). The seven untouched TeX includes also match it (7/7).

The original 14-page working folder has 21/21 original manifest matches; the repository geometry-kernel archive preserves all 14 distributable files, omitting only seven build intermediates. No preserved file was changed.

The current manuscript has ten TeX sources and nine verification scripts. It supplies concrete dual-composite and restricted-transport constructions and their response calculations. It does not establish full admissible closure, unrestricted geometric coverage, determinant selection or thermodynamic-weight selection.
