# Verification of the extended FPL manuscript

September 12, 2026.

## Current build and visual review

- Compiled successfully with TeX Live 2023, pdflatex and latexmk: 35 pages.
- Final LaTeX log has no warnings, undefined references/citations, or overfull/underfull boxes.
- All 35 pages were rendered at 110 dpi and inspected for layout. Full-page inspection additionally covered the new Section 14 on pages 27-31, including the pair differential, contact-fiber theorem, exact sequence, geometric transport and section generator. No clipping, overlap, missing glyphs, or damaged equations/tables were found.
- Title, author, date, section numbering and bibliography remain consistent with the extended manuscript.

## New exact checks

`verification/paired-section-response-check.py` passed **334 exact identities and rank checks** using SymPy 1.14.0. The captured output is `verification/paired-section-response-check.txt`.

The script differentiates the actual signed coherent overlap with both endpoints and both section phases varying. It checks rank-two overlap response, rank-seven anchor-and-overlap readout, the three-dimensional fiber, common active phase, both pointed connections, all independent relative-curvature components, the Reeb contact identities, horizontal generator and period, the nonzero second transverse response, and the coherent Reeb tangent norms. Direct differentiation of the signed kernel verifies the full section Euler generator. Homogeneous coefficients and weights are checked for all four compact degrees and the first eight negative degrees; a Vandermonde rank check corroborates the quadratic obstruction.

The infinite homogeneous-weight result, closed orbit-span argument, generator domain, submersion theorem and contact-fiber interpretation are proved analytically in the manuscript. Finite checks support their explicit formulas; they do not replace those proofs or establish full admissible closure.

## Independent mathematical review

Two independent reviews checked the complete pair differential, passive versus active phase changes, compact bundle and global readout, overlap ranks, contact fibers, exact sequence, phase conventions, Reeb lift, generator domain and the obstruction to a quadratic full-section generator. Review identified a needed precision in the geometric transport: the centered charts must be standard signed charts obtained by holomorphic isometries. That qualification is included.

The conjunction review confirmed that the argument distinguishes the datum's boundary response from the complete ten-dimensional pair tangent. It explicitly recognizes the legitimate radial bulk direction and limits the obstructions to the stated proposed response identifications. No universal anchor or contrast, extra unitarity axiom, or requirement of nonconstant predecessor histories is introduced.

## Retained verification

The following scripts and captured successful outputs are unchanged from the preserved 30-page manuscript:

| Script | Retained result | Scope |
| --- | --- | --- |
| `section-state-response-check.py` | 137 exact identities | Coherent metric, phase curvature, general curve jets, monomial norms, pointed contact and Reeb response |
| `local-response-check.py` | 114 exact identities | Signed gradients/Hessians, intrinsic scale, endpoint connection and curvature |
| `operator-thermodynamic-check.py` | 39 exact checks | Gibbs formulas, measure transport, compact composition, contraction and divergence |
| `fpl-curvature-check.py` | 256 exact components | Negative-branch curvature normalization |
| `fpl-kernel-normalization-check.py` | 546 exact checks | Compact coefficients and ball monomial norms |
| `fpl-determinant-kernel-check.py` | 15 exact identities | Determinants, kernel Hessians and covariance |

These are inherited verification records, not additional runs for this revision. The first two baseline scripts use the Python standard library; the others use the SymPy version recorded in `verification/requirements.txt`.

## Reproduction

From this source folder, with the recorded dependency installed:

```sh
python3 -m pip install -r verification/requirements.txt
python3 verification/paired-section-response-check.py
make pdf
```

The retained scripts can also be run individually to reproduce the earlier verification.

## Preservation and scope

All 25 files in the preserved 30-page snapshot were hash-verified against `archive/section-state-2026-09-12/preserved-sha256.json`. The earlier 25-page archive manifest was also checked; the 14-page archive was not modified. All six prior verification scripts and saved results remain unchanged.

The current manuscript has eight TeX sources and seven verification scripts. The new geometric return, its line algebra and its full section lift are distinct calculated actions. The update does not claim an intrinsic admitted whole-state domain, a complete identification of the datum's return channel, unrestricted geometric coverage, determinant selection, or selection of the carried thermodynamic weight.
