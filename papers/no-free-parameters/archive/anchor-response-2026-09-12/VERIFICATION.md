# Verification of the extended FPL manuscript

September 12, 2026.

## Current build and visual review

- Compiled successfully with TeX Live 2023, pdflatex and latexmk: 40 pages.
- Final LaTeX log has no warnings, undefined references/citations, or overfull/underfull boxes.
- All 40 pages were rendered at 110 dpi and reviewed for layout. Additional full-page review covered the new Section 15 on pages 32-36, including the reconstruction, transport, curvature table and domain theorem. No clipping, overlap, missing glyphs or damaged equations/tables were found.
- Title, author, date, section numbering and bibliography remain consistent with the extended manuscript.

## New exact checks

`verification/anchor-response-check.py` passed **880 exact identities and rank checks** with SymPy 1.14.0. Its captured output is `verification/anchor-response-check.txt`.

| Check group | Count |
| --- | ---: |
| Actual overlap and invertible response packet | 28 |
| Connection and full Hilbert metric reconstruction | 116 |
| Jacobi coefficients and canonical anchor lift | 50 |
| Direct coherent-section generator | 2 |
| Generator commutator | 38 |
| Metric-derived curvature | 592 |
| Curvature brackets and rank | 54 |

The checker differentiates the actual signed overlap, verifies the full ten-coordinate reconstruction and all independent metric coefficients, checks the Jacobi ODEs and the kernel lift, and evaluates the differential-operator commutator on monomials through degree four. That last calculation checks differential expressions; degree four is not asserted to be part of the compact degree-three section space.

The curvature is independently derived from second derivatives of the actual metric at the origin, with all 256 tensor components checked on each branch. Four curvature brackets have rank four in the common-phase/direction components; together with four anchor directions their rank is eight at fixed complex overlap. The packet determinant is nonzero throughout the stated regular chart.

The global presentation, Jacobi reconstruction, transport compatibility, bracket formula and conditional domain theorem have analytic proofs in the manuscript. Local exact checks corroborate their formulas; they do not replace these proofs or select an admitted state domain.

## Independent mathematical review

Two independent reviews checked the global pair presentation, both signed distance ranges, phase conventions, Jacobi reconstruction, transvection lift and generator, curvature signs, geometric return compatibility, and the local domain saturation proof. Resulting clarifications distinguish the square norm of a pair tangent, determinant-frame formulas and their compact continuation, anchor transport from transport along a Reeb orbit, infinitesimal curvature from finite-loop claims, and a conditional domain restriction from a requirement already derived under C1-C7.

The manuscript retains the distinction between the datum's boundary response and the complete pair tangent. It neither discards anchor variations nor claims that the full section return has the quadratic contact-line algebra. The response connection may have curvature even though the ambient projection has zero higher derivatives.

## Retained verification

The following scripts and captured successful outputs are unchanged from the preserved 35-page manuscript:

| Script | Retained result | Scope |
| --- | --- | --- |
| `paired-section-response-check.py` | 334 exact checks | Full pair differential, readout ranks, contact fiber, relative connection, geometric and section return |
| `section-state-response-check.py` | 137 exact identities | Coherent metric, phase curvature, general curve jets, monomial norms and pointed Reeb response |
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
python3 verification/anchor-response-check.py
make pdf
```

The retained scripts can also be run individually to reproduce their earlier results.

## Preservation and scope

All 28 files in the preceding 35-page snapshot were hash-verified against `archive/paired-response-2026-09-12/preserved-sha256.json`. The 30- and 25-page archive manifests were also checked without changing their files. The 14-page archive was not modified. All seven prior verification scripts and saved results remain unchanged.

The current manuscript has nine TeX sources and eight verification scripts. The complete response packet and anchor transport are calculated within the proposed ordered coherent-pair format. The domain theorem applies when all canonical anchor transport is allowed; its status under the joint datum remains open. These results do not establish full admissible closure, unrestricted geometric coverage, determinant selection or thermodynamic-weight selection.
