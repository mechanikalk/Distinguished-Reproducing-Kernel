A Compact-Dual Realization of the Distinguished Reproducing Kernel
Rewritten in place -- October 20, 2026
Selection-first opening revised -- October 21, 2026
Degree-general selection and critical review -- October 21, 2026
Critical-review recommendations implemented -- October 21, 2026

Editable standalone source: main.tex

The abstract leads with four-family selection and explicitly displays the DRK
datum, with proper kernel carriage and recursive admission explained in prose.
The manuscript presents the datum and four-family selection before the
compact-dual Hilbert spaces and pairings, complete state update, kernel-derived
metric and phase connection, and geometric consequences. It cites the DRK
foundation directly and replaces the earlier FPL paper rather than citing it.
It uses direct affirmative statements. Detailed exclusion calculations and
formal-verification correspondence are in appendices.

Selection follows the current Lean certificate:
  Drk.FPL.ConstructedCandidateExclusion.compact_four_family_certificate

The four specified kernel-and-return families define the search.
R is excluded for every natural homogeneous degree p >= 2 by conflicting
polynomial coefficients; the displayed family uses p = n+1 on n+1 homogeneous
coordinates, for every n >= 1. H/O retain their existing reproduction contradictions.
The complex family has nonempty admission exactly at tangent dimension two;
the unit-anchor and same-generator trace conditions are explicit in its
family definition. Both signs have recursive analytic constructions. Unique
output and history refer to the complete implemented generating specification.

Imported geometric calculations:
- Positive feature expansion and ten compact cubic modes.
- Explicit reproducing measures and monomial norms.
- Complete carried-frame and section return, covariance, and recurrence.
- Normalized overlaps and their comparison-metric identity.
- Both explicit four-dimensional real metric tensors, volume, Ricci and scalar curvature.
- A single unified compact-dual kernel formula in the conclusion.
- Section metric times geometric volume as the reproducing pairing.
- Kernel-slot phase connection and its curvature.

All metric calculations use g_K = Re(partial partial-bar log K), without
switching to the working paper's rescaled curvature convention.

Sources:
  papers/distinguished-reproducing-kernel/tex/main.tex
  papers/no-free-parameters/pdf/no-free-parameters-hybrid.pdf
  https://zenodo.org/records/22834542
  papers/no-free-parameters/carried-frame-metric-v2.tex
  papers/no-free-parameters/revisions/2026-10-07-constructed-selection/main.tex
  checks/datum-selection-dependency-trace.json

The published June FPL PDF and separate selection manuscript are preserved.
The October 17 selection trace is retained as historical provenance. The
October 21 degree-general real exclusion and updated four-family certificate
are checked separately in checks/real-homogeneous-power-verification.json.
The manuscript distinguishes displayed geometric derivations from formalized
selection, state transport, phase coefficient, and specified-history results.

The selection proof now uses the existing trace-balanced reduction Q=A directly
for its rank bound, while retaining the stronger scalar-quadratic argument as
an auxiliary appendix. The recovered companion and frame phase are displayed.
The comprehensive review and prioritized recommendations are saved in
critical-review-2026-10-21.txt; its closing implementation record tracks the
subsequent changes. Admission now has an exact mathematical definition; the
family comparison has its own table and explanation; the full H/O weighted
probe equations appear in the appendix. Selection and recursive-realization
uniqueness are separate named results. The introduction states the scientific
question and contribution, the distinct carriers have a legend, and a native
PGFPlots figure displays the compact/noncompact marker overlap through a cycle.
The local quadratic loss of overlap is identified with the kernel metric.

The formal-source archive is prepared at
output/lean-freeze/2026-10-21-fixed-point-law/
fixed-point-law-selection-fac63e71e12e788d.tar.gz
with source manifest, pinned dependencies, reproduction commands, and execution
records. The manuscript cites this exact local snapshot. Public deposition and
journal-specific final formatting remain publication steps; no release was
published and no separate PDF was exported.

Validation is recorded in verification.json beside this source. The desktop
LaTeX compiler checks the open document; draft-mode TeX checks typography and
references without producing another PDF. No separate PDF was exported for
this rewrite. The output/pdf/fixed-point-law-2026-10-19 files preserve the
previous October 19 draft and its verification record.
