# TeX Sources

The September 11 standalone Casimir revision is now current at
[`main-casimir-boundary-intertwiner.tex`](main-casimir-boundary-intertwiner.tex).
See the [paper and build guide](../casimir-intertwiner.md) for its PDF, checks
and preserved predecessor.

The earlier Gaussian-theta manuscript is preserved as the PDF:

- `../pdf/The_Riemann_Hypothesis-2.pdf`

Its original standalone TeX source has not been reconstructed in this
workspace.

The July 2026 compact-dual revision is maintained separately:

- source: `main-dual-pair.tex`
- PDF: `../pdf/The_Distinguished_Reproducing_Kernel_on_the_Dual_Pair.pdf`

This revision proves the kernel, metric, self-adjointness, projective-unitary,
special-unitary lift, and compact topological statements. It states the
critical-line conclusion conditionally on an explicit self-adjoint
determinant and compact-dual trace identity, which remains the open theorem.

## Graph-Lift Spectral Repair, September 9, 2026

- source: `main-graph-lift-spectral-repair.tex`
- PDF: `../pdf/Graph_Lift_Spectral_Transfer_Repair.pdf`
- checks and scope: `../scripts/graph-lift-repair-README.md`

This note replaces the unqualified graph-norm bounded-similarity inference
with a proved dense-intertwiner theorem for Hilbert-Schmidt operators. It
includes an exact counterexample to the old inference and a rootwise route
that does not require graph-determinant transfer. The concrete kernel
readout's global admission/covariance is not established by this repair;
global arithmetic continuation is retained. The historical grassroots and
dual-graph sources have not been overwritten.

The same note now proves that two-sided reducing-graph closure supplies the
Schatten estimate automatically. Retaining the arithmetic model's rank-one
boundary term reduces its graph estimate to one boundary-vector admission
test, conditional on the actual auxiliary transport covariance. The compact
norm and this covariance are not yet calculated. Nineteen exact algebraic
checks accompany that reduction; it does not claim to close RH.

The compact-norm update calculates the norm formula in the fixed
tensor-kernel basis and gives a boundary spectral form under covariance.
The compact readout coefficients are not specified in the existing
construction, so the requested compact norm remains uncomputed. Ten new
checks bring the total to 29, including a source-only interval calculation
which is not passed off as a compact norm.

The cross-reading update adds a shared-Gram completion theorem and derives
unit compact basis norms directly when the shared pairing is the original
arithmetic one. It verifies the existing holomorphic ball-to-compact tensor
map on full kernel packets. The arithmetic Casimir embedding instead lands
in radial L2 space, so its identification with that map is not presumed.
The arithmetic isometric adjoint and its exact radial Gram are retained;
they are not listed as missing results.
An exact model-kernel Gram identity states what would identify the actual
arithmetic readout without requiring individual coefficients. Nine new
exact tests bring the total to 38. This supersedes the earlier suggestion
that explicit compact coefficients are necessary for the norm step.

## Radial Compact Gram Test, September 9, 2026

- source: `main-radial-compact-gram-test.tex`
- PDF: `../pdf/Radial_Compact_Dual_Gram_Preservation_Test.pdf`
- checks and scope: `../scripts/radial-compact-gram-README.md`

This companion computes the scalar compact Casimir-wave Gram explicitly.
Literal wave continuation with unchanged Plancherel coefficients is not
isometric on the full radial space. Its ordinary synthesis diverges for
the original arithmetic boundary vector in one Weyl channel. These are
tests of that implementation, not an identification of the abstract DRK
closure-response carrier with scalar compact L2, or a proof that every
possible response map fails. The note retains the established arithmetic
isometry and states the restricted Gram identity still required of the
actual compact response. Eleven checks bring the combined total to 49.
No original manuscript or existing proof result is overwritten.
