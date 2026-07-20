# FPL Proof Gap Ledger

This ledger tracks the five upstream theorem gaps exposed by comparing the
current Lean development with the stronger manuscript-level FPL narrative.

The current Lean theorem ladder is intentionally conditional: it proves the
final composition from structured inputs. The work below is about replacing
some of those inputs by derived theorem packages.

## Five Problems

1. **Well-posed exact closure.**
   Define the formal well-posedness package for exact closure, including the
   state space, closure transform, kernel component, admissible topology, and
   closure stability requirements.

2. **Regularity and separation forced by closure.**
   Prove that well-posed exact closure forces the analytic constraints needed
   by the DRK/FPL layers: holomorphic or analytic kernel sections, positive
   diagonal, admissible geometry, and point-separating normalized overlap.

3. **Scalar-only obstruction from the intended closure/residue operator.**
   Replace the current scalar-obstruction input by a theorem from the actual
   closure/residue construction, or explicitly keep FPL conditional on scalar
   obstruction.

4. **Rank-one exterior absorber from exact closure.**
   Replace the current rank-one exterior input by a theorem that exact closure
   selects a rank-one absorber. This absorber must be distinguished from the
   full Kähler Hessian, which is generally not rank one in the Bergman ball.

5. **Analytic boundary-transfer and factorization data.**
   Prove the boundary-transfer and factorization packages used by the BSO/GBR
   layers from the intended analytic boundary/residue construction.

## Problem 1: Well-Posed Exact Closure

### Current Lean Status

Lean now has a common realized-closure package:

- `Common.RealizedExactClosureData`
- `Common.WellPosedExactClosure`

The data package stores the primitive exact closed-state witness together with
an admissible topology, cutoff, boundary chart, angular frame, regularization
class, boundary residue, and a cutoff/regularized realization of the exact
state transform. It proves back into the existing exact API:

- `RealizedExactClosureData.toExactClosedState`
- `RealizedExactClosureData.toExactFixedPoint`
- `RealizedExactClosureData.closure_kernel_component_eq`
- `RealizedExactClosureData.toNonProjectiveExact`

It also records the named stability/independence obligations for the realized
residue and closure topology.

### Scope Boundary

This closes the formal interface gap for issue 1. It intentionally does not
store regularity/separation as fields of the realized closure object. Problem 2
is handled by a separate theorem package saying those constraints are forced by
the fact that the closure branch is realized and stable.

### Verification

`lake build Drk.Papers.NoFreeParameters` succeeds with this interface in place.

## Problem 2: Regularity And Separation Forced By Closure

### Current Lean Status

Lean now has a concrete source package and a derived regularity bridge:

- `NoFreeParameters.ClosureAdmissibleKernelStateData`
- `NoFreeParameters.ClosureForcesAdmissibleKernelStates`
- `NoFreeParameters.ClosureForcesRegularity`

For each concrete `RealizedExactClosureData` branch,
`ClosureAdmissibleKernelStateData` supplies the stable denominator,
nonzero diagonal data, normalized-overlap equality case, and logarithmic
geometry. The same canonical data package supplies:

- `KernelNormalizedOverlapData`
- exact normalized coincidence via
  `ClosureAdmissibleKernelStateData.exactCoincidence`
- nonzero diagonal via
  `ClosureAdmissibleKernelStateData.kernel_diag_ne_zero`
- point separation via
  `ClosureAdmissibleKernelStateData.normalized_coincidence_iff_diagonal`
- logarithmic Hermitian geometry via
  `ClosureAdmissibleKernelStateData.potential_eq_log_kernel_diagonal`

This captures the logical direction requested in the manuscript: regularity is
not an extra imported assumption on the kernel. It is the output of the theorem
package attached to realized exact closure.

### Remaining Analytic Content

The manuscript now gives the concrete proof spine:

realized exact closure
-> closure-admissible nonzero kernel states
-> positive diagonal
-> normalized kernel states
-> Cauchy--Schwarz equality case
-> normalized-overlap separation
-> chart-invariant residue
-> logarithmic Hermitian geometry.

Lean now mirrors this spine with `ClosureAdmissibleKernelStateData`. The
remaining analytic work is to instantiate that source object from the actual
closure/residue operator, rather than supplying it as a theorem package.

### Verification

`lake build Drk.Papers.NoFreeParameters` succeeds with this bridge in place.

## Problem 3: Scalar-Only Obstruction

### Current Lean Status

Lean still keeps `ScalarOnlyObstruction` as the reusable obstruction API:

- `NoFreeParameters.ScalarOnlyObstruction`
- `BoundaryScalarObstruction.PurelyScalarBoundaryObstruction`
- `SelectionHypothesesData.scalarOnly`
- `UnifiedExactNormalizationData.scalarOnly`

The new concrete source package and bridge deriving this API from exact-closure
admissibility and realized closure/residue data are:

- `NoFreeParameters.AdmissibilityForcesResidueScalarityData`
- `AdmissibilityForcesResidueScalarityData.inputState_admissibleSigma`
- `AdmissibilityForcesResidueScalarityData.residueFrameIndependent`
- `AdmissibilityForcesResidueScalarityData.toClosureResidueScalarityData`
- `AdmissibilityForcesResidueScalarityData.toScalarOnlyObstruction`
- `NoFreeParameters.ClosureResidueScalarityData`
- `ClosureResidueScalarityData.toScalarOnlyObstruction`
- `ClosureResidueScalarityData.noNonRadialBoundaryResidue`
- `selection_hypotheses_data_of_realizedClosureResidue`
- `selection_hypotheses_data_of_admissibilityResidueScalarity`

This gives the proof graph the intended direction:

realized closure -> admissible Sigma -> residue frame independence
-> scalar-only obstruction
-> final selection hypotheses.

### Manuscript Status

The unified manuscript now takes the conservative Option A at the prose level:
`T_K` is admitted as an exact closure transform only on realized branches where
the cutoff integral has a stable, regulator-independent boundary residue. The
scalarity argument is then:

realized closure -> admissible Sigma -> representative/frame-independent residue
-> no angular residue -> scalar-only obstruction.

This is a domain/meaning condition for the exact closure transform, not a
claim that scalarity follows from the bare pair equation alone.

### Mathematical Risk

The review's proposed Bergman-ball calculation challenges the printed closure
formula: the leading boundary-divergent ratio may be nonconstant even in
complex dimension two. If that calculation applies to the intended operator,
then the manuscript must not claim scalarity from that formula.

### Fix Paths

Path A: **derive scalarity from a corrected closure/residue operator.**

- Define the intended closure/residue operator precisely.
- Identify the exact residue projection used by FPL.
- Prove that the residue projected by that operator is scalar under
  well-posed exact closure.
- Show that the review's nonconstant angular term is either outside the
  projected residue or is cancelled by a formally specified normalization.

Path B: **keep FPL conditional.**

- State the FPL theorem as:
  given exact non-projective closure, scalar-only obstruction, boundary
  rigidity, global topology, and exterior absorption data, the ladder selects
  canonical `CH^2`.
- Move any unproved scalarity derivation into a conjecture or companion target.
- Update prose so scalar obstruction is not presented as already derived from
  the displayed integral.

### Remaining Analytic Content

The manuscript now gives the concrete scalarity proof spine:

realized exact closure
-> admissible Sigma
-> residue independent of cutoff/chart/frame
-> frame-independent residue has no angular component
-> scalar-only obstruction.

Lean now mirrors this spine with
`AdmissibilityForcesResidueScalarityData`: exact closure supplies
`inputState_admissibleSigma`, admissibility supplies residue frame
independence, and frame-independent residues derive
`ClosureResidueScalarityData`, which then supplies scalar-only obstruction.
The remaining analytic work is to instantiate the admissibility source object
from the actual boundary residue representation.

## Problem 4: Rank-One Exterior Absorber

### Current Lean Status

Lean now has a concrete exact-closure absorber source package:

- `ExactClosureAbsorberData`
- `ExactClosureAbsorberData.inputState_admissibleSigma`
- `ExactClosureAbsorberData.absorber_exteriorRank_eq_one`
- `ExactClosureAbsorberData.exactClosure_exhausts_boundaryResponse_from_admissibility`
- `ExactClosureAbsorberData.toRankOneExteriorData`
- `ExactClosureAbsorberData.toExteriorAbsorptionData`
- `ExactClosureAbsorberData.complexDimension_eq_two`

This package distinguishes the selected absorber from the full Kähler Hessian:
it records factorization through a scalar residue line, proves the selected
absorber has exterior rank one, invokes exact-closure admissibility to produce
boundary-response exhaustion, and then produces the existing
`ExteriorAbsorptionData` consumed by dimension forcing.

The final dimension theorem remains arithmetic:

`n - 1 = 1 -> n = 2`.

Lean does not prove that the full Kähler Hessian or the full
`partial partialbar` contrast form is rank one.

### Manuscript Status

The unified manuscript now closes the prose-level gap. It distinguishes the
selected exterior absorber from the full Kähler Hessian, defines the residue
line generated by the nonzero scalar boundary/contact residue, and proves the
selection step:

realized exact closure -> admissible Sigma -> scalar-only residue
-> unified normalization -> absorber factors through the residue line
-> exhaustion of the admissible response space.

The rank-one conclusion is then a corollary because the residue line is
one-dimensional. The full Hessian remains the ambient Hermitian geometry and
is not claimed to be rank one.

### Mathematical Risk

If the manuscript identifies the absorber with the full form
`partial partialbar d_A`, the rank-one claim is false in the standard Bergman
ball: at the basepoint this form is full rank. Therefore the absorber used by
FPL must be a different object, such as a selected channel/line-projected
exterior component.

### Fix Paths

Path A: **define a separate rank-one absorber selected by exact closure.**

- Introduce a formal absorber object distinct from the full Kähler metric.
- Give it a channel, image line, exterior rank, and boundary contact degree.
- Prove exact closure selects this absorber rather than the full Hessian.
- Then the existing Lean `RankOneExteriorData` can become the conclusion of
  that theorem instead of an input.

Path B: **weaken dimension selection.**

- State dimension forcing conditionally:
  if the exact branch admits a rank-one exterior absorber compatible with
  boundary contact degree, then `n = 2`.
- Make clear that full Bergman `partial partialbar d_A` is not the absorber
  used in the argument.

### Remaining Analytic Content

The Lean source object now matches the manuscript fix. The remaining analytic
work is to instantiate `ExactClosureAbsorberData` from the actual
closure/residue operator, scalar residue line, and admissibility-to-exhaustion
argument. The arithmetic proof in
`Dimension.lean` remains unchanged.
