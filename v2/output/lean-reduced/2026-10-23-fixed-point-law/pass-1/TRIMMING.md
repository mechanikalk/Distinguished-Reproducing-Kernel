# Paper-copy reduction log

The original source tree is preserved in `original-lean-source.tar.gz`, with
file hashes in `original-source-manifest.json`. All reductions described here
apply only to the separate `source/` copy. The working project files are
unchanged.

The reduction retains the manuscript's named endpoints and their supporting
proofs. It removes alternative research branches rather than weakening
statements or adding premises. Import-closure pruning and compilation are
recorded separately by the package validation workflow.

## ConstructedCandidateExclusion.lean

Retained declarations, including their original statements and proof bodies:

- `not_admitted_of_no_transition` (private admission helper)
- `complex_certificate`
- `complex_identification_certificate`
- `quaternionic_homogeneous_admitted_empty`
- `octonionic_compact_admitted_empty`
- `compact_candidate_exclusion_certificate`
- `compact_four_family_certificate`

Removed alternative endpoints:

- `real_signed_admitted_empty`
- `real_homogeneous_admitted_empty`
- `quaternionic_compact_admitted_empty`
- `quaternionic_inverse_admitted_empty`
- `octonionic_admitted_empty`
- `candidate_exclusion_certificate`
- `evaluation_candidate_exclusion_certificate`
- `direct_return_candidate_exclusion_certificate`

The paper uses the general real homogeneous-power exclusion, the homogeneous
quaternionic norm-cubic exclusion, and the compact octonionic norm-cubic
exclusion. These are exactly the branches assembled by
`compact_four_family_certificate`. The other certificates concern alternative
evaluators, inverse kernels, or direct-return constructions.

Removed imports:

- `QuaternionicFiniteProbeExclusion`
- `OctonionicEvaluationPresentationExclusion`
- `QuaternionicRelativeConstruction`
- `OctonionicLeftReturnConstruction`
- `RealScalarConvolutionObstruction`
- `RealHomogeneousCubicObstruction`

The module documentation was shortened to describe the retained branches.

## CompactReproductiveClosure.lean

Retained unchanged:

- `compact_recursive_closure`
- `compact_recursive_section_return`
- `compact_dimension_selection`

Removed `compact_recursive_response`, the separate horizontal C7 and primitive
carrier theorem. The manuscript cites the recursive closure and section-return
theorems, not this boundary-response result.

Replaced the broad `RecursiveBoundaryCarrierConnection` import with
`RecursiveComplexCoverage`, which supplies the unchanged recursive-closure
proof directly. This removes the independent boundary-carrier research branch
from this module's import requirements.

## QuaternionicCandidateRuleExclusion.lean

All four declarations remain unchanged:

- `homogeneous_kernel_nonzero`
- `homogeneousProposal`
- `no_transition`
- `no_branch`

Replaced `QuaternionicConvolutionReturn` and
`QuaternionicInverseConvolutionReturn` imports with the actual shared action
dependency, `Drk.Papers.DistinguishedReproducingKernel.CarriedKernelConvolution`.
The `QuaternionicCompactFrameRestriction` import is retained. The homogeneous
proof does not use the affine or inverse-return wrappers. Documentation about
those omitted branches was removed.

## OctonionicConvolutionReturn.lean

Retained unchanged:

- `compact_kernel_nonzero` (private helper)
- `compactProposal`
- `no_compact_transition`
- `compact_admitted_empty`
- `no_compact_branch`

Removed the inverse/seventeen-probe branch:

- `kernel_nonzero` (private helper)
- `proposal`
- `no_transition`
- `no_branch`
- `interiorKernel`
- `interiorProbe`
- `interior_kernel_nonzero` (private helper)
- `interiorProposal`
- `no_interior_transition`
- `no_interior_branch`

Removed the `OctonionicCubicEndpointFiniteObstruction` import and the associated
namespace openings. Retained `CarriedKernelConvolution` and
`OctonionicWeightedCubicMeasure`, which provide the exact compact three-probe
argument used in the paper. Documentation now describes that branch only.

## Kernel phase support

`KernelPhaseConnection.lean` retains the general real-base coefficient,
its derivative/imaginary-value lemmas, the two private kernel helpers,
`actual_slot_derivatives`, and `actual_coefficient_eq`. The actual-marker and
normalized-triple specializations are removed, along with their namespace
openings. Retained statement and proof text is unchanged.

`ActualKernelChernJet.lean` retains `diagonalBase`, `unitaryConnection`, the
private `overlap_swap` helper, and `unitaryConnection_formula`. It imports
`GlobalReturnSuccessor` directly for the original `Vec` carrier instead of the
actual-marker/triple-phase research hierarchy. The half-marker and triple
specializations are removed. Its retained definitions/proofs are unchanged.

## Preservation check

For the six modules above, every retained declaration block (including its
statement and proof body) was checked to occur byte-for-byte in its original
working-tree source. Only imports, namespace openings associated with removed
branches, documentation, and the listed unused declarations were changed.
This source-preservation check is not a replacement for compilation of the
reduced package.

## Module closure and check replacement

After these six trims, the paper's 20 direct module roots retain 141 local
`Drk` modules. Every retained module is reachable through a local import from
`Drk.lean`; none of the original umbrella modules is used. Helper declarations
within required modules remain. This is a dependency-closed reduction, not a
claim of a globally minimal proof term or declaration-level source slice.

The 391 original check modules are replaced by one generated
`checks/PaperChecks.lean` auditing 38 paper-related declarations. The copied
`Drk.lean` imports only the 20 paper roots. `scripts/check_paper.py` replaces
the original broad audit registry and uses the unchanged audit runner.

The Lake check-target comment names the new `scripts/check_paper.py` command;
its target configuration and dependency versions are unchanged.
