# Lean Map: No Free Parameters

Canonical Lean modules for this paper live under `Drk/Papers/NoFreeParameters`
so that Lake imports remain stable.

- `Drk.Papers.NoFreeParameters`
- `Drk.Papers.NoFreeParameters.Basic`
- `Drk.Papers.NoFreeParameters.Overlap`
- `Drk.Papers.NoFreeParameters.EulerCancellation`
- `Drk.Papers.NoFreeParameters.ScalarObstruction`
- `Drk.Papers.NoFreeParameters.ContactResidue`
- `Drk.Papers.NoFreeParameters.IntrinsicRadial`
- `Drk.Papers.NoFreeParameters.Normalization`
- `Drk.Papers.NoFreeParameters.Channels`
- `Drk.Papers.NoFreeParameters.Dimension`
- `Drk.Papers.NoFreeParameters.Ladder`

Shared closure/reproduction primitives are in:

- `Drk.Papers.Common`
- `Drk.Papers.Common.Reproduction`

Realized exact closure is represented by `RealizedExactClosureData`, whose
`IntegralWellPosed` projection records that the pair-valued equation
`T_K(Σ) = (K, Σ')` is asserted only inside the cutoff/residue domain defining
the closure operator.  The proposition-level wrapper
`WellPosedExactClosure` now exposes only `WellPosedExactClosure.data`; the
domain facts are read from the selected `RealizedExactClosureData` witness.
The admissible-state side of the same domain restriction is carried by
`ExactClosedState.admissibleInputState` and
`RealizedExactClosureData.admissibleSigma`: the selected input state already
contains the maintained-kernel representative, while
`ExactClosedState.not_admissible_without_kernelEncoding` and
`RealizedExactClosureData.not_admissibleSigma_without_kernelEncoding` rule out
states that omit that kernel encoding.

The admissibility-to-residue bridge is
`AdmissibilityForcesResidueScalarityData`.  Its
`inputState_admissibleSigma` theorem invokes the exact-closure admissibility
result, `residueFrameIndependent` turns admissibility into auxiliary-frame
independence, and `toClosureResidueScalarityData` produces the scalarity package
consumed by the FPL ladder.  This is the formal place where the manuscript
prevents residue frame-independence from being used as a bare rank-one axiom.

The rank-one response to the reviewer lives in
`Drk.Papers.NoFreeParameters.Basic` as `RankOneResidueBridgeData`.  It keeps
the classical bounded-symmetric-domain residue dichotomy separate from exact
closure itself: once the admissibility bridge has produced
`ClosureResidueScalarityData` and forced all
closure-produced residues to be scalar, the bridge rules out higher-rank
spectral residue channels and yields rank one, constant holomorphic sectional
curvature, and ball realization through
`RankOneResidueBridgeData.not_higherRankSpectralResidue_of_closureResidueScalarity`,
`RankOneResidueBridgeData.rankOne_of_closureResidueScalarity`,
`RankOneResidueBridgeData.constantHolomorphicSectionalCurvature_of_closureResidueScalarity`,
and `RankOneResidueBridgeData.ballRealization_of_closureResidueScalarity`.
The packaged A1 closure result is `ClosureRankOneGeometryData`, constructed by
`closure_rank_one_geometry`; the final `PaperLadder` stores this package, and
`SelectionFromLadderData.rankOneRealization`,
`SelectionFromLadderData.constantHolomorphicSectionalCurvature`, and
`SelectionFromLadderData.ballRealization` expose it at the main theorem level.

The A2 response to the reviewer lives in
`Drk.Papers.NoFreeParameters.Channels` as `BoundaryResponseExhaustionData`.
It records the missing bridge between the selected rank-one residue-line
absorber and the whole admissible CR-horizontal boundary response space:
`BoundaryResponseExhaustionData.boundaryResponseDimension_eq_exteriorRank`
states exhaustion, `BoundaryResponseExhaustionData.boundaryResponseDimension_eq_one`
uses the rank-one absorber, and
`BoundaryResponseExhaustionData.complexDimension_sub_one_eq_one` yields
`n - 1 = 1`.  `ExteriorAbsorptionData.complexDimension_eq_two` and
`SelectionFromLadderData.selectedComplexDimension_eq_two` then feed this into
the existing arithmetic dimension-forcing theorem.
The bridge now runs through `ExactClosureAbsorberData.inputState_admissibleSigma`
and
`ExactClosureAbsorberData.exactClosure_exhausts_boundaryResponse_from_admissibility`,
so exhaustion is read as an output of admissibility, not as a hidden
dimension-two premise.

Navier-Stokes handoff:

- `Drk.Papers.NavierStokesDominantBalance.Basic` imports this theorem ladder
  through `FPLImportPackage`, `FPLBridgeTheoremAnchor`, and
  `FPLBridgeSourceAudit`.
- The bridge-facing source requirements are exact non-projective closure,
  `SelectionFromLadderData`, `PhaseContrastOverlapData`,
  `EulerCancellationData`, canonical real dimension four, selected branch,
  phase/contrast observables, and canonical normalization.
- These are provenance gates for the DRK-to-Navier-Stokes bridge, not a proof
  of all-data fluid realization or the exact projected Navier-Stokes equation.
