# Upstream DRK Source Coverage

This note records what "use DRK" means in the current Navier-Stokes paper
artifacts. It distinguishes theorem-bearing Lean imports from source-paper
intake ledgers so the route does not accidentally promote a candidate mechanism
to a proved regularity theorem.

## Current Built Imports

The Lean module `Drk.Papers.NavierStokesDominantBalance.Basic` currently imports:

```lean
import Drk.Papers.NoFreeParameters
import Drk.Papers.GeneralizedForces
import Drk.Papers.Thermodynamics
import Drk.Papers.Thermodynamics.AcrossScales
```

These cover:

- Fixed Point Law / No Free Parameters: exact non-projective closure,
  selected branch, normalization, and theorem-ladder data.
- A Sectoral Response Calculus for Exact Closure: conservative response-direction and hierarchy intake
  names for `q`, `u`, `A`, `Theta`, `H_qq`, phase-radial mixed blocks, and
  the upstream `ForcesLocalStretchingIdentityTarget` needed before the
  Navier-Stokes projected-stretching theorem.
- Thermodynamics: exact-normalized measure/evolution and entropy
  monotonicity/interpretation interfaces available in the current Lean tree.
- Thermodynamics Across Scales: conservative scale-family, shell-core, and
  local Gaussian/OU dominance intake names.

The source status is recorded in Lean by `UpstreamDRKSourceCoverage`.  The
route-ordering status is recorded by `DRKFirstRouteAudit`: the positive route
must start from the Fixed Point Law exact non-projective closure, generalized
forces/thermodynamics/hierarchy may enter only downstream of the
DRK-to-Navier-Stokes bridge, and classical PDE theory is an endpoint
continuation package rather than an initial substitute for the DRK estimate.
The bridge-facing fixed-point source audit additionally carries
`FPLBridgeTheoremAnchor`, a typed pointer to the upstream
`RealizedExactClosureData`, `NoFreeParameters.SelectionFromLadderData`,
`PhaseContrastOverlapData`, `EulerCancellationData`, and canonical
real-dimension-four output.  The realized exact-closure branch is now an
actual imported closure constraint for the bridge source: it exposes exact
fixed-point reproduction, maintained-kernel closure, stable boundary residue,
topology stability, and cutoff/chart/frame/regularization independence through
`fplAnchorRealizedClosureConstraintGates`.
The reciprocal handoff is now recorded in
`papers/no-free-parameters/claims.md` and
`papers/no-free-parameters/lean.md`: those ledgers identify the fixed-point
objects as bridge provenance gates, while keeping all-data realization and the
exact projected Navier-Stokes equation as separate bridge theorems.

## Current Intake Modules

The following source papers are required by the Navier-Stokes route and now
have conservative Lean intake modules:

- `Drk.Papers.GeneralizedForces`
- `Drk.Papers.Thermodynamics.AcrossScales`

For now, the Navier-Stokes paper consumes them through source-intake records
and local interfaces:

- `GeneralizedForcesImportPackage`
- `ThermodynamicsAcrossScalesImportPackage`
- `ClosureResponseHierarchy`
- `ClosureResponseDirections`
- `PhaseRadialMixedFamily`
- `Drk.GeneralizedForces.ForcesLocalStretchingIdentityTarget`
- `Drk.GeneralizedForces.ForcesLocalPointwiseFormulaShape`
- `Drk.GeneralizedForces.forcesLocalPointwiseFormulaShapeOfTarget`
- `Drk.GeneralizedForces.ForcesLocalPointwiseIdentitySourceTheorem`
- `Drk.GeneralizedForces.forcesLocalPointwiseIdentitySourceTheoremOfTarget`
- `Drk.GeneralizedForces.ForcesLocalPointwiseIdentitySourceProofQueue`
- `Drk.GeneralizedForces.forcesLocalPointwiseIdentitySourceProofQueueOfTheorem`
- `ForcesLocalStretchingDecompositionReduction`
- `ForcesToStretchingCertificate`
- `ExactThermodynamicScaleDominance`
- `ExactThermodynamicConcentrationChannelAudit`
- `ExactFluidThermodynamicControlReduction`

## Guardrail

The generalized-forces and across-scales papers are active sources of the
`H_qq`, phase-radial, and dominance-balance hypotheses. Their current Lean
modules are intake interfaces, not closed regularity theorem libraries. Any
Clay-facing proof must either:

1. strengthen these upstream intake modules with the needed theorem names;
2. prove the corresponding Navier-Stokes-local certificates directly; or
3. document a theorem-level failure branch such as `HqqRouteFailureCertificate`.

This is why the current positive route still depends on
`PeriodicIntegratedHqqStretchingEstimate`,
`ExactFluidThermodynamicControlCertificate`, `DRKHierarchyControl`, and
`DRKGlobalRegularityEstimateCertificate` rather than claiming the source papers
already imply them.
The thermodynamic control route now has
`ExactFluidThermodynamicControlReduction`, which records the exact same-control
assembly required before the two thermodynamics layers can be consumed by the
Navier-Stokes global estimate. It also carries
`ExactThermodynamicConcentrationChannelAudit`: the concentration theorem must
act on the specific fluid-sector channel feeding the continuation-critical
quantity, not on a subcritical, coarse-grained, or merely qualitative entropy
proxy. `ExactThermodynamicClayReadinessAudit` now packages that same-control,
finite-interval, selected-critical-channel, non-circular, no-averaging
readiness before global use. This is still a proof gate; the source papers
identify the DRK thermodynamic mechanism, but they do not by themselves close
the Navier-Stokes regularity estimate.

The construction-level positive route now carries this explicitly through
`DRKPeriodicClayPositiveRouteConstruction.drkFirstRouteAudit` and
`drkFirstRouteAuditBeforePositiveRouteOfConstruction`, preventing a purely
classical, non-DRK, projective, or coarse-grained replacement route from being
mistaken for the intended initial DRK route.
