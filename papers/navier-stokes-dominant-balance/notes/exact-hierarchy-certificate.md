# Exact Hierarchy Certificate

Purpose: make the higher-order DRK obligation precise enough that it cannot be
confused with a formal remainder symbol.

## Why This Matters

The Navier-Stokes dominant-balance paper derives the equation

```tex
\partial_t u + P((u\cdot\nabla)u) = \nu \Delta u
```

as the first stable local correction in the incompressible fluid-sector chart.
For a Clay-level route, this is not enough. One must prove that the exact DRK
law has a hierarchy beyond this truncation and that the discarded exact terms
do not reintroduce uncontrolled concentration.

## Required Certificate

An exact hierarchy certificate has five gates.

1. **Order filtration.** Define the response-order filtration in the
   fluid-sector chart. The first two retained layers must be:

   ```tex
   Euler transport,
   Laplacian first stable correction.
   ```

   All later terms must be strictly later in the same filtration.

2. **Expansion existence.** For every smooth periodic divergence-free datum
   realized by the DRK bridge, the exact fluid-sector law must admit an
   expansion

   ```tex
   \partial_t u + P((u\cdot\nabla)u) - \nu \Delta u + R_{\ge 3}(u)=0.
   ```

3. **Closure inheritance.** Every component of `R_{\ge 3}` must come from the
   exact closure-response hierarchy:

   ```tex
   R_a, H_ab, T_abc, ...
   ```

   In particular, it must be connected to the same hierarchy that contains
   `H_qq` and the phase-radial mixed response blocks.

4. **Source audit.** The response hierarchy for the remainder must be the same
   hierarchy used by the `H_qq` and mixed phase-radial blocks. No external PDE
   modeling term may be inserted, every remainder term must carry a response
   order, and the argument may not rely only on the M16 Gaussian representative.

5. **No lower-order leakage.** There must be no omitted term of Euler order,
   Laplacian order, pressure-gradient order, forcing order, or hidden
   closure-source order after projection.

6. **Projection-order audit.** Even if a term is assigned a formal higher
   response order, its projection may not renormalize viscosity, leave a
   pressure-gauge residue, become a force or closure-source order, or modify
   the first-correction Navier-Stokes equation.

7. **Continuation-critical control.** The remainder must be subordinate,
   sign-controlled, cancelling, or otherwise bounded in a way that helps close
   a continuation criterion, for example a BKM-type vorticity bound or a
   high-Sobolev bound.

## Minimum Theorem Target

The useful theorem is not merely

```tex
R_{\ge 3} exists.
```

The useful theorem is

```tex
ExactHierarchyExpansionCertificate
ExactHierarchySourceAudit
ExactHierarchyExpansionExistence
ExactHierarchyNoLowerOrderLeakage
ExactHierarchyProjectionOrderAudit
ExactHierarchyContinuationDominance
ExactHierarchyNonCircularityAudit
+ DominanceHierarchyEstimate
=> ContinuationCriticalBound.
```

The Lean assembly target is now:

```tex
ExactHierarchyBridgeCompatibilityAudit
ExactHierarchyRepresentedDataCoverageAudit
ExactHierarchyBridgeDownstreamUseAudit
exactHierarchyBridgeDownstreamUseAuditOfCompatibility
bridgeDownstreamUseAuditOfHierarchyProofQueue
ExactHierarchyForcesSourceSynchronizationAudit
exactHierarchyForcesSourceSynchronizationAuditOfSource
forcesSourceSynchronizationAuditOfHierarchyProofQueue
forcesSourceSynchronizationBeforeGlobalUseOfHierarchyProofQueue
ExactHierarchyAnalyticObligationSet
drkHierarchyControlConstructionOfAnalyticObligations
DRKHierarchyControlConstruction
drkHierarchyControlReductionOfConstruction
DRKHierarchyControlReduction
drkHierarchyControlOfReduction
```

The construction-level hierarchy target packages the source audit,
expansion-existence, no-leakage, projection-order audit, dominance, and
continuation-dominance subcertificates together with a
bridge-compatibility audit before producing the reduction.  The new
`ExactHierarchyAnalyticObligationSet` is the theorem-producing boundary for
this construction: it records the same-expansion, same-source, no-leakage,
projection-order, dominance, bridge-coverage, forces-synchronization,
no-prototype, and non-circularity propositions that must be discharged before
`drkHierarchyControlConstructionOfAnalyticObligations` may assemble
`DRKHierarchyControlConstruction`.  Naming this obligation set is not a proof
of hierarchy control or of a global bound; it is the checklist of the missing
analytic theorem.  The compatibility audit requires the expansion to use the
represented data and projected first-correction equation supplied by the same
closed DRK-to-Navier-Stokes bridge, with no auxiliary data class, no modified
bridge equation, and no pressure-gauge or viscosity drift.  The represented-data coverage audit
requires the expansion-existence theorem to cover every datum represented by
the closed bridge, with the same all-data class and no small-data, symmetry,
auxiliary exact-state, or Gaussian/prototype-only restriction.
The full-remainder coverage audit
`ExactHierarchyFullRemainderCoverageAudit`, constructed by
`exactHierarchyFullRemainderCoverageAuditOfExpansion`, adds the sharper
no-truncation condition: the hierarchy proof must account for the full exact
represented remainder after the Navier-Stokes first correction, not only a
finite Taylor/Galerkin truncation, asymptotic big-O placeholder, dense-data
subfamily, or prototype remainder.  Its extractor
`fullRemainderCoverageGatesOfExactHierarchyAudit` records the exact coverage
gates, while `hierarchyFullRemainderCoverageOpenAnalyticObligations` records
the no-proxy rule that this coverage audit is not itself
`DRKHierarchyControl` or a continuation-dominance theorem.
The hierarchy/forces source-synchronization audit
`ExactHierarchyForcesSourceSynchronizationAudit` requires the exact hierarchy
to use the same generalized-forces response source as the `H_qq` route: same
closure-response hierarchy, matching `H_qq` block, matching phase-radial mixed
blocks, the same source-to-Navier-Stokes transfer boundary, and the same
response-order filtration before global use.  The ordered proof queue exposes
this through
`forcesSourceSynchronizationAuditOfHierarchyProofQueue` and
`forcesSourceSynchronizationBeforeGlobalUseOfHierarchyProofQueue`, and exposes
the transfer boundary through
`sourceToNavierStokesTransferBoundaryOfHierarchyForcesSynchronizationAudit`
and
`forcesPointwiseTransferSynchronizationBeforeGlobalUseOfHierarchyProofQueue`,
so the global estimate cannot combine an `H_qq` stretching input from one
response hierarchy or source-to-fluid handoff with a remainder-control theorem
from another.
The generalized-forces calculation
`papers/generalized-forces/calculations/fourth-order-derivatives.md` sharpens
this source obligation: the second variations of the `H_qq` slot are the ten
symmetric fourth-order blocks
`Q_qqqq`, `Q_qqqu`, `Q_qqqA`, `Q_qqqTheta`, `Q_qquu`, `Q_qquA`,
`Q_qquTheta`, `Q_qqAA`, `Q_qqATheta`, and `Q_qqThetaTheta`.  The Lean audit
`HqqFourthOrderVariationSourceAudit` records those blocks, the 35 symmetric
fourth-order count, the 256 ordered noncommuting count, and the open
branch-measure variation decision for metric averages.  This is still source
coverage, not the continuation-dominance theorem.
`HqqFourthOrderDominanceHandoffAudit` is the next handoff: it requires those
ten `H_qq` second-variation blocks to enter the same full represented
remainder and the same standard continuation-critical dominance channel.  It
also keeps the branch-measure variation decision before averaged metric
dominance, and rejects source coverage or a fourth-order truncation as a
substitute for full-remainder hierarchy control.
`BranchAveragedFourthOrderMeasureVariationAudit` isolates the branch decision:
the averaged metric-coupling formula can use
\(\partial_{abcd}\bar G_K=\langle G_{abcd}\rangle_{\mu_*}\) only on a branch
where the exact-normalized measure is fixed in the response directions.  If
the measure varies, the fourth derivative must carry the full Leibniz
measure-variation terms and control them in the same dominance channel.
The audit
`HqqFourthOrderClosureConstraintGapAudit` records the present import/closure
answer for that note: the realized-closure constraint can police the
fourth-order source provenance, the ten selected `H_qq` blocks, the
averaged-measure branch decision, and the no-prototype boundary.  It still
does not prove the pointwise `H_qq` equality, fourth-order hierarchy
dominance, averaged metric dominance, or the finite continuation-critical
bound.
`FixedMeasureFourthOrderBranchTheoremTarget` names the clean branch theorem:
the inherited thermodynamic exact-normalized measure must be fixed along the
`q`, `u`, `A`, and `Theta` response directions, fixed for all mixed
second-variations of `H_qq`, and strong enough to justify replacing the fourth
derivative of the averaged metric coupling by the average of the fourth
derivative.  This target would close only the fixed-measure fork; it would not
by itself prove continuation-critical hierarchy dominance.
`FullMeasureVariationFourthOrderBranchTheoremTarget` names the fallback branch:
if the measure varies, the proof must produce fourth-order measure derivatives,
enumerate every Leibniz measure-variation term, show that no measure term is
dropped from the averaged fourth derivative, keep those terms in the exact
closure-response hierarchy, and control them in the same full-remainder
dominance channel.  This closes only the variation-accounting fork, not the
dominance theorem.
`BranchAveragedFourthOrderMeasureDecisionAudit` then joins the fork: both
branch targets must refer to the same measure-variation audit, one branch must
be completed before averaged dominance is used, the selected branch must clear
the measure-variation gate, and the proof may not mix fixed-measure and
varying-measure arguments.
`HqqFourthOrderMeasureDecisionFiniteDominanceAudit` carries that selected
branch decision into finite-interval hierarchy dominance: averaged
fourth-order terms may enter the finite-interval dominance theorem only after
the branch decision is made, in the same continuation-critical dominance
channel, and without treating the branch decision itself as dominance.
`HqqFourthOrderMeasureDecisionFiniteDominanceEndpointAudit` then attaches that
finite-dominance handoff to the exact finite-interval hierarchy endpoint used
by the positive route.  The endpoint gate requires the same finite-interval
dominance audit, orders the measure decision before positive-route
hierarchy/global use, and still rejects the endpoint handoff as a global
bound.
`HqqFourthOrderMeasureDecisionFiniteDominanceCompletionAudit` carries the same
endpoint handoff through the final completion layer: the completion must carry
and use the hierarchy production boundary, carry positive-route pillar
readiness, and consume the measure-decision endpoint gates before completion
use.  The open ledger records the complementary guard
`hqqFourthOrderMeasureDecisionCompletionOpenAnalyticObligations`: this wrapper
is not hierarchy dominance, the finite global bound, or a Clay completion.
`HqqFourthOrderMeasureDecisionGlobalClosureHandoffAudit` pushes the same
selected branch into the decisive global closure bottleneck: before the
closure inequality, produced finite bound, or decisive closure audit may use
the hierarchy remainder channel, the measure-decision completion gates must be
present at the global production boundary.  This still records ordering, not
the finite continuation-critical inequality itself.  The open ledger exposes
this distinction as
`hqqFourthOrderMeasureDecisionGlobalClosureOpenAnalyticObligations`.
`HqqFourthOrderMeasureDecisionPositiveRouteClosureHandoffAudit` then matches
that global-closure handoff to the selected positive route's global reduction
and production-boundary data, so the closure handoff cannot be supplied from a
different global estimate before positive-route closure use.  The open ledger
records the no-proxy side as
`hqqFourthOrderMeasureDecisionPositiveRouteClosureOpenAnalyticObligations`.
`HqqFourthOrderMeasureDecisionPositiveRouteClosureCompletionAudit` carries
that endpoint through final completion use, but only after completion carries
and uses the global estimate production boundary; the wrapper is still neither
the finite bound nor the Clay completion.  The open ledger records this through
`hqqFourthOrderMeasureDecisionPositiveRouteClosureCompletionOpenAnalyticObligations`.
The same boundary is now exposed directly at the source-synchronization,
readiness, and reduction levels by
`sourceToNavierStokesTransferBoundaryOfHierarchyForcesSynchronizationAudit`,
`sameForcesPointwiseTransferBoundaryOfHierarchyClayReadiness`, and
`sameForcesPointwiseTransferBoundaryOfHierarchyControlReduction`.
The hierarchy-specific downstream-use audit
`ExactHierarchyBridgeDownstreamUseAudit` requires the hierarchy to enter the
global route only after the same closed bridge has certificate-level official
data coverage and the no-modified-equation audit available.  The ordered proof
queue exposes this through `bridgeDownstreamUseAuditOfHierarchyProofQueue`, so
the hierarchy cannot be proved over a raw bridge, a modified projected
equation, or a bridge-readiness object treated as proxy completion.
The queue also exposes the bridge-compatibility audit directly through
`bridgeCompatibilityAuditOfHierarchyProofQueue`.  The open ledger now records
via `hierarchyBridgeCompatibilityOpenAnalyticObligations` that matching the
closed bridge, represented data, projected first correction, pressure gauge, and
viscosity is necessary ordering evidence, but it is not the hierarchy-control
or continuation-dominance theorem.
The dominance-channel audit `ExactHierarchyDominanceChannelAudit`, constructed
by `exactHierarchyDominanceChannelAuditOfReduction`, fixes the last handoff
before the hierarchy can feed the global estimate: the dominance estimate must
control the same full represented remainder, use the standard
continuation-critical quantity, keep the same forces source-to-fluid transfer
boundary, and preserve the source-free projected equation.  Its gate extractor
`dominanceChannelGatesOfExactHierarchyAudit` and the open-ledger extractor
`hierarchyDominanceChannelOpenAnalyticObligations` record that no weaker or
renamed auxiliary norm, lower-order/source leakage, bridge modification, or PDE
modification is accepted as the hierarchy-control or continuation-dominance
theorem.
The finite-interval dominance audit
`ExactHierarchyFiniteIntervalDominanceAudit`, constructed by
`exactHierarchyFiniteIntervalDominanceAuditOfReduction`, adds the constant
provenance and interval-uniformity guard for this handoff.  Its extractor
`finiteIntervalDominanceGatesOfExactHierarchyAudit` requires dominance on every
selected finite interval before continuation, constants sourced only from the
exact hierarchy/bridge/datum inputs, and non-circularity before global use.
The open-ledger extractor
`hierarchyFiniteIntervalDominanceOpenAnalyticObligations` records that endpoint
regularity, posterior smoothness, local restarts, hidden dependence on the
unknown continuation-critical supremum, and subcritical/truncated auxiliary
channels do not prove exact hierarchy control.
The production-boundary audit is now carried all the way to the positive-route
endpoint and final completion:
`DRKPeriodicClayPositiveRouteConstruction.hierarchyProductionBoundaryAudit`,
`DRKPeriodicClayPositiveRouteReduction.hierarchyProductionBoundaryBeforePositiveRoute`,
`positiveCompletionCarriesHierarchyProductionBoundary`, and
`hierarchyProductionBoundaryUseOfCompletionConstruction` keep the
source/forces, expansion/no-leakage/projection, bridge/data, and
continuation-dominance production gates attached before the hierarchy
reduction can be consumed downstream.
The open-obligation ledger now carries the same non-proxy boundary for the
hierarchy layer itself: `ExactHierarchySourceAudit`,
`ExactHierarchyForcesSourceSynchronizationAudit`,
`ExactHierarchyBridgeCompatibilityAudit`,
`ExactHierarchyRepresentedDataCoverageAudit`,
`ExactHierarchyAnalyticObligationSet`, and `DRKHierarchyProofQueue`
are ordering and theorem-production evidence, not the theorem
`DRKHierarchyControl` or the finite global bound.
The hierarchy is counted as controlled only after the source audit, expansion
existence, no lower-order leakage, projection-order audit, continuation
dominance, bridge compatibility, represented-data coverage, non-circularity,
and unchanged-standard-PDE/Clay-target gates are assembled through
`DRKHierarchyControlConstruction`, `DRKHierarchyControlReduction`, and
`drkHierarchyControlOfReduction`.
The reduction then records the
non-circularity, same-source-hierarchy, no-source/no-lower-order leakage, no
pressure-gauge residue, no viscosity renormalization, and no first-correction
modification checks needed before the result can be consumed by the global
a priori estimate.  The reduction also requires the hierarchy to use the same
closed bridge, to cover the same represented data as that bridge, and to leave
the standard PDE theorem and selected Clay target unchanged.

The finite-residual handoff is now explicit as well:
`ExactHierarchySameResidualHandoffAudit`, constructed by
`exactHierarchySameResidualHandoffAuditOfConsistency`, ties
`DRKHierarchyControlReduction` to the same
`PointwiseToFiniteResidualConsistencyAudit` used by the `H_qq` route.  The
extractor `sameResidualGatesOfExactHierarchyHandoffAudit` records that
hierarchy control may bound the same post-penalty mixed-block residual, but it
may not redefine the residual source, inject lower-order leakage, drop the
source-to-Navier--Stokes transfer boundary, alter the standard PDE theorem or
selected Clay target, or assume the continuation criterion.

The Clay-facing non-circularity gate is now named separately:

```tex
ExactHierarchyNonCircularityAudit
exactHierarchyNonCircularityAuditOfReduction
```

It certifies that the hierarchy control comes from exact closure-response data,
has no external PDE regularity input, stays higher-order after projection, uses
the standard continuation-critical quantity, does not assume the global estimate
being proved, and remains compatible with the selected Clay target.  The global
exact-input certificate `DRKExactInputGlobalEstimate` carries this audit
directly.

This is the bridge from structural DRK form selection to a real Clay-facing
regularity mechanism.

## Failure Modes

- If the expansion is chart-dependent, it cannot cover the standard periodic
  Clay problem.
- If `R_{\ge 3}` contains an unclassified term at Euler or Laplacian order,
  the claimed Navier-Stokes projection is incomplete.
- If projection of a formally higher-order term changes viscosity, pressure
  gauge, forcing, or the first-correction equation, the hierarchy has not
  landed in the official Clay PDE.
- If the hierarchy is proved for a different bridge, represented data class,
  or PDE theorem package, it cannot be consumed by the Clay-facing route.
- If the remainder is controlled only by assuming a high Sobolev bound, the
  argument is circular.
- If the estimate covers only small data, symmetric data, or the M16 Gaussian
  representative, it does not meet the selected Clay target.
- If the hierarchy enters the global estimate without the Clay-facing
  readiness object, it may be only an unsynchronized dominance placeholder
  rather than the exact closed-bridge hierarchy used by the selected problem.

## Current Formal Hooks

- `ResponseOrderFiltration`
- `ExactHierarchySourceAudit`
- `ExactHierarchyExpansionCertificate`
- `ExactHierarchyExpansionExistence`
- `ExactHierarchyNoLowerOrderLeakage`
- `ExactHierarchyProjectionOrderAudit`
- `ExactFluidRemainder`
- `DominanceHierarchyEstimate`
- `ExactHierarchyContinuationDominance`
- `ExactHierarchyBridgeCompatibilityAudit`
- `ExactHierarchyRepresentedDataCoverageAudit`
- `ExactHierarchyBridgeDownstreamUseAudit`
- `exactHierarchyBridgeDownstreamUseAuditOfCompatibility`
- `ExactHierarchyForcesSourceSynchronizationAudit`
- `exactHierarchyForcesSourceSynchronizationAuditOfSource`
- `ExactHierarchyAnalyticObligationSet`
- `drkHierarchyControlConstructionOfAnalyticObligations`
- `DRKHierarchyControlConstruction`
- `drkHierarchyControlReductionOfConstruction`
- `hierarchyBridgeCompatibilityAuditOfConstruction`
- `hierarchyRepresentedDataCoverageAuditOfConstruction`
- `representedDataCoverageAuditOfHierarchyProofQueue`
- `bridgeDownstreamUseAuditOfHierarchyProofQueue`
- `forcesSourceSynchronizationAuditOfHierarchyProofQueue`
- `forcesSourceSynchronizationBeforeGlobalUseOfHierarchyProofQueue`
- `ExactHierarchyNonCircularityAudit`
- `exactHierarchyNonCircularityAuditOfReduction`
- `ExactHierarchyClayReadinessAudit`
- `exactHierarchyClayReadinessAuditOfReduction`
- `DRKHierarchyControlReduction`
- `drkHierarchyControlOfReduction`
- `DRKHierarchyControl`
- `DRKGlobalAPrioriEstimate`
