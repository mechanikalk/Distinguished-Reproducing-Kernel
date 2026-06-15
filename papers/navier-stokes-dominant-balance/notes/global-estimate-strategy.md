# Global Estimate Strategy

This note isolates the decisive positive-route estimate. The paper is pursuing
periodic global regularity through DRK, so the estimate must be a DRK estimate
that lands in a standard Navier-Stokes continuation criterion.

## Standard Continuation Target

For smooth periodic three-dimensional Navier-Stokes, a usable continuation
target is a Beale-Kato-Majda-style vorticity quantity:

```tex
\int_0^T ||\omega(t)||_{L^\infty}\,dt < \infty.
```

An equivalent high-Sobolev continuation norm may also work, but the paper
should name one critical quantity before claiming progress.

In Lean this choice is represented by:

- `ContinuationCriticalQuantity`;
- `BKMVorticityCriterion`;
- `ContinuationCriticalBound`;
- `StandardPeriodicContinuationCriterion`.

## DRK Estimate Chain

The intended positive route is:

```tex
H_qq projected stretching inequality
+ exact-normalized thermodynamic control
+ exact higher-order hierarchy control
=> continuation-critical bound
=> standard continuation
=> periodic Clay target.
```

The Lean object `DRKMinimumPositiveProofQueue` records the same order without
claiming the proof: the M16-driven `H_qq` target, the generalized-forces source
pointwise theorem and source proof queue, and the generalized-forces local
identity plus its ordered pointwise proof queue must precede periodic
integration; the Fixed Point Law bridge production boundary and bridge closure
must precede Clay-facing `H_qq` use; projected
`H_qq` gate separation, pointwise identity, ordered pointwise queue,
source-to-fluid transfer, source-import handoff, thermodynamic channel
separation, selected thermodynamic critical-channel coverage, thermodynamic
bridge downstream-use readiness, hierarchy readiness, and the decisive
finite-interval closure audit must all be present before standard
continuation; and none of these readiness gates may substitute for the missing
analytic estimates.
The queue now also requires
`hqqRetainedPenaltyAbsorptionBeforeGlobalUse` and
`hqqRetainedPenaltyAbsorptionDoesNotSubstituteForFiniteBound`, placing the
retained `stretching + penalty` handoff before the global closure theorem
while preventing that scalar handoff from being counted as the finite
continuation-critical estimate.

More explicitly, the needed estimate is:

```tex
Q_crit(u;[0,T])
\le
\mathcal A_DRK(u_0,\nu),
```

where:

- `Q_crit` is the BKM vorticity integral or an equivalent continuation norm;
- `A_DRK` is inherited from exact normalized closure data;
- the estimate holds for every smooth periodic divergence-free datum realized
  by the DRK fluid-sector chart;
- the estimate is finite on every finite time interval.

In Lean this is represented by `DRKGlobalAPrioriEstimate`.
The forces route is wired by
`drkGlobalAPrioriEstimateOfForcesCertificate`: once a
`ForcesToStretchingCertificate`, `DRKHierarchyControl`,
`ExactNormalizedFluidThermodynamicControl`, a chosen critical quantity, and an
all-data bound are supplied, they assemble into the global a priori estimate
package.  The more direct route is
`drkGlobalAPrioriEstimateOfFirstAnalyticForcesAssembly`, which feeds the
forces-sourced first analytic `H_qq` assembly straight into the global
estimate package before any generic `HqqStretchingBound` can be substituted.
Its downstream audit keeps `hqqPointwiseQueueBeforeGlobalUse`, including the
queue-level `sourceFormulaShapeBeforeProjectionAssembly` gate, so the global
estimate cannot use a forces-local identity after dropping the source formula
shape that names the stretching, mixed-residual, `H_qq` penalty, and
pre-integration flux slots.  The same queue now retains
`sourceMinusPenaltySignBeforeProjectionAssembly`, keeping the minus-`H_qq`
penalty sign convention available when the global closure inequality reads the
forces input.
The matching audit constructor
`drkGlobalEstimateForcesInputAuditOfFirstAnalyticForcesAssembly` records this
same route using the assembly's local-decomposition, projected-estimate,
periodic integrated-bound, residual non-circularity, and projected
gate-separation gates.  In particular, `hqqGateSeparationBeforeGlobalUse`
keeps the penalty-sign proof separate from residual control, periodic flux
cancellation, and Gaussian-prototype evidence at the global boundary.  The
same audit now carries `hqqSignedPenaltyOrientationBeforeGlobalUse`, so the
global estimate cannot consume the forces input after dropping the signed
same-eigenframe orientation, no projection sign flip, or no post-projection
coercive-channel-selection gates.  The
same audit now carries `hqqPointwiseIdentityBeforeGlobalUse`, so the global
estimate cannot cite the forces route unless the local vorticity--strain
identity has already passed through the pointwise, projected, and integrated
gates without a local continuation-critical norm assumption. It also carries
`hqqPointwiseQueueBeforeGlobalUse`, so the global estimate cannot flatten the
ordered local queue--projected pairing, mixed residual, flux divergence,
penalty sign, and pointwise equality--into an unnamed local theorem before
using the forces input.
It now carries `hqqM16PrototypeBoundaryBeforeGlobalUse` as well, so the
global estimate cannot upgrade the M16 Gaussian core/shell evidence from
eigenframe target evidence into a bridge, sign, residual, or equality proof.
The same forces-input audit now carries
`retainedPenaltyAbsorptionAudit` and
`retainedPenaltyAbsorptionBeforeGlobalUse`.  These are built from the same
forces-sourced periodic integrated `H_qq` estimate, so the global estimate
cannot keep the stretching-bound package while dropping the scalar
`stretching + penalty` absorption handoff, its flux/residual/order gates, or
its no-continuation-use gate.  The top-level positive route then preserves
this as `retainedPenaltyAbsorptionBeforePositiveRoute`, and final completion
exposes it through `positiveCompletionCarriesRetainedPenaltyAbsorptionHandoff`.
Lean also proves the retained scalar handoff through the enstrophy balance:
`enstrophy_growth_plus_penalty_le_bound_of_retained_stretching` says that if
the enstrophy stretching scalar is the same scalar appearing in the forces
identity, flux vanishes, and the exact residual is bounded by `bound`, then
`growth + penalty <= bound`.  This is useful algebra for the closure step, but
the same-stretching identification and the PDE enstrophy identity remain
analytic obligations.
The next scalar composition is also proved:
`critical_quantity_le_bound_of_retained_enstrophy_handoff` says that if the
selected critical scalar is bounded by `growth + penalty + leftover`, and that
leftover is nonpositive, then the same exact-data bound controls the critical
scalar.  The missing analytic step is now sharply the PDE comparison from the
selected BKM-or-equivalent quantity to the retained enstrophy/penalty channel,
plus the proof that no positive leftover remains.
`GlobalRetainedEnstrophyScalarClosureAudit` attaches this sharper retained
scalar closure to the decisive closure boundary.  Its no-proxy gates keep the
critical-quantity comparison, same-stretching identification, and finite-bound
theorem outside the scalar audit.
`SelectedCriticalRetainedEnstrophyComparisonAudit` now names that comparison
as the next PDE bottleneck: the selected BKM-or-equivalent continuation
quantity must be compared to retained enstrophy growth plus the `H_qq` penalty
and a leftover term, using the standard periodic enstrophy identity and the
same forces-derived `H_qq` stretching scalar.  The leftover must then be proved
nonpositive without switching to an enstrophy-only proxy.

The Clay-facing certificate is stricter. It is represented by
`DRKGlobalRegularityEstimateCertificate` and must also record:

- the controlled quantity is continuation-critical;
- the controlled quantity is the same BKM-type vorticity integral, or
  explicitly equivalent continuation norm, used by the standard PDE theorem;
- the bound is finite on every finite time interval;
- the proof uses only exact DRK inputs and the closed DRK-to-Navier-Stokes
  bridge;
- the proof does not assume the high-Sobolev or vorticity bound it is meant to
  establish;
- the proof derives the finite-interval DRK bound before invoking standard
  continuation and does not use the BKM conclusion or smooth continuation as a
  hypothesis;
- the projected `H_qq` penalty, thermodynamic concentration channel, hierarchy
  remainder, and residual terms close an actual finite-interval inequality for
  the selected continuation-critical quantity;
- all smooth periodic divergence-free data covered by the closed bridge are
  included;
- the global estimate uses the bridge's standard PDE instantiation audit and
  the same continuation-critical quantity as the bridge and standard PDE
  theorem;
- the scalar enstrophy-growth handoff is instantiated against the standard
  periodic enstrophy identity, viscosity dissipation, and the same
  continuation-critical quantity before standard continuation is invoked;
- the resulting bound closes the standard periodic continuation criterion.

The first proof handles are:

```tex
DRKFiniteIntervalGlobalBound
DRKExactInputGlobalEstimate
DRKGlobalEstimateNonCircularity
DRKGlobalEstimateAllDataCoverage
DRKGlobalEstimateDependencyAudit
DRKGlobalEstimateThermodynamicBridgeAudit
DRKGlobalClosureAnalyticObligationSet
DRKGlobalEstimateClosureInequality
DRKContinuationCriticalQuantitySelection
```

Together these prevent the global estimate from hiding a finiteness assumption,
an external PDE regularity input, a continuation-criterion circularity, or a
small-data/symmetry restriction. The dependency audit fixes the order of proof:
the DRK estimate must be obtained on arbitrary finite intervals before the
standard continuation theorem is used. The constructor
`drkExactInputGlobalEstimateOfPositiveInputs` ties the exact-input audit to the
closed bridge, forces-sourced `H_qq`, thermodynamic reduction, and hierarchy
reduction, while keeping external-regularity exclusion explicit.  Its
bridge input is now split into closed-equation data, source-preserving
realized-closure data, standard-PDE instantiation data, and
no-modified-equation data, so the exact-input audit itself cannot be reused
after dropping the FPL theorem anchor, realized closure constraints, phase
observable, canonical normalization, projected equation constraint,
no-force/no-source/no-memory audit, pressure-gradient residue exclusion, or
same-continuation-quantity handoff. Its
`usesHierarchyForcesPointwiseTransferBoundary` gate now records that the
hierarchy remainder enters the exact-input audit through the same
source-to-Navier-Stokes transfer boundary as the forces-local stretching
route. The
thermodynamic bridge-handoff audit
`DRKGlobalEstimateThermodynamicBridgeAudit`, built by
`drkGlobalEstimateThermodynamicBridgeAuditOfPositiveInputs`, requires
thermodynamic concentration and selected critical-channel coverage to enter the
global estimate only after the closed bridge, official-data coverage, and
no-modified-equation bridge gates are present. The
constructor `drkGlobalEstimateNonCircularityOfEstimate` ties the
non-circularity audit to the same a priori estimate while keeping the
continuation-critical, high-Sobolev, and below-breakdown assertions explicit.
The constructor `drkGlobalEstimateAllDataCoverageOfBridgeClosure` ties all-data
coverage to the closed bridge, bridge Clay-readiness, the certificate-level
official-data audit, and the same a priori estimate, while leaving the
no-small-data/no-symmetry condition explicit.  The extractors
`bridgeReadinessOfGlobalAllDataCoverage` and
`bridgeReadinessUseOfGlobalAllDataCoverage` expose that handoff so the global
estimate cannot silently replace official data coverage with a weaker
small-data or prototype-only class. The additional field
`coverageUsesSourcePreservingClosedBridge` and extractor
`sourcePreservingBridgeUseOfGlobalAllDataCoverage` expose that this all-data
handoff still uses the source-preserving bridge gates from the FPL theorem
anchor, phase/contrast observable, canonical normalization, exact-equation,
Euler-cancellation, non-projective-closure, and admissible-Laplacian source
checks. The constructor
`drkGlobalEstimateDependencyAuditOfPositiveInputs` ties the dependency-order
audit to the same closed bridge, forces-sourced `H_qq` assembly, thermodynamic
reduction, and hierarchy reduction, while leaving the proof-order exclusions
against premature continuation, BKM-conclusion use, and compactness arguments
assuming smooth continuation explicit; its `usesSourcePreservingClosedBridge`
field keeps the same source-preserving bridge handoff in the proof-order
spine. Its `usesHierarchyForcesPointwiseTransferBoundary` field also keeps
the hierarchy-control input tied to the same source-to-fluid transfer boundary
as the forces route before the finite-interval argument is assembled. The
closure-inequality gate fixes the
actual analytic closure step: the `H_qq`, thermodynamic, hierarchy, and
residual terms must produce a Gronwall, barrier, or monotone inequality for
`Q_crit` with no uncontrolled positive critical term left over. The
constructor `drkGlobalEstimateClosureInequalityOfPositiveInputs` wires that
gate to the forces-sourced first analytic `H_qq` assembly, thermodynamic
reduction, and hierarchy reduction, while leaving the actual absorption and
barrier/monotone closure as theorem obligations.  The finite-bound bottleneck
now has a narrower theorem-producing boundary:
`DRKGlobalClosureAnalyticObligationSet`, lowered by
`drkGlobalEstimateClosureInequalityOfAnalyticObligations`.  It requires the
completed `H_qq` pointwise certificate, thermodynamic concentration theorem,
hierarchy-control theorem, critical-quantity inequality, `H_qq` absorption,
retained-penalty absorption before closure, signed penalty orientation before
closure, selected thermodynamic channel, hierarchy absorption/subcriticality,
finite residual control, no uncontrolled positive term, and the final
Gronwall/barrier/monotone closure.  It also records
`noReadinessAuditSubstitutionForClosure`, so pillar-readiness and
synchronization audits cannot be counted as the finite-interval inequality.
The forces input to this closure now also exposes retained source scalar
assembly before global use through
`hqqPointwiseCertificateSourceScalarAssemblyBeforeGlobalUse`: the completed
pointwise certificate cannot reach the finite-bound closure after losing the
source residual-minus-penalty-plus-flux scalar assembly that was checked at
certificate production.
The closure inequality also carries `hqqRetainedPenaltyAbsorptionFeedsClosure`,
and the decisive closure audit carries `hqqRetainedPenaltyAbsorptionUsed`; it
now also carries `hqqSignedPenaltyOrientationFeedsClosure` and
`hqqSignedPenaltyOrientationUsed`, so the analytic finite-bound step cannot
replace either the retained `stretching + penalty` absorption handoff or the
projected signed-orientation handoff with an unnamed penalty assertion.  The
construction-level global theorem target now carries the same
`hqqSignedPenaltyOrientationFeedsClosure` proposition explicitly, so the
positive-input constructor cannot obtain closure-stage sign information merely
from readiness bookkeeping.  It also carries
`usesHierarchyForcesPointwiseTransferBoundary`, so the analytic finite-bound
step preserves the same source-to-fluid hierarchy boundary named by the
exact-input and dependency audits.  The scalar no-positive-term extraction is
now named separately by `CriticalQuantityClosureScalarInequality` and
`critical_quantity_le_exact_bound_of_no_uncontrolled_positive_term`, and
`GlobalClosureScalarBarrierAudit` attaches that real-number lemma to the
decisive closure audit while keeping the analytic closure inequality open.
The extractors `scalarBarrierGatesOfGlobalClosureScalarBarrierAudit`,
`noProxyGateOfGlobalClosureScalarBarrierAudit`, and
`scalarBarrierOpenAnalyticObligations` now make the boundary explicit: this
scalar step may be used only after the closure inequality has supplied its
hypotheses, and it cannot substitute for the closure theorem, the finite
continuation-critical bound, or global regularity. The constructor
`drkFiniteIntervalGlobalBoundOfClosureInequality` then derives the
finite-interval bound subcertificate from the closed inequality, with
interval-uniformity still explicit.  That uniformity is now separated as
`DRKFiniteIntervalUniformityAudit`, constructed by
`drkFiniteIntervalUniformityAuditOfBound`: the arbitrary finite interval must
be chosen before standard continuation, the constants may not be supplied by
local-existence subdivision, and neither small-time/small-data restrictions
nor endpoint continuation assumptions may replace the DRK a priori bound.  The
extractor `globalFiniteIntervalUniformityOpenAnalyticObligations` records that
this is necessary interval hygiene, not the finite-bound theorem itself.
The constants in that finite-bound step now have a provenance audit carried by
the global estimate reduction and certificate:
`DRKGlobalBoundConstantProvenanceAudit`, built by
`drkGlobalBoundConstantProvenanceAuditOfExactInput` from the finite-interval
bound and exact-input estimate.  It requires constants to depend only on the
official datum, viscosity, chosen finite time, and exact DRK inputs, not on the
unknown continuation-critical supremum, maximal existence/continuation time,
compactness or subsequence limits, or a posteriori smoothness radius.  The
extractors `constantProvenanceGatesOfGlobalBound` and
`globalConstantProvenanceOpenAnalyticObligations` record the no-proxy open
obligations, while `constantProvenanceAuditOfGlobalRegularityEstimate` and
`constantProvenanceBeforeContinuationOfGlobalRegularityEstimate` expose that
the completed Clay-facing estimate itself carries the same-estimate and
before-standard-continuation provenance gates.  This provenance check is
mandatory before standard continuation but is not a proof of the finite-bound
theorem.
The production-boundary audit
`DRKGlobalEstimateProductionBoundaryAudit`, built by
`drkGlobalEstimateProductionBoundaryAuditOfClosureObligations`, now ties the
finite-bound closure obligations to the closure inequality, finite-interval
bound, decisive closure audit, barrier non-circularity audit, same-residual audit, and construction-level
global reduction. Its extractors
`productionGatesOfDRKGlobalEstimateBoundaryAudit` and
`noProxyGatesOfDRKGlobalEstimateProductionBoundaryAudit` expose the same-input,
finite-bound-before-continuation, barrier non-circularity, same-residual,
same-continuation-quantity, and no-proxy gates. The audit
is now also carried by the positive-route endpoint and final completion via
`globalEstimateProductionBoundaryBeforePositiveRouteOfReduction`,
`positiveCompletionCarriesGlobalEstimateProductionBoundary`, and
`globalEstimateProductionBoundaryUseOfCompletionConstruction`, so the route
cannot drop the finite-bound production boundary after selecting the global
construction. This still does not prove the finite-bound theorem.
The audit
`DRKGlobalEstimateDecisiveClosureAudit`, built by
`drkGlobalEstimateDecisiveClosureAuditOfClosure`, packages this exact
absorption/barrier step into the global reduction before standard continuation
is invoked. It also exposes
`closureUsesHierarchyForcesPointwiseTransferBoundary`, so the decisive closure
audit cannot drop the hierarchy/forces transfer synchronization while producing
the finite-interval bound.  The final barrier step now has
`DRKGlobalBarrierNonCircularityAudit`, built by
`drkGlobalBarrierNonCircularityAuditOfClosure` and exposed by
`barrierNonCircularityGatesOfGlobalEstimate` and
`barrierNonCircularityAuditOfGlobalRegularityEstimate`.  It requires the
barrier/Gronwall/monotone step to use the closed DRK inequality rather than
standard continuation, produce the finite bound before continuation, and avoid
endpoint smoothness, BKM-conclusion, self-assumed-bound, or
stepwise-continuation/restart substitutions.  The open-ledger extractor
`globalBarrierNonCircularityOpenAnalyticObligations` keeps these as no-proxy
guards rather than a finite-bound theorem.
The final closure boundary now also has
`DRKGlobalClosureNoSinglePillarAudit`, built by
`drkGlobalClosureNoSinglePillarAuditOfClosure`.  This audit records that the
finite continuation-critical closure must assemble all four ingredients:
forces-sourced \(H_{qq}\) absorption, thermodynamic concentration, hierarchy
remainder control, and finite residual terms before the scalar
barrier/Gronwall/monotone step.  It explicitly rejects `H_qq` alone,
thermodynamics alone, hierarchy alone, the residual finite-bound gate alone,
or any pairwise combination as a proof of the global closure.  The extractor
`globalClosureNoSinglePillarOpenAnalyticObligations` keeps this as a no-proxy
guard rather than a finite-bound theorem.
The final closure boundary also has
`DRKGlobalClosureSameResidualAudit`, built by
`drkGlobalClosureSameResidualAuditOfClosure`.  This audit reads the
`PointwiseToFiniteResidualConsistencyAudit` from the forces-sourced integrated
`H_qq` assembly, constructs the thermodynamic and hierarchy same-residual
handoffs there, and requires the global closure inequality and finite-bound
argument to act on that same post-penalty mixed-block residual.  Its extractor
`sameResidualGatesOfGlobalClosureSameResidualAudit` records that the closure
does not redefine the residual, replace the forces mixed blocks, borrow flux
or penalty gates as residual control, or move residual control after standard
continuation. The extraction maps
`hierarchyForcesPointwiseTransferBoundaryOfClosureInequality`,
`hierarchyForcesPointwiseTransferBoundaryOfDecisiveClosureAudit`, and
`hierarchyForcesPointwiseTransferBoundaryOfGlobalRegularityEstimate` expose
that boundary at the closure, decisive-audit, and global-certificate levels.
The extractors `closureSameResidualAuditOfGlobalRegularityEstimate` and
`sameResidualClosureOfGlobalRegularityEstimate` expose the same-residual
closure gate from the global certificate.
The positive-route endpoint exposes the same gate through
`decisiveClosureAuditOfPositiveRouteReduction` and
`decisiveClosureBeforeContinuationOfPositiveRouteReduction`, so the final
Clay-facing branch cannot cite the global reduction without carrying the
finite-bound closure audit. The
quantity-selection audit fixes the target of that inequality: it must be the
same standard BKM-or-equivalent continuation quantity used by the classical PDE
continuation criterion, not a weaker subcritical proxy. The constructor
`drkContinuationCriticalQuantitySelectionOfStandardBKMQuantity` enforces this
by assembling the global estimate on the standard PDE theorem's own
BKM-or-equivalent vorticity quantity, while leaving the standard continuation
implication for that selected bound explicit.

The Clay-facing assembly target is now:

```tex
DRKGlobalRegularityEstimateConstruction
drkGlobalRegularityEstimateReductionOfConstruction
DRKGlobalRegularityEstimateReduction
drkGlobalRegularityEstimateCertificateOfReduction
```

The construction-level target packages the closed bridge, forces-sourced first
analytic `H_qq` assembly, thermodynamic reduction, hierarchy reduction,
finite-interval bound, exact-input audit, non-circularity, all-data coverage,
dependency-order exclusions, closure-stage signed `H_qq` orientation, selected
continuation quantity, and standard continuation closure into one theorem
object before producing the reduction.
This reduction requires the subcertificates, forces-input audit,
closure-inequality gate, quantity-selection audit, and dependency audit to use
the same a priori estimate, ties the all-data coverage to the same closed
bridge, records continuation-criticality, exact-input provenance,
non-circularity, finite-interval boundedness, closed critical-quantity
bookkeeping, forces-sourced `H_qq` provenance, BKM-or-equivalent quantity
synchronization, bridge/PDE instantiation-audit synchronization, and
proof-order discipline, and checks that the resulting bound closes the
standard periodic continuation criterion. The reduction and certificate also
carry `globalEstimateUsesSourcePreservingClosedBridge`, exposed by
`sourcePreservingClosedBridgeUseOfGlobalRegularityEstimate`, so the global
estimate cannot be accepted after losing the source-preserving bridge handoff.
They also carry the enstrophy-growth production boundary and its lowered
instantiation audit before continuation, exposed globally and again at the
positive-route endpoint by
`enstrophyGrowthProductionBoundaryOfPositiveRouteReduction`, so the final
route cannot replace the PDE-facing enstrophy boundary with detached scalar
algebra.  The global extractor
`continuationSelectionRejectsEnstrophyOnlyProxyOfGlobalRegularityEstimate`
adds the continuation-channel guard: the selected quantity remains the
standard BKM-or-equivalent continuation quantity, so an enstrophy-only bound
cannot be read as the finite continuation-critical estimate.
The constructor `drkGlobalRegularityEstimateReductionOfPositiveInputs` is the
single positive-input join for this target: it assembles the closed bridge,
forces-sourced first analytic `H_qq` assembly, thermodynamic reduction,
hierarchy reduction, and all global-estimate subcertificate constructors into
one reduction, while leaving the analytic absorption, barrier closure,
closure-stage signed orientation, proof-order exclusions, all-data/no-symmetry
coverage, and standard continuation of the selected bound as explicit theorem
obligations.

The continuation-control package is then wired by
`drkContinuationControlOfGlobalRegularityEstimate`: a completed global
regularity estimate certificate, together with the standard enstrophy identity,
supplies `DRKContinuationControl`.
Finally, `drkPositiveRouteOfGlobalRegularityEstimate` assembles the selected
Clay target, the completed global estimate certificate, and the enstrophy
identity into `DRKPeriodicClayPositiveRoute`.
The endpoint map `clayTargetOfGlobalRegularityEstimate` then reads this
assembled route as the selected periodic Clay target.

The project-level endpoint reduction is:

```tex
DRKPeriodicClayPositiveRouteConstruction
drkPeriodicClayPositiveRouteReductionOfConstruction
DRKPeriodicClayPositiveRouteReduction
drkPositiveRouteOfPositiveRouteReduction
clayTargetOfPositiveRouteReduction
DRKPeriodicClayCompletionConstruction
drkPeriodicClayCompletionReductionOfConstruction
DRKPeriodicClayCompletionReduction
clayTargetOfCompletionPositiveReduction
```

The construction-level positive route consumes the bridge construction,
the matching `DRKBridgeProductionBoundaryAudit`, forces-sourced first
analytic `H_qq` assembly, thermodynamic reduction,
hierarchy construction, global estimate construction, and standard PDE
reduction before lowering to the synchronized positive-route reduction. This
object synchronizes the standard PDE theorem, bridge, `H_qq`,
thermodynamic, hierarchy projection-order audit, closure-inequality, selected
continuation quantity, and global-regularity reductions with the same selected
periodic Clay problem. It also requires the `H_qq` assembly to be read through
the closed bridge, to be induced by the forces-sourced first analytic assembly,
to land in the standard strain/vorticity channel, and to introduce no modified
equation term. The global reduction must also use the same closed bridge as
the bridge reduction, the same standard PDE instantiation audit, the same
continuation-critical quantity as the classical PDE layer, and the forces-input
audit for the `H_qq` term, with that audit tied to the same forces-sourced
first analytic assembly carried by the positive route. The global reduction
must also use the same thermodynamic and hierarchy controls supplied by the
positive-route reductions, and the closed inequality must be assembled from
those same `H_qq`, thermodynamic, and hierarchy inputs. The bridge input is
now exposed through `DRKBridgeClayReadinessAudit` and the positive route
requires same-closure, realized-closure preservation for official data and
projected transport, standard-PDE/continuation, and before-downstream-use
readiness gates before any later input is read as Clay-facing evidence. The
global all-data coverage handoff is also exposed at this level through
`DRKPeriodicClayPositiveRouteReduction.allDataCoverageUsesBridgeReadiness`
and `allDataCoverageBridgeReadinessOfPositiveRouteReduction`, so the final
positive route verifies that the global all-data subcertificate uses the same
bridge-readiness object supplied by the bridge reduction. It also carries
`DRKPeriodicClayPositiveRouteReduction.globalReductionUsesSourcePreservingClosedBridge`,
exposed by `sourcePreservingClosedBridgeUseOfPositiveRouteReduction`, so the
positive route inherits the global estimate's source-preserving closed-bridge
gate. The same endpoint now carries the global same-residual closure audit
through `DRKPeriodicClayPositiveRouteReduction.globalReductionCarriesSameResidualClosureAudit`
and
`DRKPeriodicClayPositiveRouteReduction.sameResidualClosureAuditUsesSamePositiveRouteInputs`,
exposed by `sameResidualClosureAuditOfPositiveRouteReduction` and
`sameResidualClosureBeforeContinuationOfPositiveRouteReduction`, so the final
positive route cannot drop the post-penalty mixed-block residual identity
before standard continuation. The
thermodynamic input is exposed through `ExactThermodynamicClayReadinessAudit`
and the positive route requires same-control, same-critical-quantity, and
channel-separation/before-global-use readiness gates before the concentration
channel can enter the global estimate. This records that exact monotonicity
and across-scales dominance are provenance/dominance inputs, not substitutes
for the finite-interval concentration-channel theorem.
`ExactThermodynamicFiniteIntervalChannelAudit`, built by
`exactThermodynamicFiniteIntervalChannelAuditOfReduction`, now pins down the
same point at the finite-interval theorem boundary: the channel must hold on
every selected finite interval before continuation, for the same exact
normalized control and the same selected critical channel. Endpoint-only or
a-posteriori regularity evidence, subcritical/averaged/coarse channels, raw
monotonicity, and across-scales dominance are all kept outside the theorem by
`finiteIntervalChannelGatesOfExactThermodynamicAudit` and
`thermodynamicFiniteIntervalChannelOpenAnalyticObligations`. The global
thermodynamic bridge audit now exposes the sharper no-proxy gate
`thermodynamicFiniteBoundNoProxyGatesOfGlobalBridgeAudit`: raw entropy/free
energy monotonicity, thermodynamics-across-scales shell/core dominance, and
same-residual/readiness handoffs are still not the finite continuation-critical
bound.  The open ledger mirrors this through
`thermodynamicFiniteBoundOpenAnalyticObligations`, so the exact same-residual
concentration theorem must still close the selected critical channel before
standard continuation is used. The hierarchy input is
exposed through
`ExactHierarchyClayReadinessAudit` and the positive route requires
same-control, source-preserving same-closed-bridge/all-data, dominance-channel,
and before-global-use readiness gates before the hierarchy remainder can enter
the global estimate.
The aggregate `DRKPositiveRoutePillarReadinessAudit` then packages the four
pillar-readiness objects together, requiring same positive-route inputs
including the source-preserving closed-bridge handoff, the same closed
inequality, the same standard continuation quantity, the
enstrophy-growth production boundary before continuation, and no
partial-pillar substitute before the completion audit can accept the positive
branch.
The thermodynamic pillar now also carries a theorem-production boundary:
`ExactThermodynamicProductionBoundaryAudit` ties the concentration analytic
obligations to the selected thermodynamic reduction and ordered proof queue,
and `thermodynamicProductionBoundaryBeforePositiveRouteOfReduction`,
`positiveCompletionCarriesThermodynamicProductionBoundary`, and
`thermodynamicProductionBoundaryUseOfCompletionConstruction` preserve that
boundary through the positive route and final completion.
The hierarchy pillar now also carries its production boundary through the
positive-route endpoint via
`hierarchyProductionBoundaryBeforePositiveRouteOfReduction` and through final
completion via `positiveCompletionCarriesHierarchyProductionBoundary` and
`hierarchyProductionBoundaryUseOfCompletionConstruction`, so the global
inequality cannot consume hierarchy control after dropping the ordered
source/forces, expansion, bridge/data, and continuation-dominance production
gates.
On the `H_qq` side this aggregate now includes the positive-route
`hqqPointwiseCertificateBeforeGlobalUse`,
`hqqSourceImportBeforeGlobalUse`, and
`hqqSourceProductionBoundaryBeforeGlobalUse` gates, exposed by
`hqqPointwiseCertificateBeforeGlobalUseOfPositiveRouteReduction` and
`hqqSourceImportBeforeGlobalUseOfPositiveRouteReduction`, so the final
positive route cannot replace the completed Navier-Stokes pointwise
certificate with the generalized-forces source theorem/proof queue, erase
that source import after the global forces-input audit has checked it, or
drop the source analytic-obligation production boundary. The same handoff is preserved at completion by
`positiveCompletionCarriesHqqPointwiseCertificateHandoff`.
The bridge side has the analogous endpoint handoff:
`bridgeProductionBoundaryBeforePositiveRouteOfReduction`,
`positiveCompletionCarriesBridgeProductionBoundary`, and
`bridgeProductionBoundaryUseOfCompletionConstruction` keep the Fixed Point
Law bridge production-boundary gates and no-proxy gates attached to the
selected bridge construction before the positive route or final completion can
use it.
The exact-input bridge-provenance gate now has the same outer-boundary
protection through `exactInputBridgeProvenanceOfPositiveRouteReduction`,
`positiveCompletionCarriesExactInputBridgeProvenance`, and
`exactInputBridgeProvenanceUseOfCompletionConstruction`: the final completion
cannot drop the source-preserving bridge data, standard PDE instantiation
data, or no-modified-equation data after the global constant-provenance audit
has required them.
The official target side is now exposed at the same outer boundary:
`positiveCompletionCarriesOfficialTargetStandardPDEAudit` and
`officialTargetStandardPDEAuditUseOfCompletionConstruction` keep the
selected-target/standard-PDE audit visible through final completion, including
same torus, zero forcing, positive viscosity, smooth divergence-free data,
mean-zero pressure gauge, selected continuation, and no target switching
before the DRK estimate.
The constructor `drkPeriodicClayPositiveRouteReductionOfGlobalReduction`
assembles this top-level reduction from the selected target, enstrophy
identity, standard PDE reduction, bridge reduction, forces-sourced first
analytic `H_qq` assembly, thermodynamic reduction, hierarchy reduction, and
completed global regularity reduction, while keeping the standard-channel,
closed-bridge, and no-modified-equation audits explicit.
It is the final positive-route audit object: proving it is equivalent, inside
the current Lean spine, to supplying the DRK-first positive route to the
selected target.
The completion reduction sits above it and checks the actual Clay fork: either
the synchronized positive route closes, or an official breakdown construction
for the same selected problem closes. Partial DRK diagnostics are not counted
as completion. The constructor
`drkPeriodicClayCompletionReductionOfPositiveRoute` closes that final audit
through a fully synchronized positive-route reduction, leaving the breakdown
branch unused in that positive construction and inheriting the route's
no-partial-certificate guard. It also fills
`positiveRouteCarriesSourcePreservingClosedBridge`, exposed by
`positiveCompletionCarriesSourcePreservingClosedBridge`, so the final
completion audit keeps the source-preserving bridge handoff attached to the
positive branch. It also fills `positiveRouteCarriesSameResidualClosure`,
exposed by `positiveCompletionCarriesSameResidualClosure` and
`sameResidualClosureUseOfCompletionConstruction`, so the final completion
audit keeps the global same-residual closure handoff attached to the positive
branch. The constructor
`drkPeriodicClayCompletionReductionOfBreakdownRoute` is the symmetric negative
branch: it closes the final audit only from an official breakdown reduction
with standard periodic data, closed-bridge projection, standard PDE
instantiation, and no substitution of a failed DRK proof method for PDE
breakdown.
The construction-level completion object
`DRKPeriodicClayCompletionConstruction` sits above that audit and names the
last theorem target directly: either the fully constructed positive route is
lowered into the audit, or the official breakdown reduction is supplied. Its
lowering map, `drkPeriodicClayCompletionReductionOfConstruction`, prevents the
paper from treating a branch-level construction as complete until it has passed
the same final two-branch audit; the extractor
`sourcePreservingClosedBridgeUseOfCompletionConstruction` exposes that the
source-preserving closed-bridge handoff survives this construction-level
lowering.

## Required Inputs

The global estimate cannot be proved from the current manuscript alone. It
requires the following theorem inputs.

1. `DRKToNavierStokesBridge`: the exact fluid-sector chart covers the standard
   periodic problem with no hidden restriction.
2. `HqqProjectedStretchingInequality`: vortex stretching is controlled by a
   nonnegative projected `H_qq` closure-curvature penalty plus exact residual
   data.
3. `ExactNormalizedFluidThermodynamicControl`: exact entropy/free-energy data
   controls concentration in the fluid-sector chart.
4. `DRKHierarchyControl`: higher-order exact terms remain subordinate or
   cancel in a continuation-critical regime.
5. `StandardPeriodicContinuationCriterion`: standard PDE theory converts the
   critical bound into continuation.

## Minimum Proof Queue

The shortest positive-route queue is:

1. Prove the projected `H_qq` geometry/sign/residual package:
   `HqqEigenframeProjectionCertificate`,
   `HqqPenaltyPositivityCertificate`, and `HqqExactResidualCertificate`.
2. Upgrade it through the generalized-forces local identity target to
   `HqqFirstAnalyticForcesAssembly`, then to
   `PeriodicIntegratedHqqStretchingEstimate` by proving
   `PeriodicDivergenceFluxCancellation` and
   `ExactDRKResidualFiniteIntervalControl`, while carrying
   `LocalToIntegratedHqqOrderAudit` so the pointwise identity and ordered local
   queue precede torus cancellation and residual finite-interval control, and
   carrying `ForcesLocalPointwiseIdentityCertificate` at the projected
   reduction boundary so a target/queue cannot be treated as the proved
   pointwise equality, and
   carrying `ExactDRKResidualSourceSeparationAudit` so thermodynamics and
   hierarchy only bound the post-penalty forces residual rather than defining
   it, plus `PointwiseToFiniteResidualConsistencyAudit` so the finite-interval
   bound controls the same residual named in the pointwise local identity.
3. Close the DRK bridge through `DRKBridgeClosureCertificate`, including
   `DRKAllDataRealizationCertificate`, `DRKExactProjectedEquationCertificate`,
   `drkViscosityCalibrationAuditOfExactProjectedEquation`,
   `drkBridgeClosureReductionOfSubreductions`, standard PDE
   instantiation-audit alignment, and the same continuation-critical quantity.
4. Promote the local/integrated `H_qq` work to a Clay-facing Navier-Stokes
   estimate only after the closed bridge has landed in the standard periodic
   PDE channel.
5. Verify that the integrated `H_qq` assembly is the one induced by the
   forces-sourced first analytic assembly and uses the same closed bridge,
   standard strain/vorticity channel, unmodified projected equation, and
   local-to-integrated order audit before any global estimate uses it.
6. Prove `ExactThermodynamicConcentrationControl` and
   `ExactHierarchyContinuationDominance`, including the no-leakage hierarchy
   gates.
7. Prove `DRKGlobalRegularityEstimateReduction`, assemble
   `DRKGlobalRegularityEstimateCertificate`, and verify that it uses the
   closed bridge, the bridge/PDE instantiation audit, the same continuation
   quantity, the enstrophy-growth instantiation audit before continuation,
   and closes the standard periodic continuation criterion.
8. Synchronize the classical PDE reduction and the five DRK pillar reductions in
   `DRKPeriodicClayPositiveRouteReduction`, including the same closed bridge,
   same standard PDE instantiation audit, and same continuation-critical
   quantity gates for the global estimate.
9. Pass `DRKPeriodicClayCompletionReduction` with
   `completionCarriesBranchIndependence`, so the final paper uses either the
   certified positive route or the certified official breakdown route, and
   never treats failure or absence of one branch as a certificate for the
   other.

## Failure Criteria

The DRK positive route fails if any of these occur:

- the fluid-sector chart realizes only a restricted class of divergence-free
  data;
- the first-correction projection differs from standard Navier-Stokes;
- `H_qq` eigensplitting does not constrain strain-vorticity alignment;
- exact thermodynamic control bounds only subcritical or non-continuation
  quantities;
- the higher-order remainder can dominate before the critical norm is bounded.

These failure modes should be treated as theorem tests, not rhetorical caveats.
