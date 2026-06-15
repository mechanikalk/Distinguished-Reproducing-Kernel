# Lean Map: Navier-Stokes Dominant Balance

Planned canonical module:

- `Drk.Papers.NavierStokesDominantBalance`

Current built Lean imports:

- `Drk.Papers.NoFreeParameters`
- `Drk.Papers.GeneralizedForces`
- `Drk.Papers.Thermodynamics`
- `Drk.Papers.Thermodynamics.AcrossScales`
- phase/contrast and normalized-overlap packages from the FPL ladder

`GeneralizedForces` and `Thermodynamics.AcrossScales` are conservative intake
modules: they provide theorem-facing names for source-paper mechanisms, not
completed Navier-Stokes estimates.

Initial Lean interface declarations now live in:

- `Drk/Papers/NavierStokesDominantBalance.lean`
- `Drk/Papers/NavierStokesDominantBalance/Basic.lean`

## Initial Formalization Targets

- Package the fluid-sector chart as structured data rather than a proposition.
- Package divergence-free transport observables and the Leray projection
  interface.
- Represent the first-order transport and second-order correction
  classifications as assumption-bearing theorem packages.
- Package the periodic Clay target as a target structure, but mark the
  continuation theorem as an open proof obligation until the DRK estimate is
  supplied.

## Proposed Declaration Spine

### Upstream DRK Import Ledger

- `FPLImportPackage`
  - records the fixed-point theorem inputs: exact non-projective closed-state
    law, phase/contrast overlap, selected `CH^2` branch, and canonical
    normalization.
- `FPLBridgeTheoremAnchor`
  - typed anchor to the theorem-bearing Fixed Point Law layer:
    `RealizedExactClosureData`, `NoFreeParameters.SelectionFromLadderData`,
    `PhaseContrastOverlapData`, `EulerCancellationData`, and the canonical
    real-dimension-four output.
- `FPLBridgeSourceAudit`
  - records the bridge-facing use of the Fixed Point Law: the all-data and
    exact-equation bridge subproofs must share the same exact non-projective
    closure source, phase/contrast observable layer, selected branch, and
    canonical normalization, with no external closure law substituted; now
    also carries the typed `FPLBridgeTheoremAnchor` and requires its realized
    exact-closure constraint.
- `fplTheoremAnchorOfBridgeSourceAudit`,
  `realizedExactClosureDataOfFPLBridgeAnchor`,
  `fplAnchorRealizedClosureConstraintGates`,
  `selectionFromLadderDataOfFPLBridgeAnchor`,
  `phaseContrastOverlapDataOfFPLBridgeAnchor`,
  `eulerCancellationDataOfFPLBridgeAnchor`,
  `fplSourceProvenanceGatesOfBridgeSourceAudit`
  - extraction maps for the bridge-facing FPL provenance: typed theorem
    anchor, realized exact-closure branch, selection-ladder data,
    phase/contrast data, Euler-cancellation data, and the combined
    no-substitution source gate.  The realized-closure gate imports the exact
    fixed-point, maintained-kernel, stable-residue, topology-stability, and
    cutoff/chart/frame/regularization independence constraints already present
    in the fixed-point paper.
- `DRKBridgeFPLSourceSynchronizationAudit`
  - bridge-construction audit requiring the all-data realization and exact
    projected-equation subproofs to use the same Fixed Point Law source:
    exact non-projective closure, phase/contrast observable layer, selected
    branch, canonical normalization, and no projective/coarse or external
    closure replacement.
- `GeneralizedForcesImportPackage`
  - records the response-direction vocabulary and derivative hierarchy used to
    expose `H_qq` and phase-radial mixed blocks; now points at
    `Drk.GeneralizedForces.GeneralizedForcesIntake`. It now also records that
    the generalized-forces source manuscript states the local `H_qq`
    pointwise target through the typed
    `ForcesSourceManuscriptHqqTargetStatement`, carries the corresponding
    `ForcesLocalPointwiseAnalyticObligationSet`, carries
    `sourcePointwiseProductionAudit` for the produced source theorem,
    four-term equality audit, ordered source proof queue, analytic gate, and
    no-proxy production guards, carries `sourceScalarAssemblyAudit` for the
    slot-matched scalar retained-penalty algebra, and still records that the
    pointwise equality is not yet proved.
- `generalizedForcesSourceManuscriptHqqTargetGate`
  - extracts the source-manuscript target, no-substitution, and no-proof gates
    from the generalized-forces import package, now including the source-side
    analytic obligation gate, the source-production audit gates, and the
    slot-matched scalar assembly gates.
- `Drk.GeneralizedForces.forcesLocalPointwiseIdentitySourceTheoremOfAnalyticObligations`
  - upstream constructor now available to turn a proved generalized-forces
    analytic obligation package into the pointwise source theorem consumed by
    the Navier-Stokes transfer layer.
- `Drk.GeneralizedForces.ForcesLocalPointwiseSourceProductionAudit`,
  `Drk.GeneralizedForces.ForcesLocalPointwiseSourceProductionAudit.hqqDerivativeAuditFeedsPenaltyQueue`,
  `Drk.GeneralizedForces.forcesLocalPointwiseSourceProductionAuditOfAnalyticObligations`,
  `Drk.GeneralizedForces.hqqDerivativeFeedsPenaltyQueueOfForcesLocalPointwiseSourceProductionAudit`,
  `Drk.GeneralizedForces.sourceProductionGatesOfForcesLocalPointwiseAudit`
  - upstream source-production audit now available to keep the produced source
    theorem, four-term audit, and ordered source proof queue tied to the same
    analytic obligations before the Navier-Stokes transfer imports the
    equality.  The import boundary also carries the derivative-to-penalty
    queue handoff, so the source `H_qq` second-configuration audit must feed
    the ordered damping-penalty slot before equality production.
- `HqqSourceDifferentiabilityHandoffAudit`,
  `hqqSourceDifferentiabilityHandoffAuditOfImport`,
  `sourceDifferentiabilityGatesOfHqqAudit`,
  `sourceDifferentiabilityHandoffOfHqqUpstreamSourceExtractionAudit`
  - source differentiability handoff now records that the generalized-forces
    route must supply second configuration differentiability and
    `H_qq = d^2 T / d q d q` before source-to-fluid slot transfer.  The
    handoff carries the upstream
    `Drk.GeneralizedForces.SourceSecondConfigurationHqqAudit` produced by the
    source-production audit, without substituting a first response,
    thermodynamic Hessian, or Gaussian prototype signature.
- `HqqSourceRealizedClosureConstraintAudit`,
  `hqqSourceRealizedClosureConstraintAuditOfImport`,
  `sourceRealizedClosureConstraintGatesOfHqqAudit`,
  `noProxyGatesOfHqqSourceRealizedClosureConstraintAudit`,
  `sourceRealizedClosureConstraintAuditOfHqqUpstreamSourceExtractionAudit`,
  `hqqSourceRealizedClosureConstraintOpenAnalyticObligations`
  - source-side realized-closure constraint audit for the forces `H_qq`
    theorem body: before the generalized-forces source equality is imported,
    the second-configuration derivative and source-production boundary must be
    tied to the same Fixed Point Law realized exact-closure anchor through
    `fplAnchorRealizedClosureConstraintGates`, the same exact-closure source,
    and the phase/contrast projected-transport anchor.  The audit is a
    provenance constraint only, not the pointwise certificate, stretching
    theorem, or finite bound; the Clay open-obligation ledger now records
    those three no-proxy exclusions explicitly.
- `ForcesLocalPointwiseProofQueueSourceClosureAudit`,
  `forcesLocalPointwiseProofQueueSourceClosureAuditOfQueue`,
  `sourceClosureGatesOfForcesLocalPointwiseProofQueue`,
  `noProxyGatesOfForcesLocalPointwiseProofQueueSourceClosureAudit`,
  `hqqPointwiseProofQueueSourceClosureOpenAnalyticObligations`
  - source-closure companion for the ordered local pointwise proof queue.  It
    requires the source-side FPL realized-closure constraint before the queue's
    source formula, source pointwise theorem, four-term audit, scalar assembly,
    minus-penalty sign, and pointwise proof queue are used in projected
    assembly.  It keeps the queue/source-closure handoff below the missing
    produced pointwise equality, projected stretching theorem, and finite
    continuation-critical bound.
- `ForcesLocalStretchingDecompositionReduction.sourceManuscriptStatement`,
  `ForcesLocalStretchingDecompositionReduction.sourceAnalyticObligations`,
  `ForcesLocalStretchingDecompositionReduction.sourcePointwiseTheoremProducedFromAnalyticObligations`
  - the Navier-Stokes local decomposition reduction now carries the forces
    source-manuscript target statement and analytic obligation package, and
    records that its imported source theorem is produced from those
    obligations.
- `Drk.GeneralizedForces.ForcesLocalPointwiseSourceProductionAudit.termwiseAnalyticSlotsAvailableBeforeEquality`
  - records that source production requires the individual mixed-expansion,
    residual-purity, `H_qq`, penalty-sign, divergence-flux, and scalar
    residual-minus-penalty-plus-flux assembly slots before the
    generalized-forces equality is assembled or imported downstream.
- `Drk.GeneralizedForces.SourceResidualMinusPenaltyFluxScalarIdentity`,
  `Drk.GeneralizedForces.source_stretching_le_residual_plus_flux_of_nonnegative_penalty`,
  `Drk.GeneralizedForces.source_stretching_plus_penalty_le_residual_plus_flux`
  - source-side scalar algebra added upstream of the pointwise theorem: once
    the generalized-forces calculation supplies `stretching = residual -
    penalty + flux` with nonnegative damping-sign `H_qq` penalty, Lean proves
    the residual-plus-flux upper bound and the retained-penalty absorption
    shape used later by the Navier-Stokes route.
- `Drk.GeneralizedForces.SourceScalarAssemblyAudit`,
  `Drk.GeneralizedForces.sourceScalarAssemblyAuditOfFourTermAudit`,
  `Drk.GeneralizedForces.sourceScalarAssemblyAuditGates`,
  `Drk.GeneralizedForces.source_scalar_upper_bound_of_assembly_audit`,
  `Drk.GeneralizedForces.source_scalar_retained_penalty_bound_of_assembly_audit`
  - upstream slot-matched scalar boundary: scalar algebra can be imported only
    after the source theorem's four slots are matched to `s`, `r`, `c`, and
    `f`; the scalar penalty slot must also keep the source theorem's
    second-configuration `H_qq` provenance, and the audit remains separate
    from the analytic proof of the local response-block expansions.
- `ForcesSourceToNavierStokesEqualityProductionExtractionAudit.sourceDerivativeHandoffBeforeEqualityProduction`
  - records that the final equality-production/source-extraction wrapper
    carries the upstream `HqqSourceDifferentiabilityHandoffAudit` before the
    produced Navier-Stokes pointwise equality can be used downstream.
- `ForcesSourceToNavierStokesEqualityProductionExtractionAudit.sourceRealizedClosureConstraintBeforeEqualityProduction`,
  `ForcesSourceToNavierStokesPointwiseTransferExtractionAudit.sourceRealizedClosureConstraintBeforeTransfer`,
  `ForcesLocalPointwiseCertificateSourceExtractionAudit.extractedRealizedClosureConstraintBeforeCertificate`,
  `ForcesToStretchingClayReadinessAudit.sourceRealizedClosureConstraintBeforeGlobalUse`,
  `DRKGlobalEstimateForcesInputAudit.hqqSourceRealizedClosureConstraintBeforeGlobalUse`,
  `DRKPeriodicClayPositiveRouteReduction.hqqSourceRealizedClosureConstraintBeforeGlobalUse`
  - threads the same source-side realized-closure constraint through equality
    production, pointwise transfer, and completed-certificate source
    extraction, and now through Clay readiness, global forces-input use, and
    positive-route synchronization.  Thus the forces-local pointwise route
  cannot import or globally consume a detached source equality after
  dropping the FPL realized-closure anchor.
- `ExactHierarchyForcesSourceSynchronizationAudit.sameSourceRealizedClosureConstraintBoundaryAsForcesRoute`,
  `sourceRealizedClosureBoundaryOfHierarchyForcesSynchronizationAudit`,
  `DRKHierarchyProofQueue.forcesSourceRealizedClosureConstraintBeforeGlobalUse`,
  `forcesSourceRealizedClosureConstraintBeforeGlobalUseOfHierarchyProofQueue`,
  `DRKHierarchyControlReduction.hierarchyUsesSameSourceRealizedClosureConstraintAsForcesRoute`,
  `ExactHierarchyDominanceChannelAudit.dominanceUsesSameForcesSourceRealizedClosureBoundary`,
  `ExactHierarchyClayReadinessAudit.sameForcesSourceRealizedClosureConstraintBoundary`,
  `sameForcesSourceRealizedClosureBoundaryOfHierarchyClayReadiness`,
  `DRKPeriodicClayPositiveRouteReduction.hierarchyReadinessUsesForcesSourceRealizedClosureConstraint`,
  `hierarchyReadinessForcesSourceRealizedClosureConstraintOfPositiveRouteReduction`
  - thread the same source-side realized-closure boundary into exact hierarchy
    synchronization, the ordered hierarchy proof queue, dominance-channel
    readiness, Clay-facing hierarchy readiness, and the positive-route
    endpoint.  This prevents hierarchy control from sharing the forces
    transfer boundary while silently dropping the forces source's FPL
    realized-closure constraint.
- `ForcesSourceToNavierStokesPointwiseTransferExtractionAudit`,
  `forcesSourceToNavierStokesPointwiseTransferExtractionAuditOfEqualityExtraction`,
  `transferOfForcesSourceToNavierStokesPointwiseTransferExtractionAudit`,
  `sourceExtractionGatesOfForcesSourceToNavierStokesPointwiseTransferAudit`
  - transfer-level source-extraction audit tying the intermediate
    source-to-Navier-Stokes pointwise transfer to the same extracted
    generalized-forces/FPL source path.  It records the source derivative
    handoff, source production, extracted transfer slots, source no-proxy
    guards, and equality-production path before the transfer is used by later
    no-averaging, signed-orientation, or completed-certificate boundaries.
- `ForcesLocalPointwiseCertificateProductionAudit`,
  `productionGatesOfForcesLocalPointwiseCertificateAudit`,
  `ForcesToStretchingClayReadinessAudit.pointwiseCertificateProductionBeforeGlobalUse`,
  `DRKGlobalEstimateForcesInputAudit.hqqPointwiseCertificateProductionBeforeGlobalUse`,
  `hqqPointwiseCertificateProductionBeforeGlobalUseOfPositiveRouteReduction`
  - keep the completed Navier-Stokes pointwise certificate attached to its
    production path from the source equality, four transfer slots,
    retained scalar residual-minus-penalty-plus-flux assembly, minus-`H_qq`
    sign convention, same chart/output, and no-leakage gates before
    integration, global use, positive-route synchronization, or final
    completion handoff.
- `ForcesLocalPointwiseCertificateSourceExtractionAudit`,
  `forcesLocalPointwiseCertificateSourceExtractionAuditOfEqualityExtraction`,
  `certificateOfForcesLocalPointwiseSourceExtractionAudit`,
  `sourceExtractionGatesOfForcesLocalPointwiseCertificateAudit`,
  `pointwiseCertificateSourceExtractionAuditOfHqqProjectedReduction`,
  `pointwiseCertificateSourceExtractionAuditOfHqqProjectedForcesReduction`,
  `pointwiseCertificateSourceExtractionBeforeProjectedAssemblyOfHqqProjectedReduction`,
  `pointwiseCertificateSourceExtractionBeforeProjectedAssemblyOfHqqProjectedForcesReduction`,
  `pointwiseCertificateMatchesSourceExtractionAuditOfHqqProjectedReduction`,
  `pointwiseCertificateMatchesSourceExtractionAuditOfHqqProjectedForcesReduction`,
  `pointwiseCertificateSourceExtractionAuditOfForcesToStretchingCertificate`,
  `pointwiseCertificateSourceExtractionBeforeIntegrationOfForcesToStretchingCertificate`,
  `pointwiseCertificateSourceExtractionBeforeGlobalUseOfForcesReadiness`,
  `pointwiseCertificateSourceScalarAssemblyBeforeGlobalUseOfForcesReadiness`,
  `hqqPointwiseCertificateSourceExtractionBeforeGlobalUseOfForcesInputAudit`,
  `hqqPointwiseCertificateSourceScalarAssemblyBeforeGlobalUseOfForcesInputAudit`,
  `hqqPointwiseCertificateSourceExtractionBeforeGlobalUseOfGlobalRegularityEstimate`,
  `hqqPointwiseCertificateSourceScalarAssemblyBeforeGlobalUseOfGlobalRegularityEstimate`,
  `hqqPointwiseCertificateSourceExtractionBeforeGlobalUseOfPositiveRouteReduction`,
  `hqqPointwiseCertificateSourceScalarAssemblyBeforeGlobalUseOfPositiveRouteReduction`
  - certificate-level audit joining upstream source extraction to completed
    certificate production.  It records that the completed pointwise
    certificate came through the extracted generalized-forces four-slot/FPL
    bridge-provenance path, that extracted transfer slots, source production,
    and retained source scalar assembly were used before the certificate, and
    that no detached equality proposition replaced the source path.  The same audit is now carried from
    the projected `H_qq` reductions through periodic integration,
    the forces-to-stretching certificate, Clay readiness, the global
    forces-input audit, the Clay-facing global regularity estimate, and the
    positive-route synchronization before any global-use gate can consume the
    certificate, with retained source scalar assembly exposed separately at
    each global-use boundary.
- `ForcesToStretchingCertificate.sourceDifferentiabilityBeforeIntegration`,
  `ForcesToStretchingClayReadinessAudit.sourceDifferentiabilityBeforeGlobalUse`,
  `sourceDifferentiabilityBeforeGlobalUseOfForcesReadiness`,
  `DRKGlobalEstimateForcesInputAudit.hqqSourceDifferentiabilityBeforeGlobalUse`,
  `hqqSourceDifferentiabilityBeforeGlobalUseOfForcesInputAudit`,
  `hqqSourceDifferentiabilityBeforeGlobalUseOfGlobalRegularityEstimate`,
  `DRKPeriodicClayPositiveRouteReduction.hqqSourceDifferentiabilityBeforeGlobalUse`,
  `hqqSourceDifferentiabilityBeforeGlobalUseOfPositiveRouteReduction`
  - carry the source-side second-configuration-Hessian handoff through
    integration, Clay-facing readiness, global forces input, the Clay-facing
    global regularity estimate, positive-route synchronization, and final
    positive completion, so the global route cannot consume an `H_qq`
    certificate after losing the source fact that `H_qq` is the genuine second
    configuration derivative rather than a first response, thermodynamic
    Hessian, or Gaussian prototype.
- `ThermodynamicsImportPackage`
  - records exact-normalized measure, admissible evolution, mass preservation,
    entropy monotonicity, and free-energy/temperature interpretation inputs.
- `ThermodynamicsAcrossScalesImportPackage`
  - records the shell-core/local-Gaussian dominance-template input, explicitly
    as scale logic rather than a closed regularity theorem; now points at
    `Drk.ThermodynamicsAcrossScales.AcrossScalesIntake`.
- `UpstreamDRKImportLedger`
  - combines the four packages so the manuscript can distinguish closed
    theorem-ladder inputs from intake-level candidate mechanisms.
- `UpstreamDRKSourceCoverage`
  - records the present source status: Fixed Point Law and Thermodynamics are
    theorem-bearing Lean imports, while A Sectoral Response Calculus for Exact Closure and Thermodynamics
    Across Scales are conservative Lean intake modules.  It also records the
    guardrail that intake-level source mechanisms cannot be treated as closed
    regularity theorems.
- `DRKSourcePriorityMap`,
  `sourcePriorityMapOfDRKFirstRouteAudit`,
  `sourcePriorityGatesOfDRKSourcePriorityMap`
  - records the source order now being used for the DRK-first route: the
    forces paper is primary for the local `H_qq` pointwise identity; Fixed
    Point Law is primary for exact non-projective bridge provenance;
    thermodynamics is primary only for downstream finite-interval
    concentration control; thermodynamics-across-scales is a dominance
    template; and M16 is only an eigenframe-seeding prototype.
- `DRKCurrentImportClosureConstraintAudit`,
  `drkCurrentImportClosureConstraintAuditOfSources`,
  `currentImportClosureConstraintUsableGates`,
  `currentImportClosureConstraintRemainingGaps`
  - records the current audit state after checking imports and closure
    handoffs.  The Fixed Point Law and thermodynamics imports are present as
    theorem-bearing layers, generalized forces and thermodynamics-across-scales
    are present as conservative intake layers, and the realized-closure
    constraint can address bridge provenance plus `H_qq` source provenance.
    The same audit keeps separate the remaining analytic theorem bodies:
    bridge closure, the forces pointwise `H_qq` certificate, thermodynamic
    concentration, hierarchy dominance, and the finite continuation bound.
- `HqqUpstreamSourceExtractionAudit`,
  `hqqUpstreamSourceExtractionAuditOfTransferSlots`,
  `sourceProductionAuditOfHqqUpstreamSourceExtractionAudit`,
  `sourceRealizedClosureConstraintAuditOfHqqUpstreamSourceExtractionAudit`,
  `transferSlotsOfHqqUpstreamSourceExtractionAudit`,
  `transferSlotSourceClosureAuditOfHqqUpstreamSourceExtractionAudit`,
  `noProxyGatesOfHqqUpstreamSourceExtractionAudit`
  - formalizes the upstream source-extraction table for the first `H_qq`
    transfer attempt: generalized forces owns the four-slot local identity,
    Fixed Point Law owns exact non-projective bridge provenance,
    thermodynamics enters only after local transfer as finite-interval
    concentration control, thermodynamics-across-scales remains a CH2
    shell/core template, and both the source-production audit and the
    source-side realized-closure constraint audit must be available before the
    slot-transfer package. The audit now also carries the transfer-slot
    source-closure companion, so the concrete slot package is tied to the same
    source-closed proof queue before equality production. The no-proxy gate
    records that these provenance/order audits are neither the completed
    pointwise certificate nor the projected stretching theorem.
- `ForcesSourceToNavierStokesTransferSlotSourceClosureAudit`,
  `forcesSourceToNavierStokesTransferSlotSourceClosureAuditOfSlots`,
  `sourceClosureGatesOfTransferSlotCertificates`,
  `noProxyGatesOfTransferSlotSourceClosureAudit`,
  `hqqTransferSlotSourceClosureOpenAnalyticObligations`
  - ties the concrete source-to-fluid slot package to the same local proof
    queue whose FPL realized-closure constraint has already been checked.  The
    upstream extraction audit records
    `pointwiseQueueSourceClosureBeforeSlotTransfer` and
    `transferSlotsAfterQueueSourceClosure`, and equality-production extraction
    records the corresponding before-equality-production gates.  The open
    ledger records that this slot/provenance handoff is not the pointwise
    certificate, projected stretching theorem, or finite bound.
- `HqqSourceScalarRetainedPenaltyExtractionAudit`,
  `hqqSourceScalarRetainedPenaltyExtractionAuditOfSourceExtraction`,
  `sourceScalarRetainedPenaltyBoundOfHqqSourceExtraction`,
  `sourceScalarRetainedPenaltyExtractionGates`,
  `noProxyGatesOfHqqSourceScalarRetainedPenaltyExtraction`
  - exposes the forces-paper scalar retained-penalty inequality through the
    Navier-Stokes source-extraction layer.  Once the generalized-forces source
    scalar assembly audit has matched the four slots, Lean extracts
    `stretching + penalty <= residual + flux` before source-to-fluid transfer.
    The no-proxy gate records that this scalar algebra is not the analytic
    slot proof, the projected pointwise certificate, the stretching theorem, or
    the finite continuation bound.
- `HqqScalarShadowToPointwiseUpgradeAudit`,
  `hqqScalarShadowToPointwiseUpgradeAuditOfScalarExtraction`,
  `scalarShadowToPointwiseUpgradeGates`,
  `scalarShadowToPointwiseUpgradeRemainingGate`,
  `noProxyGatesOfHqqScalarShadowToPointwiseUpgrade`
  - records the exact upgrade surface after the retained-penalty scalar
    shadow: the source left-hand side, residual, penalty, and flux slots must
    transfer respectively to projected vorticity-strain pairing, exact
    mixed-block residual, projected `H_qq` damping penalty, and pre-integration
    divergence.  The remaining-gate extractor keeps the produced
    Navier-Stokes pointwise equality as a separate analytic theorem.
- `ForcesSourceToNavierStokesSlotAnalyticProofMap`,
  `forcesSourceToNavierStokesSlotAnalyticProofMapOfSlots`,
  `sourceToNavierStokesSlotAnalyticProofMapGates`,
  `noProxyGatesOfSourceToNavierStokesSlotAnalyticProofMap`
  - expands the compact transfer-slot certificate into the four local
    identifications that the forces-paper route must prove: source stretching
    density equals the projected vorticity-strain pairing, mixed
    phase-radial blocks equal the Navier-Stokes residual, the
    second-configuration `H_qq` slot equals the projected damping penalty, and
    the source divergence flux equals the pre-integration flux.  The map also
    preserves the minus sign, same bridge/output/chart/hierarchy, and
    no-leakage gates, while remaining below produced equality and global
    estimates.
- `navierStokesPointwiseEquality_of_fourSlotIdentifications`
  - scalar assembly theorem for the four slot equations.  If the source
    equality has the residual-minus-penalty-plus-flux form and the source
    stretching, residual, penalty, and flux slots equal the corresponding
    Navier-Stokes slots, Lean proves the produced Navier-Stokes pointwise
    equality by substitution.  Thus the remaining burden is analytic slot
    identification, not algebraic assembly.
- `navierStokesPointwiseEquality_of_rawGradientStretchingSlot`
  - raw-gradient variant of the pointwise equality assembly.  It replaces the
    opaque left-slot equality by two concrete inputs: the source stretching
    scalar equals the raw local velocity-gradient quadratic form, and the
    Navier-Stokes stretching scalar is the symmetric-gradient quadratic form.
    Lean then uses the symmetrization theorem and the residual, penalty, and
    flux slot equalities to produce the Navier-Stokes pointwise equality.
- `navierStokesPointwiseEquality_of_directionalStretchingSlot`
  - directional-stretching variant of the pointwise equality assembly.  It
    replaces the opaque left-slot equality by the source match to the
    vorticity-equation term `omega · ((omega · grad)u)`, then uses the
    directional-to-gradient and symmetrization algebra before the same
    residual, penalty, and flux slot equalities.
- `EuclideanVorticity3`, `EuclideanVelocityGradient3`,
  `vorticityDirectionalStretching3`,
  `vorticityDirectionalStretching3_eq_gradientQuadratic3`,
  `vorticityGradientQuadratic3`, `symmetricGradientPart3`,
  `antisymmetricGradientPart3`,
  `vorticityGradientQuadratic3_antisymmetricPart_zero`,
  `vorticityGradientQuadratic3_eq_symmetricGradientPart`,
  `sourceStretching_eq_symmetricGradientQuadratic3_of_rawGradient`,
  `sourceStretching_eq_symmetricGradientQuadratic3_of_directionalStretching`
  - finite-dimensional pointwise algebra for the left stretching slot.  Lean
    proves that the vorticity-equation directional stretching term equals the
    raw velocity-gradient quadratic form, that the antisymmetric part of a
    three-dimensional velocity gradient has zero vorticity quadratic form, and
    therefore `omega · ((omega · grad)u) = omega · S(u) omega` at the
    Euclidean matrix level.  The handoff theorems say that a source stretching
    scalar already identified with either the directional stretching term or
    the raw gradient quadratic form is equal to the symmetric strain quadratic
    form.  This closes the finite-dimensional algebra, while the DRK source
    stretching density still has to be identified with the directional PDE
    term by the slot theorem.
- `ForcesSourceToNavierStokesEqualityProductionSlotMapAudit`,
  `forcesSourceToNavierStokesEqualityProductionSlotMapAuditOfMap`,
  `equalityProductionSlotMapGates`,
  `noProxyGatesOfEqualityProductionSlotMapAudit`
  - pairs the expanded slot analytic proof map with final equality
    production.  This prevents equality production from citing only the
    compact slot-certificate booleans: the same slots must be the ones whose
    term-level source-to-fluid identifications were expanded by the slot map,
    and the map must be available before the produced equality is exposed.
- `HqqProducedPointwiseEqualityTheoremTarget`,
  `hqqProducedPointwiseEqualityTheoremTargetOfUpgrade`,
  `hqqProducedPointwiseEqualityPrerequisiteGates`,
  `hqqProducedPointwiseEqualityGate`,
  `noProxyGatesOfHqqProducedPointwiseEqualityTarget`
  - names the immediate local theorem boundary after the scalar-shadow upgrade.
    It packages the retained-penalty scalar shadow, four source-to-fluid slot
    upgrades, source equality and scalar assembly availability, sign
    convention, same bridge/output/chart/hierarchy, and no-leakage checks
    before exposing the produced projected Navier-Stokes pointwise equality
    gate.  The no-proxy guard records that this target is still not the
    projected stretching theorem or finite continuation bound.
- `HqqProducedPointwiseEqualityTargetSlotMapAudit`,
  `hqqProducedPointwiseEqualityTargetSlotMapAuditOfTarget`,
  `hqqProducedPointwiseEqualityTargetSlotMapGates`,
  `noProxyGatesOfHqqProducedPointwiseEqualityTargetSlotMapAudit`
  - ties the named produced-equality theorem target to the
    equality-production object already paired with the expanded analytic slot
    map.  Thus the target's produced equality gate is downstream of the
    term-level slot identifications, not only of the compact transfer-slot
    certificate.
- `HqqProducedPointwiseEqualitySourceClosureAudit`,
  `hqqProducedPointwiseEqualitySourceClosureAuditOfTarget`,
  `hqqProducedPointwiseEqualitySourceClosureGates`,
  `noProxyGatesOfHqqProducedPointwiseEqualitySourceClosureAudit`
  - ties the named produced-equality target back to the upstream
    source-extraction/equality-production audit.  It requires the same
    equality-production object, source differentiability, extracted source
    path, and source-side realized-closure constraint before the target can be
    cited as the local pointwise theorem boundary.
- `HqqProducedPointwiseEqualityClosureConstraintGapAudit`,
  `hqqProducedPointwiseEqualityClosureConstraintGapAuditOfSourceClosure`,
  `hqqProducedEqualityClosureConstraintUsableGates`,
  `hqqProducedEqualityClosureConstraintRemainingGaps`
  - local gap audit for the closure-constraint question.  At the produced
    `H_qq` pointwise equality boundary, the FPL realized-closure constraint
    can enforce source provenance, production order, no-substitution, and
    no-leakage discipline.  The remaining-gaps extractor keeps the left-hand
    side, residual, penalty, flux, and final equality assembly as analytic
    theorem bodies rather than closure-constraint consequences.
- `HqqProducedEqualityToCertificateHandoffAudit`,
  `hqqProducedEqualityToCertificateHandoffAuditOfTarget`,
  `hqqProducedEqualityToCertificateHandoffGates`,
  `certificateOfHqqProducedEqualityToCertificateHandoff`,
  `noProxyGatesOfHqqProducedEqualityToCertificateHandoff`
  - ties the completed pointwise-certificate production path to the named
    produced-equality theorem target.  The handoff preserves the scalar-shadow
    upgrade, all source-to-fluid slots, produced equality gate, same
    bridge/output/chart/hierarchy, and no-leakage checks before exposing the
    completed certificate; it still does not prove the projected stretching
    theorem or finite continuation bound.
- `HqqReadinessProducedEqualityCertificateHandoffAudit`,
  `hqqReadinessProducedEqualityCertificateHandoffAuditOfReadiness`,
  `hqqReadinessProducedEqualityCertificateHandoffGates`,
  `producedEqualityCertificateHandoffOfForcesReadiness`,
  `noProxyGatesOfHqqReadinessProducedEqualityCertificateHandoff`
  - joins the Clay-facing forces-readiness audit to the named
    produced-equality-to-certificate handoff.  This lets downstream global
    estimates require that readiness uses the same completed pointwise
    certificate/certificate-production path as the named equality handoff,
    preserving scalar-upgrade and no-leakage gates before global use.
- `HqqReadinessProducedEqualitySourceClosureHandoffAudit`,
  `hqqReadinessProducedEqualitySourceClosureHandoffAuditOfReadiness`,
  `hqqReadinessProducedEqualitySourceClosureHandoffGates`,
  `producedEqualitySourceClosureHandoffOfReadiness`,
  `noProxyGatesOfHqqReadinessProducedEqualitySourceClosureHandoff`
  - adds the source-closure audit to the readiness-level produced-equality
    handoff.  It requires the same produced-equality target before certificate
    and global use, preserving source differentiability, the extracted source
    path, and the FPL realized-closure constraint.
- `HqqGlobalForcesInputProducedEqualityHandoffAudit`,
  `hqqGlobalForcesInputProducedEqualityHandoffAuditOfForcesInput`,
  `hqqGlobalForcesInputProducedEqualityHandoffGates`,
  `readinessProducedEqualityHandoffOfGlobalForcesInput`,
  `noProxyGatesOfHqqGlobalForcesInputProducedEqualityHandoff`
  - lifts the named produced-equality handoff from forces readiness to the
    global forces-input audit.  This gives the global estimate a direct gate
    requiring the same readiness audit, same pointwise-certificate path,
    scalar-upgrade path, and no-leakage path before the `H_qq` input is used
    globally.
- `HqqGlobalForcesInputProducedEqualitySourceClosureHandoffAudit`,
  `hqqGlobalForcesInputProducedEqualitySourceClosureHandoffAuditOfForcesInput`,
  `hqqGlobalForcesInputProducedEqualitySourceClosureHandoffGates`,
  `readinessSourceClosureHandoffOfGlobalForcesInput`,
  `noProxyGatesOfHqqGlobalForcesInputProducedEqualitySourceClosureHandoff`
  - lifts the readiness source-closure handoff to the global forces-input
    boundary.  It requires the same readiness produced-equality handoff and
    preserves source differentiability, extracted-source provenance, and the
    FPL realized-closure constraint before global forces use and
    retained-penalty absorption.
- `HqqClosureInequalityProducedEqualityHandoffAudit`,
  `hqqClosureInequalityProducedEqualityHandoffAuditOfObligations`,
  `hqqClosureInequalityProducedEqualityHandoffGates`,
  `noProxyGatesOfHqqClosureInequalityProducedEqualityHandoff`
  - carries the same produced-equality handoff into the global
    closure-inequality boundary.  Retained `H_qq` absorption and signed
    orientation use can now be audited against the same forces assembly,
    same forces-input audit, scalar-upgrade path, and no-leakage path before
    the closure inequality is consumed; this remains a handoff, not the
    projected stretching theorem or finite continuation bound.
- `HqqClosureInequalityProducedEqualitySourceClosureHandoffAudit`,
  `hqqClosureInequalityProducedEqualitySourceClosureHandoffAuditOfClosure`,
  `hqqClosureInequalityProducedEqualitySourceClosureHandoffGates`,
  `globalSourceClosureHandoffOfClosureInequality`,
  `noProxyGatesOfHqqClosureInequalityProducedEqualitySourceClosureHandoff`
  - pairs the closure-inequality produced-equality handoff with the global
    source-closure handoff for the same global forces input.  This keeps
    source differentiability, extracted-source provenance, and the FPL
    realized-closure constraint attached before retained-penalty absorption is
    used inside the closure inequality.
- `HqqProductionBoundaryProducedEqualityHandoffAudit`,
  `hqqProductionBoundaryProducedEqualityHandoffAuditOfBoundary`,
  `hqqProductionBoundaryProducedEqualityHandoffGates`,
  `noProxyGatesOfHqqProductionBoundaryProducedEqualityHandoff`
  - carries the closure-inequality produced-equality handoff into the global
    finite-bound production boundary.  The production boundary must use the
    same closure obligations and closure inequality before finite-bound
    production, decisive closure, and barrier-audit lowering; the no-proxy
    gates reject this handoff as the stretching theorem, finite bound, or
    Clay completion.
- `HqqProductionBoundaryProducedEqualitySourceClosureHandoffAudit`,
  `hqqProductionBoundaryProducedEqualitySourceClosureHandoffAuditOfBoundary`,
  `hqqProductionBoundaryProducedEqualitySourceClosureHandoffGates`,
  `closureSourceClosureHandoffOfProductionBoundary`,
  `noProxyGatesOfHqqProductionBoundaryProducedEqualitySourceClosureHandoff`
  - carries the closure source-closure handoff into finite-bound production,
    decisive closure, and barrier-audit lowering.  Thus the production boundary
    cannot preserve the produced-equality route while dropping source
    differentiability, extracted-source provenance, or the FPL
    realized-closure constraint.
- `HqqProductionBoundaryProducedEqualityCompletionAudit`,
  `hqqProductionBoundaryProducedEqualityCompletionAuditOfHandoff`,
  `hqqProductionBoundaryProducedEqualityCompletionGates`,
  `noProxyGatesOfHqqProductionBoundaryProducedEqualityCompletion`
  - exposes the same produced-equality production-boundary handoff at final
    positive completion.  The completion wrapper requires the positive branch
    to carry and use the global estimate production boundary before citing
    the handoff, and preserves the same no-proxy separation from the
    stretching theorem, finite bound, and Clay completion.
- `HqqProductionBoundaryProducedEqualitySourceClosureCompletionAudit`,
  `hqqProductionBoundaryProducedEqualitySourceClosureCompletionAuditOfHandoff`,
  `hqqProductionBoundaryProducedEqualitySourceClosureCompletionGates`,
  `productionSourceClosureHandoffOfCompletion`,
  `noProxyGatesOfHqqProductionBoundaryProducedEqualitySourceClosureCompletion`
  - exposes the source-closure version of the production-boundary handoff at
    final positive completion.  The completion wrapper requires the same
    production handoff as the source-closure route, preserving source
    differentiability, extracted-source provenance, and the FPL
    realized-closure constraint through completion while keeping it no-proxy.
- `DRKClayOpenAnalyticObligationAudit.hqqProducedEqualitySourceClosureCompletionHandoffDoesNotProveStretching`,
  `DRKClayOpenAnalyticObligationAudit.hqqProducedEqualitySourceClosureCompletionHandoffDoesNotProveFiniteBound`,
  `DRKClayOpenAnalyticObligationAudit.hqqProducedEqualitySourceClosureCompletionHandoffDoesNotProveClayCompletion`,
  `hqqProducedEqualitySourceClosureCompletionOpenAnalyticObligations`
  - records the open-ledger side of that final handoff: preserving the
    source-closure produced-equality path through completion is not the local
    pointwise certificate, the projected stretching theorem, the decisive
    finite continuation-critical bound, or Clay completion.
- `DRKFirstRouteAudit`, `drkFirstRouteAuditOfSourceCoverage`
  - records that the positive route is DRK-first: it must start from the Fixed
    Point Law exact non-projective closure, may use generalized forces,
    thermodynamics, and hierarchy only downstream of the DRK-to-NS bridge, and
    may use classical PDE theory only as the standard continuation endpoint
    after the DRK estimate supplies the finite critical bound.

### Standard PDE Interface

- `PeriodicClayNavierStokesTarget`
  - selected external target: periodic three-torus, positive viscosity, zero
    forcing, arbitrary smooth divergence-free data, global smooth solution,
    and the periodic Navier-Stokes equation.
- `VorticityData`
  - fields: velocity, vorticity, strain tensor.
- `enstrophy_stretching_identity`
  - theorem target for
    `1/2 d/dt ||omega||_2^2 = ∫ omega · S omega - nu ||nabla omega||_2^2`.
- `ContinuationCriticalBound`
  - data package for a Beale-Kato-Majda-type or Sobolev continuation bound.
- `ContinuationCriticalQuantity`
  - names the critical quantity to be controlled.
- `BKMVorticityCriterion`
  - interface for a Beale-Kato-Majda-style vorticity continuation criterion.
- `StandardPeriodicLocalWellPosedness`
  - local existence, uniqueness, and smooth persistence input for the selected
    periodic class.
- `StandardProjectedPressureEquivalence`
  - standard PDE-side certificate that the Leray-projected equation and the
    pressure formulation describe the same periodic solution class.
- `StandardMeanZeroPressureReconstruction`
  - pressure Poisson reconstruction on `T^3` with the mean-zero gauge fixed
    and uniqueness inside that gauge.
- `StandardPeriodicContinuationCriterion`
  - standard PDE continuation criterion that extends a solution from a
    continuation-critical bound.
- `OfficialClayProblemStatementAudit`
  - source/provenance audit for the selected Clay branch: Clay Millennium
    problem page, Fefferman official problem description, official periodic
    setting, three-dimensional global-smoothness branch, positive viscosity,
    smooth divergence-free periodic data, chosen forcing convention, and no
    switch to whole space, Euler, or a modified equation.
- `StandardPeriodicPDETheoremCertificate`
  - classical PDE theorem package: solution class, projected/pressure
    equivalence, mean-zero pressure reconstruction, local theory, BKM or
    equivalent continuation, and smooth persistence.
- `PeriodicClayTargetStandardPDEAudit.samePeriodicTorus`,
  `PeriodicClayTargetStandardPDEAudit.sameZeroForcing`
  - now require the target's own `periodicThreeTorus` and `zeroForcing` fields
    as well as the standard PDE instantiation gates, so target/PDE alignment
    cannot be supplied only by the reference package.
- `StandardPeriodicPDEReferencePackage`
  - PDE-side provenance package, now including the official Clay problem
    statement audit separately from the classical local theory, pressure,
    continuation, and smooth-persistence references.
- `officialClayProblemStatementAuditOfReferencePackage`
  - extracts the official Clay source audit from the standard PDE reference
    package.
- `StandardPeriodicPDEInstantiationAudit`
  - audit that the cited classical theorem is instantiated for the same torus,
    zero forcing, positive viscosity, mean-zero pressure gauge, Sobolev class,
    smooth data class, and BKM-or-equivalent continuation quantity used by the
    DRK endpoint.
- `standardPeriodicPDEInstantiationAuditOfReferencePackage`
  - constructor assembling the standard PDE instantiation audit from the
    classical reference package and explicit selected-periodic Sobolev,
    forcing, viscosity, pressure-gauge, smooth-data, continuation-quantity,
    and no-DRK-assumption checks.
- `StandardPeriodicPDETheoremReduction`
  - classical PDE reduction target: periodic Sobolev class
    `H^s_sigma(T^3)` with `s > 5/2`, projected/pressure equivalence,
    mean-zero pressure reconstruction, local theory, standard continuation,
    instantiation audit, and selected target coverage.
- `StandardPeriodicPDEAnalyticObligationSet`
  - theorem-producing proof surface for the classical periodic PDE package:
    local Sobolev theory, projected/pressure equivalence, pressure
    reconstruction, BKM-or-equivalent continuation, smooth persistence, exact
    selected-target instantiation, and a no-hidden-DRK-estimate gate.
- `standardPeriodicPDETheoremReductionOfAnalyticObligations`
  - lowering constructor from the classical PDE analytic obligations to the
    standard PDE theorem reduction.
- `standardPeriodicPDETheoremCertificateOfReduction`
  - constructor turning a completed standard PDE reduction into
    `StandardPeriodicPDETheoremCertificate`.
- `PeriodicClayTargetStandardPDEAudit`
  - pre-DRK alignment audit that the selected periodic Clay target and the
    standard PDE reduction are the same problem: same torus, zero forcing,
    positive viscosity, smooth divergence-free data class, mean-zero pressure
    gauge, continuation channel, and selected-target coverage.
- `periodicClayTargetStandardPDEAuditOfReduction`
  - constructor building the target/PDE alignment audit from the selected Clay
    target and the standard PDE reduction, with an explicit no-target-switching
    gate before any DRK global estimate is used.
- `projectedPressureEquivalenceOfStandardPDECertificate`
  - extraction map from the standard PDE theorem package to the
    projected/pressure equivalence subcertificate.
- `pressureReconstructionOfStandardPDECertificate`
  - extraction map from the standard PDE theorem package to the pressure
    reconstruction subcertificate.
- `instantiationAuditOfStandardPDECertificate`
  - extraction map from the standard PDE theorem package to the classical
    theorem instantiation audit.
- `referencePackageOfStandardPDECertificate`
  - extraction map from the standard PDE theorem package to the classical
    reference package.
- `continuationCriterionOfStandardPDECertificate`
  - extraction map from the standard PDE theorem package to the continuation
    criterion.
- `bkmCriterionOfStandardPDECertificate`
  - extraction map from the standard PDE theorem package to the
    BKM-or-equivalent continuation channel.
- `DRKPeriodicClayPositiveRoute`
  - package combining the selected Clay target, standard continuation layer,
    and DRK continuation-control theorem.
- `drkPositiveRouteOfGlobalRegularityEstimate`
  - final assembly map: selected Clay target plus completed global regularity
    estimate certificate plus enstrophy identity supply the full DRK positive
    route package.
- `clayTargetOfDRKPositiveRoute`
  - composition interface: a complete DRK positive route supplies the selected
    periodic Clay target.
- `clayTargetOfGlobalRegularityEstimate`
  - end-to-end composition interface: selected target plus completed global
    regularity estimate certificate plus enstrophy identity supplies the
    periodic Clay target.
- `DRKPeriodicClayPositiveRouteReduction`
  - top-level positive-route reduction requiring the standard PDE theorem,
    bridge, `H_qq`, thermodynamic, hierarchy, and global-regularity reductions
    to be proved and synchronized with the same selected periodic problem.
- `drkPositiveRouteOfPositiveRouteReduction`
  - constructor turning the top-level reduction into
    `DRKPeriodicClayPositiveRoute`.
- `clayTargetOfPositiveRouteReduction`
  - endpoint map from a completed top-level positive-route reduction to the
    selected periodic Clay target.
- `sameBridgeClosureOfPositiveRouteReduction`
  - extracts the top-level audit that the global reduction uses the same closed
    bridge supplied by the bridge reduction.
- `standardPDEInstantiationAuditOfPositiveRouteReduction`
  - extracts the top-level audit that the global reduction uses the standard
    PDE instantiation audit supplied by the classical PDE layer.
- `sameContinuationQuantityOfPositiveRouteReduction`
  - extracts the top-level audit that the global reduction uses the same
    continuation-critical quantity as the standard PDE theorem.
- `DRKPeriodicClayCompletionReduction`
  - final completion audit object: the paper is complete only by either a
    fully synchronized positive-route reduction or an official breakdown
    reduction, both for the same selected periodic Clay problem; the positive
    branch must retain standard-PDE/bridge/global-estimate synchronization, and
    the breakdown branch must retain closed-bridge/standard-instantiation
    synchronization.
- `DRKPeriodicClayCompletionConstruction`
  - construction-level final completion target above the audit: either a
    fully constructed positive route or an official breakdown reduction for the
    same selected periodic problem.
- `drkPeriodicClayCompletionReductionOfConstruction`
  - lowers a final completion construction to the two-branch completion
    reduction audit.
- `clayTargetOfCompletionPositiveReduction`
  - endpoint map for the completion audit when it closes through the positive
    branch.
- `positiveCompletionCarriesOfficialTargetStandardPDEAudit`
  - extracts the final audit that the positive branch preserves the official
    selected-target/standard-PDE alignment and no-target-switching guard.
- `officialTargetStandardPDEAuditUseOfCompletionConstruction`
  - exposes the same official target/PDE audit after lowering a completion
    construction.
- `positiveCompletionCarriesStandardPDEAndBridgeSynchronization`
  - extracts the final audit that the positive branch carries standard PDE and
    bridge synchronization.
- `positiveCompletionCarriesGlobalEstimateSynchronization`
  - extracts the final audit that the positive branch carries global-estimate
    synchronization.
- `breakdownCompletionCarriesClosedBridgeAndPDEInstantiation`
  - extracts the final audit that the breakdown branch carries closed-bridge
    and standard-instantiation synchronization.
- Manuscript theorem `Conditional DRK route to the periodic Clay target`
  - paper-level counterpart of `clayTargetOfDRKPositiveRoute`; the implication
    is conditional on the open bridge, stretching, hierarchy, thermodynamic,
    and global-estimate certificates.

### DRK Fluid-Sector Interface

- `FluidSectorChart`
  - stores the observable chart, density observable, transport observable,
    pressure multiplier, and no-new-normalization condition.
- `PhaseTransportObservable`
  - maps the DRK phase channel to divergence-free transport fields.
- `DRKFluidSectorRealization`
  - realizes every smooth periodic divergence-free datum as an admissible DRK
    fluid-sector observable. This is a proof obligation, not currently known.
- `DRKFirstCorrectionProjection`
  - theorem package asserting that the first stable local correction projects
    to standard periodic Navier-Stokes.
- `DRKProjectedEquationCertificate`
  - refined first-correction certificate: same positive viscosity, no extra
    forcing or closure-source term, pressure gauge compatibility, and the
    projected periodic equation.
- `PeriodicDivergenceFreeDatum`
  - abstract standard PDE datum package, separated from exact DRK state data.
- `DRKDatumRealization`
  - realizes one standard datum by one admissible exact DRK fluid-sector state.
- `DRKNoHiddenRestriction`
  - every datum in the selected class has an exact representative.
- `DRKToNavierStokesBridge`
  - full bridge certificate: fluid-sector chart, no-hidden-restriction
    realization, first-correction projection, and coverage of the chosen Clay
    problem.
- `DRKAllDataRealizationCertificate`
  - bridge subcertificate requiring every official smooth periodic
    divergence-free datum to have an admissible exact DRK representative, with
    no smallness, symmetry, topology, or hidden compatibility restriction.
  - now preserves the all-data source gates from the reduction boundary:
    `realizationUsesFPLTheoremAnchor`,
    `phaseContrastObservableForEveryDatum`, and
    `canonicalNormalizationUniformInDatum`.
- `DRKAllDataRealizationReduction`
  - first bridge proof target: realizes every official smooth periodic datum
    by admissible exact DRK states, excluding smallness, symmetry, topology,
    Fourier-support, and Gaussian-prototype restrictions.
  - now carries the same theorem-anchor, phase/contrast-observable, and
    uniform-canonical-normalization gates explicitly instead of burying them
    inside `realizesEverySmoothPeriodicDatum`.
- `DRKAllDataRealizationConstruction`
  - construction-level all-data input carrying the actual map from every
    `PeriodicDivergenceFreeDatum` to a `DRKDatumRealization` in the bridge
    chart, plus the no-smallness/no-symmetry/no-topology/no-Fourier-support/no-
    Gaussian-prototype/no-extra-compatibility obligations.
  - now carries `fplSourceAudit`,
    `exactClosedStateLawSuppliesRealization`, and
    `canonicalNormalizationNoHiddenDataRestriction`, tying all-data coverage
    to the Fixed Point Law source rather than to an auxiliary exact-state
    class.
  - now also records `realizationMapUsesFPLTheoremAnchor`,
    `realizationMapUsesRealizedClosureConstraint`,
    `phaseContrastObservableForEveryDatum`, and
    `canonicalNormalizationUniformInDatum`, so the realization map is tied
    uniformly to the typed FPL theorem anchor, its imported realized-closure
    constraint, and the phase/contrast observable layer for the whole official
    datum class.
  - now also carries pointwise map obligations:
    `pointwiseRealizationProjectsToDatum`,
    `pointwiseRealizationAdmissible`,
    `pointwiseMapAgreesWithBridgeNoHiddenRestriction`,
    `pointwiseRealizationUsesTheoremAnchor`,
    `pointwiseRealizationUsesRealizedClosureConstraint`,
    `pointwiseRealizationUsesPhaseContrastObservable`,
    `noDatumFilteredByRealizationMap`, and
    `noPrototypeDependentDatumSelector`.
- `drkAllDataRealizationReductionOfConstruction`
  - constructor converting a construction-level datum-realization theorem into
    `DRKAllDataRealizationReduction`.
- `drkAllDataRealizationCertificateOfReduction`
  - constructor turning the all-data realization reduction into
    `DRKAllDataRealizationCertificate`.
- `DRKDatumRealizationMapAudit`
  - pointwise audit for the all-data realization map: every datum maps to an
    admissible exact state projecting back to that datum, agrees datum-by-datum
    with the bridge no-hidden-restriction map, uses the typed FPL theorem
    anchor, the imported realized-closure constraint, and phase/contrast
    observable pointwise, carries uniform canonical normalization, and is not a
    filtered or Gaussian/prototype-dependent datum selector.
- `drkDatumRealizationMapAuditOfConstruction`
  - extracts the pointwise datum-map audit from
    `DRKAllDataRealizationConstruction`.
- `DRKAllDataExactRealizationNoApproximationAudit`,
  `drkAllDataExactRealizationNoApproximationAuditOfMapAudit`,
  `exactRealizationNoApproximationGatesOfBridgeMapAudit`
  - bridge all-data no-approximation audit: exact pointwise representatives
    for every official datum, exact projection back to the original datum, and
    explicit rejection of dense-subset, Galerkin, Gaussian/prototype, or
    limit-only realization substitutes before bridge closure.
- `DRKExactProjectedEquationCertificate`
  - bridge subcertificate requiring the first stable DRK correction to be
    exactly the same projected periodic Navier-Stokes equation: same viscosity,
    no force/source leakage, standard pressure gauge, and no unprojected
    gradient residue.
  - now preserves the exact-equation source and form-selection gates:
    `projectedTransportUsesFPLTheoremAnchor`,
    `eulerCancellationAnchorsLeadingTransport`,
    `leadingTransportSeparatedFromFirstCorrection`,
    `nonProjectiveClosurePreventsSourceTerm`, and
    `admissibleLaplacianFormSelection`.
- `DRKViscosityCalibrationAudit`
  - bridge audit requiring the projected viscosity to be the same fixed
    positive constant in the selected Clay target, independent of datum, not
    tuned by closure state, and not an effective coefficient from hidden
    forcing.
- `drkViscosityCalibrationAuditOfExactProjectedEquation`
  - constructor building the viscosity audit from the selected Clay target and
    exact projected-equation certificate, while leaving datum-independence,
    no closure tuning, and no hidden-forcing calibration explicit.
- `DRKExactProjectedEquationReduction`
  - second bridge proof target: identifies the projected first correction with
    standard periodic Navier-Stokes and rules out force, closure source, memory
    term, and unprojected gradient residue.
  - now carries the same theorem-anchor transport, realized-closure-constraint
    transport, Euler-cancellation, leading/first-correction separation,
    non-projective no-source, and admissible-Laplacian-selection gates
    explicitly instead of burying them inside
    `firstCorrectionIsStandardProjectedNS`.
- `DRKExactProjectedEquationConstruction`
  - construction-level exact-equation target tying the structural
    form-selection theorem to the bridge: projected Euler transport,
    admissible local isotropic parity-even dissipative second-order form
    selection, Laplacian uniqueness in the fluid sector, calibrated
    `nu * Laplacian`, standard projected convection, and no force/source/memory
    or unprojected-gradient residue.
  - now carries the same `fplSourceAudit` plus
    `phaseContrastLawSuppliesProjectedTransport`,
    `phaseContrastTransportUsesTheoremAnchor`,
    `projectedTransportUsesRealizedClosureConstraint`,
    `eulerCancellationAnchorFeedsLeadingTransport`,
    `leadingEulerTransportSeparatedFromFirstCorrection`, and
    `nonProjectiveClosurePreventsSourceTerm`, so the projected-equation proof
    cannot be detached from the Fixed Point Law source, the imported
    realized-closure constraint, or collapse the leading Euler layer into the
    first correction.
  - also carries no-limit-proxy fields excluding weak/distributional projected
    identities, compactness limits, Galerkin or mollified equations, and
    averaged integrated identities from substituting for the exact classical
    projected equation.
- `DRKExactProjectedEquationNoLeakageAudit`
  - construction-level audit for the exact projected-equation subproof:
    projected transport comes from the phase/contrast law through the typed
    theorem anchor and imported realized-closure constraint, Euler
    cancellation feeds the leading transport layer, non-projective closure
    prevents a source term, and no external force, closure source, memory term,
    or unprojected gradient residue remains before bridge assembly.
- `drkExactProjectedEquationNoLeakageAuditOfConstruction`
  - extracts the no-leakage audit from
    `DRKExactProjectedEquationConstruction`.
- `DRKExactProjectedEquationNoLimitProxyAudit`,
  `drkExactProjectedEquationNoLimitProxyAuditOfConstruction`,
  `noLimitProxyGatesOfExactProjectedEquationAudit`
  - construction-level no-limit-proxy audit for the exact projected-equation
    subproof: the bridge must produce the classical pointwise projected
    periodic Navier-Stokes identity itself, not a weak/distributional identity,
    compactness limit, Galerkin or mollified equation, averaged integrated
    identity, or vanishing-residual limit.
- `drkExactProjectedEquationReductionOfConstruction`
  - constructor converting the construction-level exact-equation theorem into
    `DRKExactProjectedEquationReduction`.
- `drkExactProjectedEquationCertificateOfReduction`
  - constructor turning the exact-equation reduction into
    `DRKExactProjectedEquationCertificate`.
- `DRKBridgeClosureCertificate`
  - Clay-facing bridge audit: standard periodic class landing, all-data
    realization, no hidden compatibility beyond pressure gauge, exact
    same-viscosity projected equation, viscosity calibration, no force/source
    leakage, standard PDE theorem alignment, standard PDE instantiation-audit
    alignment, same continuation-critical quantity, no auxiliary DRK solution
    class, and exact coverage of the chosen periodic Clay target.
- `DRKBridgeNoModifiedEquationAudit`
  - compact bridge audit excluding a nearby modified DRK PDE: exact standard
    projected Navier-Stokes, same positive viscosity, no force/source/memory,
    no unprojected gradient residue, standard pressure gauge, standard PDE
    theorem and instantiation-audit alignment, same continuation quantity, and
    no auxiliary DRK solution class.
  - now preserves theorem-anchor projected transport, Euler-cancellation
    anchoring of the leading layer, leading/first-correction separation,
    non-projective no-source protection, and admissible Laplacian
    form-selection.
- `drkBridgeNoModifiedEquationAuditOfClosure`
  - extractor constructing the no-modified-equation audit from a completed
    `DRKBridgeClosureCertificate`.
- `DRKBridgePressureProjectionGaugeAudit`,
  `drkBridgePressureProjectionGaugeAuditOfClosure`
  - bridge pressure/projection audit separating projected/pressure-form
    recovery, the mean-zero gauge, and no-gradient-residue bookkeeping from
    the missing exact projected-equation and no-modified-equation theorems.
- `DRKBridgeClassicalSolutionEquivalenceAudit`,
  `drkBridgeClassicalSolutionEquivalenceAuditOfClosure`,
  `classicalSolutionEquivalenceGatesOfBridgeAudit`,
  `bridgeClassicalSolutionEquivalenceOpenAnalyticObligations`
  - bridge classical-solution handoff audit: the closed bridge must enter the
    Clay route as a classical velocity-pressure Navier-Stokes solution in the
    selected smooth periodic class, not merely as a projected, weak, Leray,
    mild, or distributional equation.
- `DRKAllDataCanonicalParameterAudit`,
  `drkAllDataCanonicalParameterAuditOfMapAudit`,
  `canonicalParameterGatesOfAllDataRealization`,
  `bridgeAllDataCanonicalParameterOpenAnalyticObligations`
  - all-data canonical-parameter audit: the datum-to-exact-state map must use
    one fixed FPL branch and canonical normalization for every official datum,
    without hidden datum-dependent gauge/branch/normalization choices,
    auxiliary closure-parameter tuning, future-evolution tuning, or
    compatibility conditions hidden in parameter choice.
- `DRKBridgeInitialConditionCompatibilityAudit`,
  `drkBridgeInitialConditionCompatibilityAuditOfConstructions`,
  `initialConditionCompatibilityGatesOfBridgeAudit`
  - bridge IVP handoff audit: the all-data realization and exact projected
    equation must use the same realized datum, and the classical projected
    velocity-pressure solution must start at the exact official datum with no
    time shift, mollification, reinitialization, weak trace, limit initial
    condition, or auxiliary initial-data class.
- `initialConditionCompatibilityAuditOfBridgeProofQueue`,
  `initialConditionCompatibilityBeforeBridgeClosureOfQueue`
  - ordered-queue extractors exposing the initial-condition compatibility
    audit before the bridge can be counted as closed.
- `bridgeInitialConditionCompatibilityOpenAnalyticObligations`
  - open-ledger extractor recording that initial-condition compatibility is
    necessary bridge hygiene, but not the all-data/exact-equation closure
    theorem.
- `DRKBridgeCertificateOfficialDataCoverageAudit`
  - certificate-level official-data audit for a completed closed bridge,
    exposing all-data realization, projection back to the original datum,
    realized-closure-constraint use, no hidden restrictions, and exact
    selected periodic Clay target coverage.
- `drkBridgeCertificateOfficialDataCoverageAuditOfClosure`
  - extracts that certificate-level official-data audit from a completed
    `DRKBridgeClosureCertificate`.
- `DRKBridgeClayReadinessAudit`
  - Clay-facing readiness audit for the closed bridge, exposing all official
    data realization through the certificate-level official-data audit, no
    smallness/symmetry/topology/Fourier/Gaussian restriction, exact standard
    projected equation, same viscosity and pressure gauge, no
    force/source/memory or unprojected residue, standard PDE theorem and
    instantiation alignment, same continuation-critical quantity, and no
    auxiliary DRK class or modified equation.
  - now exposes the exact-equation source and form-selection gates as
    downstream-use prerequisites alongside all-data source gates, including
    the named realized-closure-constraint gates
    `officialDataUsesRealizedClosureConstraint` and
    `exactEquationUsesRealizedClosureConstraint`, plus the
    no-force/no-source/no-memory/no-residue audit.
- `drkBridgeClayReadinessAuditOfClosure`
  - constructor extracting the bridge readiness audit from a completed
    `DRKBridgeClosureCertificate`.
- `officialDataCoverageAuditOfBridgeClayReadiness`
  - extracts the certificate-level official-data coverage audit carried by
    bridge Clay-readiness.
- `officialDataCoverageAvailableOfBridgeClayReadiness`
  - extracts the readiness gate that official-data coverage is available before
    downstream Clay-facing use; this gate now includes the certificate-level
    realized-closure constraint, not only theorem-anchor provenance.
- `DRKBridgeClosureReduction`
  - bridge assembly target requiring the all-data and exact-equation
    subcertificates to use the same bridge and to pass the standard-class,
    no-source, pressure-gauge, viscosity, standard PDE theorem alignment, and
    selected-PDE-instantiation/Clay-coverage checks.
  - now exposes the all-data FPL theorem-anchor, phase/contrast-observable,
    and uniform-canonical-normalization gates and the exact-equation
    theorem-anchor transport, Euler-cancellation, leading/first-correction
    separation, non-projective no-source, and Laplacian form-selection gates
    directly at the bridge-reduction boundary.
- `drkBridgeClosureReductionOfSubreductions`
  - constructor joining the all-data realization reduction, exact projected
    equation reduction, viscosity audit, and standard PDE alignment gates into
    `DRKBridgeClosureReduction`.
- `DRKBridgeClosureConstruction`
  - construction-level bridge closure target consuming
    `DRKAllDataRealizationConstruction` and
    `DRKExactProjectedEquationConstruction`, plus the Fixed Point Law source
    audit, bridge-construction coherence audit, viscosity calibration,
    standard PDE alignment, same-continuation-quantity, no auxiliary DRK
    class, no projective/coarse closure substitution, and exact
    selected-target coverage gates.
- `DRKBridgeAnalyticObligationSet`
  - theorem-producing boundary for bridge closure: all-data realization,
    exact projected-equation identity, same Fixed Point Law source, same
    bridge coherence, official-data coverage without hidden restriction,
    no-leakage projected equation, viscosity calibration, standard-PDE
    alignment, same continuation quantity, selected-target coverage, and no
    auxiliary or modified-equation substitution.
- `drkBridgeClosureConstructionOfAnalyticObligations`
  - lowers a proved bridge analytic-obligation set to
    `DRKBridgeClosureConstruction`; the obligations themselves remain the
    missing bridge theorem surface.
- `DRKBridgeClosureProofQueue`
  - ordered bridge proof queue: Fixed Point Law closure provenance before
    bridge use, all-data realization, exact projected equation, same-FPL-source
    and same-bridge coherence, viscosity calibration, standard PDE alignment,
    pressure/projected-equation alignment, no force/source/memory or gradient
    residue, no auxiliary class/substitution, and full official periodic Clay
    data coverage before downstream use. It now carries typed FPL-theorem
    anchor sharing before bridge assembly, exact-equation no-limit-proxy
    gates, and also carries
    `DRKBridgeFPLSourceSynchronizationAudit`,
    `DRKBridgeOfficialDataCoverageAudit`, and
    `DRKExactProjectedEquationNoLeakageAudit` directly.
- `drkBridgeClosureProofQueueOfConstruction`
  - extracts that ordered bridge proof queue from a construction-level bridge
    closure.
- `DRKBridgeProductionBoundaryAudit`
  - production-boundary audit joining the bridge analytic obligations,
    construction-level bridge closure, and ordered bridge proof queue. It
    exposes Fixed Point Law source/theorem-anchor gates, all-data and
    exact-equation production, same-bridge coherence, standard-PDE and
    no-modified-equation readiness, official-data coverage, and no-proxy
    guards.
- `drkBridgeProductionBoundaryAuditOfAnalyticObligations`,
  `productionGatesOfDRKBridgeBoundaryAudit`,
  `noProxyGatesOfDRKBridgeProductionBoundaryAudit`
  - constructor and extractors for the bridge production gates and the
    no-proxy guards that keep this boundary from standing in for a closed
    bridge or global regularity theorem.
- `fplSourceSynchronizationAuditOfBridgeProofQueue`,
  `fplSourceSynchronizedBeforeBridgeAssemblyOfQueue`,
  `fplTheoremAnchorSharedBeforeBridgeAssemblyOfQueue`
  - extract the fixed-point-law source synchronization audit and its
    before-assembly gates from the ordered bridge queue, including the typed
    theorem-anchor sharing gate.
- `officialDataCoverageAuditOfBridgeProofQueue`
  - extracts the official-data coverage audit carried by the ordered bridge
    proof queue.
- `datumMapAuditOfBridgeOfficialDataCoverage`
  - extracts the pointwise datum-map audit from construction-level
    official-data coverage.
- `datumMapAuditOfBridgeProofQueue`
  - extracts the pointwise datum-map audit carried by the ordered bridge proof
    queue.
- `exactEquationNoLeakageAuditOfBridgeProofQueue`
  - extracts the construction-level no-leakage audit carried by the ordered
    bridge proof queue.
- `exactEquationNoLimitProxyAuditOfBridgeProofQueue`
  - extracts the construction-level exact-equation no-limit-proxy audit carried
    by the ordered bridge proof queue.
- `allOfficialClayDataCoveredOfBridgeProofQueue`
  - extracts the queue-level gate that all and only the official periodic Clay
    data are covered.
- `drkBridgeClosureReductionOfConstruction`
  - constructor converting the construction-level bridge closure into
    `DRKBridgeClosureReduction`.
- `DRKBridgeConstructionCoherenceAudit`
  - audit that the all-data construction and exact projected-equation
    construction use the same Fixed Point Law closure source,
    DRK-to-Navier-Stokes bridge, fluid-sector chart, no-hidden-restriction
    map, and first-correction projection, without auxiliary bridge
    substitution.
  - now carries `datumMapAudit` and `exactEquationNoLeakageAudit`, with
    `datumMapAuditUsesSameBridge` and `noLeakageAuditUsesSameBridge`, so the
    two construction-level sub-audits cannot be swapped in from another bridge.
- `bridgeConstructionCoherenceAuditOfClosureConstruction`
  - extraction map from the bridge-closure construction to its coherence audit.
- `DRKBridgeOfficialDataCoverageAudit`
  - construction-level audit that every official smooth periodic
    divergence-free datum is represented by an admissible exact DRK state,
    with no smallness, symmetry, topology, Fourier-support, Gaussian-prototype,
    or extra compatibility restriction; it now carries
    `DRKDatumRealizationMapAudit` directly.
- `drkBridgeOfficialDataCoverageAuditOfConstruction`
  - extracts official-data coverage from an all-data realization construction.
- `bridgeOfficialDataCoverageAuditOfClosureConstruction`
  - extracts official-data coverage from a bridge-closure construction.
- `DRKBridgeCertificateOfficialDataCoverageAudit`
  - certificate-boundary official-data audit for a completed bridge; now also
    preserves theorem-anchor use, realized-closure-constraint use,
    phase/contrast observable coverage for every datum, and uniform canonical
    normalization after the older all-data reduction/certificate boundary.
- `DRKBridgeClayReadinessAudit`
  - closed-bridge readiness object for downstream use; now exposes
    `officialDataUsesFPLTheoremAnchor`,
    `officialDataUsesRealizedClosureConstraint`,
    `officialDataUsesPhaseContrastObservable`, and
    `officialDataCanonicalNormalizationUniform`, together with
    `exactEquationUsesRealizedClosureConstraint`, so `H_qq`, thermodynamic,
    hierarchy, global, and breakdown pillars cannot use a source-erased or
    realized-closure-erased closed bridge.
- `sameBridgeOfBridgeClosureConstruction`
  - extracts the proposition-level same-bridge gate for the two
    construction-level bridge subtheorems.
- `drkBridgeClosureCertificateOfReduction`
  - constructor turning a completed bridge-closure reduction into
    `DRKBridgeClosureCertificate`.
- `DRKBridgeClosureCertificate`
  - now exposes the same all-data and exact-equation source-preservation gates
    directly on the closed bridge, including realized-closure-constraint use
    for both all-data realization and projected transport, not only through
    the all-data and exact-equation subcertificates.
- `allDataRealizationOfBridgeClosure`
  - extraction map from the bridge closure certificate to the all-data
    realization subcertificate.
- `exactProjectedEquationOfBridgeClosure`
  - extraction map from the bridge closure certificate to the exact projected
    equation subcertificate.
- `viscosityCalibrationOfBridgeClosure`
  - extraction map from the bridge closure certificate to the viscosity
    calibration audit.
- `allDataSourceGatesOfBridgeClosure`,
  `exactEquationSourceGatesOfBridgeClosure`,
  `sourcePreservationGatesOfBridgeClosure`
  - extract the closed-bridge source-preservation gates directly, so
    downstream pillars can require the closed bridge itself to carry DRK/FPL
    source provenance and the imported realized-closure constraint rather than
    relying on source-erased subcertificate projections.
- `DRKBridgeDownstreamUseAudit`
  - bridge-side downstream-use audit: every later `H_qq`, thermodynamic,
    hierarchy, global, or breakdown pillar may use the bridge as Clay-facing
    evidence only after certificate-level official-data coverage, realized
    exact-closure constraints for both all-data and projected transport, and
    the no-modified-equation audit are present.  The raw-or-modified-bridge
    exclusion gate now also requires
    `noModifiedEquationAudit.projectedEquationUsesRealizedClosureConstraint`.
- `drkBridgeDownstreamUseAuditOfReadiness`,
  `drkBridgeDownstreamUseAuditOfClosure`
  - constructors from bridge Clay-readiness or from a closed bridge
    certificate.
- `StandardPeriodicBreakdownCertificate`
  - explicit standard-PDE breakdown/nonexistence certificate for the negative
    Clay route; recorded for completeness, but not pursued by the current
    positive-route manuscript.

### Exact Hierarchy Control

- `ResponseOrderFiltration`
  - identifies Euler transport as the leading layer, Laplacian viscosity as the
    first stable local correction, and all other terms as strictly later.
- `ExactHierarchySourceAudit`
  - source-provenance check for the higher-order hierarchy: the remainder must
    come from the same closure-response hierarchy as `H_qq` and the
    phase-radial mixed blocks, with no external PDE modeling term and no
    Gaussian-prototype-only assumption.
- `ExactHierarchyExpansionCertificate`
  - proves expansion existence for represented data, closure-response
    inheritance of the remainder, recovery of the first-correction equation
    when the remainder is dropped, and absence of lower-order leakage.
- `ExactHierarchyExpansionExistence`
  - subcertificate requiring the exact fluid-sector expansion to exist for
    every represented datum and to be inherited from the same closure-response
    hierarchy.
- `ExactHierarchyFullRemainderCoverageAudit`,
  `exactHierarchyFullRemainderCoverageAuditOfExpansion`,
  `fullRemainderCoverageGatesOfExactHierarchyAudit`
  - no-truncation coverage audit for the exact hierarchy: the full represented
    remainder after the first Navier-Stokes correction must be accounted for,
    not only a finite Taylor/Galerkin truncation, asymptotic big-O placeholder,
    dense-data subfamily, or prototype remainder.
- `ExactHierarchyNoLowerOrderLeakage`
  - subcertificate excluding discarded Euler-order, Laplacian-order, gradient,
    or source leakage after projection.
- `ExactHierarchyProjectionOrderAudit`
  - subcertificate excluding projected pressure-gauge residue, viscosity
    renormalization, forcing/closure-source order, and first-correction
    modification by formally higher-order remainder terms.
- `ExactFluidRemainder`
  - stores the abstract `R_{\ge 3}` remainder.
- `DominanceHierarchyEstimate`
  - packages subordination/control of the exact remainder in a
    continuation-critical regime.
- `ExactHierarchyContinuationDominance`
  - subcertificate requiring the remainder estimate to use the standard
    continuation-critical quantity, stay finite on finite intervals, and avoid
    circular reliance on global regularity.
- `ExactHierarchyDominanceChannelAudit`,
  `exactHierarchyDominanceChannelAuditOfReduction`,
  `dominanceChannelGatesOfExactHierarchyAudit`
  - dominance-channel guard requiring continuation dominance to use the same
    full represented remainder, standard continuation-critical quantity,
    forces source-to-fluid transfer boundary, and source-free projected
    equation, with no weaker/renamed auxiliary norm or hidden lower-order,
    source, bridge, or PDE modification.
- `ExactHierarchyNonCircularityAudit`
  - Clay-facing audit requiring exact closure-response provenance, no external
    PDE regularity input, no projected lower-order/source leakage, standard
    continuation-critical quantity use, no assumption of the global estimate,
    and compatibility with the selected Clay target.
- `exactHierarchyNonCircularityAuditOfReduction`
  - constructor extracting the hierarchy non-circularity audit from
    `DRKHierarchyControlReduction`.
- `ExactHierarchyClayReadinessAudit`
  - Clay-facing readiness audit for the hierarchy input, exposing exact
    closure-response provenance, projection-order safety, standard
    continuation quantity use, continuation-critical dominance, no external
    regularity/global-estimate assumption, no lower-order/source leakage,
    same closed-bridge/all-data synchronization, dominance-channel readiness,
    and no Gaussian-prototype or local-only `H_qq` substitution.
- `exactHierarchyClayReadinessAuditOfReduction`
  - constructor extracting the hierarchy readiness audit from
    `DRKHierarchyControlReduction`.
- `dominanceChannelAuditOfHierarchyClayReadiness`,
  `dominanceChannelBeforeGlobalUseOfHierarchyClayReadiness`,
  `hierarchyDominanceChannelOpenAnalyticObligations`
  - expose the hierarchy dominance-channel audit from Clay readiness and record
    in the open ledger that channel alignment is necessary before global use
    but not the hierarchy-control theorem.
- `ExactHierarchyFiniteIntervalDominanceAudit`,
  `exactHierarchyFiniteIntervalDominanceAuditOfReduction`,
  `finiteIntervalDominanceGatesOfExactHierarchyAudit`,
  `ExactHierarchyFiniteIntervalDominanceEndpointAudit`,
  `exactHierarchyFiniteIntervalDominanceEndpointAuditOfPositiveRoute`,
  `hierarchyFiniteIntervalDominanceEndpointGates`,
  `ExactHierarchyFiniteIntervalDominanceCompletionAudit`,
  `exactHierarchyFiniteIntervalDominanceCompletionAuditOfEndpoint`,
  `hierarchyFiniteIntervalDominanceCompletionGates`,
  `hierarchyFiniteIntervalDominanceOpenAnalyticObligations`
  - finite-interval/constant-provenance guard requiring hierarchy dominance on
    every selected finite interval with exact-input constants, excluding
    endpoint/posterior smoothness, local restarts, hidden critical-norm
    dependence, and subcritical/truncated auxiliary channels.  The endpoint
    audit matches that finite-interval dominance certificate to the hierarchy
    input actually consumed by a positive-route reduction and records that it
    remains pre-global-use evidence, not the decisive finite-bound theorem.
    The completion audit carries the same endpoint handoff through final
    completion while preserving that it is not Clay completion.
- `ExactHierarchyBridgeCompatibilityAudit`
  - audit that the exact hierarchy expansion is over the represented data and
    projected first-correction equation supplied by the same closed DRK bridge,
    while preserving the bridge's realized FPL closure constraints for both
    all-data realization and projected transport, with no auxiliary data
    class, no modified bridge equation, and no pressure gauge or viscosity
    drift.
- `ExactHierarchyRepresentedDataCoverageAudit`
  - audit that hierarchy expansion existence covers every datum represented by
    the closed bridge, with the same all-data class and no small-data,
    symmetry, auxiliary exact-state, or Gaussian/prototype-only restriction.
- `ExactHierarchyBridgeDownstreamUseAudit`
  - hierarchy-specific bridge downstream-use audit requiring the hierarchy to
    use the closed bridge only after certificate-level official-data coverage
    realized-closure preservation, and no-modified-equation readiness are
    available.
- `exactHierarchyBridgeDownstreamUseAuditOfCompatibility`
  - constructor from `ExactHierarchyBridgeCompatibilityAudit` and
    `ExactHierarchyRepresentedDataCoverageAudit`.
- `ExactHierarchyForcesSourceSynchronizationAudit`
  - audit that the exact hierarchy uses the same generalized-forces response
    source as the `H_qq` stretching route: same closure-response hierarchy,
    matching `H_qq` block, matching phase-radial mixed blocks, same
    source-to-Navier-Stokes transfer boundary, same response-order filtration,
    and no external PDE/prototype-only hierarchy source.
- `exactHierarchyForcesSourceSynchronizationAuditOfSource`
  - constructor from an exact hierarchy source audit and a generalized-forces
    adapter.
- `HqqFourthOrderVariationSourceAudit`,
  `hqqFourthOrderVariationSourceAuditOfSynchronization`,
  `hqqFourthOrderBlockCoverageGates`,
  `noProxyGatesOfHqqFourthOrderVariationSourceAudit`
  - source audit from the generalized-forces fourth-derivative note. It records
    the ten symmetric second variations of `H_qq`
    (`Q_qqqq`, `Q_qqqu`, `Q_qqqA`, `Q_qqqTheta`, `Q_qquu`, `Q_qquA`,
    `Q_qquTheta`, `Q_qqAA`, `Q_qqATheta`, `Q_qqThetaTheta`), the 35 symmetric
    fourth-order blocks versus 256 ordered noncommuting derivatives, and the
    unresolved branch-measure variation issue. This is source coverage, not
    hierarchy dominance.
- `HqqFourthOrderDominanceHandoffAudit`,
  `hqqFourthOrderDominanceHandoffAuditOfSourceAndDominance`,
  `hqqFourthOrderDominanceHandoffGates`,
  `noProxyGatesOfHqqFourthOrderDominanceHandoffAudit`
  - handoff from fourth-order source coverage to the hierarchy dominance
    channel. It requires the ten `H_qq` second-variation blocks to enter the
    controlled full remainder, to be controlled in the same standard
    continuation-critical dominance channel, and to resolve branch-measure
    variation before averaged metric dominance is claimed. It rejects source
    coverage or fourth-order truncation as a replacement for full-remainder
    dominance.
- `BranchAveragedFourthOrderMeasureVariationAudit`,
  `branchAveragedFourthOrderMeasureVariationAuditOfHandoff`,
  `branchAveragedFourthOrderMeasureVariationGates`,
  `noProxyGateOfBranchAveragedFourthOrderMeasureVariationAudit`
  - branch-averaged metric coupling audit for fourth derivatives. It records
    that the simple averaged derivative formula is allowed only on a
    fixed-exact-normalized-measure branch; otherwise every measure-variation
    derivative term must be included in the fourth derivative and controlled in
    the same dominance channel before averaged fourth-order dominance is used.
- `HqqFourthOrderClosureConstraintGapAudit`,
  `hqqFourthOrderClosureConstraintGapAuditOfMeasureAudit`,
  `hqqFourthOrderClosureConstraintAddressableGates`,
  `hqqFourthOrderClosureConstraintRemainingGaps`
  - current gap audit for the fourth-order forces note. It records that the
    imported realized-closure constraint can address fourth-order source
    provenance, ten-block `H_qq` selection, averaged-measure branch discipline,
    and no-prototype substitution, while still leaving the pointwise `H_qq`
    equality, fourth-order dominance, averaged metric dominance, and finite
    continuation-critical bound as analytic theorem bodies.
- `FixedMeasureFourthOrderBranchTheoremTarget`,
  `fixedMeasureFourthOrderBranchTheoremTargetOfAudit`,
  `fixedMeasureFourthOrderBranchGates`,
  `noProxyGateOfFixedMeasureFourthOrderBranchTheoremTarget`
  - theorem target for the clean fixed-measure branch. It requires the
    thermodynamic exact-normalized measure inherited by the fluid sector to be
    fixed along the `q`, `u`, `A`, and `Theta` response directions, fixed for
    all `H_qq` fourth-order mixed directions, and strong enough to justify the
    averaged fourth derivative as the average of the fourth derivative. This is
    still not the hierarchy dominance theorem.
- `FullMeasureVariationFourthOrderBranchTheoremTarget`,
  `fullMeasureVariationFourthOrderBranchTheoremTargetOfAudit`,
  `fullMeasureVariationFourthOrderBranchGates`,
  `noProxyGateOfFullMeasureVariationFourthOrderBranchTheoremTarget`
  - theorem target for the varying-measure branch. It requires fourth-order
    measure derivatives to exist, all Leibniz measure-variation terms to be
    enumerated, no measure term to be dropped, those terms to stay in the exact
    closure-response hierarchy, enter the controlled full remainder, and be
    controlled in the same dominance channel. This is the fallback branch, not
    a completed dominance theorem.
- `BranchAveragedFourthOrderMeasureDecisionAudit`,
  `branchAveragedFourthOrderMeasureDecisionAuditOfBranches`,
  `branchAveragedFourthOrderMeasureDecisionGates`,
  `noProxyGateOfBranchAveragedFourthOrderMeasureDecisionAudit`
  - join audit for the fixed-measure/full-variation fork. It requires both
    branch targets to refer to the same measure-variation audit, one branch to
    be completed before averaged dominance, the selected branch to clear the
    measure-variation gate, and no mixing of fixed-measure and varying-measure
    arguments. This branch decision is still not hierarchy dominance.
- `HqqFourthOrderMeasureDecisionFiniteDominanceAudit`,
  `hqqFourthOrderMeasureDecisionFiniteDominanceAuditOfDecision`,
  `hqqFourthOrderMeasureDecisionFiniteDominanceGates`,
  `noProxyGateOfHqqFourthOrderMeasureDecisionFiniteDominanceAudit`
  - handoff from the averaged-measure branch decision into finite-interval
    hierarchy dominance. It requires the branch decision before finite
    dominance, the selected branch to use the same continuation-critical
    dominance channel, averaged fourth-order terms to enter finite-interval
    dominance, and no use of the branch decision as a dominance theorem.
- `HqqFourthOrderMeasureDecisionFiniteDominanceEndpointAudit`,
  `hqqFourthOrderMeasureDecisionFiniteDominanceEndpointAuditOfPositiveRoute`,
  `hqqFourthOrderMeasureDecisionFiniteDominanceEndpointGates`
  - positive-route endpoint handoff for the fourth-order measure decision. It
    requires the selected measure-decision finite-dominance audit to use the
    same finite-interval hierarchy dominance audit consumed by the positive
    route, orders that handoff before positive-route hierarchy/global use, and
    forbids treating the endpoint handoff as a global bound.
- `HqqFourthOrderMeasureDecisionFiniteDominanceCompletionAudit`,
  `hqqFourthOrderMeasureDecisionFiniteDominanceCompletionAuditOfEndpoint`,
  `hqqFourthOrderMeasureDecisionFiniteDominanceCompletionGates`,
  `DRKClayOpenAnalyticObligationAudit.hqqFourthOrderMeasureDecisionCompletionHandoffDoesNotProveClayCompletion`,
  `hqqFourthOrderMeasureDecisionCompletionOpenAnalyticObligations`
  - completion-layer wrapper for the fourth-order measure decision endpoint.
    It keeps the selected measure-decision endpoint gates attached through
    final completion use, requires the hierarchy production boundary and
    positive-route pillar readiness, and the open ledger rejects the wrapper
    as hierarchy dominance, a finite global bound, or a Clay completion proof.
- `HqqFourthOrderMeasureDecisionGlobalClosureHandoffAudit`,
  `hqqFourthOrderMeasureDecisionGlobalClosureHandoffAuditOfBoundary`,
  `hqqFourthOrderMeasureDecisionGlobalClosureHandoffGates`,
  `noProxyGateOfHqqFourthOrderMeasureDecisionGlobalClosureHandoff`,
  `DRKClayOpenAnalyticObligationAudit.hqqFourthOrderMeasureDecisionGlobalClosureHandoffDoesNotProveFiniteBound`,
  `hqqFourthOrderMeasureDecisionGlobalClosureOpenAnalyticObligations`
  - global-closure boundary handoff for the fourth-order measure decision. It
    requires the selected measure-decision completion gates to be present at
    the decisive global production boundary before closure-inequality,
    finite-bound, and decisive-closure use, while the open ledger rejects the
    handoff as a finite continuation-critical bound.
- `HqqFourthOrderMeasureDecisionPositiveRouteClosureHandoffAudit`,
  `hqqFourthOrderMeasureDecisionPositiveRouteClosureHandoffAuditOfReduction`,
  `hqqFourthOrderMeasureDecisionPositiveRouteClosureHandoffGates`,
  `noProxyGateOfHqqFourthOrderMeasureDecisionPositiveRouteClosureHandoff`,
  `DRKClayOpenAnalyticObligationAudit.hqqFourthOrderMeasureDecisionPositiveRouteClosureHandoffDoesNotProveFiniteBound`,
  `hqqFourthOrderMeasureDecisionPositiveRouteClosureOpenAnalyticObligations`
  - positive-route endpoint for the fourth-order global-closure handoff. It
    matches the handoff's global production boundary to the selected positive
    route's global reduction, orders it before closure/decisive-closure use,
    and the open ledger preserves the finite-bound no-proxy guard.
- `HqqFourthOrderMeasureDecisionPositiveRouteClosureCompletionAudit`,
  `hqqFourthOrderMeasureDecisionPositiveRouteClosureCompletionAuditOfHandoff`,
  `hqqFourthOrderMeasureDecisionPositiveRouteClosureCompletionGates`,
  `noProxyGatesOfHqqFourthOrderMeasureDecisionPositiveRouteClosureCompletion`,
  `DRKClayOpenAnalyticObligationAudit.hqqFourthOrderMeasureDecisionPositiveRouteClosureCompletionDoesNotProveFiniteBound`,
  `DRKClayOpenAnalyticObligationAudit.hqqFourthOrderMeasureDecisionPositiveRouteClosureCompletionDoesNotProveClayCompletion`,
  `hqqFourthOrderMeasureDecisionPositiveRouteClosureCompletionOpenAnalyticObligations`
  - final-completion wrapper for the positive-route fourth-order closure
    endpoint. It requires completion to carry and use the global estimate
    production boundary before citing the endpoint, and the open ledger blocks
    the wrapper from serving as the finite bound or Clay completion.
- `sourceToNavierStokesTransferBoundaryOfHierarchyForcesSynchronizationAudit`
  - extracts the hierarchy/forces source-synchronization gate that the exact
    hierarchy uses the same source-to-Navier-Stokes transfer boundary as the
    forces-local stretching route.
- `DRKHierarchyControlConstruction`
  - construction-level hierarchy theorem target assembling the expansion,
    source, no-leakage, projection-order, dominance, continuation-dominance,
    bridge-compatibility, represented-data coverage, and hierarchy/forces
    source-synchronization audits before producing the reduction layer.
- `ExactHierarchyAnalyticObligationSet`
  - theorem-producing boundary for the exact hierarchy: names the expansion,
    source, no-leakage, projection-order, dominance, bridge-compatibility,
    represented-data, forces-synchronization, no-prototype, and
    non-circularity facts that must be proved before hierarchy control exists.
- `drkHierarchyControlConstructionOfAnalyticObligations`
  - packaging constructor from `ExactHierarchyAnalyticObligationSet` to
    `DRKHierarchyControlConstruction`; it does not prove any analytic
    obligation by itself.
- `ExactHierarchyProductionBoundaryAudit`
  - production-boundary audit joining the hierarchy analytic obligations,
    construction-level hierarchy theorem, and ordered proof queue. It exposes
    source/forces synchronization, full-remainder coverage before dominance,
    expansion/no-leakage/projection ordering, bridge/data compatibility, and
    continuation-dominance ordering while
    recording that this boundary is not the dominance theorem or the global
    finite-bound theorem.
- `exactHierarchyProductionBoundaryAuditOfAnalyticObligations`,
  `productionGatesOfExactHierarchyBoundaryAudit`,
  `noProxyGatesOfExactHierarchyProductionBoundaryAudit`
  - constructor and extractors for the hierarchy production gates and the
    no-proxy guards.
- `DRKPeriodicClayPositiveRouteConstruction.hierarchyProductionBoundaryAudit`,
  `DRKPeriodicClayPositiveRouteReduction.hierarchyProductionBoundaryBeforePositiveRoute`,
  `hierarchyProductionBoundaryBeforePositiveRouteOfReduction`,
  `DRKPeriodicClayPositiveRouteReduction.globalReductionUsesHierarchyProductionBoundary`,
  `globalReductionUsesHierarchyProductionBoundaryOfPositiveRouteReduction`
  - carry the exact hierarchy production-boundary gates from the
    construction-level positive route into the synchronized endpoint before
    the hierarchy reduction is accepted downstream.  The construction-level
    lowering also records that the global estimate's hierarchy reduction is
    the reduction produced by the selected hierarchy construction, so the
    global estimate cannot consume an unrelated hierarchy-control object after
    the hierarchy production boundary has been checked.
- `forcesPointwiseTransferSynchronizationBeforeGlobalUseOfHierarchyProofQueue`
  - extractor exposing that the hierarchy proof queue uses the same
    source-to-Navier-Stokes transfer boundary as the forces-local stretching
    route before global use.
- `sameForcesPointwiseTransferBoundaryOfHierarchyClayReadiness`
  - extracts the same transfer-boundary gate from the Clay-facing hierarchy
    readiness audit.
- `sameForcesPointwiseTransferBoundaryOfHierarchyControlReduction`
  - extracts the same transfer-boundary gate from the completed hierarchy
    control reduction.
- `ExactHierarchyFiniteIntervalDominanceAudit`,
  `exactHierarchyFiniteIntervalDominanceAuditOfReduction`,
  `finiteIntervalDominanceGatesOfExactHierarchyAudit`,
  `ExactHierarchyFiniteIntervalDominanceEndpointAudit`,
  `exactHierarchyFiniteIntervalDominanceEndpointAuditOfPositiveRoute`,
  `hierarchyFiniteIntervalDominanceEndpointGates`,
  `ExactHierarchyFiniteIntervalDominanceCompletionAudit`,
  `exactHierarchyFiniteIntervalDominanceCompletionAuditOfEndpoint`,
  `hierarchyFiniteIntervalDominanceCompletionGates`
  - finite-interval dominance audit requiring hierarchy dominance on every
    selected finite interval before continuation, with constants depending
    only on exact hierarchy, bridge, and datum inputs; endpoint/posterior
    smoothness, local restarts, critical-norm-dependent constants, and
    subcritical or truncated auxiliary channels are excluded as substitutes.
    The endpoint audit ties this finite-interval dominance evidence to the
    same hierarchy control used by the positive route, and the completion
    audit carries that endpoint evidence through final completion without
    turning it into the finite-bound theorem.
- `DRKHierarchyProofQueue`
  - ordered proof queue for the exact higher-order hierarchy: source
    provenance, expansion existence, no lower-order leakage, projection-order
    safety, bridge compatibility, continuation dominance, non-circularity,
    unchanged standard PDE/Clay target, and same `H_qq`/mixed-block source
    hierarchy as the forces route. It now carries
    `ExactHierarchyRepresentedDataCoverageAudit`,
    `ExactHierarchyBridgeDownstreamUseAudit`, and
    `ExactHierarchyForcesSourceSynchronizationAudit` directly.
- `drkHierarchyProofQueueOfConstruction`
  - extracts the ordered hierarchy proof queue from
    `DRKHierarchyControlConstruction`.
- `drkHierarchyControlReductionOfConstruction`
  - constructor converting the construction-level hierarchy theorem into
    `DRKHierarchyControlReduction`.
- `hierarchyBridgeCompatibilityAuditOfConstruction`
  - extraction map from the construction-level hierarchy theorem to the
    bridge-compatibility audit.
- `hierarchyRepresentedDataCoverageAuditOfConstruction`
  - extraction map from the construction-level hierarchy theorem to the
    represented-data coverage audit.
- `representedDataCoverageAuditOfHierarchyProofQueue`
  - extraction map from the ordered hierarchy proof queue to the
    represented-data coverage audit.
- `bridgeDownstreamUseAuditOfHierarchyProofQueue`
  - extraction map from the ordered hierarchy proof queue to the hierarchy
    bridge downstream-use audit.
- `forcesSourceSynchronizationAuditOfHierarchyProofQueue`,
  `forcesSourceSynchronizationBeforeGlobalUseOfHierarchyProofQueue`
  - extract the hierarchy/forces source-synchronization audit and before-global
    gate from the ordered hierarchy queue.
- `DRKHierarchyControl`
  - combines the expansion certificate, source audit, no-leakage certificate,
    projection-order audit, and dominance estimate.
- `DRKHierarchyControlReduction`
  - assembly target requiring the source audit, expansion existence,
    no-leakage, projection-order audit, dominance, and
    continuation-dominance subcertificates to use the same exact hierarchy
    expansion and controlled remainder, while also using the same closed
    bridge, represented data class, standard PDE theorem package, and selected
    Clay target.
- `ExactHierarchySameResidualHandoffAudit`,
  `exactHierarchySameResidualHandoffAuditOfConsistency`,
  `sameResidualGatesOfExactHierarchyHandoffAudit`
  - handoff audit tying hierarchy control to the same post-penalty mixed-block
    residual named by the forces-local pointwise route and the
    pointwise-to-finite residual consistency audit. It forbids the hierarchy
    remainder from redefining the residual source, injecting lower-order terms,
    altering the standard PDE theorem or Clay target, dropping the
    source-to-Navier-Stokes transfer boundary, or assuming the continuation
    criterion.
- `drkHierarchyControlOfReduction`
  - constructor turning a completed hierarchy-control reduction into
    `DRKHierarchyControl`.
- `expansionExistenceOfHierarchyControl`
  - extraction map from hierarchy control to the exact expansion-existence
    subcertificate.
- `noLowerOrderLeakageOfHierarchyControl`
  - extraction map from hierarchy control to the no-leakage subcertificate.
- `projectionOrderAuditOfHierarchyControl`
  - extraction map from hierarchy control to the projection-order audit.
- `continuationDominanceOfHierarchyControl`
  - extraction map from hierarchy control to the continuation-critical
    dominance subcertificate.

### Generalized-Forces Imports

- `ClosureResponseDirections`
  - directions `q`, `u`, `A`, `Theta`.
- `ClosureResponseHierarchy`
  - response fields `R_a`, `H_ab`, and `T_abc`.
- `ConfigurationHessianLayer`
  - stores `H_qq = D_q D_q T_K`.
- `PhaseRadialMixedFamily`
  - stores `H_ATheta`, `T_qATheta`, `T_uATheta`, `T_AThetaTheta`.
- `closureResponseHierarchyOfGeneralizedForces`
  - adapter from `Drk.GeneralizedForces.ExactClosureResponseHierarchy` to the
    local type-level response hierarchy used by the Navier-Stokes route.
- `closureResponseDirectionsOfGeneralizedForces`
  - adapter selecting `q`, `u`, `A`, and `Theta` from the generalized-forces
    direction enum.
- `GeneralizedForcesClosureResponseAdapter`
  - package tying the local `H_qq` block and mixed phase-radial blocks back to
    `Drk.GeneralizedForces.GeneralizedForcesIntake`, and carrying the upstream
    `ForcesLocalStretchingIdentityTarget`, while still recording that the
    downstream stretching estimate remains to be proved.
- `Drk.GeneralizedForces.ForcesLocalPointwiseFormulaShape`,
  `Drk.GeneralizedForces.forcesLocalPointwiseFormulaShapeOfTarget`
  - source-level formula-shape certificate naming the pointwise slots:
    stretching density, exact mixed-block residual, damping-sign `H_qq`
    penalty, minus-penalty sign convention, divergence flux before
    integration, and the fact that the identity is pointwise before
    integration.
- `ForcesToStretchingCertificate`
  - packages the candidate answer route from mixed generalized-force response
    blocks, the `H_qq` projected inequality, and the forces-local pointwise
    identity target to a stretching certificate with canonical projection,
    eigenframe constraint, before-integration local identity, source-import
    audit, completed-certificate source-extraction audit, exact-data residual
    control, and all-data coverage.
- `ForcesToStretchingCertificateReduction`
  - assembly package connecting the periodic integrated `H_qq` reduction to
    mixed phase-radial generalized-forces blocks and all-data/canonicality
    checks.
- `forcesToStretchingCertificateOfReduction`
  - constructor assembling `ForcesToStretchingCertificate` from the integrated
    `H_qq` reduction and mixed-block reduction data.
- `sourceImportAuditOfForcesToStretchingCertificate`,
  `sourceImportBeforeIntegrationOfForcesToStretchingCertificate`
  - extract the positive generalized-forces source-import audit and the gate
    that this import is verified before the forces-to-stretching certificate
    is used after periodic integration.
- `pointwiseCertificateSourceExtractionAuditOfForcesToStretchingCertificate`,
  `pointwiseCertificateSourceExtractionBeforeIntegrationOfForcesToStretchingCertificate`
  - extract the completed-certificate source-extraction audit and the gate
    that the extracted generalized-forces/FPL source path survives before the
    forces-to-stretching certificate is used after periodic integration.
- `hqqStretchingBoundOfForcesToStretchingCertificate`
  - composition map: a completed forces-to-stretching certificate supplies the
    `HqqStretchingBound` required by the global a priori estimate.

### Hqq-To-Strain Bridge

- `ClosureHessianEigenframeData`
  - closure Hessian, eigenvalues/eigenvectors, core/shell sign-transition
    data.
- `GaussianInclusionHessianData`
  - concrete M16-style model with
    `W(q) = exp(-||q-c||^2/rho^2)` and
    `Hess(W) = W (4 r r^T / rho^4 - 2 I / rho^2)`.
- `radialClosureHessianRadialEigenvalue`
  - general radial closure-response Hessian eigenvalue
    `4 * s * Fpp + 2 * Fp` for `W(q) = F(|q-c|^2)`.
- `radialClosureHessianTangentialEigenvalue`
  - general tangential eigenvalue `2 * Fp`.
- `radialClosureHessian_shell_condition`
  - proved: the radial sign-switch equation is equivalent to
    `2 * s * Fpp + Fp = 0`.
- `RadialClosureHessianEigenSplit`
  - packages the general radial/tangential Hessian eigensplit before any
    Gaussian specialization.
- `RadialClosureShellThreshold`
  - packages the abstract shell threshold for a radial closure weight.
- `gaussian_inclusion_radial_eigenvalue`
  - computes the radial eigenvalue
    `W * (4 |r|^2 / rho^4 - 2 / rho^2)`.
- `gaussian_inclusion_tangential_eigenvalue`
  - computes the tangential eigenvalue `-2 W / rho^2`.
- `gaussian_inclusion_shell_radius`
  - proves the radial eigenvalue changes sign at `|r| = rho / sqrt 2`.
- `gaussianInclusionRadialEigenvalue`
  - implemented as the squared-radius radial eigenvalue
    `W * (4 * rSq / rho^4 - 2 / rho^2)`.
- `gaussianInclusionTangentialEigenvalue`
  - implemented as the tangential eigenvalue `-(2 * W / rho^2)`.
- `gaussianInclusionRadialEigenvalue_is_radialClosureHessian`
  - proved: the Gaussian radial formula is the general radial Hessian
    eigenvalue with `F'(s) = -W/rho^2` and `F''(s) = W/rho^4`.
- `gaussianInclusionTangentialEigenvalue_is_radialClosureHessian`
  - proved: the Gaussian tangential formula is the general tangential
    eigenvalue with `F'(s) = -W/rho^2`.
- `gaussianInclusionRadialEigenvalue_shell_sq`
  - proved: the radial eigenvalue is zero at `rSq = rho^2 / 2`.
- `gaussianInclusionRadialEigenvalue_negative_inside_shell`
  - proved: for `W > 0`, `rho ≠ 0`, and `rSq < rho^2 / 2`, the radial
    eigenvalue is negative.
- `gaussianInclusionRadialEigenvalue_positive_outside_shell`
  - proved: for `W > 0`, `rho ≠ 0`, and `rho^2 / 2 < rSq`, the radial
    eigenvalue is positive.
- `gaussianInclusionTangentialEigenvalue_negative`
  - proved: for `W > 0` and `rho ≠ 0`, the tangential eigenvalue is negative.
- `GaussianCoreShellSignSplit`
  - packages the M16 Gaussian sign split: radial negative inside the shell,
    zero at the shell, radial positive outside the shell, and tangential
    negative.
- `gaussianInclusionCoreShellSignSplit`
  - constructs `GaussianCoreShellSignSplit` from `W > 0` and `rho ≠ 0`.
- `directedGaussianLongitudinalEigenvalue`
  - directed/accelerating representative eigenvalue
    `W * (|grad E|^2 - 2 / rho^2)` along the biased direction.
- `directedGaussianTransverseEigenvalue`
  - directed/accelerating representative transverse eigenvalue
    `-(2 * W / rho^2)`.
- `DirectedGaussianAnisotropicSignSplit`
  - packages the directed Gaussian sign split: longitudinal negative below
    `|grad E|^2 = 2 / rho^2`, zero at the threshold, positive above it, and
    transverse negative.
- `directedGaussianAnisotropicSignSplit`
  - constructs `DirectedGaussianAnisotropicSignSplit` from `W > 0` and
    `rho ≠ 0`.
- `M16HqqPrototypeEvidence`
  - packages the radial core/shell and directed anisotropic Gaussian sign
    splits together, records that the observed layer is the second
    configuration response rendered through primary/secondary eigen-axes
    rather than `R_q`, `H_qTheta`, or `H_ThetaTheta`, records the smooth
    Gaussian representative, radial/tangential eigendirections, and directed
    eigen-axis bias, and keeps the interpretation as closure-density
    curvature/susceptibility rather than a flow field.
- `m16HqqPrototypeEvidence`
  - constructs `M16HqqPrototypeEvidence` from `W > 0`, `rho ≠ 0`, the
    second-response/eigen-axis/source-exclusion propositions, the
    curvature-not-flow proposition, the smooth-representative/eigenframe
    propositions, the directed-bias proposition, and the prototype caveat
    proposition.
- `observedLayerIsSecondConfigurationResponseOfM16Evidence`
  - extracts the statement that the M16 core/shell pattern belongs to the
    second configuration response layer.
- `primarySecondaryEigenAxesRenderedOfM16Evidence`
  - extracts that the observed M16 layer was rendered through primary and
    secondary eigen-axes of the second configuration response tensor.
- `notFirstResponseOrThermodynamicHessianOfM16Evidence`
  - extracts the exclusion of `R_q`, `H_qTheta`, and `H_ThetaTheta` as the
    source of the observed pattern.
- `closureDensityCurvatureNotFlowFieldOfM16Evidence`
  - extracts the interpretation of the `H_qq` pattern as closure-density
    curvature/susceptibility rather than a flow field.
- `smoothGaussianInclusionRepresentativeOfM16Evidence`
  - extracts that the M16 algebra is the smooth Gaussian inclusion
    representative, not a material-boundary computation.
- `radialTangentialEigenDirectionsOfM16Evidence`
  - extracts the radial/tangential eigendirection split underlying the
    core/shell sign change.
- `directedVariantBiasesEigenAxisSwitchOfM16Evidence`
  - extracts that the directed representative biases the eigen-axis switch
    along the prescribed direction.
- `HqqGaussianPrototypeUseAudit`
  - usage-boundary audit for the M16 Gaussian calculation: the radial
    core/shell, radial/tangential, primary/secondary eigen-axis, and directed
    anisotropic sign data may seed the eigenframe target, but do not prove the
    material-boundary theorem, `H_qq`-to-strain bridge, penalty positivity,
    residual control, or Clay-facing standard PDE bridge.
- `hqqGaussianPrototypeUseAuditOfM16Evidence`
  - constructs the prototype-use audit from packaged M16 evidence plus the
    explicit downstream gates still required.
- `derivativeSupportedNotMaterialBoundaryOfM16Evidence`
  - extracts the caveat that the smooth Gaussian inclusion calculation is
    prototype evidence, not a material-boundary theorem.
- `HqqM16SecondConfigurationHessianPrototypeAudit`
  - focused audit for the user-observed M16 layer: the core/shell pattern is
    the second-configuration Hessian/eigen-axis clue, not `R_q`, `H_qTheta`,
    `H_ThetaTheta`, a flow field, or a material boundary.  The Gaussian and
    directed-Gaussian facts may seed only the exact `H_qq` eigenframe target.
- `hqqM16SecondConfigurationHessianPrototypeAuditOfQueue`,
  `m16SecondConfigurationHessianPrototypeGates`,
  `noProxyGatesOfM16SecondConfigurationHessianPrototypeAudit`
  - constructor and extractors tying that M16 Hessian diagnosis to the
    source-differentiability handoff and ordered forces-local queue while
    blocking it from counting as a pointwise certificate, stretching theorem,
    or finite-bound theorem.
- `hqqM16SecondConfigurationHessianOpenAnalyticObligations`
  - open-ledger extractor recording the same no-proxy rule at the completion
    audit layer: the M16 Hessian diagnosis is not the local pointwise
    certificate, projected stretching theorem, or finite-bound theorem.
- `HqqStrainBridgeMap`
  - bridge map from closure Hessian data to symmetric velocity-gradient
    representatives.
- `ProjectedStrainRepresentative`
  - PDE-facing representative for the standard strain channel later
    formalized as `S(u) = (nabla u + nabla u^T)/2` in the periodic
    incompressible projection, with the antisymmetric gradient part excluded
    from the vorticity quadratic form.
- `projectedStrainRepresentativeOfStandardPDE`
  - constructor building the projected strain representative from the standard
    PDE theorem package plus the explicit symmetrized-gradient and
    antisymmetric-part assertions.
- `HqqBridgeLandsInProjectedStrainRepresentative`
  - certificate that the `H_qq` bridge lands in that standard projected
    strain channel rather than in an auxiliary unprojected gradient object.
- `HqqProjectedStrainOutputIdentity`
  - concrete bridge-output target naming the `H_qq` layer and requiring
    `bridge.map hqqLayer = representative.strain`.
- `HqqProjectedStrainOutputReduction`
  - proof checklist for the concrete bridge-output equality: same
    generalized-forces adapter, same M16 second-response layer, standard
    projected strain channel, symmetrization/projection compatibility,
    pressure-residue removal, antisymmetric-gradient removal, and exclusions
    of first-response, thermodynamic-Hessian, flow-field, Gaussian-boundary,
    and auxiliary unprojected-output substitutions.
- `hqqProjectedStrainOutputIdentityOfReduction`
  - constructor assembling `HqqProjectedStrainOutputIdentity` from the output
    reduction while keeping the equality as the theorem-bearing field.
- `hqqProjectedStrainOutputIdentityOfM16Layer`
  - constructor tying that equality target to the M16 second-response layer,
    excluding `R_q`, `H_qTheta`, `H_ThetaTheta`, flow-field substitution, and
    auxiliary unprojected output channels.
- `hqqBridgeLandsInProjectedStrainRepresentativeOfClosedBridge`
  - constructor tying that landing certificate to the closed DRK-to-NS bridge
    and the standard PDE theorem package, while keeping the actual
    bridge-output identification explicit.
- `hqqBridgeLandsInProjectedStrainRepresentativeOfOutputIdentity`
  - promotion constructor turning a proved concrete bridge-output identity
    into the standard projected-strain landing certificate under the closed
    bridge and standard PDE theorem package.
- `HqqStrainAlignmentAudit`
  - PDE-facing audit for the `H_qq` route: identifies the positive strain
    eigenchannels and vorticity alignment channel in the same projected strain
    frame controlled by `H_qq`, with no independent choice of stretching
    eigendirections.
- `VorticityStrainPairing`
  - placeholder for the classical stretching density
    `omega · S(u) omega`.
- `ClosureCurvaturePenalty`
  - nonnegative DRK-side penalty extracted from the `H_qq` eigensplitting.
- `ResidualMinusPenaltyFluxScalarIdentity`,
  `stretching_le_residual_plus_flux_of_nonnegative_penalty`,
  `stretching_le_bound_of_flux_vanishes_and_residual_le`
  - proved scalar sign algebra for the local forces shape: from
    `stretching = residual - penalty + flux` and `0 <= penalty`, Lean derives
    `stretching <= residual + flux`. The integrated corollary adds that if
    the flux vanishes and the residual is bounded by `bound`, then
    `stretching <= bound`. These are only the numerical sign steps; the
    pointwise identity, penalty nonnegativity, flux cancellation, and residual
    bounds remain separate analytic obligations.
- `EnstrophyGrowthScalarIdentity`,
  `enstrophy_growth_le_stretching_of_nonnegative_dissipation`,
  `enstrophy_growth_le_bound_of_stretching_le`,
  `enstrophy_growth_plus_penalty_le_bound_of_retained_stretching`,
  `critical_quantity_le_bound_of_retained_enstrophy_handoff`
  - proved scalar enstrophy handoff: from
    `growth = stretching - dissipation` and `0 <= dissipation`, Lean derives
    `growth <= stretching`, and therefore `growth <= bound` once a stretching
    bound is available.  The retained-penalty lemma adds that if the
    enstrophy stretching scalar is the same scalar in the forces identity, and
    the forces identity has flux cancellation plus residual bound, then
    `growth + penalty <= bound`. The composite closure lemma adds that if the
    selected critical scalar is below `growth + penalty + leftover` and the
    leftover is nonpositive, then the same exact-data bound controls the
    critical scalar. This remains numerical bookkeeping only; the standard
    periodic enstrophy identity, same-stretching identification,
    critical-quantity comparison, and continuation-critical estimate are still
    separate PDE obligations.
- `GlobalRetainedEnstrophyScalarClosureAudit`,
  `globalRetainedEnstrophyScalarClosureAuditOfDecisiveClosure`,
  `retainedEnstrophyScalarClosureGates`,
  `noProxyGatesOfGlobalRetainedEnstrophyScalarClosureAudit`
  - decisive-closure boundary for the retained scalar closure algebra.  It
    packages `critical_quantity_le_bound_of_retained_enstrophy_handoff` at the
    global bottleneck while recording that the critical-quantity comparison,
    same-stretching identification, and finite-bound theorem remain analytic
    obligations.
- `SelectedCriticalRetainedEnstrophyComparisonAudit`,
  `selectedCriticalRetainedEnstrophyComparisonAuditOfInputs`,
  `comparisonGatesOfSelectedCriticalRetainedEnstrophyAudit`,
  `noProxyGatesOfSelectedCriticalRetainedEnstrophyAudit`
  - PDE-facing comparison boundary for the next bottleneck. It requires the
    selected BKM-or-equivalent continuation quantity to be the scalar compared
    to retained enstrophy growth plus the `H_qq` penalty and a leftover term,
    uses the standard periodic enstrophy identity and same forces `H_qq`
    stretching scalar, and keeps the leftover sign and comparison inequality as
    analytic obligations rather than a completed finite-bound theorem.
- `EnstrophyGrowthInstantiationAudit`,
  `noProxyGatesOfEnstrophyGrowthInstantiationAudit`
  - PDE-facing instantiation boundary for the scalar enstrophy handoff. It
    requires the scalar growth, stretching, and dissipation slots to be
    identified with the standard periodic enstrophy derivative, vorticity-strain
    pairing, and viscosity-normalized dissipation, and it records that neither
    the scalar algebra nor the instantiation audit proves the continuation
    bound or global regularity theorem.
- `EnstrophyGrowthAnalyticObligationSet`,
  `enstrophyGrowthInstantiationAuditOfAnalyticObligations`,
  `productionGatesOfEnstrophyGrowthAnalyticObligations`,
  `noProxyGatesOfEnstrophyGrowthAnalyticObligations`
  - theorem-producing boundary for the enstrophy instantiation audit. It names
    the PDE obligations that must identify the standard enstrophy derivative,
    vorticity-strain pairing, viscosity dissipation, dissipation positivity,
    and same continuation quantity before lowering to the audit consumed by the
    global estimate.
- `EnstrophyGrowthProductionBoundaryAudit`,
  `enstrophyGrowthProductionBoundaryAuditOfAnalyticObligations`,
  `productionGatesOfEnstrophyGrowthProductionBoundaryAudit`,
  `noProxyGatesOfEnstrophyGrowthProductionBoundaryAudit`
  - production-boundary wrapper tying the analytic obligations to the
    instantiation audit. The global estimate now consumes this boundary and
    takes the instantiated audit from it, rather than accepting an unrelated
    raw audit.
- `HqqEigenframeProjectionCertificate`
  - subcertificate requiring projected `H_qq` eigendata and the strain
    alignment audit to constrain the strain eigenframe relevant to vortex
    stretching.
- `HqqPenaltyPositivityCertificate`
  - subcertificate requiring the closure-curvature penalty to detect dangerous
    vorticity-strain alignment and remain nonnegative pointwise or after
    integration.
- `HqqExactResidualCertificate`
  - subcertificate requiring residual terms to be inherited from exact closure
    data and controlled by DRK energy, entropy, or dominance data without
    circular use of the stretching bound.
- `HqqEigenframeProjectionReduction`
  - first reduction for the eigenframe gate: records the forces adapter, M16
    prototype evidence, same `H_qq` layer, survival of the core/shell split
    under projection, radial/tangential projection to the strain frame, and
    subordination of positive strain channels and vorticity alignment to
    projected `H_qq`.
- `hqqEigenframeProjectionCertificateOfReduction`
  - constructor showing that a completed eigenframe reduction supplies
    `HqqEigenframeProjectionCertificate`.
- `HqqPenaltyPositivityReduction`
  - second gate reduction: records that the penalty is built from projected
    `H_qq` curvature, the radial/tangential sign split gives the coercive
    channel, dangerous alignment is detected, nonnegativity is pointwise or
    periodic-integrated, and no sign is borrowed from residual terms.
- `hqqPenaltyPositivityCertificateOfReduction`
  - constructor showing that a completed penalty reduction supplies
    `HqqPenaltyPositivityCertificate`.
- `HqqSignedPenaltyOrientationAudit`,
  `hqqSignedPenaltyOrientationAuditOfPointwiseTarget`,
  `signedPenaltyOrientationGatesOfHqqAudit`
  - signed local-orientation audit for the `H_qq` damping penalty: the penalty
    must appear in the signed vorticity-strain pairing with the source-transfer
    minus-penalty convention in the same projected strain eigenframe.  It now
    also records that projection does not flip the radial/tangential sign and
    that the coercive channel is not selected only after projection; it cannot
    be replaced by absolute-value coercivity, eigenvalue relabeling,
    positive-part truncation, adaptive orientation, or weak/integrated sign
    substitutes.
- `HqqExactResidualReduction`
  - third gate reduction: records the residual terms left after penalty
    extraction, their inheritance from exact closure responses, control by
    forces/thermodynamic/hierarchy data, finite-time boundedness, no assumed
    continuation-critical bound, and no uncontrolled source, force, or gradient
    residue.
- `hqqExactResidualCertificateOfReduction`
  - constructor showing that a completed residual reduction supplies
    `HqqExactResidualCertificate`.
- `HqqRouteFailureCertificate`
  - theorem-level failure certificate for the `H_qq` route: records whether
    eigenframe projection, penalty positivity, local mixed-block
    decomposition, exact residual control, or the periodic integrated estimate
    fails as mathematics rather than as a simulation artifact.
- `HqqRouteFailureHandoffAudit`
  - handoff audit for theorem-level `H_qq` failure: the failure is not a Clay
    breakdown theorem by itself and must hand off to another synchronized
    positive mechanism or the official breakdown reduction.
- `ForcesLocalStretchingDecompositionReduction`
  - forces-paper local identity target: before periodic integration, the
    generalized-forces blocks must identify the stretching density as exact
    mixed-block residual minus damping-sign projected `H_qq` penalty plus a
    divergence flux, while excluding `R_q`, `H_qTheta`, and `H_ThetaTheta`
    substitutions and any hidden continuation-critical norm assumption; it
    also records that the consumed local identity target is the one carried by
    the generalized-forces adapter and is formulated in the same response
    hierarchy.
- `localIdentityTargetMatchesAdapterOfForcesReduction`
  - exposes the same-adapter target synchronization check from a forces-local
    reduction.
- `localIdentityTargetUsesSameResponseHierarchyOfForcesReduction`
  - exposes the same-response-hierarchy synchronization check from a
    forces-local reduction.
- `hqqLocalStretchingDecompositionOfForcesReduction`
  - constructor turning the forces-paper local identity reduction into the
    `HqqLocalStretchingDecomposition` consumed by the projected `H_qq`
    inequality.
- `HqqProjectedStretchingInequalityForcesReduction`
  - forces-sourced projected assembly: combines eigenframe, penalty, exact
    residual, and the forces-local decomposition reduction, with synchronization
    checks that the forces-local reduction uses the same bridge, pairing,
    penalty, `H_qq` layer, mixed blocks, adapter target, and signed penalty
    orientation audit.
- `signedPenaltyOrientationAuditOfHqqProjectedReduction`,
  `signedPenaltyOrientationAuditOfHqqProjectedForcesReduction`
  - extract the signed-orientation audit carried by generic and forces-sourced
    projected `H_qq` reductions.
- `PeriodicFluxNoBoundaryProxyAudit`,
  `periodicFluxNoBoundaryProxyAuditOfReduction`,
  `periodicFluxNoBoundaryProxyGates`
  - integrated flux-cancellation no-proxy audit: the divergence flux must
    cancel by smooth periodicity on the selected torus, not by decay at
    infinity, artificial cutoffs, boundary conditions from another domain,
    averaged weak cancellation, or hidden source/pressure/residual terms.
- `hqqPeriodicFluxCancellationOpenAnalyticObligations`
  - open-ledger extractor recording that periodic flux cancellation is not the
    pointwise identity, not a residual bound, and not replaceable by non-torus
    boundary or weak-averaging arguments.
- `ExactDRKResidualFiniteIntervalNoProxyAudit`,
  `exactDRKResidualFiniteIntervalNoProxyAuditOfReduction`,
  `residualFiniteIntervalNoProxyGates`
  - finite residual-bound no-proxy audit: the bounded quantity must be the same
    post-penalty mixed-block residual, bounded by exact DRK data, with
    thermodynamic and hierarchy inputs only bounding rather than redefining it.
    Renamed continuation norms, small-data/symmetry restrictions, posterior
    smoothness, and endpoint-continuation assumptions are excluded.
- `hqqResidualFiniteIntervalOpenAnalyticObligations`
  - open-ledger extractor recording that the residual finite-bound audit is not
    the pointwise identity, not the residual identity, and not a projected
    stretching theorem.
- `hqqProjectedStretchingInequalityReductionOfForcesReduction`
  - converts the forces-sourced projected assembly into the generic
    `HqqProjectedStretchingInequalityReduction`.
- `hqqProjectedStretchingInequalityOfForcesReduction`
  - direct constructor from the forces-sourced projected assembly to the
    projected `H_qq` stretching inequality.
- `HqqFirstAnalyticForcesAssembly`
  - forces-sourced first analytic assembly: uses the forces-sourced projected
    reduction together with periodic flux and finite-interval residual gates
    to enter the generic first analytic route.
- `hqqFirstAnalyticReductionAssemblyOfForcesAssembly`
  - converts the forces-sourced first analytic assembly into the generic
    `HqqFirstAnalyticReductionAssembly`.
- `periodicIntegratedHqqStretchingEstimateReductionOfForcesAssembly`
  - produces the periodic integrated `H_qq` reduction from the forces-sourced
    first analytic assembly.
- `periodicIntegratedHqqStretchingEstimateOfForcesAssembly`
  - produces the periodic integrated `H_qq` stretching estimate from the
    forces-sourced first analytic assembly.
- `ForcesToStretchingCertificateForcesReduction`
  - forces-sourced reduction to the generalized-forces stretching certificate:
    consumes the forces-sourced first analytic assembly and records that the
    resulting stretching certificate uses the generalized-forces local identity
    target and forces-sourced integrated estimate.
- `forcesToStretchingCertificateReductionOfForcesReduction`
  - converts the forces-sourced stretching-certificate reduction into the
    generic `ForcesToStretchingCertificateReduction`.
- `forcesToStretchingCertificateOfForcesReduction`
  - produces the generalized-forces stretching certificate from the
    forces-sourced reduction.
- `hqqStretchingBoundOfFirstAnalyticForcesAssembly`
  - sends the forces-sourced first analytic assembly directly to the
    `HqqStretchingBound` input consumed by the global a priori estimate.
- `ForcesToStretchingClayReadinessAudit`
  - Clay-facing readiness audit for the forces-to-stretching route: requires a
    closed DRK-to-Navier-Stokes bridge, the standard PDE theorem and
    instantiation audit, standard projected-strain landing, same-closed-bridge
    synchronization, no modified equation term, and no substitution of M16
    prototype or local-only evidence for the actual theorem. It now carries
    the projected gate-separation audit and the pointwise-identity-before-global-use
    gate, plus the certificate-source-extraction and retained source scalar
    assembly gates before global use. It also exposes
    `bridgeRealizedClosureConstraintsBeforeGlobalUse`, requiring the
    source-preserving closed bridge's all-data and projected-equation
    realized-closure constraints before the `H_qq` route can be used globally.
- `bridgeRealizedClosureConstraintsBeforeGlobalUseOfForcesReadiness`
  - extracts the forces-readiness gate that the closed bridge still carries
    the realized-closure constraints needed by the `H_qq` route before global
    use.
- `forcesToStretchingClayReadinessAuditOfCertificate`
  - constructor for the readiness audit from a closed bridge, standard PDE
    theorem package, forces-to-stretching certificate, and projected-strain
    landing certificate.
- `HqqProjectedStretchingInequality`
  - minimal bridge certificate: bridge map, classical pairing,
    closure-curvature penalty, local pre-integration decomposition,
    controlled residual, gate-separation audit, and stretching bound.
- `HqqProjectedStretchingGateSeparationAudit`
  - audit separating the damping-sign penalty, exact residual control, and
    flux/divergence bookkeeping: residual control cannot supply the penalty
    sign, flux cancellation is not a pointwise sign proof, and Gaussian
    prototype sign information cannot replace the local theorem.
- `gateSeparationAuditOfHqqProjectedInequality`
  - extracts the gate-separation audit from a completed projected `H_qq`
    stretching inequality.
- `HqqNextAnalyticTarget`
  - immediate proof target after the M16 observation: records that the next
    theorem must use the second configuration Hessian layer `H_qq`, not the
    simpler `R_q`, `H_qTheta`, or `H_ThetaTheta` layers, must keep the
    Gaussian core/shell calculation as prototype evidence only, must account
    for the directed anisotropic variant, and must end either in
    `HqqProjectedStretchingInequality` or in a valid
    `HqqRouteFailureHandoffAudit`.
- `hqqNextAnalyticTargetOfM16AndForcesAdapter`
  - constructor building the next analytic target from the generalized-forces
    closure-response adapter and packaged M16 prototype evidence, with the
    positive projected-stretching and failure-handoff outcomes left explicit.
- `HqqForcesLocalTargetSynchronization`
  - audit that the forces-local decomposition reduction attacks the same
    next analytic target: same forces adapter, same M16 prototype, same
    response hierarchy, same second-response diagnosis, same no-substitution
    exclusions, and no local continuation-critical norm insertion.
- `hqqForcesLocalTargetSynchronizationOfReduction`
  - constructor building the synchronization audit from a named
    `HqqNextAnalyticTarget`, a forces-local reduction, and explicit
    adapter/prototype alignment propositions.
- `ForcesLocalIdentityTargetUseAudit`
  - source-use audit that the local Navier-Stokes decomposition consumes the
    actual `ForcesLocalStretchingIdentityTarget` fields from the
    generalized-forces module: second-configuration `H_qq`, mixed-block
    residual, damping-sign penalty, pre-integration flux, no substitution,
    and no local continuation criterion. It now carries the source
    `ForcesLocalPointwiseFormulaShape` and checks that the pointwise
    formula slots, the minus-`H_qq` penalty sign convention, and the
    pointwise-before-integration status are named upstream. It also carries
    `ForcesLocalPointwiseIdentitySourceTheorem`, separating the actual
    source equality theorem from mere formula-shape bookkeeping, and
    `ForcesLocalPointwiseIdentitySourceProofQueue`, requiring the source
    theorem to order response blocks, slots, residual, penalty, flux, sign
    convention, no periodic cancellation, and no continuation criterion before
    the equality is imported downstream. The source theorem also now carries
    `ForcesLocalPointwiseFourTermEqualityAudit`, so the upstream theorem names
    the same stretching-density, mixed-residual, `H_qq` penalty, and
    divergence-flux slots consumed by the Navier-Stokes term audit.
- `forcesLocalIdentityTargetUseAuditOfReduction`
  - constructor extracting the generalized-forces target-use audit from a
    local decomposition reduction.
- `HqqPrototypeForcesCompatibilityAudit`
  - audit tying the M16 prototype-use boundary to the local forces theorem:
    the Gaussian sign split may seed only the eigenframe target, while the
    local identity, strain bridge, penalty positivity, residual control, and
    Clay-facing standard PDE bridge remain separate gates.
- `hqqPrototypeForcesCompatibilityAuditOfSynchronization`
  - constructor carrying the prototype-use audit into the synchronized
    forces-local target.
- `ForcesLocalStretchingAlgebraChecklist`
  - compact checklist for the pointwise forces-local theorem: stretching
    density identification, mixed phase-radial residual, damping-sign `H_qq`
    penalty, divergence flux, no forbidden substitutions, exact-forces-block
    residual, and no local continuation-critical norm. It now carries
    `ForcesLocalIdentityTargetUseAudit` directly, so downstream projected
    assemblies inherit the upstream generalized-forces target-use gate. It
    also records `sourceFormulaShapeNamesAllPointwiseSlots` and
    `sourceFormulaShapeUsedBeforeProjectedAssembly`, with separate gates for
    the upstream source theorem, source four-term audit, slot-matched source
    scalar assembly audit, source proof queue, source minus-penalty sign
    convention, and pointwise-before-integration status.
- `forcesLocalStretchingAlgebraChecklistOfSynchronizedReduction`
  - constructor extracting that pointwise algebra checklist from a synchronized
    forces-local reduction.
- `ForcesLocalPointwiseIdentityProofTarget.sourceScalarAssemblyAuditBeforePointwiseAssembly`,
  `ForcesLocalPointwiseIdentityProofQueue.sourceScalarAssemblyAuditBeforeProjectionAssembly`
  - carry the slot-matched source scalar assembly audit past the checklist into
    the local pointwise theorem target and ordered queue, so retained-penalty
    scalar algebra cannot be dropped before the projected assembly boundary.
- `ProjectedStrainPairingIdentification`
  - first pointwise subcertificate: identifies the local density as the
    projected vorticity-strain pairing in the same strain frame controlled by
    the `H_qq` bridge, its concrete output identity, and its projected strain
    representative, with same-bridge/same-representative checks and no
    auxiliary unprojected pairing.
- `projectedStrainPairingIdentificationOfChecklist`
  - constructor extracting the projected-pairing gate from the algebra
    checklist, eigenframe reduction, and concrete `H_qq` output identity.
- `MixedBlockResidualIdentification`
  - second pointwise subcertificate: after the damping-sign `H_qq` penalty is
    removed, identifies the residual as exact phase-radial generalized-forces
    blocks with no hidden source, gradient residue, or continuation norm.
- `mixedBlockResidualIdentificationOfChecklist`
  - constructor extracting the mixed-block residual gate from the algebra
    checklist and exact-residual reduction.
- `LocalFluxDivergenceIdentification`
  - third pointwise subcertificate: identifies the flux term as a divergence
    before periodic integration, and records that flux cancellation is not used
    to prove the pointwise penalty sign or hide residual/continuation control.
- `localFluxDivergenceIdentificationOfChecklist`
  - constructor extracting the flux-divergence gate from the local algebra
    checklist.
- `LocalHqqPenaltySignIdentification`
  - fourth pointwise subcertificate: identifies the projected `H_qq`
    closure-curvature term as the local damping-sign penalty, with the sign
    coming from the penalty gate rather than the residual, flux cancellation,
    or Gaussian prototype.
- `localHqqPenaltySignIdentificationOfChecklist`
  - constructor extracting the local penalty-sign gate from the algebra
    checklist, penalty-positivity reduction, and flux-divergence gate.
- `ForcesLocalPointwiseIdentityProofTarget`
  - next theorem target after the pointwise subcertificates: the
    local vorticity-strain pairing must equal the exact mixed-block residual
    minus the projected `H_qq` damping penalty plus a divergence flux, all
    before periodic integration or any continuation argument.
- `ForcesLocalPointwiseIdentityCoherenceAudit`
  - chart/response-hierarchy audit for the pointwise identity: pairing,
    residual, flux, and penalty must use the same checklist, projected strain
    output, local decomposition, post-penalty split, and generalized-forces
    response hierarchy before the equality can feed projected assembly.
- `forcesLocalPointwiseIdentityCoherenceAuditOfTarget`
  - constructor extracting the coherence audit from a pointwise identity
    target.
- `forcesLocalPointwiseIdentityProofTargetOfChecklist`
  - constructor naming that pointwise target from the local algebra checklist,
    projected-pairing gate, mixed-residual gate, flux-divergence gate, local
    penalty-sign gate, and penalty-positivity reduction, while keeping
    bridge/output synchronization and no-substitution gates explicit.
- `projectedPairingOfForcesLocalPointwiseIdentity`,
  `mixedResidualOfForcesLocalPointwiseIdentity`,
  `fluxDivergenceOfForcesLocalPointwiseIdentity`,
  `penaltySignOfForcesLocalPointwiseIdentity`,
  `noSubstitutionOfForcesLocalPointwiseIdentity`,
  `noContinuationNormOfForcesLocalPointwiseIdentity`
  - extraction maps exposing the four pointwise subcertificates and the
    no-substitution/no-local-continuation guards from the pointwise target.
- `ForcesLocalPointwiseIdentityProofQueue`
  - ordered local proof queue for the pointwise identity: projected pairing
    first, mixed residual second, flux divergence third, damping-sign `H_qq`
    penalty fourth, and pointwise equality before projected assembly. It now
    also records `sourceFormulaShapeBeforeProjectionAssembly`, so the
    generalized-forces pointwise formula shape is retained before projected
    assembly, and `sourceMinusPenaltySignBeforeProjectionAssembly`, so the
    source-side residual-minus-penalty-plus-flux sign convention cannot be
    dropped at the projected handoff. It records
    `coherentLocalAssemblyBeforeProjection`, so projected assembly cannot use
    four locally incompatible subcertificates as one identity. It records
    `m16PrototypeOnlySeedsEigenframeTarget`, so the M16
    Gaussian core/shell calculation can seed the eigenframe target but cannot
    replace the local bridge, penalty, residual, or equality proof.
- `forcesLocalPointwiseIdentityProofQueueOfTarget`
  - constructor extracting the ordered local queue from a completed
    `ForcesLocalPointwiseIdentityProofTarget`.
- `pointwiseEqualityBeforeProjectionAssemblyOfForcesQueue`
  - extractor for the gate that the pointwise equality is available before
    projected assembly or periodic integration.
- `sourceFormulaShapeBeforeProjectionAssemblyOfForcesQueue`
  - extractor for the gate that the generalized-forces pointwise formula shape
    is still present before the projected assembly uses the local identity.
- `sourcePointwiseTheoremBeforeProjectionAssemblyOfForcesQueue`,
  `sourcePointwiseProofQueueBeforeProjectionAssemblyOfForcesQueue`
  - extractors for the gates that the upstream generalized-forces source
    theorem and source proof queue are present before projected assembly.
- `sourceMinusPenaltySignBeforeProjectionAssemblyOfForcesQueue`
  - extractor for the gate that the generalized-forces pointwise formula keeps
    the minus-`H_qq` penalty sign convention before projected assembly.
- `coherentLocalAssemblyBeforeProjectionOfForcesQueue`
  - extractor for the gate that the local pairing/residual/flux/penalty
    assembly is coherent before projected use.
- `m16PrototypeBoundaryOfForcesQueue`
  - extractor for the queue-level M16 prototype-use boundary.
- `HqqM16SecondConfigurationHessianPrototypeAudit`
  - queue-level audit that refines the M16 boundary into the specific
    second-configuration Hessian, radial/tangential eigen-axis, directed-bias,
    and no-material-boundary caveats before projected use.
- `HqqLocalStretchingDecomposition`
  - local algebraic target before periodic integration: resolves
    `omega · S omega` into exact mixed phase-radial DRK residual blocks, an
    `H_qq` closure-curvature penalty with damping sign, and a divergence flux;
    it also rules out substituting `R_q` or thermodynamic Hessian layers for
    the second configuration response.
- `HqqProjectedStretchingInequalityReduction`
  - assembly package collecting the eigenframe, penalty, and exact-residual
    reductions plus the local decomposition and remaining checks for the
    projected stretching inequality; it carries the concrete output identity
    and requires the local decomposition to use the same bridge, pairing,
    penalty, `H_qq` layer, output identity, and forces mixed blocks as the
    projected certificate.  It now also carries
    `ForcesLocalPointwiseIdentityProofTarget` and
    `ForcesLocalPointwiseIdentityProofQueue`, and
    `ForcesLocalPointwiseIdentityCertificate`, with same-local-decomposition,
    before-projected-assembly, ordered-queue, and completed-certificate gates,
    so the projected inequality cannot bypass the pointwise identity theorem
    or its local proof order, including the source formula-shape gate and M16
    prototype boundary.  It now also carries matching gates requiring the
    pointwise transfer and completed certificate consumed by projected
    assembly to be the transfer and certificate produced by the
    equality-production audit, and requiring the source-import audit to attach
    to that produced certificate.  It also carries the completed-certificate
    source-extraction audit, requires that audit before projected assembly,
    and records that the projected certificate matches the source-extraction
    audit.
    It also carries
    gate-separation obligations so residual control, flux cancellation, or
    Gaussian prototype signs cannot replace the penalty-positivity proof.
- `ForcesLocalPointwiseIdentityCertificate`
  - completed-certificate boundary for the forces-local equality: it packages
    the target, ordered queue, coherence audit, explicit
    `pointwiseEqualityProved` gate, residual-minus-penalty-plus-flux use,
    before-projection and before-integration order, and no-continuation/no
    prototype/flux/residual/thermodynamic substitution guards.
- `forcesLocalPointwiseIdentityCertificateOfQueue`
  - constructor upgrading an ordered pointwise queue to the certificate layer
    only after an explicit local equality proof gate is supplied.
- `ForcesSourceToNavierStokesPointwiseTransfer`
  - transfer certificate between the generalized-forces four-term equality and
    the Navier-Stokes pointwise equality: it identifies the source stretching
    slot with the projected vorticity-strain pairing, the source residual with
    the mixed-block residual, the source penalty with the projected `H_qq`
    damping penalty, and the source flux with the pre-integration divergence
    flux, while preserving same bridge/output, same local chart/response
    hierarchy, minus-penalty sign, slot-matched scalar assembly, and no
    source/pressure/continuation leakage.
- `ForcesSourceToNavierStokesTransferSlotCertificates`,
  `forcesSourceToNavierStokesTransferSlotCertificatesOfQueue`,
  `forcesSourceToNavierStokesPointwiseTransferOfSlotCertificates`,
  `slotCertificatesOfPointwiseTransfer`
  - slot-by-slot transfer package and constructors.  This is the immediate
    pre-equality proof layer: establish the source left-side, residual,
    penalty, flux, sign-convention, scalar-assembly, same-output, same-chart,
    and no-leakage transfers first, then add the final produced Navier-Stokes
    pointwise equality gate.
- `ForcesSourceToNavierStokesEqualityProductionAudit`,
  `forcesSourceToNavierStokesEqualityProductionAuditOfSlots`
  - final equality-production audit after the slot package.  It records that
    the produced Navier-Stokes equality uses the source four-term equality and
    all slot transfers, preserves the minus-penalty convention, keeps the
    slot-matched scalar assembly available before production, uses the same
    bridge/output/chart, and introduces no extra source, pressure-gradient
    residue, or continuation-critical input.
- `ForcesSourceToNavierStokesEqualityProductionExtractionAudit`,
  `forcesSourceToNavierStokesEqualityProductionExtractionAuditOfEquality`,
  `equalityProductionOfSourceExtractionAudit`,
  `sourceExtractionGatesOfEqualityProductionAudit`
  - wrapper audit tying final equality production back to
    `HqqUpstreamSourceExtractionAudit`. It records that the equality-production
    slot package is the extracted slot package, that source production was
    available before equality production, that slot-matched scalar assembly was
    available before equality production, that source extraction stayed no-proxy,
    and that the produced equality uses this extracted source path.
- `forcesSourceToNavierStokesPointwiseTransferOfEqualityProductionAudit`
  - preferred constructor lowering the equality-production audit into the
    completed source-to-Navier-Stokes pointwise transfer, so the transfer is
    produced from the source equality, all four slot certificates, the
    minus-penalty convention, the slot-matched scalar assembly gate, and the
    no-leakage checks rather than from a bare equality proposition.
- `ForcesSourceToNavierStokesPointwiseTransferNoAveragingAudit`,
  `forcesSourceToNavierStokesPointwiseTransferNoAveragingAuditOfTransfer`,
  `noAveragingGatesOfForcesSourceToNavierStokesPointwiseTransfer`
  - no-averaging guard for the source-to-fluid transfer: the equality must be
    local and pointwise before periodic integration, in the same bridge/output,
    chart, and response hierarchy; periodic flux cancellation, finite residual
    estimates, thermodynamic concentration, and limit-only arguments cannot
    replace the transfer or completed pointwise certificate.
- `sourceEqualityAvailableOfEqualityProductionAudit`,
  `allSlotsUsedOfEqualityProductionAudit`,
  `minusPenaltyConventionOfEqualityProductionAudit`,
  `sameOutputChartOfEqualityProductionAudit`,
  `noLeakageOfEqualityProductionAudit`,
  `navierStokesPointwiseEqualityOfEqualityProductionAudit`
  - equality-production extractors exposing the source-equality, all-slots,
    sign-convention, same-output/chart, no-leakage, and final produced
    equality gates.
- `forcesLocalPointwiseIdentityCertificateOfTransfer`
  - preferred constructor from a completed source-to-Navier-Stokes transfer
    into `ForcesLocalPointwiseIdentityCertificate`.
- `forcesLocalPointwiseIdentityCertificateOfEqualityProductionAudit`,
  `ForcesLocalPointwiseCertificateProductionAudit`,
  `forcesLocalPointwiseCertificateProductionAuditOfEqualityProduction`,
  `certificateOfForcesLocalPointwiseProductionAudit`,
  `productionGatesOfForcesLocalPointwiseCertificateAudit`
  - certificate-production boundary from the equality-production audit to the
    completed local pointwise certificate.  It records that the certificate was
    produced through the source four-term equality, every transferred slot,
    the retained scalar residual-minus-penalty-plus-flux assembly, the
    residual-minus-penalty convention, same output/chart, and no-leakage gates
    before projected or periodic use.
- `ForcesLocalPointwiseCertificateSourceExtractionAudit`,
  `forcesLocalPointwiseCertificateSourceExtractionAuditOfEqualityExtraction`,
  `certificateOfForcesLocalPointwiseSourceExtractionAudit`,
  `sourceExtractionGatesOfForcesLocalPointwiseCertificateAudit`
  - certificate-level source-provenance wrapper for the same production path:
    the completed pointwise certificate is tied to the extracted
    generalized-forces/FPL source path, including the extracted scalar
    retained-penalty assembly, and cannot be produced from an unrelated bare
    equality proposition.
- `sourceLhsPairingIdentificationOfPointwiseTransfer`,
  `sourceResidualIdentificationOfPointwiseTransfer`,
  `sourcePenaltyIdentificationOfPointwiseTransfer`,
  `sourceFluxIdentificationOfPointwiseTransfer`,
  `sourceMinusPenaltySignIdentificationOfPointwiseTransfer`,
  `sameBridgeOutputOfPointwiseTransfer`,
  `noLeakageOfPointwiseTransfer`,
  `navierStokesPointwiseEqualityOfTransfer`
  - transfer-slot extractors exposing, without record-field reaching, the
    five source-to-fluid slot identifications, same bridge/output gate,
    no-leakage gate, and actual Navier-Stokes pointwise equality gate.
- `pointwiseEqualityProvedOfForcesLocalCertificate`,
  `pointwiseIdentityCertificateBeforeProjection`
  - extractors exposing the proved-equality and before-projection gates.
- `ForcesLocalSourceImportCertificateAudit`
  - positive source-import audit from the generalized-forces source theorem
    and proof queue into the completed Navier-Stokes pointwise certificate. It
    records same-target import, source four-term audit preservation,
    same-source-theorem queue order, residual-minus-penalty-plus-flux
    preservation, pre-integration status, and no bypass of the completed
    certificate.
- `forcesLocalSourceImportCertificateAuditOfCertificate`,
  `sourceImportAuditOfForcesLocalCertificate`,
  `sourceImportNoBypassOfForcesLocalCertificate`
  - constructor and extractors exposing that a completed pointwise certificate
    really imports the upstream source theorem/queue through the local target
    and ordered queue rather than using them as proxy completion.
- `pointwiseIdentityTargetOfHqqProjectedReduction`,
  `pointwiseIdentityTargetOfHqqProjectedForcesReduction`
  - reduction-level extractors exposing the forces-local pointwise identity
    target before the projected certificate is manufactured.
- `pointwiseIdentityQueueOfHqqProjectedReduction`,
  `pointwiseIdentityQueueOfHqqProjectedForcesReduction`
  - reduction-level extractors exposing the ordered forces-local pointwise
    proof queue, including its source formula-shape gate, before the projected
    certificate is manufactured.
- `pointwiseTransferOfHqqProjectedReduction`,
  `pointwiseTransferOfHqqProjectedForcesReduction`,
  `pointwiseTransferBeforeProjectedAssemblyOfHqqProjectedReduction`,
  `pointwiseTransferBeforeProjectedAssemblyOfHqqProjectedForcesReduction`
  - reduction-level extractors exposing that the source-to-Navier-Stokes
    transfer, including its produced pointwise equality gate, is present before
    the projected `H_qq` assembly manufactures the projected certificate.
- `pointwiseTransferExtractionAuditOfHqqProjectedReduction`,
  `pointwiseTransferExtractionAuditOfHqqProjectedForcesReduction`,
  `pointwiseTransferSourceExtractionBeforeProjectedAssemblyOfHqqProjectedReduction`,
  `pointwiseTransferSourceExtractionBeforeProjectedAssemblyOfHqqProjectedForcesReduction`,
  `pointwiseTransferMatchesSourceExtractionAuditOfHqqProjectedReduction`,
  `pointwiseTransferMatchesSourceExtractionAuditOfHqqProjectedForcesReduction`
  - projected reductions now carry the transfer-level source-extraction audit
    itself, require its gates before projected assembly, and record that the
    transfer consumed by projected stretching is the transfer produced through
    the extracted generalized-forces/FPL source path.
- `pointwiseTransferMatchesProductionAuditOfHqqProjectedReduction`,
  `pointwiseTransferMatchesProductionAuditOfHqqProjectedForcesReduction`,
  `pointwiseCertificateMatchesProductionAuditOfHqqProjectedReduction`,
  `pointwiseCertificateMatchesProductionAuditOfHqqProjectedForcesReduction`,
  `sourceImportAuditUsesProducedCertificateOfHqqProjectedReduction`,
  `sourceImportAuditUsesProducedCertificateOfHqqProjectedForcesReduction`
  - reduction-level matching gates forcing projected assembly to consume the
    same source-to-Navier-Stokes transfer and completed certificate produced
    by the equality-production/certificate-production audit, with the
    source-import audit attached to that produced certificate rather than to a
    separately supplied bare certificate.
- `pointwiseTransferOfPeriodicIntegratedEstimate`,
  `pointwiseTransferBeforeIntegrationOfPeriodicIntegratedEstimate`,
  `pointwiseTransferExtractionAuditOfPeriodicIntegratedEstimate`,
  `pointwiseTransferSourceExtractionBeforeIntegrationOfPeriodicIntegratedEstimate`,
  `pointwiseTransferOfForcesToStretchingCertificate`,
  `pointwiseTransferBeforeIntegrationOfForcesToStretchingCertificate`,
  `pointwiseTransferExtractionAuditOfForcesToStretchingCertificate`,
  `pointwiseTransferSourceExtractionBeforeIntegrationOfForcesToStretchingCertificate`,
  `pointwiseTransferBeforeGlobalUseOfForcesReadiness`,
  `pointwiseTransferSourceExtractionBeforeGlobalUseOfForcesReadiness`,
  `hqqPointwiseTransferBeforeGlobalUseOfForcesInputAudit`,
  `hqqPointwiseTransferSourceExtractionBeforeGlobalUseOfForcesInputAudit`,
  `hqqPointwiseTransferBeforeGlobalUseOfGlobalRegularityEstimate`,
  `hqqPointwiseTransferSourceExtractionBeforeGlobalUseOfGlobalRegularityEstimate`,
  `hqqPointwiseTransferBeforeGlobalUseOfPositiveRouteReduction`,
  `hqqPointwiseTransferSourceExtractionBeforeGlobalUseOfPositiveRouteReduction`
  - downstream extractors exposing that the same source-to-Navier-Stokes
    transfer remains attached through periodic integration, the
    forces-to-stretching certificate, Clay-facing readiness, the global
    forces-input audit, the Clay-facing global estimate, and the positive-route
    endpoint.  The periodic, forces-certificate, readiness, global-input, and
    positive-route layers now also expose the transfer-level source-extraction
    audit and require its gates before integration/global use.
- `pointwiseIdentityCertificateOfHqqProjectedReduction`,
  `pointwiseIdentityCertificateOfHqqProjectedForcesReduction`
  - reduction-level extractors exposing the completed forces-local pointwise
    identity certificate before the projected certificate is manufactured.
- `ForcesLocalPointwiseEqualityTermAudit`,
  `forcesLocalPointwiseEqualityTermAuditOfTarget`
  - term-by-term audit for the missing local equality: the left-hand side is
    the projected vorticity-strain pairing, while the three right-hand slots
    are the exact mixed-block residual, projected `H_qq` damping penalty, and
    pre-integration divergence flux in the same local chart and response
    hierarchy.
- `termAuditOfForcesLocalPointwiseIdentity`,
  `termAuditOfForcesLocalCertificate`
  - extractors exposing the term-by-term equality audit from the proof target
    and completed certificate.
- `sourceImportAuditOfHqqProjectedReduction`,
  `sourceImportAuditOfHqqProjectedForcesReduction`
  - reduction-level extractors exposing the positive generalized-forces
    source-import audit before the projected certificate is manufactured.
- `sourceImportBeforeProjectedAssemblyOfHqqProjectedReduction`,
  `sourceImportBeforeProjectedAssemblyOfHqqProjectedForcesReduction`
  - reduction-level extractors exposing that the source theorem/queue import
    and no-bypass audit are still present before projected assembly.
- `pointwiseIdentityCertificateOfPeriodicIntegratedEstimate`,
  `pointwiseCertificateBeforeIntegrationOfPeriodicIntegratedEstimate`
  - periodic-estimate extractors exposing the completed pointwise certificate
    and the audit that it was verified before periodic integration.
- `hqqProjectedStretchingInequalityOfReduction`
  - constructor assembling `HqqProjectedStretchingInequality` from the
    projected-stretching reduction.
- `eigenframeProjectionOfHqqProjectedInequality`
  - extraction map to the projected eigenframe subcertificate.
- `outputIdentityOfHqqProjectedInequality`
  - extraction map to the concrete `H_qq` bridge-output identity used by the
    projected stretching inequality.
- `strainAlignmentAuditOfHqqProjectedInequality`
  - extraction map to the PDE-facing strain-alignment audit carried by the
    projected eigenframe subcertificate.
- `penaltyPositivityOfHqqProjectedInequality`
  - extraction map to the penalty-positivity subcertificate.
- `localDecompositionOfHqqProjectedInequality`
  - extraction map to the local pre-integration stretching decomposition.
- `exactResidualOfHqqProjectedInequality`
  - extraction map to the exact-residual subcertificate.
- `PeriodicDivergenceFluxCancellation`
  - named subcertificate for the `H_qq` flux term: it must be a genuine
    periodic divergence whose boundary contribution vanishes on `T^3`.
- `PeriodicDivergenceFluxCancellationReduction`
  - periodic-flux gate reduction: records identification of the projected flux,
    genuine divergence form, standard torus periodicity, vanishing boundary
    contribution, and absence of hidden source/gradient residue.
- `periodicDivergenceFluxCancellationOfReduction`
  - constructor showing that a completed flux reduction supplies
    `PeriodicDivergenceFluxCancellation`.
- `ExactDRKResidualFiniteIntervalControl`
  - named subcertificate for residual terms left after extracting the
    `H_qq` penalty: the bound must use only exact DRK data, be finite on every
    finite time interval, carry residual source separation, and avoid assuming
    the continuation criterion.
- `ExactDRKResidualSourceSeparationAudit`
  - audit that the residual source remains the post-penalty forces mixed-block
    remainder, while thermodynamic and hierarchy inputs only bound it; flux
    cancellation, penalty sign, and the continuation-critical quantity cannot
    be reused as residual source data.
- `PointwiseToFiniteResidualConsistencyAudit`
  - audit that the finite-interval residual bound controls the same
    post-penalty mixed-block residual named in the pointwise forces-local
    identity, using the same forces adapter and projected inequality.
- `ExactDRKResidualFiniteIntervalReduction`
  - finite-interval residual gate reduction: upgrades exact residual
    provenance and source separation to a finite-time bound using exact DRK
    data, thermodynamic and hierarchy input availability, all-data
    compatibility, and no assumed continuation-critical norm.
- `exactDRKResidualFiniteIntervalControlOfReduction`
  - constructor showing that a completed finite-interval residual reduction
    supplies `ExactDRKResidualFiniteIntervalControl`.
- `PeriodicIntegratedHqqStretchingEstimate`
  - periodic Clay-facing version: divergence term integrates to zero on
    `T^3`, the forces-local pointwise identity target and its ordered local
    proof queue, completed certificate, source-import audit, and
    completed-certificate source-extraction audit are carried and verified
    before integration, exact-data residual control holds on
    finite intervals through the two named subcertificates, the
    local-to-integrated order audit is carried, and the integrated stretching
    production is bounded.
- `LocalToIntegratedHqqOrderAudit`
  - audit that the pointwise identity and ordered local queue precede torus
    cancellation and finite-interval residual control, that flux cancellation
    follows an identified divergence, and that residual control does not repair
    a pointwise identity or penalty-extraction gap; it also requires residual
    source separation and pointwise-to-finite residual consistency before
    finite-interval residual bounds are used.
- `PeriodicIntegratedHqqStretchingEstimateReduction`
  - assembly package combining the projected-stretching reduction, periodic
    flux-cancellation reduction, finite-interval residual reduction, and the
    same pointwise identity target, ordered proof queue, and
    completed-certificate source-extraction audit carried by the projected
    reduction.
- `periodicIntegratedHqqStretchingEstimateOfReduction`
  - constructor assembling `PeriodicIntegratedHqqStretchingEstimate` from the
    integrated reduction package.
- `pointwiseIdentityTargetOfPeriodicIntegratedEstimate`,
  `pointwiseIdentityQueueOfPeriodicIntegratedEstimate`,
  `localToIntegratedOrderAuditOfPeriodicIntegratedEstimate`,
  `pointwiseIdentityBeforeIntegrationOfPeriodicIntegratedEstimate`,
  `pointwiseQueueBeforeIntegrationOfPeriodicIntegratedEstimate`,
  `sourceImportAuditOfPeriodicIntegratedEstimate`,
  `sourceImportBeforeIntegrationOfPeriodicIntegratedEstimate`
  - extract the local identity target, ordered local proof queue, order audit,
    source-import audit, and audits that the local objects and source import
    were verified before periodic integration.
- `HqqRouteDecision`
  - bookkeeping object requiring the `H_qq` mechanism to finish in either a
    projected/integrated stretching estimate route or a theorem-level failure
    route with a valid handoff before the manuscript moves to another
    mechanism. It also records that the inactive branch's absence does not
    prove the alternative branch and that an `H_qq` route decision is not Clay
    completion.
- `hqqRouteDecisionOfPeriodicIntegratedEstimate`
  - positive-branch constructor closing the `H_qq` route decision from a
    completed periodic integrated stretching estimate, while requiring explicit
    inactive-failure-branch and no-Clay-completion gates.
- `hqqRouteDecisionOfFirstAnalyticForcesAssembly`
  - positive-branch constructor closing the `H_qq` route decision from the
    forces-sourced first analytic assembly, with the same inactive-failure and
    no-Clay-completion guards.
- `hqqRouteDecisionOfFailureHandoff`
  - negative-branch constructor closing the `H_qq` route decision only from a
    theorem-level route failure paired with the failure-handoff audit, while
    requiring an inactive-positive-branch guard and recording that the handoff
    itself is not Clay completion.
- `HqqFirstAnalyticReduction`
  - first named proof checklist for the `H_qq` theorem: generalized-forces
    provenance, same response hierarchy, eigenframe gate, penalty gate,
    local mixed-block decomposition gate, pointwise identity target gate,
    ordered pointwise proof-queue gate, residual gate, periodic flux gate,
    finite-interval residual gate, and non-circularity before a projected or
    integrated estimate may be claimed.
- `HqqFirstAnalyticReductionAssembly`
  - assembly object saying that once the first analytic checklist accepts the
    eigenframe, penalty, local-decomposition, pointwise target, pointwise
    proof-queue, exact-residual, periodic-flux, and finite-interval residual
    gates, the projected, flux, and residual reductions are enough to
    manufacture the periodic integrated `H_qq` estimate; it also exposes the
    local-decomposition synchronization checks from the projected reduction.
- `periodicIntegratedHqqStretchingEstimateReductionOfFirstAnalyticAssembly`
  - constructor turning a completed first analytic assembly into
    `PeriodicIntegratedHqqStretchingEstimateReduction`.
- `periodicIntegratedHqqStretchingEstimateOfFirstAnalyticAssembly`
  - constructor turning a completed first analytic assembly into the periodic
    integrated `H_qq` stretching estimate itself.
- `hqqStretchingBoundOfFirstAnalyticAssembly`
  - composition map from a completed first analytic assembly to the
    `HqqStretchingBound` package consumed by the global a priori estimate.
- `hqqProjectedInequalityOfPeriodicIntegratedEstimate`
  - projection map from the periodic integrated estimate back to the abstract
    `HqqProjectedStretchingInequality` package.
- `divergenceCancellationOfPeriodicIntegratedEstimate`
  - projection map extracting the periodic flux-cancellation certificate from
    the integrated theorem.
- `residualControlOfPeriodicIntegratedEstimate`
  - projection map extracting the exact finite-interval residual-control
    certificate from the integrated theorem.
- `eigenframeProjectionOfPeriodicIntegratedEstimate`
  - projection map extracting the `H_qq` eigenframe-projection subcertificate
    from the integrated theorem.
- `strainAlignmentAuditOfPeriodicIntegratedEstimate`
  - projection map extracting the PDE-facing strain-alignment audit from the
    integrated theorem.
- `penaltyPositivityOfPeriodicIntegratedEstimate`
  - projection map extracting the `H_qq` penalty-positivity subcertificate from
    the integrated theorem.
- `exactResidualOfPeriodicIntegratedEstimate`
  - projection map extracting the `H_qq` exact-residual subcertificate from the
    integrated theorem.
- `hqqStretchingBoundOfPeriodicIntegratedEstimate`
  - direct map from the periodic integrated theorem target to the
    `HqqStretchingBound` package consumed by the global estimate route.
- `hqqStretchingBoundOfProjectedInequality`
  - converts the minimal projected inequality package into the broader
    `HqqStretchingBound` package used by continuation control.
- `hqq_eigenframe_projects_to_strain_eigenframe`
  - target theorem: projected `H_qq` constrains the strain eigenframe.
- `hqq_stretching_bound`
  - target theorem:
    `∫ omega · S omega <= C(E_DRK, S_DRK) - c ∫ C_qq(omega)`.

### Thermodynamic Control

- `ExactNormalizedFluidDensity`
  - pushforward density on exact closure states induced by the fluid observable.
- `DRKFluidEntropy`
  - exact-normalized entropy `-∫ rho_u log rho_u dmu_*`.
- `DRKFluidFreeEnergy`
  - exact-normalized free energy `E_DRK - beta^{-1} S_DRK`.
- `exact_normalized_fluid_entropy_controls_critical_norm`
  - target theorem connecting thermodynamic monotonicity to continuation
    control.
- `ExactThermodynamicFunctionalInheritance`
  - subcertificate requiring the fluid entropy/free energy to be inherited from
    exact normalized measure and contrast data, with no new coarse-grained
    entropy.
- `ExactThermodynamicMonotonicity`
  - subcertificate transporting admissible exact-evolution monotonicity and
    mass preservation to the fluid-sector observable.
- `ExactThermodynamicConcentrationControl`
  - subcertificate requiring the thermodynamic bound to control the
    concentration channel feeding the continuation-critical quantity on finite
    intervals, without assuming regularity.
- `ExactThermodynamicSameResidualHandoffAudit`,
  `exactThermodynamicSameResidualHandoffAuditOfConsistency`,
  `sameResidualGatesOfExactThermodynamicHandoffAudit`
  - handoff audit tying the thermodynamic concentration input to the same
    post-penalty mixed-block residual named by the forces-local pointwise
    identity and the finite-interval residual consistency audit.  It forbids
    thermodynamics from redefining the residual, replacing the forces
    mixed-block source, borrowing flux or penalty gates, or assuming the
    continuation-critical norm.
- `ExactThermodynamicConcentrationAnalyticObligationSet`
  - theorem-producing boundary for the finite-interval concentration theorem:
    exact functional inheritance, admissible exact-evolution monotonicity,
    coercivity for the fluid concentration channel, selected
    continuation-critical channel control, finite-interval control before
    continuation, closed-bridge/standard-PDE compatibility, and no
    subcritical, averaged, coarse, or across-scales substitution.
- `exactThermodynamicConcentrationControlOfAnalyticObligations`
  - lowers a proved thermodynamic analytic-obligation set to
    `ExactThermodynamicConcentrationControl`; the obligations themselves
    remain the missing analytic theorem.
- `ExactThermodynamicProductionBoundaryAudit`,
  `exactThermodynamicProductionBoundaryAuditOfAnalyticObligations`,
  `productionGatesOfExactThermodynamicBoundaryAudit`,
  `noProxyGatesOfExactThermodynamicProductionBoundaryAudit`
  - production-boundary audit tying the thermodynamic analytic-obligation set
    to the selected thermodynamic-control reduction and ordered proof queue,
    while exposing the exact-functional/monotonicity, finite critical-channel,
    across-scales-only-after-concentration, closed-bridge/standard-PDE, and
    no-proxy gates.
- `ExactThermodynamicConcentrationChannelAudit`
  - proof gate requiring the specific fluid-sector concentration channel and
    continuation-critical quantity to be identified, excluding merely
    subcritical or coarse-grained entropy control.
- `ExactThermodynamicScaleDominance`
  - subcertificate importing the thermodynamics-across-scales dominance
    template without averaging away the exact law; it now carries the
    `Drk.ThermodynamicsAcrossScales.AcrossScalesIntake` source record.
- `ThermodynamicsAcrossScalesDominanceAdapter`
  - provenance adapter tying shell-core and local Gaussian/OU scale logic from
    `Drk.Papers.Thermodynamics.AcrossScales` to the fluid-sector scale
    dominance gate, while keeping concentration control as a separate theorem.
- `ExactThermodynamicChannelSeparationAudit`
  - readiness audit ensuring finite-interval concentration control comes from
    the concentration-control theorem, while exact monotonicity and
    across-scales dominance remain provenance/dominance inputs rather than
    substitutes for that theorem.
- `ExactThermodynamicCriticalChannelCoverageAudit`
  - audit requiring the finite-interval concentration theorem to control the
    same selected continuation-critical channel used by the global estimate,
    with no subcritical, averaged, or auxiliary proxy channel.
- `ExactThermodynamicFiniteIntervalChannelAudit`,
  `exactThermodynamicFiniteIntervalChannelAuditOfReduction`,
  `finiteIntervalChannelGatesOfExactThermodynamicAudit`
  - finite-interval exactness audit requiring the concentration theorem to
    hold on every selected finite interval before continuation, for the same
    exact-normalized control and selected critical channel; it excludes
    endpoint/a-posteriori regularity evidence, subcritical/averaged/coarse
    channels, raw monotonicity, and across-scales dominance as substitutes.
- `ExactThermodynamicFiniteIntervalChannelEndpointAudit`,
  `exactThermodynamicFiniteIntervalChannelEndpointAuditOfPositiveRoute`,
  `thermodynamicFiniteIntervalChannelEndpointGates`,
  `ExactThermodynamicFiniteIntervalChannelCompletionAudit`,
  `exactThermodynamicFiniteIntervalChannelCompletionAuditOfEndpoint`,
  `thermodynamicFiniteIntervalChannelCompletionGates`
  - endpoint and completion wrappers requiring the finite-interval channel
    audit to be the one attached to the selected positive-route thermodynamic
    reduction and its global thermodynamic-control input, while recording that
    this handoff is not the concentration theorem, the decisive finite-bound
    theorem, or a Clay completion.
- `ExactThermodynamicBridgeDownstreamUseAudit`
  - downstream-use audit requiring the thermodynamic concentration channel and
    critical-channel coverage to be consumed only after the closed standard
    bridge, official-data coverage, and no-modified-equation guards are in
    place.
- `exactThermodynamicBridgeDownstreamUseAuditOfClosure`
  - constructor building the thermodynamic downstream-use audit from a closed
    bridge and the two thermodynamic channel audits.
- `DRKPeriodicClayPositiveRouteConstruction.thermodynamicProductionBoundaryAudit`,
  `DRKPeriodicClayPositiveRouteReduction.thermodynamicProductionBoundaryBeforePositiveRoute`,
  `DRKPeriodicClayPositiveRouteReduction.globalReductionUsesThermodynamicProductionBoundary`,
  `thermodynamicProductionBoundaryBeforePositiveRouteOfReduction`,
  `globalReductionUsesThermodynamicProductionBoundaryOfPositiveRouteReduction`
  - carry the thermodynamic production-boundary gates from the
    construction-level positive route into the synchronized endpoint before
    the thermodynamic reduction is consumed downstream; the global estimate
    must consume the thermodynamic control produced by the selected
    thermodynamic reduction and its production boundary, not an unrelated
    thermodynamic-control object.
- `ExactFluidThermodynamicControlCertificate`
  - package combining the thermodynamic subcertificates and concentration
    channel audit for the Navier-Stokes route.
- `ExactFluidThermodynamicControlReduction`
  - assembly target requiring functional inheritance, monotonicity,
    concentration control, concentration-channel audit, and scale dominance to
    refer to the same exact-normalized fluid control, with across-scales source
    provenance, critical-channel coverage, and no averaging replacement of the
    exact law.
- `ExactFluidThermodynamicProofQueue`
  - ordered thermodynamic proof queue: functional inheritance, exact
    monotonicity, finite-interval concentration control, concentration-channel
    audit, across-scales dominance provenance, same-control synchronization,
    non-circularity, no coarse-grained replacement, and feeding the selected
    continuation-critical quantity.
- `exactFluidThermodynamicProofQueueOfReduction`
  - extracts the ordered thermodynamic queue from
    `ExactFluidThermodynamicControlReduction`.
- `exactFluidThermodynamicControlCertificateOfReduction`
  - constructor turning a completed thermodynamic-control reduction into
    `ExactFluidThermodynamicControlCertificate`.
- `ExactThermodynamicClayReadinessAudit`
  - Clay-facing readiness audit for the thermodynamic input, exposing the same
    exact-normalized control, proof queue, concentration-channel audit,
    channel-separation audit, critical-channel coverage audit,
    finite-interval concentration before continuation, selected
    continuation-critical quantity feeding, non-circularity, exact
    across-scales dominance provenance, and no coarse-grained or averaged
    entropy replacement, with channel separation available before global use.
- `exactThermodynamicClayReadinessAuditOfReduction`
  - constructor extracting the thermodynamic readiness audit from
    `ExactFluidThermodynamicControlReduction`.
- `thermodynamicChannelSeparationAuditOfReadiness`,
  `thermodynamicChannelSeparationBeforeGlobalUseOfReadiness`
  - extraction maps for the thermodynamic channel-separation audit and its
    before-global-use gate.
- `thermodynamicCriticalChannelCoverageAuditOfReadiness`,
  `thermodynamicCriticalChannelCoverageBeforeGlobalUseOfReadiness`
  - extraction maps for the selected critical-channel coverage audit and its
    before-global-use gate.
- `functionalInheritanceOfThermodynamicCertificate`,
  `monotonicityOfThermodynamicCertificate`,
  `concentrationControlOfThermodynamicCertificate`,
  `scaleDominanceOfThermodynamicCertificate`
  - extraction maps from the thermodynamic certificate to its proof gates.

### Exact Hierarchy Control

- `ExactFluidRemainder`
  - abstract package for terms beyond the first stable Navier-Stokes
    correction.
- `DominanceHierarchyEstimate`
  - dominance package asserting that the exact remainder stays subordinate and
    controls a continuation-critical norm.
- `DRKHierarchyControl`
  - exact higher-order hierarchy obligation now required by
    `DRKContinuationControl`.
- `DRKGlobalAPrioriEstimate`
  - decisive positive-route estimate package: projected `H_qq` estimate,
    exact thermodynamic control, hierarchy estimate, and a bound for all smooth
    periodic data.
- `drkGlobalAPrioriEstimateOfForcesCertificate`
  - assembly map: a critical quantity, completed forces-to-stretching
    certificate, hierarchy control, thermodynamic control, and all-data bound
    form the `DRKGlobalAPrioriEstimate` package.
- `drkGlobalAPrioriEstimateOfFirstAnalyticForcesAssembly`
  - direct assembly map from the forces-sourced first analytic `H_qq` route to
    the global a priori estimate package.
- `DRKGlobalEstimateForcesInputAudit`
  - global-estimate subcertificate requiring the `H_qq` input to come through
    the forces-sourced first analytic assembly and forbidding a generic or
    unsourced `HqqStretchingBound` substitution.
  - now carries the actual `ForcesToStretchingClayReadinessAudit`, plus
    same-projected-inequality and same-closed-bridge synchronization gates,
    and the `H_qq` bridge-realized-closure constraint handoff before recording
    readiness before global use, `H_qq` gate separation
    before global use, signed penalty orientation before global use,
    pointwise identity before global use, ordered pointwise
    proof queue before global use, completed pointwise certificate before
    global use, completed-certificate source-extraction before global use,
    retained source scalar assembly before global use, source-import audit
    before global use, local-to-integrated order before global use, the M16
    prototype boundary before global use,
    standard-channel landing, no
    modified equation from the forces route,
    and no prototype or local-only evidence substituted for the actual
    projected theorem.
- `drkGlobalEstimateForcesInputAuditOfFirstAnalyticForcesAssembly`
  - constructor for the forces-input audit when the global a priori estimate is
    assembled directly from the forces-sourced first analytic `H_qq` route; it
    uses the assembly's local-decomposition, projected-estimate, periodic
    integrated-bound, residual non-circularity, the readiness audit, and
    explicit Clay-readiness gates as the audit content.
- `hqqSignedPenaltyOrientationBeforeGlobalUseOfForcesInputAudit`,
  `hqqSignedPenaltyOrientationBeforeGlobalUseOfGlobalRegularityEstimate`,
  `hqqSignedPenaltyOrientationBeforeGlobalUseOfPositiveRouteReduction`
  - extract the global-use handoff that the signed `H_qq` penalty-orientation
    audit survives through forces readiness, global forces input, and the
    positive route before the finite-bound argument consumes the stretching
    channel.
- `hqqBridgeRealizedClosureConstraintsBeforeGlobalUseOfGlobalRegularityEstimate`
  - extracts the global-estimate gate that the forces-sourced `H_qq` route
    retains the selected closed bridge's all-data and projected-equation
    realized-closure constraints before global use.
- `DRKGlobalRegularityEstimateCertificate`
  - Clay-facing refinement of the global estimate: continuation-criticality,
    finite bound on every finite interval, exact-input-only proof,
    non-circularity, all-data coverage, constant-provenance audit,
    dependency-order audit, forces-input audit, thermodynamic bridge-handoff
    audit, closed-inequality assembly, decisive closure audit, closure
    same-residual audit, BKM-or-equivalent quantity selection,
    enstrophy-growth production boundary and
    instantiation audit, and standard continuation closure, all through a closed
    `DRKBridgeClosureCertificate`, with the source-preserving closed-bridge
    gates, same post-penalty residual gates, and same-continuation enstrophy
    instantiation gate still present at the global-estimate boundary; it now
    also carries the finite-interval, exact-input, non-circularity,
    all-data/bridge, and dependency-audit same-estimate gates needed to rebuild
    the reduction at the two-branch decision boundary without placeholder
    assumptions.
- `DRKGlobalRegularityEstimateReduction`
  - assembly target requiring the finite-interval, exact-input,
    non-circularity, all-data, dependency-audit, thermodynamic bridge-handoff,
    constant-provenance, forces-input, closure-inequality, decisive-closure,
    closure-same-residual, quantity-selection, and enstrophy production/
    instantiation subcertificates to use the same a priori estimate and to close the selected
    standard continuation criterion through the same closed
    bridge, source-preserving bridge handoff, standard PDE instantiation audit,
    same post-penalty residual, continuation quantity, and PDE-facing
    enstrophy-growth handoff.
- `drkGlobalRegularityEstimateReductionOfPositiveInputs`
  - constructor joining the closed bridge, forces-sourced first analytic
    `H_qq` assembly, thermodynamic reduction, hierarchy reduction, and all
    global-estimate subcertificate constructors into one
    `DRKGlobalRegularityEstimateReduction`, with the analytic closure and
    standard-continuation hypotheses kept explicit, including the named
    `hqqSignedPenaltyOrientationFeedsClosure` closure-stage sign gate; it also
    requires the constant-provenance assertions for the finite-bound constants
    and packages them into the reduction's carried
    `constantProvenanceAudit`, alongside the thermodynamic bridge-handoff audit
    plus the forces-route Clay-readiness audit, the enstrophy-growth
    production-boundary audit, and synchronization assertions before building
    the global input audits.
- `DRKGlobalRegularityEstimateConstruction`
  - construction-level theorem target for the decisive estimate: closed bridge,
    forces-sourced `H_qq`, thermodynamic reduction, hierarchy reduction,
    finite-interval bound, exact-input audit, non-circularity, all-data
    coverage, constant-provenance inputs excluding circular constants,
    dependency-order exclusions, forces-route Clay-readiness audit,
    closure-stage signed `H_qq` orientation, quantity selection, and standard
    continuation closure must all be supplied before the reduction exists.
- `drkGlobalRegularityEstimateReductionOfConstruction`
  - constructor converting the construction-level global estimate theorem into
    `DRKGlobalRegularityEstimateReduction`.
- `drkGlobalRegularityEstimateCertificateOfReduction`
  - constructor turning a completed global-regularity estimate reduction into
    `DRKGlobalRegularityEstimateCertificate`.
- `sameEstimateCoreGatesOfGlobalRegularityEstimate`
  - extractor bundling the certificate-carried finite-interval, finite-interval
    uniformity, exact-input, non-circularity, all-data/bridge, and dependency
    same-estimate gates used when the Clay decision interface reconstructs the
    positive reduction from a completed global estimate certificate.
- `sourcePreservingClosedBridgeUseOfGlobalRegularityEstimate`
  - extractor exposing that the completed global estimate still uses the
    source-preserving closed bridge.
- `forcesInputAuditOfGlobalRegularityEstimate`
  - extractor exposing the forces-sourced `H_qq` input audit from the
    Clay-facing global regularity estimate.
- `hqqPointwiseCertificateBeforeGlobalUseOfForcesInputAudit`,
  `hqqPointwiseCertificateBeforeGlobalUseOfGlobalRegularityEstimate`
  - extractors exposing that the completed forces-local pointwise certificate,
    not merely the target or queue, is available before global use.
- `sourceImportBeforeGlobalUseOfForcesReadiness`,
  `hqqSourceImportBeforeGlobalUseOfForcesInputAudit`,
  `hqqSourceImportBeforeGlobalUseOfGlobalRegularityEstimate`
  - extractors exposing that the generalized-forces source theorem and source
    proof queue are still imported through the completed pointwise certificate
    before Clay-facing global use.
- `DRKPeriodicClayPositiveRouteReduction.globalReductionUsesForcesInputAudit`
  - top-level positive-route gate requiring the global reduction to carry the
    forces-input audit.
- `forcesInputAuditOfPositiveRouteReduction`
  - extractor exposing the positive-route forces-input audit gate.
- `DRKFiniteIntervalGlobalBound`
  - global-estimate subcertificate requiring the DRK bound to be finite on
    every finite time interval.
- `drkFiniteIntervalGlobalBoundOfClosureInequality`
  - constructor deriving the finite-interval global-bound subcertificate from
    the closed critical-quantity inequality, residual finiteness,
    barrier/monotone closure, and absence of uncontrolled positive critical
    terms, while leaving interval-uniformity as an explicit obligation.
- `DRKFiniteIntervalUniformityAudit`,
  `drkFiniteIntervalUniformityAuditOfBound`,
  `intervalUniformityGatesOfDRKFiniteIntervalBound`,
  `finiteIntervalUniformityAuditOfGlobalRegularityEstimate`,
  `finiteIntervalUniformityBeforeContinuationOfGlobalRegularityEstimate`,
  `finiteIntervalUniformityAuditOfPositiveRouteReduction`,
  `positiveCompletionCarriesFiniteIntervalUniformityHandoff`,
  `finiteIntervalUniformityUseOfCompletionConstruction`
  - no-proxy interval-uniformity audit: the bound must apply on arbitrary
    finite intervals before standard continuation, with constants not supplied
    by local-existence subdivision, small-time/small-data restrictions, or
    endpoint continuation assumptions.  The audit is now carried by the global
    estimate certificate/reduction, positive-route synchronization, and final
    completion handoff, while remaining no-proxy evidence rather than the
    finite-bound theorem.
- `DRKExactInputGlobalEstimate`
  - global-estimate subcertificate requiring the proof to use only the closed
    bridge, projected `H_qq`, exact thermodynamics, and exact hierarchy data,
    with no external regularity input; it carries
    `ExactHierarchyNonCircularityAudit` and the
    `usesHierarchyForcesPointwiseTransferBoundary` gate.  Its bridge input is
    now split into closed-equation data, source-preserving realized-closure
    data, standard-PDE instantiation data, and no-modified-equation data, so
    the exact-input and constant provenance stages cannot keep a generic
    closed-bridge proposition after dropping the Fixed Point Law theorem
    anchor, realized-closure constraints, phase observable, canonical
    normalization, projected-equation constraint, no-force/no-source/no-memory
    audit, pressure-gradient residue exclusion, or same-continuation-quantity
    handoff.
- `drkExactInputGlobalEstimateOfPositiveInputs`
  - constructor for the exact-input-only subcertificate from the closed bridge,
    forces-sourced first analytic `H_qq` assembly, thermodynamic reduction,
    and hierarchy reduction, while attaching
    `exactHierarchyNonCircularityAuditOfReduction` and leaving the exclusion of
    external regularity input as an explicit obligation; it also populates
    `usesSourcePreservingBridgeData`, `usesBridgePDEInstantiationData`, and
    `usesBridgeNoModifiedEquationData`.
- `bridgeProvenanceGatesOfExactInputGlobalEstimate`,
  `exactInputBridgeProvenanceOfGlobalRegularityEstimate`,
  `constantProvenanceUsesExactInputBridgeProvenance`
  - extract the exact-input bridge provenance package and the corresponding
    constant-provenance handoff: closed-equation bridge data,
    source-preserving realized-closure data, standard-PDE instantiation data,
    and no-modified-equation data must remain together before the finite-bound
    constants are accepted.
- `DRKGlobalBoundConstantProvenanceAudit`,
  `drkGlobalBoundConstantProvenanceAuditOfExactInput`,
  `constantProvenanceGatesOfGlobalBound`,
  `globalConstantProvenanceOpenAnalyticObligations`
  - no-proxy constant-provenance audit for the finite bound: constants must
    come from official data, viscosity, the chosen finite time, and exact DRK
    inputs, not from the unknown continuation-critical supremum, maximal
    existence or continuation time, compactness/subsequence limits, or
    a-posteriori smoothness radius.
- `DRKGlobalRegularityEstimateReduction.constantProvenanceAudit`,
  `DRKGlobalRegularityEstimateCertificate.constantProvenanceAudit`
  - the constant-provenance audit is now carried by the decisive global
    estimate reduction and the Clay-facing certificate themselves, with
    same-estimate and before-standard-continuation gates, rather than remaining
    only a side audit next to the finite-bound subcertificate.
- `DRKGlobalEstimateNonCircularity`
  - global-estimate subcertificate excluding assumptions of the
    continuation-critical or high-Sobolev bound being proved.
- `drkGlobalEstimateNonCircularityOfEstimate`
  - constructor tying the non-circularity audit to a named global a priori
    estimate while keeping the three non-circularity assertions explicit.
- `DRKGlobalEstimateAllDataCoverage`
  - global-estimate subcertificate requiring all smooth periodic data covered
    by the closed bridge and the bridge Clay-readiness official-data audit,
    with no small-data or symmetry restriction; its
    `coverageUsesSourcePreservingClosedBridge` field records that the
    all-data handoff uses the source-preserving bridge gates, including
    realized-closure constraints for all-data and projected transport.
- `drkGlobalEstimateAllDataCoverageOfBridgeClosure`
  - constructor for all-data coverage from the closed bridge and a named
    global a priori estimate, while carrying the bridge readiness audit and
    leaving the absence of small-data or symmetry restriction as an explicit
    obligation.
- `bridgeReadinessOfGlobalAllDataCoverage`
  - extracts the bridge Clay-readiness audit used by the global all-data
    coverage subcertificate.
- `bridgeReadinessUseOfGlobalAllDataCoverage`
  - extracts the gate that global all-data coverage uses bridge readiness,
    including certificate-level official-data coverage.
- `sourcePreservingBridgeUseOfGlobalAllDataCoverage`
  - extracts the source-preserving closed-bridge gate carried by the global
    all-data coverage subcertificate.
- `DRKGlobalEstimateDependencyAudit`
  - proof-order audit requiring the finite-interval DRK bound to be obtained
    before standard continuation is invoked, using the closed bridge and its
    standard PDE instantiation audit, without using the BKM conclusion or
    smooth continuation as a hypothesis; its
    `usesSourcePreservingClosedBridge` field keeps the source-preserving bridge
    handoff, including both realized-closure gates, in the dependency spine, and
    `usesHierarchyForcesPointwiseTransferBoundary` keeps the hierarchy
    remainder tied to the same source-to-Navier-Stokes transfer boundary as
    the forces-local stretching route.
- `drkGlobalEstimateDependencyAuditOfPositiveInputs`
  - constructor for the dependency-order audit from the closed bridge,
    forces-sourced first analytic `H_qq` assembly, thermodynamic reduction, and
    hierarchy reduction, while leaving the proof-order exclusions as explicit
    obligations.
- `DRKGlobalEstimateThermodynamicBridgeAudit`
  - global-estimate subcertificate requiring thermodynamic concentration and
    selected critical-channel coverage to enter the decisive estimate only
    after the closed bridge, official-data coverage, and no-modified-equation
    bridge gates; it also records that raw entropy/free-energy monotonicity,
    across-scales dominance, and channel-readiness evidence are not the finite
    continuation-critical bound.
- `drkGlobalEstimateThermodynamicBridgeAuditOfPositiveInputs`
  - constructor for the thermodynamic bridge-handoff audit from the same
    closed bridge and thermodynamic reduction used by the decisive estimate.
- `thermodynamicBridgeAuditOfGlobalRegularityEstimate`,
  `thermodynamicBridgeAuditBeforeGlobalUseOfGlobalRegularityEstimate`,
  `thermodynamicFiniteBoundNoProxyGatesOfGlobalBridgeAudit`,
  `thermodynamicFiniteBoundNoProxyGatesOfGlobalRegularityEstimate`
  - extraction maps for the global-estimate thermodynamic bridge-handoff audit
    and its before-global-use / finite-bound no-proxy gates.
- `continuationSelectionRejectsEnstrophyOnlyProxyOfGlobalRegularityEstimate`
  - extraction map recording that the selected continuation quantity remains
    BKM-or-equivalent, and the enstrophy-growth handoff cannot substitute for
    that finite continuation-critical bound.
- `DRKGlobalEstimateClosureInequality`
  - global-estimate subcertificate requiring the projected `H_qq` penalty,
    thermodynamic concentration channel, hierarchy remainder, and residual
    terms to close a Gronwall, barrier, or monotone finite-interval inequality
    for the selected continuation-critical quantity; it also carries
    `hqqSignedPenaltyOrientationFeedsClosure` and
    `usesHierarchyForcesPointwiseTransferBoundary`.
- `constantProvenanceAuditOfGlobalRegularityEstimate`,
  `constantProvenanceBeforeContinuationOfGlobalRegularityEstimate`
  - extraction maps showing that the completed global estimate itself carries
    the constant-provenance audit and its same-estimate / before-standard-
    continuation gates.
- `DRKGlobalClosureAnalyticObligationSet`
  - theorem-producing boundary for the finite-interval closure bottleneck:
    requires the completed `H_qq` pointwise certificate, thermodynamic
    concentration theorem, hierarchy-control theorem, critical-quantity
    inequality, `H_qq` absorption, retained-penalty absorption, signed penalty
    orientation before closure, selected thermodynamic channel, hierarchy
    absorption/subcriticality, finite residual control, final barrier/monotone
    closure, and no readiness-audit substitution.
- `drkGlobalEstimateClosureInequalityOfAnalyticObligations`
  - packaging constructor from `DRKGlobalClosureAnalyticObligationSet` to
    `DRKGlobalEstimateClosureInequality`; it does not prove the finite-bound
    inequality from pillar readiness.
- `signedPenaltyOrientationFeedsClosureInequality`,
  `signedPenaltyOrientationOfDecisiveClosureAudit`,
  `signedPenaltyOrientationOfGlobalRegularityEstimate`
  - extraction maps recording that the signed `H_qq` penalty orientation gates
    feed the finite-bound closure inequality and decisive closure audit, not
    merely the pre-global-readiness handoff.
- `DRKGlobalClosureNoSinglePillarAudit`,
  `drkGlobalClosureNoSinglePillarAuditOfClosure`,
  `noSinglePillarGatesOfGlobalClosureAudit`
  - no-single-pillar audit for the global closure bottleneck: the finite
    continuation-critical inequality must assemble `H_qq`, thermodynamic,
    hierarchy, and residual inputs before barrier closure; no single pillar,
    pair of pillars, readiness audit, or production boundary is accepted as
    the closed global estimate.
- `globalClosureNoSinglePillarOpenAnalyticObligations`
  - open-ledger extractor recording that `H_qq` alone, thermodynamics or
    hierarchy alone, pairwise pillar closure, and the no-single-pillar audit
    itself do not prove the finite bound.
- `DRKGlobalEstimateProductionBoundaryAudit`
  - production-boundary audit joining the finite-bound closure obligations,
    closure inequality, finite-interval bound, decisive closure audit,
    barrier non-circularity audit, same-residual audit, and
    construction-level global estimate reduction.
    It exposes same-input, finite-bound-before-continuation,
    barrier non-circularity before continuation,
    same-residual-before-continuation, same-continuation-quantity, and
    no-proxy gates.
- `drkGlobalEstimateProductionBoundaryAuditOfClosureObligations`,
  `productionGatesOfDRKGlobalEstimateBoundaryAudit`,
  `noProxyGatesOfDRKGlobalEstimateProductionBoundaryAudit`,
  `bridgeRealizedClosureConstraintsFeedGlobalProductionBoundary`
  - constructor and extractors for the global production boundary and its
    no-proxy guards; the production boundary also exposes the closed-bridge
    realized-closure constraints together with the closure-stage
    hierarchy/forces source-closure gate, but this boundary cannot stand in for
    the global regularity proof or final Clay completion.
- `globalEstimateProductionBoundaryBeforePositiveRouteOfReduction`,
  `globalReductionUsesGlobalEstimateProductionBoundaryOfPositiveRouteReduction`,
  `positiveCompletionCarriesGlobalEstimateProductionBoundary`,
  `positiveCompletionUsesGlobalEstimateProductionBoundary`,
  `globalEstimateProductionBoundaryUseOfCompletionConstruction`,
  `globalEstimateProductionBoundaryAntiSpliceUseOfCompletionConstruction`
  - carry the decisive global production-boundary gates through the
    positive-route endpoint and final completion, and preserve that the
    accepted global reduction is the one lowered from the selected global
    construction and boundary, while keeping them separate from the
    finite-bound/global-regularity proof.
- `drkGlobalEstimateClosureInequalityOfPositiveInputs`
  - constructor for the closure-inequality gate from the named positive-route
    inputs: forces-sourced first analytic `H_qq`, thermodynamic reduction, and
    hierarchy reduction. It wires their shared a priori estimate and keeps the
    genuine analytic closure steps as explicit theorem obligations.
- `DRKGlobalEstimateDecisiveClosureAudit`
  - audit for the decisive finite-interval closure step: critical-quantity
    inequality, `H_qq` absorption, thermodynamic critical-channel input,
    hierarchy absorption/subcriticality, finite residual control,
    barrier/monotone closure, no uncontrolled positive critical term, and
    proof order before standard continuation, with
    `closureUsesHierarchyForcesPointwiseTransferBoundary` preserving the
    source-to-fluid hierarchy boundary through the finite-bound step.
- `drkGlobalEstimateDecisiveClosureAuditOfClosure`
  - constructor packaging a closed inequality and its finite-interval bound
    into the decisive closure audit.
- `DRKGlobalBarrierNonCircularityAudit`,
  `drkGlobalBarrierNonCircularityAuditOfClosure`,
  `barrierNonCircularityGatesOfGlobalEstimate`,
  `barrierNonCircularityAuditOfGlobalRegularityEstimate`
  - final barrier-step non-circularity audit: the
    barrier/Gronwall/monotone step must use the closed DRK inequality rather
    than standard continuation, produce the finite bound before continuation,
    and avoid endpoint smoothness, BKM-conclusion, self-assumed-bound, and
    stepwise continuation/restart substitutions.
- `globalBarrierNonCircularityOpenAnalyticObligations`
  - open-ledger extractor recording that the barrier non-circularity audit and
    endpoint/BKM/restart exclusions do not themselves prove the finite bound.
- `DRKGlobalClosureSameResidualAudit`,
  `drkGlobalClosureSameResidualAuditOfClosure`,
  `sameResidualGatesOfGlobalClosureSameResidualAudit`
  - global-closure audit tying the final finite-interval inequality to the
    same post-penalty mixed-block residual named by the forces-local pointwise
    identity and the pointwise-to-finite residual consistency audit. It
    constructs the thermodynamic and hierarchy same-residual handoffs at the
    closure boundary, records that neither pillar may redefine the residual,
    borrow flux/penalty/continuation inputs as residual control, or move after
    standard continuation, and exposes the combined same-residual gate.
- `closureSameResidualAuditOfGlobalRegularityEstimate`,
  `sameResidualClosureOfGlobalRegularityEstimate`
  - extractors exposing the global-closure same-residual audit and its
    no-redefinition gate from the Clay-facing global regularity estimate.
- `DRKContinuationCriticalQuantitySelection`
  - global-estimate subcertificate requiring the DRK estimate to control the
    same BKM-type or equivalent continuation quantity used by the standard PDE
    theorem, with no switch to a weaker subcritical proxy.
- `drkContinuationCriticalQuantitySelectionOfStandardBKMQuantity`
  - constructor for the quantity-selection audit when the global estimate is
    assembled on the standard PDE theorem's own BKM-or-equivalent vorticity
    quantity; the standard continuation implication for the selected bound
    remains explicit.
- `finiteIntervalBoundOfGlobalRegularityEstimate`
  - extraction map to the finite-interval bound subcertificate.
- `exactInputEstimateOfGlobalRegularityEstimate`
  - extraction map to the exact-input subcertificate.
- `nonCircularityOfGlobalRegularityEstimate`
  - extraction map to the non-circularity subcertificate.
- `closureInequalityOfGlobalRegularityEstimate`
  - extraction map to the closed-inequality subcertificate.
- `decisiveClosureAuditOfGlobalRegularityEstimate`
  - extraction map to the decisive closure audit.
- `hierarchyForcesPointwiseTransferBoundaryOfClosureInequality`
  - extracts the gate that the closure inequality keeps the hierarchy
    remainder on the same source-to-Navier-Stokes pointwise transfer boundary
    as the forces-local route.
- `hierarchyForcesSourceRealizedClosureBoundaryOfClosureInequality`
  - extracts the parallel gate that the closure inequality keeps the hierarchy
    remainder on the same source-side realized-closure constraint boundary as
    the forces-local route.
- `hierarchyForcesPointwiseTransferBoundaryOfDecisiveClosureAudit`
  - extracts the decisive-closure gate preserving that same hierarchy/forces
    transfer boundary through the finite-bound audit.
- `hierarchyForcesSourceRealizedClosureBoundaryOfDecisiveClosureAudit`
  - extracts the decisive-closure gate preserving the same hierarchy/forces
    source-side realized-closure boundary through the finite-bound audit.
- `hierarchyForcesPointwiseTransferBoundaryOfGlobalRegularityEstimate`
  - extracts both global-regularity transfer-boundary gates, one from the
    closure inequality and one from the decisive closure audit.
- `hierarchyForcesSourceRealizedClosureBoundaryOfGlobalRegularityEstimate`
  - extracts both global-regularity source-closure gates, one from the closure
    inequality and one from the decisive closure audit.
- `bridgeRealizedClosureConstraintsFeedGlobalClosure`
  - extracts the combined global-closure provenance gate: the forces-sourced
    `H_qq` input still carries the closed bridge's realized-closure
    constraints, while the closure inequality and decisive finite-bound audit
    still carry the hierarchy/forces source-side realized-closure boundary.
- `criticalQuantitySelectionOfGlobalRegularityEstimate`
  - extraction map to the quantity-selection subcertificate.
- `allDataCoverageOfGlobalRegularityEstimate`
  - extraction map to the all-data coverage subcertificate.
- `bridgeClosureOfGlobalRegularityEstimate`
  - extraction map to the closed DRK-to-Navier-Stokes bridge certificate used
    by the global estimate.
- `closedBridgeUseOfGlobalRegularityEstimate`
  - extracts the audit that the global estimate uses the closed bridge rather
    than a raw fluid-sector bridge.
- `bridgePDEInstantiationAuditUseOfGlobalRegularityEstimate`
  - extracts the audit that the global estimate uses the bridge/PDE
    instantiation alignment before standard continuation.
- `sameContinuationQuantityOfGlobalRegularityEstimate`
  - extracts the audit that the global estimate, bridge, and standard PDE
    layer use the same continuation-critical quantity.
- `exactInputBridgeProvenanceOfPositiveRouteReduction`
  - exposes the same exact-input bridge provenance package at the top-level
    positive route, so endpoint assembly cannot retain only the separate
    source-preserving/PDE-instantiation/same-continuation gates while dropping
    the exact-input no-modified-equation bundle.
- `drkContinuationControlOfGlobalRegularityEstimate`
  - assembly map: a completed global regularity estimate certificate plus the
    enstrophy identity supplies the `DRKContinuationControl` package.
- `PeriodicClayBreakdownTarget`
  - official negative-route target: smooth periodic divergence-free data,
    finite breakdown time, standard solution before breakdown, divergence of
    a continuation-critical quantity, and no smooth continuation in the Clay
    class.
- `DRKBreakdownConstructionCertificate`
  - DRK-side breakdown package: a localized exact failure mode must project
    through the same closed DRK-to-Navier-Stokes bridge and standard PDE
    instantiation audit to official periodic Clay breakdown data with no
    hidden nonstandard forcing, and it now carries the classical/no-weak
    substitution audit used by the official negative branch.
- `DRKBreakdownOfficialDataAudit`
  - negative-branch official-data audit: the datum, finite time,
    pre-breakdown solution, and breakdown criterion must all belong to the
    standard periodic Navier-Stokes problem, and a DRK-only failure cannot be
    substituted for PDE breakdown.
- `DRKBreakdownOfficialClassicalNoWeakSubstitutionAudit`,
  `drkBreakdownOfficialClassicalNoWeakSubstitutionAuditOfOfficialData`,
  `classicalNoWeakSubstitutionGatesOfBreakdownAudit`
  - official negative-branch no-substitution audit: weak Leray failure,
    distributional failure, DRK-only mechanism failure, and modified or
    auxiliary equation failure cannot replace the classical periodic
    Navier-Stokes breakdown construction.
- `DRKBreakdownMechanismProjectionAudit`
  - negative-branch mechanism audit: localized `H_qq`, thermodynamic, or
    hierarchy failure must project through the same closed bridge to
    divergence of a standard continuation criterion, not merely to failure of
    the positive DRK proof strategy.
- `DRKBreakdownConstructionReduction`
  - reduction target for the negative route: a DRK failure mode must produce
    smooth periodic divergence-free data, standard pre-breakdown evolution,
    divergence of a standard continuation criterion, official-data and
    classical/no-weak, and mechanism-projection audits, closed-bridge/
    standard-instantiation projection, and no modified equation.
- `DRKBreakdownAnalyticObligationSet`
  - theorem-producing boundary for the negative route: supplies the official
    datum, pre-breakdown standard evolution, continuation-critical divergence
    or no-continuation theorem, closed-bridge projection, standard PDE
    instantiation audit, and explicit no-substitution gates excluding failed
    positive-route evidence, `H_qq` failure handoffs, and decision bookkeeping.
- `drkBreakdownConstructionReductionOfAnalyticObligations`
  - packaging constructor from `DRKBreakdownAnalyticObligationSet` to
    `DRKBreakdownConstructionReduction`; it does not infer official breakdown
    from failure of the positive route.
- `drkBreakdownConstructionCertificateOfReduction`
  - constructor turning a completed breakdown reduction into
    `DRKBreakdownConstructionCertificate`.
- `DRKBreakdownBridgeDownstreamUseAudit`,
  `drkBreakdownBridgeDownstreamUseAuditOfCertificate`,
  `drkBreakdownBridgeDownstreamUseAuditOfReduction`,
  `breakdownBridgeDownstreamUseGates`,
  `breakdownBridgeRealizedClosureConstraintsGate`,
  `breakdownBridgeDownstreamUseNoProxyGate`
  - breakdown-specific closed-bridge downstream-use audit: the official
    negative route may consume the bridge only after the same official-data
    coverage, realized-closure constraints, source-preserving closed-bridge
    gates, and no-modified-equation gates used by the positive route, and this
    downstream-use audit is not a proof of breakdown.
- `DRKBreakdownProductionBoundaryAudit`
  - production-boundary audit joining the official negative-route analytic
    obligations, breakdown reduction, and breakdown certificate while keeping
    the no-proxy rule visible.
- `drkBreakdownProductionBoundaryAuditOfAnalyticObligations`,
  `productionGatesOfDRKBreakdownBoundaryAudit`,
  `noProxyGatesOfDRKBreakdownProductionBoundaryAudit`
  - constructor and extractors for official breakdown data, standard
    pre-breakdown evolution/divergence, closed-bridge/standard-PDE projection,
    classical/no-weak substitution exclusions, failure-substitution
    exclusions, and no-proxy guards.
- `breakdownCompletionCarriesBridgeDownstreamUse`,
  `breakdownCompletionCarriesRealizedClosureConstraints`,
  `breakdownCompletionCarriesProductionBoundary`,
  `breakdownCompletionUsesProductionBoundary`
  - exposes the final-completion gates that closed-bridge downstream-use
    readiness, realized-closure constraints, and the official breakdown
    production boundary, including no-proxy guards, survive into the accepted
    negative branch, and that the branch uses the reduction and certificate
    produced by that selected boundary.
- `bridgeClosureOfBreakdownConstruction`
  - extracts the closed DRK-to-Navier-Stokes bridge used by an official
    breakdown construction.
- `closedBridgeProjectionOfBreakdownConstruction`
  - extracts the closed-bridge projection gate from an official breakdown
    construction.
- `classicalNoWeakSubstitutionAuditOfBreakdownConstruction`,
  `classicalNoWeakSubstitutionGatesOfBreakdownConstruction`
  - extract the classical/no-weak-substitution audit and gates carried by the
    completed official breakdown construction, so the decision interface cannot
    reconstruct a negative branch without weak/distributional, DRK-only, and
    modified-equation exclusions.
- `synchronizationGatesOfBreakdownConstruction`,
  `exactMechanismAndNoModifiedEquationGatesOfBreakdownConstruction`
  - extract the same-target/same-bridge gates and exact mechanism plus
    no-modified-equation gates carried by the completed official breakdown
    construction, replacing the earlier decision-boundary placeholders with
    certificate-carried evidence.
- `standardPDEInstantiationAuditOfBreakdownConstruction`
  - extracts the audit that the breakdown construction uses the same standard
    PDE instantiation audit as the selected Clay problem.
- `DRKPeriodicClayDecision`
  - two-branch bookkeeping object recording that the selected periodic Clay
    problem must be finished either by a global regularity certificate or by
    an official breakdown construction.
- `DRKPeriodicClayDecisionReduction`
  - two-branch reduction requiring either the positive global-regularity
    reduction or the official breakdown reduction, both tied to the same
    bridge and selected periodic problem; the breakdown branch now reuses the
    mechanism projection audit's closed-bridge and standard-instantiation
    gates rather than a placeholder synchronization claim.
- `drkPeriodicClayDecisionOfReduction`
  - constructor turning the two-branch reduction into `DRKPeriodicClayDecision`.
- `breakdownRouteOpenAnalyticObligations`
  - extracts the negative-route open obligations: the official breakdown
    construction is still open, theorem-level `H_qq` failure handoff is not a
    breakdown proof, a failed positive route is not a breakdown proof, and the
    decision reduction cannot prove a missing branch; it now also includes
    weak/distributional, DRK-only mechanism, and modified-equation
    non-substitution guards.
- `breakdownOfficialClassicalNoWeakOpenAnalyticObligations`
  - extracts the open obligations rejecting weak-solution failure, DRK-only
    mechanism failure, and modified-equation failure as substitutes for the
    official classical breakdown route.
- `DRKMinimumPositiveProofQueue`
  - bookkeeping object recording the intended proof order from projected
    `H_qq` geometry/sign/residual control through the global estimate and
    standard continuation. It now carries `HqqNextAnalyticTarget` as the first
    target so the queue remains tied to the M16 second-configuration-response
    clue, while distinguishing local/exploratory `H_qq` work from Clay-facing
    use after the Fixed Point Law bridge production boundary, bridge closure,
    and standard PDE channel landing. It also records
    that the generalized-forces source pointwise theorem, source proof queue,
    local identity target, and ordered pointwise proof queue must precede
    periodic integrated `H_qq` use, that projected
    `H_qq` gate separation, pointwise identity, ordered pointwise queue,
    source-to-Navier-Stokes transfer, completed-certificate production,
    completed-certificate source-extraction, source-import handoff,
    thermodynamic channel separation, thermodynamic selected critical-channel coverage,
    thermodynamic bridge downstream-use readiness, hierarchy readiness, and
    the decisive closure audit must be available before global/continuation
    use, and that these readiness gates cannot substitute for the missing
    analytic proofs.
    This is not a proof object.
- `DRKPeriodicClayPositiveRouteReduction`
  - project-level positive-route proof object tying all named reductions to
    the selected periodic Clay endpoint, including synchronization of the
    target/standard-PDE alignment audit, hierarchy projection-order audit,
    selected continuation quantity, bridge closure, forces-sourced first
    analytic `H_qq` assembly, induced generic `H_qq` standard strain/vorticity
    landing, no modified equation term, global estimate's same closed bridge,
    standard PDE instantiation audit, same continuation-critical quantity, the
    `DRKBridgeClayReadinessAudit` with same-closure,
    standard-PDE/continuation, and before-downstream-use gates, same
    thermodynamic control, the `ExactThermodynamicClayReadinessAudit` with
    same-control, same-critical-quantity, and before-global-use gates, same
    hierarchy control, the
    `ForcesToStretchingClayReadinessAudit` carried by the global forces-input
    audit, readiness same-projected-inequality/same-closed-bridge gates, and
    the `ExactHierarchyClayReadinessAudit` with same-control,
    same-closed-bridge, and before-global-use gates, plus the
    closure-inequality gate with
    the `H_qq`, thermodynamic, and hierarchy pillars; its
    `globalReductionUsesSourcePreservingClosedBridge` field carries the global
    estimate's source-preserving closed-bridge handoff into the final positive
    route, its `hqqPointwiseCertificateSourceExtractionBeforeGlobalUse` and
    `hqqPointwiseCertificateSourceScalarAssemblyBeforeGlobalUse` fields carry
    the completed-certificate source-extraction and retained scalar-assembly
    handoffs into the final positive route, and its enstrophy-growth fields carry both the
    production-boundary audit and the lowered instantiation audit before
    standard continuation.
- `DRKPositiveRoutePillarReadinessAudit`
  - aggregate readiness audit for the four positive-route pillars: bridge,
    forces-sourced `H_qq`, thermodynamic concentration, and exact hierarchy.
    It records that all four readiness objects are available before global
    use, preserve the source-preserving closed bridge and its realized-closure
    constraints through the same positive-route inputs, feed the same closed
    inequality and standard continuation quantity, preserve the enstrophy-growth
    production boundary before continuation, keep the completed `H_qq`
    pointwise certificate tied to its source-extraction path, and do not allow
    partial pillar readiness to stand in for completion.
- `bridgeProductionBoundaryBeforePositiveRouteOfReduction`
  - extracts the positive-route gate that the Fixed Point Law bridge
    production-boundary audit has been no-proxy checked and matched to the
    selected bridge construction before the bridge is consumed downstream.
- `globalReductionUsesBridgeProductionBoundaryOfPositiveRouteReduction`
  - extracts the positive-route gate that the global estimate consumes the
    closed, source-preserving bridge carried through the selected Fixed Point
    Law bridge production boundary and bridge construction, rather than a
    separately supplied closed-bridge object.
- `positiveRoutePillarReadinessAuditOfReduction`
  - extracts the aggregate pillar-readiness audit from a synchronized
    `DRKPeriodicClayPositiveRouteReduction`.
- `drkPeriodicClayPositiveRouteReductionOfGlobalReduction`
  - constructor assembling the top-level positive-route reduction from the
    selected target, enstrophy identity, standard PDE reduction, bridge
    reduction, forces-sourced first analytic `H_qq` assembly, thermodynamic
    reduction, hierarchy reduction, and completed global regularity reduction,
    with the no-target-switching and standard-channel/no-modified-equation
    audits explicit.
- `DRKPeriodicClayPositiveRouteConstruction`
  - construction-level positive-route target consuming the bridge construction,
    bridge production-boundary audit,
    forces-sourced first analytic `H_qq` assembly, thermodynamic reduction,
    hierarchy construction, global regularity estimate construction, and the
    `DRKFirstRouteAudit` before lowering to the synchronized positive-route
    reduction.
- `drkFirstRouteAuditOfPositiveRouteConstruction`,
  `drkFirstRouteAuditBeforePositiveRouteOfConstruction`
  - expose the construction-level audit that the positive route starts from
    DRK exact closure and rejects purely classical, non-DRK, projective, or
    coarse-grained replacement routes.
- `drkPeriodicClayPositiveRouteReductionOfConstruction`
  - constructor converting the construction-level positive route into
    `DRKPeriodicClayPositiveRouteReduction`.
- `positiveCompletionCarriesBridgeProductionBoundary`,
  `positiveCompletionUsesBridgeProductionBoundary`,
  `bridgeProductionBoundaryUseOfCompletionConstruction`,
  `bridgeProductionBoundaryAntiSpliceUseOfCompletionConstruction`
  - expose the final-completion handoff that the bridge production-boundary
    gates survive into the accepted positive branch, and that the global
    estimate still uses the bridge produced by that selected boundary, without
    being counted as a bridge theorem or global regularity proof.
- `clayTargetStandardPDEAuditOfPositiveRouteReduction`
  - extracts the selected-target/standard-PDE alignment audit carried by the
    top-level positive route.
- `standardPDEReductionMatchesClayTargetOfPositiveRouteReduction`
  - extracts the proposition-level gate that the target/PDE alignment audit
    passes inside the positive route.
- `bridgeClayReadinessAuditOfPositiveRouteReduction`
  - extracts the `DRKBridgeClayReadinessAudit` carried by the positive route.
- `bridgeDownstreamUseAuditOfPositiveRouteReduction`
  - extracts the bridge downstream-use audit carried by the positive route.
- `bridgeReadinessSameClosureOfPositiveRouteReduction`
  - extracts the audit that bridge readiness uses the same bridge closure
    supplied by the positive-route bridge reduction.
- `bridgeReadinessStandardPDEAndContinuationOfPositiveRouteReduction`
  - extracts the audit that bridge readiness uses the standard PDE
    theorem/instantiation layer and the same continuation-critical quantity.
- `bridgeReadinessBeforeDownstreamUseOfPositiveRouteReduction`
  - extracts the gate that bridge readiness is available before downstream
    Clay-facing use of the `H_qq`, thermodynamic, hierarchy, global, or
    breakdown inputs.
- `bridgeDownstreamUseBeforeAllPillarsOfPositiveRouteReduction`
  - extracts the gate that bridge downstream-use readiness is available before
    all positive-route analytic pillars.
- `allDataCoverageBridgeReadinessOfPositiveRouteReduction`
  - extracts the top-level positive-route gate that global all-data coverage
    uses the same bridge Clay-readiness object as the bridge reduction.
- `sourcePreservingClosedBridgeUseOfPositiveRouteReduction`
  - extractor exposing that the positive route consumes a global reduction
    whose closed bridge is still source-preserving.
- `enstrophyGrowthProductionBoundaryOfPositiveRouteReduction`
  - extractor exposing that the positive route carries the global estimate's
    enstrophy-growth production-boundary audit through to the endpoint before
    standard continuation is used.
- `enstrophyGrowthInstantiationOfPositiveRouteReduction`
  - extractor exposing that the positive route carries both the lowered
    enstrophy-growth instantiation audit and its before-continuation gate.
- `globalReductionUsesEnstrophyGrowthProductionBoundaryOfPositiveRouteReduction`
  - extractor exposing that the global estimate's enstrophy-growth
    instantiation audit is the one lowered from its production-boundary audit,
    with the same-continuation and before-continuation gates still attached.
- `sameResidualClosureAuditOfPositiveRouteReduction`,
  `sameResidualClosureBeforeContinuationOfPositiveRouteReduction`
  - extract the positive-route gates that the global reduction carries the
    same-residual closure audit, that this audit uses the same positive-route
    `H_qq`, thermodynamic, and hierarchy inputs as the finite-bound closure,
    and that the same-residual check is available before standard
    continuation.
- `hqqAssemblyComesFromForcesAssemblyOfPositiveRouteReduction`
  - extracts the top-level audit that the generic `H_qq` assembly in the
    positive route is definitionally the assembly induced by the forces-sourced
    first analytic assembly, not a detached bookkeeping placeholder.
- `globalForcesAuditUsesSameAssemblyOfPositiveRouteReduction`
  - extracts the top-level audit that the global estimate's forces-input audit
    uses the same forces-sourced `H_qq` assembly carried by the positive route.
- `hqqForcesClayReadinessAuditOfPositiveRouteReduction`
  - extracts the `ForcesToStretchingClayReadinessAudit` carried by the
    positive route.
- `hqqReadinessSameProjectedInequalityOfPositiveRouteReduction`
  - extracts the top-level audit that the readiness certificate uses the same
    projected `H_qq` inequality as the forces-sourced assembly.
- `hqqReadinessSameClosedBridgeOfPositiveRouteReduction`
  - extracts the top-level audit that the readiness certificate uses the same
    closed bridge as the global route.
- `hqqReadinessBridgeRealizedClosureConstraintsOfPositiveRouteReduction`
  - extracts the top-level audit that `H_qq` readiness keeps the selected
    source-preserving bridge's realized-closure constraints before global use.
- `DRKClayOpenAnalyticObligationAudit.hqqBridgeRealizedClosureConstraintHandoffDoesNotProvePointwiseCertificate`,
  `DRKClayOpenAnalyticObligationAudit.hqqBridgeRealizedClosureConstraintHandoffDoesNotProveStretching`,
  `DRKClayOpenAnalyticObligationAudit.hqqBridgeRealizedClosureConstraintHandoffDoesNotProveFiniteBound`,
  `hqqBridgeRealizedClosureConstraintOpenAnalyticObligations`
  - record and extract the no-proxy guard that the `H_qq`
    realized-closure handoff is necessary before global use but is not the
    completed pointwise certificate, projected stretching theorem, or finite
    continuation-critical estimate.
- `hqqGateSeparationBeforeGlobalUseOfPositiveRouteReduction`
  - extracts the top-level audit that projected `H_qq` gate separation is
    available before the forces route enters the global estimate.
- `hqqPointwiseIdentityBeforeGlobalUseOfPositiveRouteReduction`
  - extracts the top-level audit that the forces-local pointwise identity is
    available before the forces route enters the global estimate.
- `hqqPointwiseQueueBeforeGlobalUseOfPositiveRouteReduction`
  - extracts the top-level audit that the ordered forces-local pointwise queue
    is still available before global use.
- `hqqPointwiseCertificateBeforeGlobalUseOfPositiveRouteReduction`
  - extracts the top-level audit that the completed forces-local pointwise
    certificate is still available before global use.
- `hqqSourceImportBeforeGlobalUseOfPositiveRouteReduction`
  - extracts the top-level audit that the generalized-forces source theorem
    and proof queue import survives through the positive-route endpoint before
    global use.
- `hqqSourceProductionBoundaryBeforeGlobalUseOfPositiveRouteReduction`
  - extracts the top-level audit that the generalized-forces source theorem was
    produced from the named source analytic obligations before entering the
    positive-route global estimate.
- `hqqLocalToIntegratedOrderBeforeGlobalUseOfPositiveRouteReduction`
  - extracts the top-level audit that the pointwise-to-integrated order is
    still available before global use.
- `hqqM16PrototypeBoundaryBeforeGlobalUseOfPositiveRouteReduction`
  - extracts the top-level audit that the M16 prototype-use boundary survives
    until global use.
- `hqqForcesLocalIdentityOfPositiveRouteReduction`
  - extracts the top-level audit that the positive route uses the
    generalized-forces local identity target before forming the integrated
    `H_qq` estimate.
- `hqqForcesIntegratedEstimateOfPositiveRouteReduction`
  - extracts the top-level audit that the forces-sourced `H_qq` assembly lands
    in the periodic integrated stretching estimate used by the positive route.
- `sameThermodynamicControlOfPositiveRouteReduction`
  - extracts the top-level audit that the global estimate uses the same
    thermodynamic control supplied by the positive-route thermodynamic
    reduction.
- `globalReductionUsesThermodynamicProductionBoundaryOfPositiveRouteReduction`
  - extracts the top-level anti-splice audit that the global estimate consumes
    the thermodynamic control carried by the selected thermodynamic reduction
    and production boundary.
- `thermodynamicClayReadinessAuditOfPositiveRouteReduction`
  - extracts the `ExactThermodynamicClayReadinessAudit` carried by the
    positive route.
- `thermodynamicBridgeDownstreamUseAuditOfPositiveRouteReduction`
  - extracts the thermodynamic downstream-use audit tying the concentration
    channel to the closed bridge boundary before global use.
- `thermodynamicReadinessSameControlOfPositiveRouteReduction`
  - extracts the audit that the thermodynamic readiness object uses the same
    exact-normalized control as the positive-route thermodynamic reduction.
- `thermodynamicReadinessSameCriticalQuantityOfPositiveRouteReduction`
  - extracts the audit that thermodynamic readiness feeds the same selected
    continuation-critical quantity used by the global route.
- `thermodynamicBridgeDownstreamSameClosedBridgeOfPositiveRouteReduction`
  - extracts the audit that the thermodynamic downstream-use object uses the
    same closed bridge boundary carried by the positive route.
- `thermodynamicReadinessBeforeGlobalUseOfPositiveRouteReduction`
  - extracts the gate that thermodynamic readiness is available before the
    concentration channel is used in the global estimate.
- `thermodynamicChannelSeparationBeforeGlobalUseOfPositiveRouteReduction`
  - extracts the gate that the positive route carries thermodynamic
    channel-separation before the global estimate uses the concentration
    channel.
- `thermodynamicCriticalChannelCoverageBeforeGlobalUseOfPositiveRouteReduction`
  - extracts the gate that the positive route carries selected
    critical-channel coverage before the global estimate uses thermodynamic
    concentration control.
- `thermodynamicBridgeDownstreamUseBeforeGlobalUseOfPositiveRouteReduction`
  - extracts the gate that thermodynamic concentration is used only after the
    bridge downstream-use audit and no-modified-equation guard.
- `sameHierarchyControlOfPositiveRouteReduction`
  - extracts the top-level audit that the global estimate uses the same
    hierarchy control supplied by the positive-route hierarchy reduction.
- `globalReductionUsesHierarchyProductionBoundaryOfPositiveRouteReduction`
  - extracts the top-level gate that the global estimate consumes the
    hierarchy control carried through the exact hierarchy production boundary,
    including the construction-level same-hierarchy synchronization.
- `hierarchyClayReadinessAuditOfPositiveRouteReduction`
  - extracts the `ExactHierarchyClayReadinessAudit` carried by the positive
    route.
- `hierarchyReadinessSameControlOfPositiveRouteReduction`
  - extracts the audit that the hierarchy readiness object uses the same
    hierarchy control as the positive-route hierarchy reduction.
- `fullRemainderCoverageBeforeGlobalUseOfHierarchyClayReadiness`,
  `hierarchyReadinessFullRemainderCoverageOfPositiveRouteReduction`
  - extract the hierarchy-readiness gate that the full represented-remainder
    coverage audit, including no finite/asymptotic/prototype substitution, is
    available before hierarchy control is consumed by the global estimate.
- `hierarchyReadinessSameClosedBridgeOfPositiveRouteReduction`
  - extracts the audit that the hierarchy readiness object is tied to the same
    closed bridge/all-data class as the global route.
- `hierarchyReadinessBridgeRealizedClosureConstraintsOfPositiveRouteReduction`
  - extracts the audit that hierarchy readiness keeps the bridge realized-closure
    constraints attached to the source-preserving closed bridge before the
    global estimate consumes hierarchy control.
- `hierarchyReadinessBeforeGlobalUseOfPositiveRouteReduction`
  - extracts the gate that hierarchy readiness is available before the
    hierarchy input is used in the global estimate.
- `closureInequalityInputsOfPositiveRouteReduction`
  - extracts the top-level audit that the closed global inequality is assembled
    from the same `H_qq`, thermodynamic, and hierarchy inputs carried by the
    positive-route reduction.
- `decisiveClosureAuditOfPositiveRouteReduction`
  - extracts the top-level audit that the global reduction carries the
    decisive finite-interval closure audit.
- `decisiveClosureBeforeContinuationOfPositiveRouteReduction`
  - extracts the gate that the decisive closure audit uses the same
    positive-route inputs and is available before standard continuation.
- `DRKPeriodicClayCompletionReduction`
  - final two-branch completion audit object; partial DRK mechanisms,
    failed-route diagnostics, unsynchronized certificates, or partial pillar
    readiness are not accepted as Clay completion. It now carries a
    branch-independence gate so failure or absence of one branch cannot be used
    as a certificate for the other; it also carries
    `inactiveBranchAbsenceDoesNotCertifyOppositeBranch` and
    `oneSidedCompletionConstructorDoesNotProveMissingBranch` so a one-sided
    constructor cannot be read as proof of the missing branch. It keeps the
    positive branch's source-preserving closed-bridge, exact-input bridge
    provenance, same-residual global-closure, enstrophy-growth production-boundary, exact thermodynamic
    production-boundary, exact hierarchy production-boundary, and completed
    `H_qq` pointwise-certificate/source handoffs visible at completion time.
- `DRKPeriodicClayCompletionConstruction`
  - final construction-level target above the completion audit, with positive
    and breakdown branches.
- `drkPeriodicClayCompletionReductionOfConstruction`
  - lowers the final construction-level branch to
    `DRKPeriodicClayCompletionReduction`, preserving the source-preserving
    closed-bridge, exact-input bridge provenance, hierarchy/forces source-side
    realized-closure boundary, same-residual global-closure, enstrophy-growth
    production-boundary, exact thermodynamic production-boundary, exact
    hierarchy production-boundary, and `H_qq` pointwise-certificate/source
    handoffs through the positive branch.
- `positiveCompletionCarriesExactInputBridgeProvenance`,
  `exactInputBridgeProvenanceUseOfCompletionConstruction`
  - extract the final completion-level gate that the positive branch preserves
    the global estimate's exact-input bridge provenance package after
    construction-level lowering: source-preserving bridge data, standard PDE
    instantiation data, and no-modified-equation data cannot be dropped at the
    completion boundary.
- `positiveCompletionCarriesHierarchyForcesSourceRealizedClosureBoundary`
  `hierarchyForcesSourceClosureUseOfCompletionConstruction`
  - extracts the final completion-level gate that the hierarchy/forces
    source-side realized-closure boundary survives through hierarchy readiness,
    the global closure inequality, and the decisive finite-bound audit, including
    after lowering a construction-level completion branch to the final audit.
- `positiveCompletionCarriesSameResidualClosure`,
  `sameResidualClosureUseOfCompletionConstruction`
  - extract the final completion-level gate that the positive branch preserves
    the global same-residual closure audit after construction-level lowering.
- `positiveCompletionCarriesEnstrophyGrowthProductionBoundary`,
  `positiveCompletionUsesEnstrophyGrowthProductionBoundary`,
  `enstrophyGrowthProductionBoundaryUseOfCompletionConstruction`,
  `enstrophyGrowthProductionBoundaryAntiSpliceUseOfCompletionConstruction`
  - extract the final completion-level gate that the positive branch preserves
    the enstrophy-growth production-boundary audit and lowered instantiation
    gate before standard continuation after construction-level lowering,
    while preserving that the lowered instantiation is the one used globally.
- `positiveCompletionCarriesHierarchyProductionBoundary`,
  `positiveCompletionUsesHierarchyProductionBoundary`,
  `hierarchyProductionBoundaryUseOfCompletionConstruction`,
  `hierarchyProductionBoundaryAntiSpliceUseOfCompletionConstruction`
  - extract the final completion-level gate that the positive branch preserves
    the exact hierarchy production-boundary audit before hierarchy control is
    used in the global estimate, and preserves that the global estimate uses
    the hierarchy control produced by the selected boundary.
- `positiveCompletionCarriesThermodynamicProductionBoundary`,
  `positiveCompletionUsesThermodynamicProductionBoundary`,
  `thermodynamicProductionBoundaryUseOfCompletionConstruction`,
  `thermodynamicProductionBoundaryAntiSpliceUseOfCompletionConstruction`
  - extract the final completion-level gate that the positive branch preserves
    the exact thermodynamic production-boundary audit before concentration
    control is used in the global estimate, and preserves that the global
    estimate uses the control produced by the selected boundary.
- `positiveCompletionCarriesHqqPointwiseCertificateHandoff`,
  `hqqPointwiseCertificateHandoffUseOfCompletionConstruction`,
  `positiveCompletionCarriesHqqPointwiseCertificateSourceExtractionHandoff`,
  `hqqPointwiseCertificateSourceExtractionHandoffUseOfCompletionConstruction`
  - extract the final completion-level gate that the positive branch preserves
    the completed forces-local pointwise certificate, source-to-fluid transfer,
    completed-certificate source-extraction, source-import,
    local-to-integrated order, and M16 prototype-boundary gates after
    construction-level lowering.  The source-extraction handoff is also
    exposed separately so final completion can cite that exact no-detached-
    equality path without unpacking the broader certificate handoff.
- `DRKClayOpenAnalyticObligationAudit.hqqSourceImportAuditDoesNotProvePointwiseCertificate`,
  `DRKClayOpenAnalyticObligationAudit.hqqSourceImportAuditDoesNotProveStretching`
  - open-ledger guards recording that the positive source-import audit is a
    provenance/no-bypass check, not the missing pointwise equality certificate
    or projected stretching theorem.
- `DRKClayOpenAnalyticObligationAudit.hqqPointwiseCertificateSourceExtractionAuditDoesNotProvePointwiseCertificate`,
  `DRKClayOpenAnalyticObligationAudit.hqqPointwiseCertificateSourceExtractionAuditDoesNotProveStretching`,
  `DRKClayOpenAnalyticObligationAudit.hqqPointwiseCertificateSourceExtractionHandoffDoesNotProveClayCompletion`,
  `hqqPointwiseCertificateSourceExtractionOpenAnalyticObligations`
  - open-ledger guards recording that the completed-certificate
    source-extraction audit and its final-completion handoff preserve
    provenance, but do not prove the pointwise equality certificate, the
    projected stretching theorem, or Clay completion.
- `DRKClayOpenAnalyticObligationAudit.hqqPointwiseProofQueueSourceClosureAuditDoesNotProvePointwiseCertificate`,
  `DRKClayOpenAnalyticObligationAudit.hqqPointwiseProofQueueSourceClosureAuditDoesNotProveStretching`,
  `DRKClayOpenAnalyticObligationAudit.hqqPointwiseProofQueueSourceClosureAuditDoesNotProveFiniteBound`,
  `hqqPointwiseProofQueueSourceClosureOpenAnalyticObligations`
  - open-ledger guards recording that ordering the source-side realized-closure
    constraint before the local pointwise proof queue is necessary provenance
    discipline, but not the produced pointwise equality certificate, projected
    stretching theorem, or finite bound.
- `DRKClayOpenAnalyticObligationAudit.hqqPointwiseTransferAuditDoesNotProvePointwiseCertificate`,
  `DRKClayOpenAnalyticObligationAudit.hqqPointwiseTransferAuditDoesNotProveStretching`
  - open-ledger guards recording that the source-to-Navier-Stokes transfer
    audit preserves the equality handoff but is not itself the completed
    pointwise equality certificate or projected stretching theorem.
- `DRKClayOpenAnalyticObligationAudit.hqqSourceFourTermAuditDoesNotProvePointwiseCertificate`,
  `DRKClayOpenAnalyticObligationAudit.hqqSourceFourTermAuditDoesNotProveStretching`
  - open-ledger guards recording that the upstream four-term equality audit
    names the source theorem's slots but is not the completed Navier-Stokes
    pointwise equality certificate or stretching theorem.
- `DRKClayOpenAnalyticObligationAudit.hqqTermwiseEqualityAuditDoesNotProvePointwiseCertificate`,
  `DRKClayOpenAnalyticObligationAudit.hqqTermwiseEqualityAuditDoesNotProveStretching`
  - open-ledger guards recording that the term-by-term equality audit names the
    slots of the missing local equality but does not prove that equality or the
    projected stretching estimate.
- `drkPeriodicClayCompletionReductionOfPositiveRoute`
  - constructor closing the final completion audit through a fully synchronized
    positive-route reduction, with the breakdown branch unused in that
    construction and the no-partial-certificate guard inherited.
- `drkPeriodicClayCompletionReductionOfBreakdownRoute`
  - constructor closing the final completion audit through an official
    breakdown reduction, with the positive branch unused and with closed-bridge
    projection, standard PDE instantiation, official data, and no-failed-proof
    substitution gates required.
- `clayTargetOfCompletionPositiveReduction`
  - reads a completion audit closed by a positive-route reduction as the
    selected periodic Clay target.
- `positiveCompletionCarriesOfficialTargetStandardPDEAudit`
  - extracts the final positive-branch gate that the selected Clay target and
    standard PDE reduction remain the same official periodic problem through
    completion, including the no-target-switching guard.
- `officialTargetStandardPDEAuditUseOfCompletionConstruction`
  - extracts the same official selected-target/standard-PDE gate after
    lowering a construction-level completion branch.
- `positiveCompletionCarriesStandardPDEAndBridgeSynchronization`
  - extracts the final positive-branch standard-PDE and bridge synchronization
    gate.
- `positiveCompletionCarriesGlobalEstimateSynchronization`
  - extracts the final positive-branch global-estimate synchronization gate.
- `positiveCompletionCarriesSourcePreservingClosedBridge`
  - extracts the final positive-branch source-preserving closed-bridge handoff
    inherited through the global estimate.
- `sourcePreservingClosedBridgeUseOfCompletionConstruction`
  - extracts the same source-preserving closed-bridge handoff after lowering a
    construction-level completion branch to the final audit.
- `positiveCompletionCarriesPillarReadiness`
  - extracts the final aggregate bridge, `H_qq`, thermodynamic, and hierarchy
    readiness gate for the positive branch.
- `completionCarriesBranchIndependence`
  - extracts the final audit that the positive and breakdown branches are
    certified independently.
- `completionInactiveBranchAbsenceDoesNotCertifyOppositeBranch`,
  `completionOneSidedConstructorDoesNotProveMissingBranch`
  - extract the final no-proxy gates that an unused positive or breakdown
    branch is not evidence for the opposite branch and that the selected
    one-sided constructor does not prove the branch it did not construct.
- `breakdownCompletionCarriesClosedBridgeAndPDEInstantiation`
  - extracts the final breakdown-branch closed-bridge and standard-PDE
    instantiation gate.
- `DRKClayOpenAnalyticObligationAudit`
  - Lean-level open-obligation audit mirroring the completion checklist.  It
    records the selected target and the still-open bridge construction,
    forces-sourced `H_qq` assembly, thermodynamic reduction, hierarchy
    construction, global regularity construction, positive-route construction,
    official breakdown construction, and final completion construction. It
    exposes `finalCompletionStillOpen` together with the other major theorem
    blockers, so the final completion target cannot disappear behind the
    lower-level route audits. It
    also records that the bridge proof queue, typed fixed-point theorem
    anchor, fixed-point-law synchronization audit, official-data audit,
    exact-equation no-leakage audit, bridge initial-condition compatibility
    audit, bridge
    readiness audit, and bridge downstream-use audit do not prove the bridge
    closure theorem, that time-shift, mollified, reinitialized, weak-trace,
    limit-initial-condition, or auxiliary-initial-data handoffs do not prove
    exact initial-condition compatibility, that the source formula-shape audit and local coherence
    audit do not prove the forces-local pointwise identity, that the source
    pointwise theorem target and source proof queue do not prove the completed
    Navier-Stokes pointwise certificate, that the source-to-fluid transfer
    slot package, equality-production audit, and transfer audit do not prove
    the completed pointwise certificate, that the source pointwise theorem
    target and source proof queue do not prove the stretching estimate, that
    the transfer slot package, equality-production audit, and transfer audit
    do not prove the stretching estimate, that
    the ordered `H_qq` pointwise queue audit does not prove the
    stretching estimate, that the
    completed pointwise-certificate readiness gate does not prove the
    stretching estimate, that the M16
    prototype-boundary audit does not prove the stretching estimate, that the
    thermodynamic functional-inheritance, monotonicity, scale-dominance,
    channel, channel-separation, critical-channel coverage, proof-queue,
    readiness, and bridge downstream-use audits do not prove concentration
    control, and that raw entropy/free-energy monotonicity, across-scales
    dominance, and same-residual/readiness handoffs do not prove the finite
    continuation-critical bound, that hierarchy source, forces-synchronization, represented-data,
    proof-queue, readiness, non-circularity, and bridge downstream-use audits
    do not prove hierarchy control, and that the global
    thermodynamic bridge audit does not prove the finite global bound. It also
    records that the standard PDE reference package, local theory, and
    continuation criterion do not prove global regularity unless the DRK route
    supplies a finite continuation-critical bound. It also records that a
    green Lean build, rebuilt manuscript PDF, and completion checklist verify
    artifacts and interfaces but do not prove any missing analytic theorem or
    certify Clay completion. It also records that the completion-level
    source-preserving closed-bridge handoff preserves the Fixed Point Law
    source, realized-closure constraints, phase observable, and canonical
    normalization, but does not prove the bridge theorem, finite-bound theorem,
    or Clay completion. It also records that the completion-level
    exact-input bridge-provenance handoff preserves source-preserving bridge,
    standard PDE instantiation, and no-modified-equation data, but does not
    prove the finite-bound theorem or certify Clay completion. It also records that the source-priority map
    identifies the intended upstream sources but does not prove bridge
    closure, the forces-local `H_qq` pointwise identity, thermodynamic
    concentration control, or global regularity. It also records that the
    generalized-forces source analytic obligation package does not by itself
    prove the source pointwise theorem, the completed Navier-Stokes pointwise
    certificate, or the stretching estimate. It also
    records that bridge, thermodynamic, hierarchy, global-estimate, enstrophy,
    breakdown, and final-completion anti-splice handoffs prevent object
    substitution but do not prove the corresponding analytic theorem bodies or
    Clay completion. It also
    records that an `H_qq` failure handoff, failed positive route, or
    two-branch decision reduction does not prove the missing official
    breakdown branch.
- `positiveRouteOpenAnalyticObligations`
  - extracts the conjunction of the current positive-route analytic gaps:
    bridge closure, projected `H_qq` stretching, ordered `H_qq` pointwise
    queue proof, thermodynamic concentration, hierarchy control, and the
    decisive global estimate, including the guards that bridge proof-queue,
    fixed-point theorem anchor, fixed-point-law synchronization, official-data,
    exact-equation no-leakage, bridge initial-condition compatibility,
    bridge-readiness, bridge downstream-use, source formula-shape,
    local-coherence, source-analytic-obligation, source-production,
    pointwise-queue, M16-boundary, thermodynamic
    inheritance/monotonicity/scale/channel/proof-queue/readiness/bridge,
    hierarchy source/forces-synchronization/represented-data/proof-queue,
    hierarchy readiness/non-circularity/downstream-use, standard-PDE
    local/continuation, source-priority, and Lean/PDF/checklist no-proxy
    audits are not analytic substitutes.
- `openAuditRejectsProxyCompletion`
  - extracts the guard that conditional endpoint maps and readiness audits are
    not completion evidence, now including bridge proof-queue/FPL-anchor/FPL-
    synchronization/official-data, no-leakage, and initial-condition
    compatibility no-proxy guards, standard-PDE local/continuation no-proxy
    guards, `H_qq` source-formula/local-coherence/pointwise/M16-boundary,
    source-production,
    thermodynamic inheritance/monotonicity/scale/channel/proof-queue/readiness
    guards, thermodynamic bridge-audit, and hierarchy
    source/forces-synchronization/represented-data/proof-queue/readiness
    guards, source-priority and source-analytic-obligation no-proxy guards,
    the anti-splice handoff no-proof guards,
    Lean/PDF/checklist verification no-proxy guards, and failed-route or
    missing-branch breakdown substitutions.
- `antiSpliceHandoffOpenAnalyticObligations`
  - extracts the dedicated open-obligation guard saying that the bridge,
    thermodynamic, hierarchy, global-estimate, enstrophy, breakdown, and final
    completion anti-splice handoffs are object-identity protections, not proofs
    of closure, concentration, dominance, finite boundedness, the PDE enstrophy
    identity, official breakdown, or Clay completion.
- `completionExactInputBridgeProvenanceOpenAnalyticObligations`
  - extracts the dedicated open-obligation guard saying that the
    completion-level exact-input bridge-provenance handoff prevents a
    source-preserving/standard-PDE/no-modified-equation provenance drop, but is
    not itself the finite-bound theorem or Clay completion.
- `completionHierarchyForcesSourceClosureOpenAnalyticObligations`
  - extracts the dedicated open-obligation guard saying that the
    completion-level hierarchy/forces source-closure handoff prevents dropping
    the FPL realized-closure constraint attached to the forces source route,
    but is not hierarchy control, the finite-bound theorem, or Clay completion.
- `hqqProducedEqualitySourceClosureCompletionOpenAnalyticObligations`
  - extracts the dedicated open-obligation guard saying that the
    completion-level produced-equality source-closure handoff preserves
    provenance through the production-boundary completion wrapper, but is not
    the pointwise certificate, projected stretching theorem, finite-bound
    theorem, or Clay completion.
- `completionSourcePreservingBridgeOpenAnalyticObligations`
  - extracts the dedicated open-obligation guard saying that the
    completion-level source-preserving closed-bridge handoff prevents dropping
    the FPL source, realized-closure constraints, phase observable, and
    canonical normalization, but is not itself the bridge theorem, finite-bound
    theorem, or Clay completion.
- `clayGoalMajorOpenAnalyticObligations`
  - extracts the compact objective-level blocker list: bridge closure,
    projected `H_qq` stretching, thermodynamic concentration, hierarchy
    control, decisive global estimate, official breakdown, and final
    completion are still open theorem bodies.
- `DRKClayBranchAlternativeOpenAudit`,
  `drkClayBranchAlternativeOpenAuditOfOpenObligations`,
  `positiveBranchOpenOfClayBranchAlternativeAudit`,
  `breakdownBranchOpenOfClayBranchAlternativeAudit`,
  `noCompletedBranchYetOfClayBranchAlternativeAudit`
  - branch-aware blocker audit for the Clay fork.  It separates the positive
    finite-bound route from the official breakdown route and records the
    current fact that neither branch is complete, without making a future
    completed positive branch depend on also proving breakdown or a future
    official breakdown depend on also proving global regularity.
- `DRKClayGoalCompletionAudit`,
  `drkClayGoalCompletionAuditOfOpenObligations`
  - goal-facing prompt-to-artifact checklist built from the open-obligation
    ledger.  It records the selected official target, the standard PDE
    theorem-reduction predicate, upstream DRK source integration, verification
    artifact checks, the no-proxy status of those checks, the current
    no-completed-branch gate, and each still-open objective deliverable.  Its
    no-proxy bundle now also carries the produced-equality source-closure
    completion handoff, so that final provenance guard cannot be mistaken for
    the pointwise certificate, finite bound, or Clay completion.
- `clayGoalCompletionAuditOpenDeliverables`,
  `clayGoalCompletionAuditRejectsProxyCompletion`
  - extractors exposing the open bridge, `H_qq`, thermodynamic, hierarchy,
    global-estimate, breakdown, and final-completion deliverables from the
    goal checklist, and the guard that verification artifacts plus the
    checklist do not certify completion while those theorem bodies remain
    open.
- `DRKPromptToArtifactClayChecklist`,
  `drkPromptToArtifactClayChecklistOfGoalAudit`
  - stricter prompt-to-artifact checklist layered on the goal audit.  It maps
    the user's explicit requested deliverables--official target, standard PDE
    theorem, upstream DRK imports, bridge, `H_qq`, thermodynamic input,
    hierarchy, decisive global estimate, official breakdown alternative, and
    manuscript/Lean verification--to inspected artifact gates.
- `promptToArtifactChecklistMappingGates`,
  `promptToArtifactChecklistOpenBlockers`
  - extract the artifact mapping and the unresolved-requirements gate; checked
    artifacts remain evidence only, not completion, while either Clay branch is
    still analytically open.

## Verification Gates

Before claiming Clay-level progress, require:

- a theorem or explicit hypothesis package for realization of arbitrary smooth
  periodic divergence-free data;
- a theorem or explicit hypothesis package for the first-correction projection
  to the standard PDE;
- a proved `HqqStrainBridgeMap` estimate or a documented failure of the
  `H_qq` route;
- a continuation-critical norm bound, not merely energy dissipation;
- a successful `lake build` once Lean files are introduced.

Current first build gate:

```text
lake build Drk.Papers.NavierStokesDominantBalance.Basic
```

Status: passed after adding the initial interface module.

Current strengthened build gate:

```text
lake build Drk.Papers.NavierStokesDominantBalance.Basic
```

Status: passed after adding the M16 Gaussian `H_qq` eigenvalue algebra.

Latest build gate:

```text
lake build Drk.Papers.NavierStokesDominantBalance.Basic
```

Status: passed after adding the projected `H_qq` stretching-inequality
interface and the exact hierarchy-control interface.
