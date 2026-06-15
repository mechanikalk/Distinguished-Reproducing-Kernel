# Sectoral Response Calculus To Stretching Certificate

Purpose: isolate the theorem that would turn *A Sectoral Response Calculus for Exact Closure* from
response-hierarchy vocabulary into an actual Navier-Stokes regularity
mechanism.

## Starting Point

The standard PDE obstruction is the enstrophy stretching term

```tex
\int_{\mathbb T^3} \omega \cdot S(u)\omega\,dx,
```

where `S(u) = (nabla u + nabla u^T)/2`.

The sectoral response calculus paper points to the pre-projection closure-response
hierarchy

```tex
R_a = D_a T_K,
H_ab = D_b D_a T_K,
T_abc = D_c D_b D_a T_K,
```

for the resolved directions

```tex
q, u, A, Theta.
```

The M16 clue says the visually nontrivial core/shell response was specifically
the second configuration Hessian

```tex
H_qq = D_q D_q T_K,
```

not `R_q`, `H_qTheta`, or `H_ThetaTheta`.

## Candidate Certificate

A forces-to-stretching certificate should have five parts.

1. **Projection map.** Construct a chart-level map from the exact response
   hierarchy to the strain representative:

   ```tex
   Pi_strain : {H_qq, H_uTheta, H_ATheta, T_uATheta, T_AThetaTheta} -> S_rep.
   ```

2. **Eigenframe compatibility.** Prove that the positive eigendirections of
   `S(u)` cannot be chosen independently of the projected `H_qq` eigenframe.
   This is where the M16 core/shell split must become a theorem rather than an
   analogy.

3. **Penalty extraction.** Define a nonnegative closure-curvature penalty

   ```tex
   C_qq(omega) >= 0
   ```

   that detects the forbidden alignment of vorticity with the stretching
   eigendirections.

4. **Mixed-block residual.** Show that the phase-radial and transport-radial
   mixed blocks account for the part of the stretching density not absorbed by
   `C_qq`:

   ```tex
   omega · S(u) omega
   =
   R_DRK(omega, H_qq, H_uTheta, H_ATheta, T_uATheta, T_AThetaTheta)
   - C_qq(omega)
   + div J.
   ```

5. **Exact control.** Bound the residual `R_DRK` using only exact DRK data:
   normalized contrast, exact entropy/free energy, and dominance-hierarchy
   quantities. No external PDE regularity estimate may be inserted here.

The projected inequality also carries
`HqqProjectedStretchingGateSeparationAudit`.  This keeps the proof gates
disjoint: the damping sign must be certified by the penalty-positivity
subcertificate, residual control may not supply that sign, periodic flux
cancellation may not be used as a pointwise sign proof, and the M16 Gaussian
core/shell sign calculation may only seed the eigenframe target rather than
replace the local theorem.
The signed-orientation bottleneck is now explicit as
`HqqSignedPenaltyOrientationAudit`.  The `H_qq` penalty must enter the local
vorticity-strain identity with the source-transfer minus-penalty convention
and the signed radial/tangential eigensplitting in the same projected strain
frame as the vorticity-strain pairing.  The audit now also requires that
projection does not flip the radial/tangential sign and that the coercive
channel is not selected only after projection.  Absolute values, relabeling the
eigenvalues after seeing the sign, truncating the stretching channel to a
positive part, choosing the orientation after seeing the vorticity, or using a
weak/integrated sign surrogate do not prove the projected stretching theorem.
The generic and forces-sourced projected reductions carry this audit through
`signedPenaltyOrientationAudit`, and the open ledger records the no-proxy rule
through `hqqSignedPenaltyOrientationOpenAnalyticObligations`.
The scalar sign algebra behind this separation is now formalized by
`ResidualMinusPenaltyFluxScalarIdentity`.  Besides the upper-bound lemma
`stretching_le_residual_plus_flux_of_nonnegative_penalty`, Lean now proves the
retained-penalty absorption form
`stretching_plus_penalty_le_residual_plus_flux`.  Thus, once the actual local
identity, penalty positivity, flux cancellation, and residual estimate are
proved, the algebraic step that moves the nonnegative `H_qq` penalty to the
left is already available.  The integrated scalar corollary
`stretching_plus_penalty_le_bound_of_flux_vanishes_and_residual_le` packages
the exact closure shape needed downstream: after flux cancellation and an
exact residual bound, stretching plus the retained `H_qq` penalty is bounded
by the same residual bound.
The companion audit `HqqRetainedPenaltyAbsorptionAudit` is constructed by
`hqqRetainedPenaltyAbsorptionAuditOfPeriodicIntegratedEstimate`.  It records
that this scalar absorption step is fed by the periodic integrated estimate's
divergence cancellation, exact finite-interval residual control,
local-to-integrated order audit, and projected gate-separation audit, and that
no continuation criterion is being used at the absorption stage.

The Clay-facing readiness object carries this audit through
`ForcesToStretchingClayReadinessAudit.projectedGateSeparationAudit` and
`gateSeparationBeforeGlobalUse`.  It now also carries the signed-orientation
audit itself through `signedPenaltyOrientationBeforeGlobalUse`, so the global
route cannot preserve only generic gate separation while dropping the
same-eigenframe/no-sign-flip/no-post-selection orientation guard.  The global
forces-input audit then records the same handoffs as
`hqqGateSeparationBeforeGlobalUse` and
`hqqSignedPenaltyOrientationBeforeGlobalUse`, and the positive route exposes
them through `hqqGateSeparationBeforeGlobalUseOfPositiveRouteReduction` and
`hqqSignedPenaltyOrientationBeforeGlobalUseOfPositiveRouteReduction`.
The same handoff now carries the ordered pointwise proof queue: the
forces-to-stretching certificate records `pointwiseQueueBeforeIntegration`,
the Clay-readiness audit records `pointwiseQueueBeforeGlobalUse`, the global
forces-input audit records `hqqPointwiseQueueBeforeGlobalUse`, and the
positive route exposes this through
`hqqPointwiseQueueBeforeGlobalUseOfPositiveRouteReduction`.  Thus the global
estimate cannot cite the forces route after losing the order of projected
pairing, mixed residual, flux divergence, damping-sign penalty, and pointwise
equality.  The queue also keeps
`coherentLocalAssemblyBeforeProjection`, so the handoff still knows those four
local subcertificates were assembled in one checklist, projected output,
local decomposition, post-penalty split, and response hierarchy.  The queue
also keeps
`sourceFormulaShapeBeforeProjectionAssembly`, so the handoff still knows the
identity was sourced from the generalized-forces pointwise formula shape rather
than from a post-integration or thermodynamic proxy.  It also keeps
`sourceMinusPenaltySignBeforeProjectionAssembly`, so the global handoff retains
the pointwise residual-minus-penalty-plus-flux convention instead of only a
nameless `H_qq` slot.
The completion ledger now also records the boundary on this evidence:
the source formula-shape audit and the local coherence audit do not prove the
forces-local pointwise identity.  They identify slots, sign convention,
same-chart assembly, and no-substitution conditions; the equality is only
counted after the `ForcesLocalPointwiseIdentityCertificate` carries
`pointwiseEqualityProved`.
That certificate now also carries `ForcesLocalPointwiseEqualityTermAudit`,
which keeps the missing equality termwise: projected vorticity-strain pairing
equals exact mixed-block residual minus projected `H_qq` damping penalty plus
pre-integration divergence flux, with no extra source, pressure-gradient, or
continuation-critical term.
Likewise, the upstream source pointwise theorem target, its source-side
`ForcesLocalPointwiseFourTermEqualityAudit`, and source proof queue
do not replace the completed Navier-Stokes pointwise certificate; they remain
source-side inputs that must pass through the local target, queue, and
certificate boundary before the stretching route may use them.
The positive version of this handoff is
`ForcesLocalSourceImportCertificateAudit`, constructed by
`forcesLocalSourceImportCertificateAuditOfCertificate`: it records that the
source theorem matches the certificate target, the source four-term audit is
preserved through the certificate target, the source proof queue matches that
theorem, the residual-minus-penalty-plus-flux convention and pre-integration
status are preserved, and the source layer does not bypass the completed
`ForcesLocalPointwiseIdentityCertificate`.
The handoff is sharpened by `ForcesSourceToNavierStokesPointwiseTransfer` and
`forcesLocalPointwiseIdentityCertificateOfTransfer`, which make the actual
source-to-fluid equality transfer the boundary before the completed pointwise
certificate may feed the stretching route.
That transfer now has its own no-averaging guard:
`ForcesSourceToNavierStokesPointwiseTransferNoAveragingAudit`, built by
`forcesSourceToNavierStokesPointwiseTransferNoAveragingAuditOfTransfer`.  It
requires the transfer to be pointwise before periodic integration in the same
bridge, projected output, local chart, and response hierarchy.  It explicitly
blocks periodic flux cancellation, finite residual control, thermodynamic
concentration, and limit or weak-convergence arguments from substituting for
the source-to-fluid pointwise equality.  The extractor
`hqqPointwiseTransferNoAveragingOpenAnalyticObligations` adds the corresponding
open-ledger rule: this audit is necessary ordering evidence, not the completed
pointwise certificate or projected stretching theorem.
The projected reductions preserve this positive source-import boundary through
`sourceImportAuditOfHqqProjectedReduction`,
`sourceImportAuditOfHqqProjectedForcesReduction`,
`sourceImportBeforeProjectedAssemblyOfHqqProjectedReduction`, and
`sourceImportBeforeProjectedAssemblyOfHqqProjectedForcesReduction`, so the
source theorem/queue cannot disappear between the completed pointwise
certificate and projected `H_qq` assembly.
They now also carry `pointwiseTransferOfHqqProjectedReduction`,
`pointwiseTransferOfHqqProjectedForcesReduction`, and the corresponding
before-projected-assembly gates, so the projected `H_qq` inequality cannot
consume the completed certificate without preserving the source-to-fluid
transfer theorem.
The projected reductions also require the consumed transfer and completed
certificate to match the objects produced by the
equality-production/certificate-production audit, and require the source-import
audit to attach to that produced certificate.  This prevents projected
stretching from mixing a source-production path with an unrelated bare local
certificate.
The completed certificate now has a source-extraction wrapper as well:
`ForcesLocalPointwiseCertificateSourceExtractionAudit`, constructed by
`forcesLocalPointwiseCertificateSourceExtractionAuditOfEqualityExtraction`.
It joins `HqqUpstreamSourceExtractionAudit` to the certificate-production
audit, exposes
`sourceExtractionGatesOfForcesLocalPointwiseCertificateAudit`, and records
that no detached equality proposition may replace the extracted
generalized-forces/FPL source path before the certificate feeds projected
`H_qq` stretching.
That source-extraction wrapper is now preserved after the local stage:
the projected generic and forces reductions carry the same audit and matching
gates, the periodic integrated estimate verifies it before integration, the
`ForcesToStretchingCertificate` exposes it before integration, and the
Clay-readiness/global forces-input audits require it before global use.  The
Clay-facing global regularity estimate and the positive-route reduction now
expose the same before-global-use gate, so the handoff survives to the route
endpoint rather than stopping at the input audit.  This keeps the completed
pointwise certificate tied to the extracted forces/FPL source path all the way
to the global estimate interface and positive-branch synchronization.
The retained source scalar assembly has its own global-use gate in the same
path:
`pointwiseCertificateSourceScalarAssemblyBeforeGlobalUseOfForcesReadiness`,
`hqqPointwiseCertificateSourceScalarAssemblyBeforeGlobalUseOfForcesInputAudit`,
`hqqPointwiseCertificateSourceScalarAssemblyBeforeGlobalUseOfGlobalRegularityEstimate`,
and
`hqqPointwiseCertificateSourceScalarAssemblyBeforeGlobalUseOfPositiveRouteReduction`.
Thus the source residual-minus-penalty-plus-flux scalar assembly remains tied
to the completed certificate through Clay-facing use, rather than being
available only at the local production boundary.
That transfer now survives beyond the projected stage as well:
`PeriodicIntegratedHqqStretchingEstimate`,
`ForcesToStretchingCertificate`, `ForcesToStretchingClayReadinessAudit`,
`DRKGlobalEstimateForcesInputAudit`, and the positive-route reduction all
carry before-integration or before-global-use transfer gates.  The exposed
extractors are `pointwiseTransferOfPeriodicIntegratedEstimate`,
`pointwiseTransferBeforeIntegrationOfPeriodicIntegratedEstimate`,
`pointwiseTransferOfForcesToStretchingCertificate`,
`pointwiseTransferBeforeIntegrationOfForcesToStretchingCertificate`,
`pointwiseTransferBeforeGlobalUseOfForcesReadiness`,
`hqqPointwiseTransferBeforeGlobalUseOfForcesInputAudit`, and
`hqqPointwiseTransferBeforeGlobalUseOfPositiveRouteReduction`.
The same audit is now carried by the periodic integrated estimate, the
forces-to-stretching certificate, the Clay-readiness audit, and the global
forces-input audit through
`sourceImportAuditOfPeriodicIntegratedEstimate`,
`sourceImportBeforeIntegrationOfPeriodicIntegratedEstimate`,
`sourceImportAuditOfForcesToStretchingCertificate`,
`sourceImportBeforeIntegrationOfForcesToStretchingCertificate`,
`sourceImportBeforeGlobalUseOfForcesReadiness`, and
`hqqSourceImportBeforeGlobalUseOfForcesInputAudit`.  This keeps the
generalized-forces source theorem and source proof queue attached to the
completed pointwise certificate all the way to Clay-facing global use.
The source differentiability handoff now follows the same path through
`ForcesToStretchingCertificate.sourceDifferentiabilityBeforeIntegration`,
`ForcesToStretchingClayReadinessAudit.sourceDifferentiabilityBeforeGlobalUse`,
`DRKGlobalEstimateForcesInputAudit.hqqSourceDifferentiabilityBeforeGlobalUse`,
and the positive-route endpoint.  Thus the global `H_qq` route cannot retain
only a completed pointwise certificate while dropping the source-side fact that
`H_qq` is the genuine second configuration Hessian.
The local-to-integrated handoff is now represented by
`LocalToIntegratedHqqOrderAudit`.  It is carried by the integrated estimate and
the forces-to-stretching certificate, then reappears as
`ForcesToStretchingClayReadinessAudit.localToIntegratedOrderBeforeGlobalUse`,
`DRKGlobalEstimateForcesInputAudit.hqqLocalToIntegratedOrderBeforeGlobalUse`,
and `hqqLocalToIntegratedOrderBeforeGlobalUseOfPositiveRouteReduction`.  This
prevents periodic cancellation or finite-interval residual control from being
used as a substitute for the pointwise equality, the ordered local queue, or
the damping-sign penalty extraction.
The residual part of that handoff is also source-separated by
`ExactDRKResidualSourceSeparationAudit`: the residual must remain the
post-penalty forces mixed-block remainder, while thermodynamic and hierarchy
inputs only bound it.  Flux cancellation, the penalty-sign argument, and the
continuation-critical quantity are not residual-source inputs.
`PointwiseToFiniteResidualConsistencyAudit` then ties that separated residual
to the same `MixedBlockResidualIdentification` used in the local pointwise
identity, so the downstream finite-interval bound cannot silently switch to a
different residual.
The same handoff now also exposes
`hqqM16PrototypeBoundaryBeforeGlobalUse` and
`hqqM16PrototypeBoundaryBeforeGlobalUseOfPositiveRouteReduction`, so the M16
core/shell Hessian calculation remains eigenframe-seeding evidence only at
the global boundary.
The integrated flux gate now has its own no-boundary-proxy audit:
`PeriodicFluxNoBoundaryProxyAudit`, built from
`PeriodicDivergenceFluxCancellationReduction`.  It records that the flux term
must be a pre-integration divergence and that cancellation must use smooth
periodicity on the selected torus.  Decay at infinity, artificial cutoffs,
boundary conditions from another domain, averaged weak cancellation, or hiding
source/pressure/residual terms in the flux do not prove the periodic
cancellation.  The open-ledger extractor
`hqqPeriodicFluxCancellationOpenAnalyticObligations` also records that flux
cancellation is not the pointwise identity and not the residual bound.
The finite residual bound has the corresponding guard
`ExactDRKResidualFiniteIntervalNoProxyAudit`, built from
`ExactDRKResidualFiniteIntervalReduction`.  It requires the bounded object to
be the same post-penalty mixed-block residual, bounded by exact DRK data on
finite intervals.  Thermodynamic concentration and hierarchy control may only
bound that residual; they may not redefine it.  Renaming the continuation
norm, imposing small-data or special-symmetry restrictions, or assuming
posterior smoothness or endpoint continuation does not prove the residual
bound.  The open-ledger extractor is
`hqqResidualFiniteIntervalOpenAnalyticObligations`.

## Minimum Useful Theorem

The first theorem worth proving is the periodic integrated certificate

```tex
\int_{\mathbb T^3} \omega \cdot S(u)\omega\,dx
\le
C_DRK[u_0,\nu]
-
c\int_{\mathbb T^3} C_qq(\omega)\,dx,
```

with `c > 0` and `C_DRK` finite under exact-normalized thermodynamic and
hierarchy-control hypotheses.

This is weaker than full Clay regularity, but it is the first point where the
forces hierarchy could actually touch the classical obstruction.

## Failure Modes

- If `Pi_strain` is not canonical, the bridge is chart-dependent and cannot
  close the Clay route.
- If the `H_qq` eigenframe does not constrain the strain eigenframe, the M16
  signal remains diagnostic only.
- If `C_qq` is not nonnegative, it cannot serve as a barrier.
- If the synchronized local decomposition cannot be proved, the route has no
  exact identity connecting the forces hierarchy to the stretching density.
- If the mixed-block residual requires an uncontrolled PDE norm, the argument
  has smuggled in the original regularity problem.
- If the theorem covers only special data, it does not satisfy the chosen
  periodic Clay target.

## Relation To Existing Artifacts

- Manuscript target: `Projected H_qq stretching inequality`.
- Lean interfaces: `HqqStrainBridgeMap`, `ClosureCurvaturePenalty`,
  `HqqLocalStretchingDecomposition`, `HqqProjectedStretchingInequality`,
  `DRKGlobalAPrioriEstimate`.
- Source adapter: `closureResponseHierarchyOfGeneralizedForces`,
  `closureResponseDirectionsOfGeneralizedForces`, and
  `GeneralizedForcesClosureResponseAdapter` tie the local `H_qq` and
  phase-radial mixed blocks back to
  `Drk.GeneralizedForces.GeneralizedForcesIntake`.  The adapter now also
  carries the upstream `ForcesLocalStretchingIdentityTarget`, so the local
  identity is a forces-paper theorem target before it is consumed by the
  Navier-Stokes projected-stretching reduction.
- Lean composition: `hqqStretchingBoundOfForcesToStretchingCertificate` shows
  that a completed `ForcesToStretchingCertificate` supplies the
  `HqqStretchingBound` input expected by the global estimate package.
- Lean assembly: `ForcesToStretchingCertificateReduction` and
  `forcesToStretchingCertificateOfReduction` connect the periodic integrated
  `H_qq` reduction with mixed phase-radial generalized-forces blocks to produce
  the forces-to-stretching certificate.
- Local decomposition gate: `HqqLocalStretchingDecomposition` is the exact
  pre-integration identity the forces paper must supply. It builds the
  residual from the mixed phase-radial family, places the `H_qq` penalty with
  damping sign, identifies the divergence flux, and rules out replacing
  `H_qq` by `R_q`, `H_qTheta`, or `H_ThetaTheta`.
- Local forces reduction: `ForcesLocalStretchingDecompositionReduction` is the
  first theorem-level target before periodic integration. It must use the same
  sectoral response hierarchy, identify `H_qq` as the second
  configuration response, build the phase-radial mixed-block residual, place
  the projected `H_qq` penalty with damping sign, identify the flux before
  torus cancellation, and avoid any hidden continuation-critical norm
  assumption. The constructor
  `hqqLocalStretchingDecompositionOfForcesReduction` turns this local theorem
  into the `HqqLocalStretchingDecomposition` consumed by the projected
  inequality.
- Forces-sourced projected assembly:
  `HqqProjectedStretchingInequalityForcesReduction`,
  `hqqProjectedStretchingInequalityReductionOfForcesReduction`, and
  `hqqProjectedStretchingInequalityOfForcesReduction` record the next link:
  once the forces-local reduction is synchronized with the same bridge,
  pairing, penalty, `H_qq` layer, mixed blocks, and adapter target, it can be
  used to manufacture the generic projected `H_qq` reduction and then the
  projected inequality.
- Forces-sourced first analytic assembly: `HqqFirstAnalyticForcesAssembly`,
  `hqqFirstAnalyticReductionAssemblyOfForcesAssembly`,
  `periodicIntegratedHqqStretchingEstimateReductionOfForcesAssembly`, and
  `periodicIntegratedHqqStretchingEstimateOfForcesAssembly` record the route
  from that forces-sourced projected reduction through periodic flux
  cancellation and finite-interval residual control to the periodic integrated
  `H_qq` estimate.
- Forces-sourced stretching certificate:
  `ForcesToStretchingCertificateForcesReduction`,
  `forcesToStretchingCertificateReductionOfForcesReduction`,
  `forcesToStretchingCertificateOfForcesReduction`, and
  `hqqStretchingBoundOfFirstAnalyticForcesAssembly` record the route from the
  forces-sourced first analytic assembly to the `HqqStretchingBound` consumed
  by the global estimate; the route also keeps
  `ForcesLocalPointwiseIdentityProofQueue` visible through
  `ForcesToStretchingCertificate.pointwiseQueueBeforeIntegration`, while the
  projected reduction now separately requires
  `ForcesLocalPointwiseIdentityCertificate` before the pointwise equality can
  be consumed as a proved local theorem.
- First analytic assembly: `HqqFirstAnalyticReductionAssembly`,
  `periodicIntegratedHqqStretchingEstimateReductionOfFirstAnalyticAssembly`,
  `periodicIntegratedHqqStretchingEstimateOfFirstAnalyticAssembly`, and
  `hqqStretchingBoundOfFirstAnalyticAssembly` record the narrower route from
  accepted eigenframe, penalty, exact-residual, periodic-flux, and
  finite-interval residual gates to the periodic integrated `H_qq` estimate
  and then to the global-estimate stretching-bound input before mixed
  phase-radial blocks are added.
- Retained-penalty absorption audit:
  `HqqRetainedPenaltyAbsorptionAudit`,
  `hqqRetainedPenaltyAbsorptionAuditOfPeriodicIntegratedEstimate`,
  `periodicIntegratedEstimateOfRetainedPenaltyAbsorptionAudit`, and
  `scalarAbsorptionLemmaOfHqqRetainedPenaltyAudit` record the scalar
  absorption handoff from the periodic integrated estimate without upgrading it
  into the missing continuation-critical finite bound.
- Program notes: `hqq-strain-bridge.md` and `global-estimate-strategy.md`.
