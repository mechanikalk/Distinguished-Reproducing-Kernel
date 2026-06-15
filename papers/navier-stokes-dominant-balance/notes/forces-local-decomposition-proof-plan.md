# Forces Local Decomposition Proof Plan

This note isolates the next theorem after the M16 `H_qq` diagnosis.

## Target

Prove `ForcesLocalStretchingDecompositionReduction` and feed it through
`hqqLocalStretchingDecompositionOfForcesReduction`.

The local identity must be proved before periodic integration:

```tex
\omega \cdot S(u)\omega
=
\mathcal R_{\mathrm{forces}}
-
\mathcal C_{qq}(\omega)
+
\operatorname{div}J .
```

## Source Data

The upstream generalized-forces module now exposes
`ForcesLocalStretchingIdentityTarget`.  The Navier-Stokes adapter must carry
that target together with:

- `H_qq` as the second configuration Hessian;
- phase-radial mixed blocks;
- the statement that no first response or thermodynamic Hessian is substituted;
- the statement that no continuation criterion is used locally.

The downstream reduction also has two synchronization checks:

- `localIdentityTargetMatchesAdapterOfForcesReduction`;
- `localIdentityTargetUsesSameResponseHierarchyOfForcesReduction`.

These prevent a different local identity target, or the right target in the
wrong response hierarchy, from being consumed by the `H_qq` route.
The target-use audit
`ForcesLocalIdentityTargetUseAudit`, constructed by
`forcesLocalIdentityTargetUseAuditOfReduction`, now records that the local
Navier-Stokes decomposition is using the actual generalized-forces target
fields: second-configuration `H_qq`, mixed-block residual, damping-sign
projected penalty, pre-integration flux, no `R_q`/thermodynamic-Hessian
replacement, and no local continuation criterion.
The source module now also exposes `ForcesLocalPointwiseFormulaShape`, with
constructor `forcesLocalPointwiseFormulaShapeOfTarget`.  The Navier-Stokes
local reduction carries this `sourceFormulaShape`, and the target-use audit
checks that the upstream formula has named all four slots before downstream
projection: stretching density, mixed residual, `H_qq` penalty, and
divergence flux.
The formula-shape layer is not enough by itself, so the source module now also
exposes `ForcesLocalPointwiseIdentitySourceTheorem`.  The Navier-Stokes local
reduction carries this as `sourcePointwiseTheorem`, and the target-use audit
checks three source-theorem gates before projection: the pointwise equality is
the source equality, the equality has the residual-minus-penalty-plus-flux
sign convention, and the proof is pointwise before periodic integration or any
continuation criterion.
The same source theorem now also exposes
`ForcesLocalPointwiseFourTermEqualityAudit`, carried downstream as
`sourceFourTermAudit`.  This source-side audit records the exact four slots
that the Navier-Stokes term audit will later demand: stretching-density left
side, exact mixed-block residual, projected `H_qq` damping penalty, and
pre-integration divergence flux.
That source theorem now has its own proof queue,
`ForcesLocalPointwiseIdentitySourceProofQueue`, carried downstream as
`sourcePointwiseProofQueue`.  Its order is: response blocks before formula
slots, formula slots before equality, mixed residual before equality,
projected `H_qq` penalty before equality, divergence flux before equality,
residual-minus-penalty-plus-flux sign convention before equality, no periodic
cancellation, no continuation criterion, and only then source equality.
The next-target synchronization is now made explicit by
`HqqForcesLocalTargetSynchronization` and
`hqqForcesLocalTargetSynchronizationOfReduction`: the local forces theorem
must use the same generalized-forces adapter, the same M16 prototype, the same
response hierarchy, and the same second-response/no-substitution diagnosis as
`HqqNextAnalyticTarget`.

## Pointwise Algebra Checklist

Before any periodic integration, the local theorem must satisfy the compact
checklist

```tex
ForcesLocalStretchingAlgebraChecklist
forcesLocalStretchingAlgebraChecklistOfSynchronizedReduction
```

This checklist is the exact pointwise work item.  It extracts the following
six claims from the synchronized forces-local reduction and now carries
`ForcesLocalIdentityTargetUseAudit` directly, so the upstream
generalized-forces target-use check is inherited by the projected assembly.
It also records `sourceFormulaShapeNamesAllPointwiseSlots` and
`sourceFormulaShapeUsedBeforeProjectedAssembly`, plus
`sourcePointwiseTheoremBeforeProjectedAssembly`,
`sourceFourTermAuditBeforeProjectedAssembly`,
`sourceScalarAssemblyAuditBeforeProjectedAssembly`, and
`sourcePointwiseProofQueueBeforeProjectedAssembly`, so the source-side
stretching, residual, penalty, flux slots, source equality theorem,
four-term audit, slot-matched scalar retained-penalty algebra, and source proof
order are fixed before any pointwise subcertificate is assembled:
the upstream `SourceScalarAssemblyAudit` now also records that the scalar
penalty slot uses the second-configuration `H_qq` provenance from the source
theorem, so the retained-penalty scalar step cannot swap in a detached
nonnegative scalar after the four-term equality is named.

The same boundary is preserved by
`ForcesLocalPointwiseIdentityProofTarget.sourceScalarAssemblyAuditBeforePointwiseAssembly`
and
`ForcesLocalPointwiseIdentityProofQueue.sourceScalarAssemblyAuditBeforeProjectionAssembly`,
so the scalar retained-penalty step cannot be silently dropped after the
checklist but before projected assembly.

1. identify the pointwise stretching density in the projected chart;
2. express the non-penalty residual using only phase-radial generalized-forces
   blocks;
3. put the projected `H_qq` closure-curvature penalty in with the damping sign;
4. identify the leftover flux as a divergence before torus periodicity is
   used;
5. rule out substitution by `R_q`, `H_qTheta`, or `H_ThetaTheta`;
6. keep the residual free of any assumed continuation-critical norm.

The intended local identity therefore has the schematic form

```tex
omega · S omega
= R_{qTheta/uTheta/ATheta/T-blocks}
- C_qq(omega)
+ div J,
```

where `R_{qTheta/uTheta/ATheta/T-blocks}` is not an arbitrary error term: it
must be built from the exact phase-radial response blocks imported from the
generalized-forces hierarchy.  `C_qq` must be the projected second
configuration-Hessian penalty, not a first-response or thermodynamic Hessian
replacement.

The first three pointwise gates are now split out:

```tex
ProjectedStrainPairingIdentification
projectedStrainPairingIdentificationOfChecklist
MixedBlockResidualIdentification
mixedBlockResidualIdentificationOfChecklist
LocalFluxDivergenceIdentification
localFluxDivergenceIdentificationOfChecklist
LocalHqqPenaltySignIdentification
localHqqPenaltySignIdentificationOfChecklist
ForcesLocalPointwiseIdentityProofTarget
forcesLocalPointwiseIdentityProofTargetOfChecklist
```

`ProjectedStrainPairingIdentification` is the PDE-facing pairing gate: it
checks that the local density being decomposed is the vorticity-strain
pairing in the same projected strain frame controlled by the `H_qq` bridge and
not an auxiliary unprojected strain expression.  This is where
`omega · S(u) omega` must be identified with the strain alignment channel
from the eigenframe reduction.  The Lean gate now factors this through
`ProjectedStrainRepresentative` and
`HqqBridgeLandsInProjectedStrainRepresentative`, so the strain channel is the
standard symmetrized-gradient representative
`S(u) = (nabla u + nabla u^T)/2` after incompressible projection, with the
antisymmetric gradient part excluded from the quadratic vorticity pairing.
It now also carries `HqqProjectedStrainOutputIdentity` itself, plus explicit
same-bridge and same-representative checks, so the projected pairing gate uses
the concrete equality `bridge.map hqqLayer = representative.strain` rather
than only a generic landing certificate.
The representative is constructed from the standard PDE theorem package by
`projectedStrainRepresentativeOfStandardPDE`, and the `H_qq` landing
certificate is constructed by
`hqqBridgeLandsInProjectedStrainRepresentativeOfClosedBridge` from the closed
DRK-to-NS bridge plus that standard PDE package. The remaining analytic work is
the concrete bridge-output identity into this representative.  That work is
now named by `HqqProjectedStrainOutputIdentity`, whose central equality is
`bridge.map hqqLayer = representative.strain` for the specified M16
second-response `H_qq` layer.  The constructor
`hqqProjectedStrainOutputIdentityOfM16Layer` attaches the M16 exclusions
(`R_q`, `H_qTheta`, `H_ThetaTheta`, and flow-field substitution), while
`HqqProjectedStrainOutputReduction` records the exact proof gates: same
generalized-forces adapter, same M16 second-response layer, standard projected
strain channel, symmetrization/projection compatibility, no pressure residue,
antisymmetric-gradient removal, and no first-response, thermodynamic-Hessian,
flow-field, Gaussian-boundary, or auxiliary unprojected-output substitution.
The constructor `hqqProjectedStrainOutputIdentityOfReduction` turns that
reduction into the concrete identity, and
`hqqBridgeLandsInProjectedStrainRepresentativeOfOutputIdentity` promotes a
proved equality to the standard projected-strain landing certificate under the
closed DRK bridge.

The signed-penalty orientation gate has been sharpened in the same place:
`HqqSignedPenaltyOrientationAudit` now requires the coercive radial/tangential
channel to use the same eigenframe orientation as this projected strain
pairing.  The projection step may not flip the radial/tangential sign, and the
coercive channel may not be selected after projection or after seeing the
vorticity.  This keeps the M16 eigensplitting useful as an eigenframe target
without letting eigenvalue relabeling, absolute values, positive-part
truncation, or integrated sign evidence replace the pointwise theorem.

`MixedBlockResidualIdentification` is the non-penalty residual gate: after the
damping-sign `H_qq` penalty is split off, the leftover local term must be the
phase-radial generalized-forces residual, with no hidden source, force,
gradient residue, or assumed continuation-critical norm.

`LocalFluxDivergenceIdentification` is the pre-integration flux gate: the
leftover non-residual, non-penalty term must be a divergence before periodic
torus cancellation is invoked, and that cancellation cannot be used as a
pointwise sign proof or as hidden residual control.

`LocalHqqPenaltySignIdentification` is the local damping-sign gate: the
projected `H_qq` term must be the closure-curvature penalty supplied by the
penalty-positivity reduction, with its radial/tangential sign split feeding the
coercive channel.  The sign cannot be borrowed from residual estimates, from
periodic flux cancellation, or from the smooth Gaussian prototype alone.

`ForcesLocalPointwiseIdentityProofTarget` is the next theorem-sized local
target.  It packages the four pointwise subcertificates together with the
penalty-positivity reduction and the local decomposition supplied by
`hqqLocalStretchingDecompositionOfForcesReduction`.  The target says that the
projected vorticity-strain pairing equals the exact mixed-block residual minus
the projected `H_qq` damping penalty plus a divergence flux, all before
periodic integration and without first-response, thermodynamic-Hessian,
flow-field, or continuation-critical substitutions.
`ForcesLocalPointwiseIdentityCoherenceAudit` is the associated chart and
response-hierarchy guard.  It requires the pairing, residual, flux, and
penalty subcertificates to use the same checklist, projected strain output,
local decomposition, post-penalty split, and generalized-forces response
hierarchy before the equality can feed projected assembly.  The ordered queue
exposes this through `coherentLocalAssemblyBeforeProjectionOfForcesQueue`.
`ForcesLocalPointwiseEqualityTermAudit` now sharpens the target into four
named slots: projected vorticity-strain pairing on the left, and exact
mixed-block residual, projected `H_qq` damping penalty, plus pre-integration
divergence flux on the right.  Its extractors
`termAuditOfForcesLocalPointwiseIdentity` and
`termAuditOfForcesLocalCertificate` make the same termwise audit available
before and after the completed-certificate boundary.
The extractors
`projectedPairingOfForcesLocalPointwiseIdentity`,
`mixedResidualOfForcesLocalPointwiseIdentity`,
`fluxDivergenceOfForcesLocalPointwiseIdentity`,
`penaltySignOfForcesLocalPointwiseIdentity`,
`noSubstitutionOfForcesLocalPointwiseIdentity`, and
`noContinuationNormOfForcesLocalPointwiseIdentity` expose those four
subcertificates and the local no-substitution/non-circularity guards for the
next proof layer.

The local theorem now also has an ordered proof queue:

```tex
ForcesLocalPointwiseIdentityProofQueue
forcesLocalPointwiseIdentityProofQueueOfTarget
pointwiseEqualityBeforeProjectionAssemblyOfForcesQueue
sourceFormulaShapeBeforeProjectionAssemblyOfForcesQueue
sourceMinusPenaltySignBeforeProjectionAssemblyOfForcesQueue
```

This queue fixes the order of the local work before the projected assembly is
allowed to use the identity:

1. projected vorticity-strain pairing in the concrete `H_qq` output frame;
2. mixed phase-radial residual identification;
3. divergence-flux identification before torus periodicity;
4. damping-sign projected `H_qq` penalty, with no sign borrowed from the
   residual, flux cancellation, or Gaussian prototype;
5. pointwise equality before projected assembly or periodic integration.

It also carries `sourceFormulaShapeBeforeProjectionAssembly`, exposed by
`sourceFormulaShapeBeforeProjectionAssemblyOfForcesQueue`, so the projected
assembly cannot forget that the local equality came from the generalized-forces
pointwise formula shape with the same phase-radial blocks, stretching slot,
mixed-residual slot, `H_qq` penalty slot, and pre-integration flux slot.
The paired gate `sourceMinusPenaltySignBeforeProjectionAssembly`, exposed by
`sourceMinusPenaltySignBeforeProjectionAssemblyOfForcesQueue`, now keeps the
source-side sign convention pointwise: stretching is residual minus the
damping-sign `H_qq` penalty plus divergence flux before integration.

The queue now exposes `m16PrototypeOnlySeedsEigenframeTarget`, with extractor
`m16PrototypeBoundaryOfForcesQueue`, to pin down the M16 boundary at the local
proof-order level: the core/shell Hessian evidence can seed the eigenframe
target, but it cannot serve as the bridge, penalty-sign, residual-control, or
pointwise-equality proof.

The completed-equality boundary is separate:

```tex
ForcesLocalPointwiseIdentityCertificate
forcesLocalPointwiseIdentityCertificateOfQueue
pointwiseEqualityProvedOfForcesLocalCertificate
pointwiseIdentityCertificateBeforeProjection
```

This prevents a proof target or an ordered queue from being used as if it were
the pointwise theorem.  The projected route must now carry an explicit
`pointwiseEqualityProved` gate, with residual-minus-penalty-plus-flux use,
before-projection order, before-integration order, and the no-continuation/no
prototype/flux/residual/thermodynamic-substitution guards.
The open ledger now makes the same distinction for the upstream source layer:
`ForcesLocalPointwiseIdentitySourceTheorem` and
`ForcesLocalPointwiseIdentitySourceProofQueue` are source-side theorem/ordering
inputs, not substitutes for the completed Navier-Stokes
`ForcesLocalPointwiseIdentityCertificate`.
The positive import boundary is
`ForcesLocalSourceImportCertificateAudit`, with extractor
`sourceImportNoBypassOfForcesLocalCertificate`: after the certificate is
completed, this audit records that the source theorem, source proof queue,
residual-minus-penalty-plus-flux sign convention, and pre-integration status
survive into the Navier-Stokes pointwise certificate without bypassing it.
The ordered queue now has a source-closure companion,
`ForcesLocalPointwiseProofQueueSourceClosureAudit`, so the source-side FPL
realized-closure constraint is present before the source formula, source
theorem, four-term audit, scalar assembly, minus-penalty sign, and proof queue
are used in projected assembly.  This addresses a provenance-order gap; it
does not prove the produced pointwise equality.
Between the ordered queue and the completed certificate, the Lean interface now
also isolates `ForcesSourceToNavierStokesPointwiseTransfer`.  This is the
actual transfer theorem to prove next: the source stretching-density,
mixed-residual, `H_qq`-penalty, and divergence-flux slots must become the
projected vorticity-strain pairing, mixed-block residual, projected `H_qq`
damping penalty, and pre-integration divergence flux in the same bridge/output
and local response hierarchy.  The constructor
`forcesLocalPointwiseIdentityCertificateOfTransfer` is the preferred way to
close `ForcesLocalPointwiseIdentityCertificate` once that transfer is proved.
Concretely, the next proof pass has four pointwise slot equations:

```tex
\mathcal S_{\mathrm{loc}}
  =
\omega\cdot S(u)\omega ,
```

```tex
\mathcal R_{\mathrm{mix}}
  =
\mathcal R_{\mathrm{NS}}^{\mathrm{mix}}
    (H_{q\Theta},H_{u\Theta},H_{A\Theta},\ldots),
```

```tex
\mathcal C_{qq}
  =
\mathcal C_{\mathrm{NS}}^{qq}
    (D_qD_qT_K;\omega,S(u)),
```

```tex
\operatorname{div}J_{\mathrm{source}}
  =
\operatorname{div}J_{\mathrm{NS}}
```

all in the same projected strain representative supplied by the closed
DRK-to-Navier-Stokes bridge.  The last identity must be a divergence identity
before torus integration; the residual identity may not hide pressure-gradient,
external-source, closure-source, averaging, or continuation-critical terms; and
the penalty identity must use the second-configuration `H_qq` damping sign
rather than a first response, thermodynamic Hessian, absolute value, or
Gaussian prototype sign.
The immediate pre-equality layer is now
`ForcesSourceToNavierStokesTransferSlotCertificates`, built from the ordered
queue by `forcesSourceToNavierStokesTransferSlotCertificatesOfQueue` and
assembled into the transfer by
`forcesSourceToNavierStokesPointwiseTransferOfSlotCertificates`.  This splits
the transfer proof into slot certificates before the final produced
Navier-Stokes pointwise equality is admitted; `slotCertificatesOfPointwiseTransfer`
recovers the same package from a completed transfer.
`ForcesSourceToNavierStokesSlotAnalyticProofMap` now names exactly this four
equation pass, and
`ForcesSourceToNavierStokesEqualityProductionSlotMapAudit` plus
`HqqProducedPointwiseEqualityTargetSlotMapAudit` force equality production and
the named theorem target to use this expanded slot map rather than only the
compact transfer-slot booleans.
The scalar algebra after these four identities is already closed by
`navierStokesPointwiseEquality_of_fourSlotIdentifications`: from the source
identity
`sourceStretching = sourceResidual - sourcePenalty + sourceFlux` and the four
slot equalities, Lean proves
`nsStretching = nsResidual - nsPenalty + nsFlux` by substitution.  Therefore
the remaining theorem work is exactly the four analytic slot identifications,
not an additional algebraic assembly problem.
The final production boundary is
`ForcesSourceToNavierStokesEqualityProductionAudit`, constructed by
`forcesSourceToNavierStokesEqualityProductionAuditOfSlots`.  It records that
the produced Navier-Stokes equality must use the source four-term equality plus
all slot transfers, preserve the minus-penalty convention, stay in the same
bridge/output/chart, and introduce no extra source, pressure-gradient residue,
or continuation-critical input.  Its extractors
`sourceEqualityAvailableOfEqualityProductionAudit`,
`allSlotsUsedOfEqualityProductionAudit`,
`minusPenaltyConventionOfEqualityProductionAudit`,
`sameOutputChartOfEqualityProductionAudit`, `noLeakageOfEqualityProductionAudit`,
and `navierStokesPointwiseEqualityOfEqualityProductionAudit` expose these
production gates directly.
The additional wrapper
`ForcesSourceToNavierStokesEqualityProductionExtractionAudit`, built by
`forcesSourceToNavierStokesEqualityProductionExtractionAuditOfEquality`, ties
equality production back to `HqqUpstreamSourceExtractionAudit`: the produced
equality must use the extracted slot package, source production must be
available before equality production, the source-extraction no-proxy gates
must still hold, and `sourceExtractionGatesOfEqualityProductionAudit` exposes
that combined path.
The production audit now lowers directly by
`forcesSourceToNavierStokesPointwiseTransferOfEqualityProductionAudit` to the
source-to-Navier-Stokes pointwise transfer, and by
`forcesLocalPointwiseIdentityCertificateOfEqualityProductionAudit` to the
completed local certificate.  The additional audit
`ForcesLocalPointwiseCertificateProductionAudit`, built by
`forcesLocalPointwiseCertificateProductionAuditOfEqualityProduction`, records
that the certificate was produced through the source equality, all four slot
certificates, the minus-penalty convention, same output/chart, and no-leakage
gates rather than from a bare pointwise-equality proposition.  Its extractors
`certificateOfForcesLocalPointwiseProductionAudit` and
`productionGatesOfForcesLocalPointwiseCertificateAudit` expose that path before
the projected or periodic estimates consume the certificate.
The projected reductions now also carry the matching gates
`pointwiseTransferMatchesProductionAudit`,
`pointwiseCertificateMatchesProductionAudit`, and
`sourceImportAuditUsesProducedCertificate`, exposed by the corresponding
generic and forces-sourced extractors.  Thus projected assembly cannot take the
source/equality-production audit from one path and a separate bare pointwise
transfer or completed certificate from another path.
The individual transfer slots are now exposed by
`sourceLhsPairingIdentificationOfPointwiseTransfer`,
`sourceResidualIdentificationOfPointwiseTransfer`,
`sourcePenaltyIdentificationOfPointwiseTransfer`,
`sourceFluxIdentificationOfPointwiseTransfer`,
`sourceMinusPenaltySignIdentificationOfPointwiseTransfer`,
`sameBridgeOutputOfPointwiseTransfer`, `noLeakageOfPointwiseTransfer`, and
`navierStokesPointwiseEqualityOfTransfer`.  These are the concrete subgoals
for the transfer proof: identify the left side, residual, penalty, flux, and
minus-sign convention in the same projected output frame, with no source,
pressure-gradient, or continuation-critical leakage.

The source side has also been sharpened by
`ForcesLocalPointwiseAnalyticObligationSet`.  This is the proof surface before
the source theorem can be imported: second-configuration differentiability,
`H_qq` as the second configuration Hessian, exact phase-radial and
transport-radial mixed expansions, residual purity, projected `H_qq` penalty
sign from the second response, pre-integration divergence form, and the
residual-minus-penalty-plus-flux equality, all without first-response,
thermodynamic-Hessian, Gaussian-prototype, or Navier-Stokes-continuation
substitution.
The constructor
`forcesLocalPointwiseIdentitySourceTheoremOfAnalyticObligations` is now the
source theorem-producing boundary: once those analytic obligations are proved,
it yields `ForcesLocalPointwiseIdentitySourceTheorem`, whose four-term audit
and source proof queue can then feed the source-to-Navier-Stokes transfer.
The upstream package now also exposes
`ForcesLocalPointwiseSourceProductionAudit`, built by
`forcesLocalPointwiseSourceProductionAuditOfAnalyticObligations`, which
bundles that source theorem, `ForcesLocalPointwiseFourTermEqualityAudit`, and
`ForcesLocalPointwiseIdentitySourceProofQueue` behind the same analytic
obligation gate.  Its production gate now also carries
`termwiseAnalyticSlotsAvailableBeforeEquality`, requiring exact mixed
phase-radial and transport-radial expansions, residual purity,
second-configuration `H_qq`, projected `H_qq` penalty sign, and
pre-integration divergence flux before the source equality is assembled. Its
extractor
`sourceProductionGatesOfForcesLocalPointwiseAudit` is now required by the
Navier-Stokes `GeneralizedForcesImportPackage`, so the local transfer cannot
cite an opaque source equality detached from the source proof surface.
The Navier-Stokes-side `ForcesLocalStretchingDecompositionReduction` now
carries the same source-manuscript statement and
`ForcesLocalPointwiseAnalyticObligationSet`, plus the gate
`sourcePointwiseTheoremProducedFromAnalyticObligations`.  The target-use audit
therefore checks that the local source theorem consumed by the NS route is
produced from the named forces analytic obligations, rather than imported as
an opaque theorem disconnected from the source proof surface.

## Upstream Source Extraction

The source papers now determine the first proof-attempt order:

| Source | What it supplies | What it does not supply |
| --- | --- | --- |
| Generalized forces, Section "Navier--Stokes Local `H_qq` Target" and claim `GF.S10` | The four-slot pointwise source theorem target: stretching density equals exact mixed-block residual minus projected second-configuration `H_qq` damping penalty plus pre-integration divergence flux. It also gives the no-substitution rules: no `R_q`, no `H_qTheta`, no `H_ThetaTheta`, no thermodynamic Hessian, no flow-field reading, no Gaussian-prototype replacement, and no continuation criterion at the local stage. | It does not prove the Navier-Stokes pointwise certificate; it leaves the source analytic obligations and the source-to-Navier-Stokes transfer theorem open. |
| Fixed Point Law, "Navier-Stokes Bridge Handoff" | Exact non-projective closure, selected branch, phase/contrast layer, Euler-cancellation source, and canonical real-dimension-four normalization that the all-data realization and exact projected-equation bridge must share. | It does not prove all smooth divergence-free data are represented, nor that the exact projected output is the standard Navier-Stokes equation with no source or force leakage. |
| Thermodynamics, Navier-Stokes intake rows | Exact-normalized entropy/free-energy provenance for a finite-interval fluid-sector concentration theorem after the local forces identity is available. | It cannot replace the forces-local `H_qq` pointwise identity, produce the damping sign, or redefine the post-penalty mixed-block residual. |
| Thermodynamics across scales, `TAS.S1`--`TAS.S5` | The shell/core and exact `CH^2` radial-crossover template that may guide the critical channel and improve the M16 Gaussian prototype into a CH2-compatible model target. | It remains a dominance template; it is not yet `ExactThermodynamicConcentrationControl`, channel separation, or critical-channel coverage for the fluid estimate. |

This makes the immediate mathematical work smaller and sharper: prove the
generalized-forces source analytic obligations first, then prove the slotwise
source-to-Navier-Stokes transfer.  Only after those two facts exist should the
thermodynamic concentration and hierarchy estimates be used to bound the
post-penalty residual on finite intervals.

The Lean counterpart is `HqqUpstreamSourceExtractionAudit`, built by
`hqqUpstreamSourceExtractionAuditOfTransferSlots`.  It carries the source
priority map, the FPL bridge source audit, the generalized-forces and
thermodynamic import packages, and the concrete
`ForcesSourceToNavierStokesTransferSlotCertificates`.  It now also carries
the generalized-forces source-production audit from the import package, so the
source theorem, four-term audit, and source queue remain upstream of the
slot-transfer package.  It also carries
`ForcesSourceToNavierStokesTransferSlotSourceClosureAudit`, so the slot package
itself must come from the same source-closed local proof queue before equality
production.  Its extractor
`sourceProductionAuditOfHqqUpstreamSourceExtractionAudit` recovers that source
production package, and
`transferSlotsOfHqqUpstreamSourceExtractionAudit` recovers the slot package,
while
`transferSlotSourceClosureAuditOfHqqUpstreamSourceExtractionAudit` recovers the
slot/source-closure handoff.  The extractor
`hqqTransferSlotSourceClosureOpenAnalyticObligations` records that this
slot/provenance handoff is not the completed pointwise equality, projected
stretching theorem, or finite bound, while
`noProxyGatesOfHqqUpstreamSourceExtractionAudit` keeps the same no-proxy guard
inside the source-extraction object.

## Projected Assembly

After `ForcesLocalStretchingDecompositionReduction` is proved, the next Lean
assembly is `HqqProjectedStretchingInequalityForcesReduction`.  It requires
`ForcesLocalPointwiseIdentityProofTarget` with same-forces-local-reduction and
before-projected-assembly gates, so the projected route cannot use the local
decomposition without first naming the exact pointwise identity theorem.  It
now also carries `ForcesLocalPointwiseIdentityProofQueue`, with
`pointwiseIdentityQueueOfHqqProjectedReduction`,
`pointwiseIdentityQueueOfHqqProjectedForcesReduction`, and
`pointwiseEqualityBeforeProjectionAssemblyOfForcesQueue` exposing that the
ordered local queue is available before projected assembly.  The same queue
also exposes `sourceFormulaShapeBeforeProjectionAssemblyOfForcesQueue`, so the
forces-source formula shape survives the transition from the local identity
target to projected assembly.  It also exposes
`sourceMinusPenaltySignBeforeProjectionAssemblyOfForcesQueue`, so the projected
route cannot silently change the source sign convention into a generic
penalty slot.  It also carries `ForcesLocalPointwiseIdentityCertificate`, with
`pointwiseIdentityCertificateOfHqqProjectedReduction`,
`pointwiseIdentityCertificateOfHqqProjectedForcesReduction`, and
`pointwiseCertificateBeforeProjectedAssembly`, so the projected inequality
cannot treat the target/queue itself as the proved local equality.  It also
carries `ForcesLocalSourceImportCertificateAudit` and
`sourceImportBeforeProjectedAssembly`, exposed by
`sourceImportAuditOfHqqProjectedReduction`,
`sourceImportAuditOfHqqProjectedForcesReduction`,
`sourceImportBeforeProjectedAssemblyOfHqqProjectedReduction`, and
`sourceImportBeforeProjectedAssemblyOfHqqProjectedForcesReduction`, so the
projected route preserves the source theorem/queue import through the
completed certificate boundary instead of bypassing it.  It also requires
the projected transfer and certificate to match the equality-production audit
that produced them, and the source-import audit to use that same produced
certificate, before the projected stretching inequality may consume the local
identity.  It also requires
the gate-separation obligations that the penalty sign comes from the
penalty-positivity gate, residual control does not supply that sign, periodic
flux cancellation is not used as a pointwise sign proof, and Gaussian
prototype signs are not substituted for the theorem.  The readiness handoff
keeps the same M16 prototype boundary before global use.  It also requires
the forces-local decomposition to use the same:

- bridge;
- concrete `H_qq` output identity;
- vorticity-strain pairing;
- closure-curvature penalty;
- `H_qq` layer;
- mixed response blocks;
- generalized-forces adapter target.

The projected assembly also checks that the output identity itself uses the
same bridge, same `H_qq` layer, and same projected strain frame as the
projected certificate.  The generic projected inequality now exposes this via
`outputIdentityOfHqqProjectedInequality`.
The pointwise identity target itself is exposed at reduction level by
`pointwiseIdentityTargetOfHqqProjectedReduction` and
`pointwiseIdentityTargetOfHqqProjectedForcesReduction`, before the projected
certificate is manufactured.

The constructors
`hqqProjectedStretchingInequalityReductionOfForcesReduction` and
`hqqProjectedStretchingInequalityOfForcesReduction` then feed that
forces-sourced local identity into the generic projected `H_qq` inequality.
The positive source-import audit is then preserved by the periodic and global
handoffs: `PeriodicIntegratedHqqStretchingEstimate`,
`ForcesToStretchingCertificate`, `ForcesToStretchingClayReadinessAudit`, and
`DRKGlobalEstimateForcesInputAudit` carry source-import-before-integration or
source-import-before-global-use gates, so later estimates cannot erase the
generalized-forces source theorem/queue after the projected assembly step.

The next assembly is `HqqFirstAnalyticForcesAssembly`.  It combines the
forces-sourced projected reduction with the periodic divergence cancellation
and finite-interval residual-control gates.  The constructors
`hqqFirstAnalyticReductionAssemblyOfForcesAssembly`,
`periodicIntegratedHqqStretchingEstimateReductionOfForcesAssembly`, and
`periodicIntegratedHqqStretchingEstimateOfForcesAssembly` send the
forces-sourced first analytic assembly into the periodic integrated `H_qq`
estimate.
The first analytic checklist now has an explicit
`HqqFirstAnalyticReduction.pointwiseIdentityGate` and
`HqqFirstAnalyticReduction.pointwiseIdentityQueueGate`, and the generic and
forces-sourced first assemblies must show that the same
`ForcesLocalPointwiseIdentityProofTarget` and ordered
`ForcesLocalPointwiseIdentityProofQueue` are accepted before the projected and
periodic-integrated certificates are manufactured.  The periodic integrated
estimate carries both
`PeriodicIntegratedHqqStretchingEstimate.pointwiseIdentityTarget` and
`PeriodicIntegratedHqqStretchingEstimate.pointwiseIdentityQueue`, with
`pointwiseIdentityBeforeIntegrationOfPeriodicIntegratedEstimate` and
`pointwiseQueueBeforeIntegrationOfPeriodicIntegratedEstimate` exposing the
before-integration audits.
It also carries `LocalToIntegratedHqqOrderAudit`, exposed by
`localToIntegratedOrderAuditOfPeriodicIntegratedEstimate`, so the pointwise
equality and ordered local queue must precede torus cancellation and
finite-interval residual control.  The same audit records that flux
cancellation follows only after an identified divergence, that residual bounds
enter only after the damping-sign penalty is extracted, and that the
integrated estimate does not use the continuation criterion to repair a local
identity gap.
The finite-interval residual gate now carries
`ExactDRKResidualSourceSeparationAudit`, which keeps the residual source as the
post-penalty forces mixed-block remainder.  Thermodynamic and hierarchy inputs
may bound that residual, but they cannot redefine it, provide the penalty sign,
replace the forces residual, or use the continuation-critical quantity as an
input.
The same handoff now carries `PointwiseToFiniteResidualConsistencyAudit`: the
finite-interval residual bound must apply to the same post-penalty mixed-block
residual named by `MixedBlockResidualIdentification`, through the same forces
adapter and projected inequality.

The downstream certificate gate is
`ForcesToStretchingCertificateForcesReduction`.  Its constructors
`forcesToStretchingCertificateReductionOfForcesReduction` and
`forcesToStretchingCertificateOfForcesReduction` turn the forces-sourced first
analytic assembly into the generalized-forces stretching certificate.  The map
`hqqStretchingBoundOfFirstAnalyticForcesAssembly` exposes the same
forces-sourced route as the `HqqStretchingBound` input used by the global
estimate.
At the Clay-facing boundary, `ForcesToStretchingCertificate` carries
`pointwiseIdentityBeforeIntegration`, `pointwiseQueueBeforeIntegration`, and
the local-to-integrated order audit, while
`ForcesToStretchingClayReadinessAudit` carries
`pointwiseIdentityBeforeGlobalUse`, `pointwiseQueueBeforeGlobalUse`, and
`localToIntegratedOrderBeforeGlobalUse`.
The global audit `DRKGlobalEstimateForcesInputAudit` and positive-route
extractors `hqqPointwiseQueueBeforeGlobalUseOfPositiveRouteReduction` and
`hqqLocalToIntegratedOrderBeforeGlobalUseOfPositiveRouteReduction` then
prevent the global estimate from citing the forces route unless the local
identity and its ordered proof queue have already been synchronized before
integration and without a local continuation-critical norm.

## Required Gates

1. Identify the strain pairing `omega · S omega` in the same projected chart as
   the DRK bridge.
2. Project `H_qq` into the strain representative and fix the damping sign of
   `C_qq`.
3. Expand the non-penalty terms in the sectoral response hierarchy.
4. Show those terms are exactly the phase-radial mixed-block residual.
5. Identify the leftover term as a divergence flux before using torus
   periodicity.
6. Check the residual uses only exact forces blocks, not a hidden
   continuation-critical norm.

## Failure Meaning

Failure of this gate is an `HqqRouteFailureCertificate.localDecompositionFails`
case.  It is not a Clay breakdown construction by itself.
