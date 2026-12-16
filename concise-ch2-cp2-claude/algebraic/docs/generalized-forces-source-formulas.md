# Generalized-Forces Response Source Formulas

This note records the formula-level source target for the response side of the
selected `CH2` closure calculus.

The checked Lean targets are:

```text
HermitianCH2ResponseDirectionAssignment
GeneralizedForcesCH2ResponseFormulaInput
SelectedCH2BranchResponseFormulaInput
SelectedCH2SingleBranchResponseFormulaInput
SelectedCH2ClosureCalculusSourceTheoremInput
GeneralizedForcesHermitianResponseInput
SelectedHermitianResponseTheoremData
```

The point of this note is to make the response-source obligation as explicit
as the boundary and selected-kernel obligations.  The generalized-forces paper
owns the response theorem; the `CH2` calculus supplies the Hermitian
provenance of the response inputs.

## 1. Direction Assignment

The generalized-forces vocabulary uses four response directions:

```text
q, u, A, Theta.
```

The selected `CH2` calculus uses the standard assignment:

```text
configuration        -> q
transport/contact    -> u
phase/connection     -> A
radial/contrast      -> Theta
```

This assignment is now named in Lean as:

```text
standardHermitianCH2ResponseDirectionAssignment
```

with checked projections:

```text
standard_configuration_eq_q
standard_transport_eq_u
standard_phaseConnection_eq_A
standard_radialContrast_eq_Theta
```

This is only a provenance assignment.  It does not by itself prove a response
identity.

## 2. Hermitian Source Channels

The algebraic `CH2` inputs feed the generalized-forces response channels as
follows:

```text
selected pair modulus / selected contrast
  -> radial/contrast response channel
  -> Theta direction

Hermitian triple product / phase class
  -> phase/connection response channel
  -> A direction

Heisenberg boundary contact data
  -> contact-residue response channel
  -> u transport/contact direction
```

The configuration direction `q` remains the background configuration response
direction used by the generalized-forces hierarchy and by downstream `H_qq`
targets.  The current `CH2` calculus does not claim a downstream fluid
regularity theorem.

These three channel labels are now canonical Lean statements, proved from the
already checked phase/contrast and boundary-chart bridges:

```text
hermitianPairModulusFeedsRadialContrastStatement
hermitianPairModulusFeedsRadialContrast
hermitianTriplePhaseFeedsAResponseStatement
hermitianTriplePhaseFeedsAResponse
heisenbergBoundaryContactFeedsResidueResponseStatement
heisenbergBoundaryContactFeedsResidueResponse
```

Thus the remaining response-source theorem does not need to invent separate
propositions for these channels when it uses the canonical constructors below.
It still must supply the generalized-forces intake, availability, and
sector-pull-through proofs.

## 3. Formula-Level Source Target

The formula-level checked target is:

```text
GeneralizedForcesCH2ResponseFormulaInput
```

It stores:

```text
phaseContrast
boundaryChart
intake
sectorPullThrough
directionAssignment
directionAssignment_is_standard
pairModulusFeedsRadialContrast
triplePhaseFeedsAResponse
boundaryContactFeedsResidueResponse
```

plus the generalized-forces availability and pull-through proofs:

```text
sectorVocabularyAvailable_proof
responseCalculusAvailable_proof
noFluidRegularityTheoremClaimed_proof
hAThetaAvailable_proof
tUAThetaAvailable_proof
connectionDirectionSplits_proof
firstResponsePullsThrough_proof
hAThetaPullsThrough_proof
tUAThetaPullsThrough_proof
```

The checked constructor

```text
GeneralizedForcesCH2ResponseFormulaInput.toGeneralizedForcesHermitianResponseInput
```

fills the earlier response input target:

```text
GeneralizedForcesHermitianResponseInput
```

and the checked constructor

```text
GeneralizedForcesCH2ResponseFormulaInput.toSelectedHermitianResponseTheoremData
```

fills:

```text
SelectedHermitianResponseTheoremData
```

The formula-level source now also exposes direct audit readouts:

```text
GeneralizedForcesCH2ResponseFormulaInput.ofStandardDirection
GeneralizedForcesCH2ResponseFormulaInput.ofCanonicalResponseChannels
GeneralizedForcesCH2ResponseFormulaInput.sectorVocabularyAvailable
GeneralizedForcesCH2ResponseFormulaInput.responseCalculusAvailable
GeneralizedForcesCH2ResponseFormulaInput.noFluidRegularityTheoremClaimed
GeneralizedForcesCH2ResponseFormulaInput.pairModulusFeedsRadialContrast_readout
GeneralizedForcesCH2ResponseFormulaInput.triplePhaseFeedsAResponse_readout
GeneralizedForcesCH2ResponseFormulaInput.boundaryContactFeedsResidueResponse_readout
GeneralizedForcesCH2ResponseFormulaInput.connectionDirectionSplits
GeneralizedForcesCH2ResponseFormulaInput.firstResponsePullsThrough
GeneralizedForcesCH2ResponseFormulaInput.hAThetaPullsThrough
GeneralizedForcesCH2ResponseFormulaInput.tUAThetaPullsThrough
```

The stronger local pointwise hook is now checked separately:

```text
HermitianForcesLocalPointwiseSourceInput
HermitianForcesLocalPointwiseSourceInput.toForcesStretchingInput
HermitianForcesLocalPointwiseSourceInput.toForcesLocalStretchingIdentityTarget
HermitianForcesLocalPointwiseSourceInput.toForcesLocalPointwiseFormulaShape
HermitianForcesLocalPointwiseSourceInput.toForcesLocalPointwiseIdentitySourceTheorem
HermitianForcesLocalPointwiseSourceInput.toForcesLocalPointwiseFourTermEqualityAudit
HermitianForcesLocalPointwiseSourceInput.toForcesLocalPointwiseIdentitySourceProofQueue
HermitianForcesLocalPointwiseSourceInput.formulaShape_usesSamePhaseRadialBlocks
HermitianForcesLocalPointwiseSourceInput.sourceTheorem_pointwiseEqualityProvedAtSource
HermitianForcesLocalPointwiseSourceInput.sourceTheorem_equalityUsesSamePhaseRadialBlocks
HermitianForcesLocalPointwiseSourceInput.sourceTheorem_mixedResidualIsBuiltFromExactBlocks
HermitianForcesLocalPointwiseSourceInput.sourceTheorem_projectedHqqPenaltyHasDampingSignAtSource
HermitianForcesLocalPointwiseSourceInput.sourceTheorem_divergenceFluxBeforeIntegrationAtSource
HermitianForcesLocalPointwiseSourceInput.sourceTheorem_residualMinusPenaltyPlusFluxSignConvention
HermitianForcesLocalPointwiseSourceInput.sourceTheorem_noFirstResponseOrThermodynamicReplacementAtSource
HermitianForcesLocalPointwiseSourceInput.sourceTheorem_noPeriodicCancellationUsedInPointwiseProof
HermitianForcesLocalPointwiseSourceInput.sourceTheorem_noContinuationCriterionUsedInPointwiseProof
HermitianForcesLocalPointwiseSourceInput.sourceProofQueue_sourceEqualityAfterAllLocalGates
SelectedCH2ClosureCalculusLocalPointwiseForcesInput.ofTheoremData
SelectedCH2ClosureCalculusLocalPointwiseForcesInput.responseData_matches_closureData
SelectedCH2ClosureCalculusLocalPointwiseForcesInput.toForcesLocalPointwiseFormulaShape
SelectedCH2ClosureCalculusLocalPointwiseForcesInput.toForcesLocalPointwiseIdentitySourceTheorem
SelectedCH2ClosureCalculusLocalPointwiseForcesInput.toForcesLocalPointwiseFourTermEqualityAudit
SelectedCH2ClosureCalculusLocalPointwiseForcesInput.toForcesLocalPointwiseIdentitySourceProofQueue
SelectedCH2ClosureCalculusLocalPointwiseForcesInput.formulaShape_usesSamePhaseRadialBlocks
SelectedCH2ClosureCalculusLocalPointwiseForcesInput.sourceTheorem_pointwiseEqualityProvedAtSource
SelectedCH2ClosureCalculusLocalPointwiseForcesInput.sourceTheorem_equalityUsesSamePhaseRadialBlocks
SelectedCH2ClosureCalculusLocalPointwiseForcesInput.sourceTheorem_mixedResidualIsBuiltFromExactBlocks
SelectedCH2ClosureCalculusLocalPointwiseForcesInput.sourceTheorem_projectedHqqPenaltyHasDampingSignAtSource
SelectedCH2ClosureCalculusLocalPointwiseForcesInput.sourceTheorem_divergenceFluxBeforeIntegrationAtSource
SelectedCH2ClosureCalculusLocalPointwiseForcesInput.sourceTheorem_residualMinusPenaltyPlusFluxSignConvention
SelectedCH2ClosureCalculusLocalPointwiseForcesInput.sourceTheorem_noFirstResponseOrThermodynamicReplacementAtSource
SelectedCH2ClosureCalculusLocalPointwiseForcesInput.sourceTheorem_noPeriodicCancellationUsedInPointwiseProof
SelectedCH2ClosureCalculusLocalPointwiseForcesInput.sourceTheorem_noContinuationCriterionUsedInPointwiseProof
SelectedCH2ClosureCalculusLocalPointwiseForcesInput.sourceProofQueue_sourceEqualityAfterAllLocalGates
```

It starts from `SelectedHermitianResponseTheoremData`, adds the remaining
local block gates `H_qq`, `H_uTheta`, and `T_AThetaTheta`, and then reuses the
FPL generalized-forces constructors for formula shape, source theorem target,
four-term audit, and ordered proof queue.  It is deliberately still local and
pointwise: the no-continuation and no-fluid-regularity boundaries remain
explicit.

The endpoint-level wrapper
`SelectedCH2ClosureCalculusLocalPointwiseForcesInput` pins that local pointwise
source to the response theorem data produced by the filled `CH2`
closure-calculus theorem endpoint.  Stage 5 also exposes
`SelectedCH2ClosureCalculusSourceTheoremInput.toSelectedCH2ClosureCalculusLocalPointwiseForcesInput`
for attaching an already-filled local pointwise source to the flattened source
theorem endpoint.

The preferred branch-level response source is:

```text
SelectedCH2BranchResponseFormulaInput
SelectedCH2BranchResponseFormulaInput.ofStandardDirection
SelectedCH2BranchResponseFormulaInput.ofCanonicalResponseChannels
SelectedCH2SingleBranchResponseFormulaInput
SelectedCH2ClosureCalculusSourceTheoremInput
SelectedCH2ClosureCalculusSourceTheoremInput.ofCanonicalResponseChannels
SelectedCH2ClosureCalculusSourceTheoremInput.ofCanonicalBoundaryKernelPowerLaw
```

The final external target now wraps this route in the modular source
certificates:

```text
SelectedCH2ForcesSourceCertificate
SelectedCH2ModularSourceCertificate
SelectedCH2ModularSourceCertificateForSelection
SelectedCH2ClosureCalculusSourceTheoremForSelection
```

It embeds the selected-boundary formula source and selected-kernel branch
formula source, then defines:

```text
SelectedCH2BranchResponseFormulaInput.phaseContrast
SelectedCH2BranchResponseFormulaInput.boundaryChart
SelectedCH2BranchResponseFormulaInput.toGeneralizedForcesCH2ResponseFormulaInput
SelectedCH2BranchResponseFormulaInput.response_phaseContrast_eq_kernel
SelectedCH2BranchResponseFormulaInput.response_boundaryChart_eq_boundary
```

Thus the response phase/contrast data is produced by the selected-kernel source,
and the response boundary chart is produced by the selected-boundary source, by
construction.  The single-branch wrapper additionally names one
`FPLSelectedCH2BranchProvenance` object and checks that both embedded formula
sources are anchored in it.  The flattened source theorem input lists these
same ingredients directly, so the source theorem does not have to build the
nested wrappers by hand.  The sharper `ofCanonicalBoundaryKernelPowerLaw`
constructor goes one step further: it builds the selected-boundary and
selected-kernel formula sources from the raw chart, density, closed-form
power-law, and dimension data before applying the canonical response channels.

## 4. Preferred Source Theorem Shape

The preferred response source theorem should fill
`SelectedCH2ForcesSourceCertificate`; in the final selected-ladder route this
is combined with the boundary and kernel certificates to prove
`SelectedCH2ClosureCalculusSourceTheoremForSelection selection`.  Its flattened
conversion still yields:

```text
exists response : SelectedCH2ClosureCalculusSourceTheoremInput P,
  response.directionAssignment =
    standardHermitianCH2ResponseDirectionAssignment
  and response.sectorPullThrough.connectionDirectionSplits
  and response.sectorPullThrough.firstResponsePullsThrough
  and response.sectorPullThrough.hAThetaPullsThrough
  and response.sectorPullThrough.tUAThetaPullsThrough.
```

When this theorem is built with
`SelectedCH2ClosureCalculusSourceTheoremInput.ofCanonicalBoundaryKernelPowerLaw`,
the boundary source, kernel source, provenance anchors, and three channel
propositions are filled automatically from the selected raw source data.  In
the modular route this call is performed by the certificate conversion, not by
the external theorem statement.

Vacuity guard: `GeneralizedForcesIntake` and `SectorPullThroughTarget` store
their theorem gates as abstract propositions.  The intended source theorem
must instantiate those propositions with the named exact-closure response
claims, not by choosing a synthetic intake in which every gate is definitionally
`True`.

The theorem must prove that the embedded selected-boundary and selected-kernel
source packages are anchored in the named selected FPL branch.  The
phase/contrast, boundary-chart, and boundary/kernel branch-agreement equalities
are then checked by the wrappers:

```text
SelectedCH2BranchResponseFormulaInput.response_phaseContrast_eq_kernel
SelectedCH2BranchResponseFormulaInput.response_boundaryChart_eq_boundary
SelectedCH2SingleBranchResponseFormulaInput.boundaryProvenance_eq_kernelProvenance
SelectedCH2SingleBranchResponseFormulaInput.toSelectedCH2ClosureCalculusTheoremData
SelectedCH2ClosureCalculusSourceTheoremInput.toSelectedCH2ClosureCalculusTheoremData
SelectedCH2ClosureCalculusSourceTheoremInput.toSelectedHermitianResponseTheoremData
SelectedCH2ClosureCalculusSourceTheoremInput.hAThetaAvailable
SelectedCH2ClosureCalculusSourceTheoremInput.tUAThetaAvailable
SelectedCH2ClosureCalculusSourceTheoremInput.pairModulusFeedsRadialContrast_readout
SelectedCH2ClosureCalculusSourceTheoremInput.triplePhaseFeedsAResponse_readout
SelectedCH2ClosureCalculusSourceTheoremInput.boundaryContactFeedsResidueResponse_readout
SelectedCH2ClosureCalculusSourceTheoremInput.selectedCH2ClosureCalculusTheoremData_exists
SelectedCH2ClosureCalculusBranchFormulaSourceInput.ofBranchResponseFormulaInput
SelectedCH2ClosureCalculusTheoremData.ofBranchResponseFormulaInput
```

## 5. What This Does Not Claim

This response source target is still upstream of any fluid-sector regularity
argument.  The source must explicitly carry:

```text
noFluidRegularityTheoremClaimed_proof
```

The intended claim is only that the selected `CH2` Hermitian invariants feed
the generalized-forces response hierarchy and expose the `H_ATheta` and
`T_uATheta` pull-through gates.
