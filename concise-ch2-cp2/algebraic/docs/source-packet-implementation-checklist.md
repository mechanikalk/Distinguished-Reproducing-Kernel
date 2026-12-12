# Source Packet Implementation Checklist

Status: downstream application bridge.

This file records optional FPL/DRK selected-branch source-packet obligations.
It is not a completion gate for the CH2-native algebraic calculus.  Core CH2
completion is governed by `docs/development-audit.md` and
`docs/completion-gate-audit.md`: independent Hermitian/projective/contact/kernel
geometry, the general finite rank-two incidence theorem, and manuscript
integration.

This checklist is the source-paper handoff for:

```text
formalization/Stage6SourceCertificatePacket.lean
```

It records the exact Lean packet shapes that remain to be filled.  The packet
interface is checked; the mathematical source proofs are not yet supplied by
current FPL records.

For paper-sized proof routes and proxy-rejection criteria, see:

```text
docs/source-paper-outlines.md
```

## Final Assembly Signature

A completed selected-ladder source paper should provide:

```lean
def selectedCH2_sourceSubpacketTriple
    {P : ReproductionProblem}
    (selection : NoFreeParameters.SelectionFromLadderData P) :
    SelectedCH2SourceSubpacketTripleForSelection selection := {
  boundary := selectedCH2_boundarySourcePacket selection
  kernel := selectedCH2_kernelSourcePacket selection
  forces := selectedCH2_forcesSourcePacket
}

theorem selectedCH2_sourcePacket
    {P : ReproductionProblem}
    (selection : NoFreeParameters.SelectionFromLadderData P) :
    SelectedCH2SourceCertificatePacketForSelection selection := by
  exact (selectedCH2_sourceSubpacketTriple selection).toSourceCertificatePacket
```

Then the checked capstone is immediate:

```lean
exact sourceTheoremForSelection_of_sourceSubpacketTriple
  (selectedCH2_sourceSubpacketTriple selection)
```

Equivalently, first build `selectedCH2_sourcePacket` and then use
`sourceTheoremForSelection_of_sourceCertificatePacket`.

The direct raw-source equivalence is:

```text
selectedCH2RawSourceTheoremForSelection_iff_sourceSubpacketTriple
```

## Boundary Packet

Target:

```lean
theorem selectedCH2_boundarySourcePacket
    {P : ReproductionProblem}
    (selection : NoFreeParameters.SelectionFromLadderData P) :
    SelectedCH2BoundarySourcePacketForSelection selection
```

The shortest constructor is:

```lean
SelectedCH2BoundarySourcePacketForSelection.ofFieldObligations
```

After construction, the packet exposes:

```text
SelectedCH2BoundarySourcePacketForSelection.chart
SelectedCH2BoundarySourcePacketForSelection.contactCarrierEquiv
SelectedCH2BoundarySourcePacketForSelection.infinityDensity
SelectedCH2BoundarySourcePacketForSelection.chart_contactVolumeDensity_eq
```

It needs:

```lean
SelectedCH2BoundaryFieldObligationsForSelection selection
```

Expanded fields:

```text
chart :
  ULift HeisenbergBoundaryPoint ->
    (FPLSelectedCH2BranchProvenance.ofSelection selection)
      .standardContactResidue.angularData.point

contactCarrierEquiv :
  selected angular carrier ~= stored standard contact-volume carrier

infinityDensity : Real

chart_contactVolumeDensity_eq :
  stored volumeDensity (contactCarrierEquiv (chart xi))
    =
  standardHeisenbergContactVolumeDensityCandidate infinityDensity xi
```

Current FPL evidence:

```text
BoundaryAngularData.point
BoundaryAngularData.factor
StandardContactVolumeData.boundaryCarrier
StandardContactVolumeData.volumeDensity
FPLSelectedCH2BranchProvenance.standardContactResidue
FPLSelectedCH2BranchProvenance.toBoundaryContactSpreadFPLBridge
```

Still missing:

```text
selected Heisenberg chart into the FPL angular carrier
carrier equivalence to stored standard contact-volume carrier
compactification/infinity density convention
global density identity against the standard Heisenberg candidate
```

## Kernel Packet

Target:

```lean
theorem selectedCH2_kernelSourcePacket
    {P : ReproductionProblem}
    (selection : NoFreeParameters.SelectionFromLadderData P) :
    SelectedCH2KernelSourcePacketForSelection selection
```

The shortest constructor is:

```lean
SelectedCH2KernelSourcePacketForSelection.ofFieldObligations
```

After construction, the packet exposes:

```text
SelectedCH2KernelSourcePacketForSelection.globalPowerLaw_modelKernel_eq_selectedBallFormula
```

It needs:

```lean
SelectedCH2KernelFieldObligationsForSelection selection
```

Expanded field:

```text
(FPLSelectedCH2BranchProvenance.globalPowerLaw
  (FPLSelectedCH2BranchProvenance.ofSelection selection)).powerLaw.modelKernel
  =
BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
  2
  (FPLSelectedCH2BranchProvenance.ofSelection selection)
    .boundaryModel.powerLaw.exponent
  (SelectedCH2KernelSourceCertificate.selectedNormalizedBallEquiv
    (FPLSelectedCH2BranchProvenance.ofSelection selection))
```

Current FPL evidence:

```text
GlobalBergmanPowerLaw.kernel_eq_model
GlobalCH2TopologyData.normalizedBallModel
FPLSelectedCH2BranchProvenance.boundaryPowerLaw_modelKernel_eq_globalPowerLaw_modelKernel
ClosedFormEuclideanBergmanPowerLawData
```

Still missing:

```text
the selected global model kernel equals the pulled-back Euclidean-ball
closed form through the selected normalized-ball equivalence
```

The packet may also be filled from raw kernel data:

```lean
SelectedCH2KernelSourcePacketForSelection.ofRawKernelSourceData
```

## Forces Packet

Target:

```lean
theorem selectedCH2_forcesSourcePacket :
    SelectedCH2ForcesSourcePacket
```

The shortest constructor is:

```lean
SelectedCH2ForcesSourcePacket.ofFieldObligations
```

After construction, the packet exposes:

```text
SelectedCH2ForcesSourcePacket.intake
SelectedCH2ForcesSourcePacket.sectorPullThrough
SelectedCH2ForcesSourcePacket.sectorVocabularyAvailable
SelectedCH2ForcesSourcePacket.responseCalculusAvailable
SelectedCH2ForcesSourcePacket.noFluidRegularityTheoremClaimed
SelectedCH2ForcesSourcePacket.hAThetaAvailable
SelectedCH2ForcesSourcePacket.tUAThetaAvailable
SelectedCH2ForcesSourcePacket.connectionDirectionSplits
SelectedCH2ForcesSourcePacket.firstResponsePullsThrough
SelectedCH2ForcesSourcePacket.hAThetaPullsThrough
SelectedCH2ForcesSourcePacket.tUAThetaPullsThrough
```

It needs:

```lean
SelectedCH2ForcesFieldObligations
```

Expanded fields:

```text
intake : GeneralizedForcesIntake
sectorPullThrough : SectorPullThroughTarget intake.hierarchy
intake.sectorVocabularyAvailable
intake.responseCalculusAvailable
intake.noFluidRegularityTheoremClaimed
intake.phaseRadialBlocks.hAThetaAvailable
intake.phaseRadialBlocks.tUAThetaAvailable
sectorPullThrough.connectionDirectionSplits
sectorPullThrough.firstResponsePullsThrough
sectorPullThrough.hAThetaPullsThrough
sectorPullThrough.tUAThetaPullsThrough
```

Current FPL evidence:

```text
GeneralizedForcesIntake
PhaseRadialResponseBlocks
SectorPullThroughTarget
ForcesLocalPointwiseIdentitySourceTheorem
ForcesLocalPointwiseIdentitySourceProofQueue
```

Still missing:

```text
named source proofs that those proposition fields hold for the intended
exact-closure response hierarchy, not a synthetic all-True intake
```

## Application-Bridge Completion Rule

The source packet is accepted as completion evidence for the selected-ladder
application bridge only when all three subpackets are supplied from genuine
source theorems or raw source data:

```text
SelectedCH2BoundarySourcePacketForSelection
SelectedCH2KernelSourcePacketForSelection
SelectedCH2ForcesSourcePacket
```

Lean checks this split as:

```text
selectedCH2SourceCertificatePacketForSelection_iff_exists_subpackets
```

Filling only the modular capstone with an arbitrary closed-form chart, or
filling the forces fields with synthetic `True` propositions, is insufficient
for the selected raw-source theorem.
