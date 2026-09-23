# Source Paper Outlines for the Selected CH2 Calculus

This note turns the Stage 6 source packet into paper-sized proof projects.  It
is not another proxy interface.  Its purpose is to say what the boundary,
kernel, and generalized-forces source papers must actually prove before the
selected `CH2` closure calculus can be called complete.

The common endpoint is:

```lean
theorem selectedCH2_sourcePacket
    {P : ReproductionProblem}
    (selection : NoFreeParameters.SelectionFromLadderData P) :
    SelectedCH2SourceCertificatePacketForSelection selection
```

The preferred proof is by independently filled subpackets:

```lean
SelectedCH2SourceCertificatePacketForSelection.ofSubpackets
  (selectedCH2_boundarySourcePacket selection)
  (selectedCH2_kernelSourcePacket selection)
  selectedCH2_forcesSourcePacket
```

This is the Hermitian analogue of the Wildberger motivation: keep the
projective/null incidence algebraic, expose rational-style invariant readouts,
and then name the exact extra `CH2` structures that have no real-hyperbolic
quadrance/spread substitute: phase, contact residue, normalized ball kernel,
and response pull-through.

## 1. Boundary/contact source paper

Lean target:

```lean
theorem selectedCH2_boundarySourcePacket
    {P : ReproductionProblem}
    (selection : NoFreeParameters.SelectionFromLadderData P) :
    SelectedCH2BoundarySourcePacketForSelection selection
```

Shortest constructor:

```lean
SelectedCH2BoundarySourcePacketForSelection.ofFieldObligations
```

Required field block:

```lean
SelectedCH2BoundaryFieldObligationsForSelection selection
```

The paper should prove a selected Heisenberg/null boundary chart, not merely
describe the standard chart abstractly.  The intended route is:

1. Define the selected Heisenberg chart
   ```lean
   ULift HeisenbergBoundaryPoint ->
     (FPLSelectedCH2BranchProvenance.ofSelection selection)
       .standardContactResidue.angularData.point
   ```
   using the projectivized standard null lift.
2. Prove the chart is the projectivized standard lift in the selected FPL
   angular carrier.
3. Prove cross-ratio and triple-product compatibility with the standard
   Hermitian pairing readouts:
   `standardHeisenbergBoundaryCrossRatio` and
   `standardHeisenbergBoundaryTripleProduct`.
4. Construct the carrier equivalence from the selected angular carrier to the
   stored standard contact-volume carrier:
   ```text
   standardContactResidue.angularData.point
   ~= storedStandardContactVolumeData.boundaryCarrier
   ```
5. Choose the compactification and infinity-density convention.  The finite
   density `4` is only the finite-chart anchor; the source paper must also say
   how the compactified/infinity point is handled.
6. Prove the global density identity:
   ```lean
   stored volumeDensity (contactCarrierEquiv (chart xi))
     =
   standardHeisenbergContactVolumeDensityCandidate infinityDensity xi
   ```

Readouts that should become meaningful once the packet is filled:

```text
SelectedCH2BoundarySourcePacketForSelection.chart
SelectedCH2BoundarySourcePacketForSelection.contactCarrierEquiv
SelectedCH2BoundarySourcePacketForSelection.infinityDensity
SelectedCH2BoundarySourcePacketForSelection.chart_contactVolumeDensity_eq
```

Do not accept these proxies as completion evidence:

```text
BoundaryAngularData.point
StandardContactVolumeData.volumeDensity
FPLSelectedCH2BranchProvenance.standardContactResidue
standardFiniteHeisenbergContactVolumeDensity
```

Those objects show the carrier and finite formula are available.  They do not
prove the selected chart, the selected carrier equivalence, or the compactified
contact-density identity.

## 2. Kernel-normalization source paper

Lean target:

```lean
theorem selectedCH2_kernelSourcePacket
    {P : ReproductionProblem}
    (selection : NoFreeParameters.SelectionFromLadderData P) :
    SelectedCH2KernelSourcePacketForSelection selection
```

Shortest constructor:

```lean
SelectedCH2KernelSourcePacketForSelection.ofFieldObligations
```

Required field block:

```lean
SelectedCH2KernelFieldObligationsForSelection selection
```

The source theorem should identify the selected global model kernel with the
closed-form normalized-ball power law in complex dimension two:

```lean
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

The intended route is:

1. Identify the selected normalized-ball equivalence from the FPL
   `GlobalCH2TopologyData.normalizedBallModel`.
2. Prove that the selected branch's canonical complex dimension is `2`, not
   only that some closed-form ball model has dimension `2`.
3. Tie the selected boundary exponent to the closed-form Euclidean-ball
   exponent used by the pulled-back kernel.
4. Prove one of the accepted formula equalities:
   ```text
   selected normalized-ball kernel formula
   selected boundary power-law model-kernel formula
   selected global power-law model-kernel formula
   ```
5. Use the existing Stage 5/Stage 6 constructors to turn that equality into
   the kernel packet.

Useful constructor routes:

```text
SelectedCH2KernelSourcePacketForSelection.ofRawKernelSourceData
SelectedCH2RawKernelSourceData.ofSelectedNormalizedBallKernelFormula
SelectedCH2RawKernelSourceData.ofSelectedBoundaryPowerLawModelKernelFormula
SelectedCH2RawKernelSourceData.ofSelectedGlobalPowerLawModelKernelFormula
selectedCH2KernelSourceTheoremAt_of_selectedNormalizedBallKernelFormula
selectedCH2KernelSourceTheoremAt_of_selectedBoundaryPowerLawModelKernelFormula
selectedCH2KernelSourceTheoremAt_of_selectedGlobalPowerLawModelKernelFormula
```

Readout that should become meaningful once the packet is filled:

```text
SelectedCH2KernelSourcePacketForSelection.globalPowerLaw_modelKernel_eq_selectedBallFormula
```

Do not accept these proxies as completion evidence:

```text
GlobalBergmanPowerLaw.kernel_eq_model
ClosedFormEuclideanBergmanPowerLawData
FPLSelectedCH2BranchProvenance.boundaryPowerLaw_modelKernel_eq_globalPowerLaw_modelKernel
```

Those facts are useful.  They do not by themselves prove the selected
normalized-ball pulled-back formula for the selected global model kernel.

## 3. Generalized-forces source paper

Lean target:

```lean
theorem selectedCH2_forcesSourcePacket :
    SelectedCH2ForcesSourcePacket
```

Shortest constructor:

```lean
SelectedCH2ForcesSourcePacket.ofFieldObligations
```

Required field block:

```lean
SelectedCH2ForcesFieldObligations
```

The source theorem must prove that the intended generalized-forces hierarchy
has the response vocabulary and pull-through gates used by the `CH2` calculus.
The intended route is:

1. Choose the intended `GeneralizedForcesIntake` hierarchy.  This must be the
   hierarchy from the DRK/FPL generalized-forces paper, not a synthetic all
   `True` witness.
2. Instantiate the standard `q,u,A,Theta` response direction assignment through
   the Hermitian `CH2` source data.
3. Prove:
   ```text
   intake.sectorVocabularyAvailable
   intake.responseCalculusAvailable
   intake.noFluidRegularityTheoremClaimed
   ```
4. Prove the phase/radial response availability gates:
   ```text
   intake.phaseRadialBlocks.hAThetaAvailable
   intake.phaseRadialBlocks.tUAThetaAvailable
   ```
5. Construct the sector pull-through target:
   ```lean
   SectorPullThroughTarget intake.hierarchy
   ```
6. Prove the pull-through gates:
   ```text
   sectorPullThrough.connectionDirectionSplits
   sectorPullThrough.firstResponsePullsThrough
   sectorPullThrough.hAThetaPullsThrough
   sectorPullThrough.tUAThetaPullsThrough
   ```
7. Preserve scope: the source paper should retain
   `noFluidRegularityTheoremClaimed`.  The calculus supplies a response
   closure route; it does not claim a Navier-Stokes regularity theorem.

Readouts that should become meaningful once the packet is filled:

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

Do not accept these proxies as completion evidence:

```text
GeneralizedForcesIntake
PhaseRadialResponseBlocks
SectorPullThroughTarget
ForcesLocalPointwiseIdentitySourceTheorem
ForcesLocalPointwiseIdentitySourceProofQueue
```

Those records and targets name the gates.  Completion requires source proofs
that the intended exact-closure response hierarchy satisfies them.

## 4. Assembly source paper

Once the three subpackets exist, the assembly proof is meant to be short:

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

The selected-ladder capstone then follows by:

```lean
sourceTheoremForSelection_of_sourceSubpacketTriple
  (selectedCH2_sourceSubpacketTriple selection)
```

Equivalently:

```lean
sourceTheoremForSelection_of_sourceCertificatePacket
  (selectedCH2_sourcePacket selection)
```

The theorem-facing closure data follows by:

```lean
selectedCH2ClosureCalculusTheoremData_nonempty_of_sourceSubpackets
  (selectedCH2_boundarySourcePacket selection)
  (selectedCH2_kernelSourcePacket selection)
  selectedCH2_forcesSourcePacket
```

or by:

```lean
selectedCH2ClosureCalculusTheoremData_nonempty_of_sourceSubpacketTriple
  (selectedCH2_sourceSubpacketTriple selection)
```

## Proof acceptance checklist

A completion claim should include all of the following:

```text
selectedCH2_boundarySourcePacket
selectedCH2_kernelSourcePacket
selectedCH2_forcesSourcePacket
selectedCH2_sourceSubpacketTriple
selectedCH2_sourcePacket
```

The proof should also pass the current packet/triple equivalences:

```text
selectedCH2SourceCertificatePacketForSelection_iff_exists_subpackets
selectedCH2SourceSubpacketTripleForSelection_iff_sourceCertificatePacket
selectedCH2RawSourceTheoremForSelection_iff_sourceSubpacketTriple
```

and expose the proposition-level endpoint:

```text
SelectedCH2RawSourceTheoremForSelection selection
SelectedCH2ClosureCalculusSourceTheoremForSelection selection
SelectedCH2ClosureCalculusTheoremData
```

Minimal verification after adding source proofs:

```sh
cd /Users/socrates/projects/physics/fpl
LEAN_PATH=/Users/socrates/projects/physics/algebraic/formalization:/private/tmp/algebraic-olean \
/Users/socrates/.elan/bin/lake env lean \
  /Users/socrates/projects/physics/algebraic/formalization/Stage6SourceCertificatePacket.lean
```

Source review should also search for fake witnesses or placeholder proofs in
the new source files:

```sh
rg -n "sorry|admit|synthetic all-True|all True|trivial witness|placeholder" \
  /Users/socrates/projects/physics/algebraic \
  /Users/socrates/projects/physics/fpl
```
