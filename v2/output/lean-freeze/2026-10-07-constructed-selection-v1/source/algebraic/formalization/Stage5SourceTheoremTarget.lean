import Stage4FPLBoundaryBridge

/-!
# Stage 5 Source Theorem Target

This file exposes the theorem-source shape that remains after the checked
Hermitian/FPL bridge has been assembled.  Stage 4 defines the conditional
objects.  Stage 5 flattens the final obligation into one source theorem input:
one selected FPL branch provenance, the selected boundary formula source, the
selected-kernel formula source, the generalized-forces response data, and the
two anchoring proofs saying the boundary and kernel sources use that same
selected branch.

The file is checked as a local module rooted at `formalization/`:

```sh
cd /Users/socrates/projects/physics/fpl
mkdir -p /private/tmp/algebraic-olean
/Users/socrates/.elan/bin/lake env lean \
  -R /Users/socrates/projects/physics/algebraic/formalization \
  -o /private/tmp/algebraic-olean/Stage4FPLBoundaryBridge.olean \
  /Users/socrates/projects/physics/algebraic/formalization/Stage4FPLBoundaryBridge.lean
LEAN_PATH=/private/tmp/algebraic-olean \
/Users/socrates/.elan/bin/lake env lean \
  /Users/socrates/projects/physics/algebraic/formalization/Stage5SourceTheoremTarget.lean
```
-/

namespace Drk
namespace UniversalHermitianClosureGeometryCH2

universe u v

/-- Flattened final source theorem input for the selected `CH2` closure
calculus.

This is the preferred statement shape for the remaining source theorem.  It
does not ask the prover to first build the nested branch-response wrapper.
Instead it lists the actual source packages and generalized-forces fields that
must be supplied.  The constructors below then build
`SelectedCH2SingleBranchResponseFormulaInput` and hence the theorem-facing
`SelectedCH2ClosureCalculusTheoremData`. -/
structure SelectedCH2ClosureCalculusSourceTheoremInput
    (P : ReproductionProblem.{u}) where
  provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P
  boundaryFormulaSource :
    SelectedHeisenbergContactAngularFormulaInput.{u, v} P
  kernelFormulaSource :
    SelectedBallLeftNormalizedBranchFormulaInput.{u, v} P
  boundary_provenance_eq :
    boundaryFormulaSource.provenance = provenance
  kernel_provenance_eq :
    kernelFormulaSource.provenance = provenance
  intake : GeneralizedForces.GeneralizedForcesIntake.{u}
  sectorPullThrough :
    GeneralizedForces.SectorPullThroughTarget intake.hierarchy
  directionAssignment : HermitianCH2ResponseDirectionAssignment
  directionAssignment_is_standard :
    directionAssignment = standardHermitianCH2ResponseDirectionAssignment
  pairModulusFeedsRadialContrast : Prop
  triplePhaseFeedsAResponse : Prop
  boundaryContactFeedsResidueResponse : Prop
  sectorVocabularyAvailable_proof :
    intake.sectorVocabularyAvailable
  responseCalculusAvailable_proof :
    intake.responseCalculusAvailable
  noFluidRegularityTheoremClaimed_proof :
    intake.noFluidRegularityTheoremClaimed
  hAThetaAvailable_proof :
    intake.phaseRadialBlocks.hAThetaAvailable
  tUAThetaAvailable_proof :
    intake.phaseRadialBlocks.tUAThetaAvailable
  pairModulusFeedsRadialContrast_proof :
    pairModulusFeedsRadialContrast
  triplePhaseFeedsAResponse_proof :
    triplePhaseFeedsAResponse
  boundaryContactFeedsResidueResponse_proof :
    boundaryContactFeedsResidueResponse
  connectionDirectionSplits_proof :
    sectorPullThrough.connectionDirectionSplits
  firstResponsePullsThrough_proof :
    sectorPullThrough.firstResponsePullsThrough
  hAThetaPullsThrough_proof :
    sectorPullThrough.hAThetaPullsThrough
  tUAThetaPullsThrough_proof :
    sectorPullThrough.tUAThetaPullsThrough

namespace SelectedCH2ClosureCalculusSourceTheoremInput

variable {P : ReproductionProblem.{u}}
  (I : SelectedCH2ClosureCalculusSourceTheoremInput.{u, v} P)

/-- Build the flattened source theorem input from an already integrated
single-provenance branch response source. -/
noncomputable def ofSingleBranchResponseFormulaInput
    (S : SelectedCH2SingleBranchResponseFormulaInput.{u, v} P) :
    SelectedCH2ClosureCalculusSourceTheoremInput.{u, v} P where
  provenance := S.provenance
  boundaryFormulaSource := S.response.boundaryFormulaSource
  kernelFormulaSource := S.response.kernelFormulaSource
  boundary_provenance_eq := S.boundary_provenance_eq
  kernel_provenance_eq := S.kernel_provenance_eq
  intake := S.response.intake
  sectorPullThrough := S.response.sectorPullThrough
  directionAssignment := S.response.directionAssignment
  directionAssignment_is_standard :=
    S.response.directionAssignment_is_standard
  pairModulusFeedsRadialContrast :=
    S.response.pairModulusFeedsRadialContrast
  triplePhaseFeedsAResponse :=
    S.response.triplePhaseFeedsAResponse
  boundaryContactFeedsResidueResponse :=
    S.response.boundaryContactFeedsResidueResponse
  sectorVocabularyAvailable_proof :=
    S.response.sectorVocabularyAvailable_proof
  responseCalculusAvailable_proof :=
    S.response.responseCalculusAvailable_proof
  noFluidRegularityTheoremClaimed_proof :=
    S.response.noFluidRegularityTheoremClaimed_proof
  hAThetaAvailable_proof :=
    S.response.hAThetaAvailable_proof
  tUAThetaAvailable_proof :=
    S.response.tUAThetaAvailable_proof
  pairModulusFeedsRadialContrast_proof :=
    S.response.pairModulusFeedsRadialContrast_proof
  triplePhaseFeedsAResponse_proof :=
    S.response.triplePhaseFeedsAResponse_proof
  boundaryContactFeedsResidueResponse_proof :=
    S.response.boundaryContactFeedsResidueResponse_proof
  connectionDirectionSplits_proof :=
    S.response.connectionDirectionSplits_proof
  firstResponsePullsThrough_proof :=
    S.response.firstResponsePullsThrough_proof
  hAThetaPullsThrough_proof :=
    S.response.hAThetaPullsThrough_proof
  tUAThetaPullsThrough_proof :=
    S.response.tUAThetaPullsThrough_proof

/-- Build the flattened source theorem input from an integrated branch
response source and a named selected FPL provenance. -/
noncomputable def ofBranchResponseFormulaInput
    (R : SelectedCH2BranchResponseFormulaInput.{u, v} P)
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P)
    (hBoundary : R.boundaryFormulaSource.provenance = provenance)
    (hKernel : R.kernelFormulaSource.provenance = provenance) :
    SelectedCH2ClosureCalculusSourceTheoremInput.{u, v} P :=
  ofSingleBranchResponseFormulaInput
    ({ provenance := provenance
       response := R
       boundary_provenance_eq := hBoundary
       kernel_provenance_eq := hKernel } :
      SelectedCH2SingleBranchResponseFormulaInput.{u, v} P)

/-- Build the flattened source theorem input with the standard `q,u,A,Theta`
direction assignment filled by construction. -/
noncomputable def ofStandardDirection
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P)
    (boundaryFormulaSource :
      SelectedHeisenbergContactAngularFormulaInput.{u, v} P)
    (kernelFormulaSource :
      SelectedBallLeftNormalizedBranchFormulaInput.{u, v} P)
    (hBoundary : boundaryFormulaSource.provenance = provenance)
    (hKernel : kernelFormulaSource.provenance = provenance)
    (intake : GeneralizedForces.GeneralizedForcesIntake.{u})
    (sectorPullThrough :
      GeneralizedForces.SectorPullThroughTarget intake.hierarchy)
    (pairModulusFeedsRadialContrast : Prop)
    (triplePhaseFeedsAResponse : Prop)
    (boundaryContactFeedsResidueResponse : Prop)
    (sectorVocabularyAvailable_proof :
      intake.sectorVocabularyAvailable)
    (responseCalculusAvailable_proof :
      intake.responseCalculusAvailable)
    (noFluidRegularityTheoremClaimed_proof :
      intake.noFluidRegularityTheoremClaimed)
    (hAThetaAvailable_proof :
      intake.phaseRadialBlocks.hAThetaAvailable)
    (tUAThetaAvailable_proof :
      intake.phaseRadialBlocks.tUAThetaAvailable)
    (pairModulusFeedsRadialContrast_proof :
      pairModulusFeedsRadialContrast)
    (triplePhaseFeedsAResponse_proof :
      triplePhaseFeedsAResponse)
    (boundaryContactFeedsResidueResponse_proof :
      boundaryContactFeedsResidueResponse)
    (connectionDirectionSplits_proof :
      sectorPullThrough.connectionDirectionSplits)
    (firstResponsePullsThrough_proof :
      sectorPullThrough.firstResponsePullsThrough)
    (hAThetaPullsThrough_proof :
      sectorPullThrough.hAThetaPullsThrough)
    (tUAThetaPullsThrough_proof :
      sectorPullThrough.tUAThetaPullsThrough) :
    SelectedCH2ClosureCalculusSourceTheoremInput.{u, v} P :=
  ofBranchResponseFormulaInput
    (SelectedCH2BranchResponseFormulaInput.ofStandardDirection
      boundaryFormulaSource
      kernelFormulaSource
      intake
      sectorPullThrough
      pairModulusFeedsRadialContrast
      triplePhaseFeedsAResponse
      boundaryContactFeedsResidueResponse
      sectorVocabularyAvailable_proof
      responseCalculusAvailable_proof
      noFluidRegularityTheoremClaimed_proof
      hAThetaAvailable_proof
      tUAThetaAvailable_proof
      pairModulusFeedsRadialContrast_proof
      triplePhaseFeedsAResponse_proof
      boundaryContactFeedsResidueResponse_proof
      connectionDirectionSplits_proof
      firstResponsePullsThrough_proof
      hAThetaPullsThrough_proof
      tUAThetaPullsThrough_proof)
    provenance hBoundary hKernel

/-- Build the flattened source theorem input with the standard direction
assignment and canonical Hermitian response-channel labels filled by the
embedded selected-boundary and selected-kernel formula sources.

This is the preferred flattened source theorem constructor once the remaining
generalized-forces gates have been proved. -/
noncomputable def ofCanonicalResponseChannels
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P)
    (boundaryFormulaSource :
      SelectedHeisenbergContactAngularFormulaInput.{u, v} P)
    (kernelFormulaSource :
      SelectedBallLeftNormalizedBranchFormulaInput.{u, v} P)
    (hBoundary : boundaryFormulaSource.provenance = provenance)
    (hKernel : kernelFormulaSource.provenance = provenance)
    (intake : GeneralizedForces.GeneralizedForcesIntake.{u})
    (sectorPullThrough :
      GeneralizedForces.SectorPullThroughTarget intake.hierarchy)
    (sectorVocabularyAvailable_proof :
      intake.sectorVocabularyAvailable)
    (responseCalculusAvailable_proof :
      intake.responseCalculusAvailable)
    (noFluidRegularityTheoremClaimed_proof :
      intake.noFluidRegularityTheoremClaimed)
    (hAThetaAvailable_proof :
      intake.phaseRadialBlocks.hAThetaAvailable)
    (tUAThetaAvailable_proof :
      intake.phaseRadialBlocks.tUAThetaAvailable)
    (connectionDirectionSplits_proof :
      sectorPullThrough.connectionDirectionSplits)
    (firstResponsePullsThrough_proof :
      sectorPullThrough.firstResponsePullsThrough)
    (hAThetaPullsThrough_proof :
      sectorPullThrough.hAThetaPullsThrough)
    (tUAThetaPullsThrough_proof :
      sectorPullThrough.tUAThetaPullsThrough) :
    SelectedCH2ClosureCalculusSourceTheoremInput.{u, v} P :=
  ofBranchResponseFormulaInput
    (SelectedCH2BranchResponseFormulaInput.ofCanonicalResponseChannels
      boundaryFormulaSource
      kernelFormulaSource
      intake
      sectorPullThrough
      sectorVocabularyAvailable_proof
      responseCalculusAvailable_proof
      noFluidRegularityTheoremClaimed_proof
      hAThetaAvailable_proof
      tUAThetaAvailable_proof
      connectionDirectionSplits_proof
      firstResponsePullsThrough_proof
      hAThetaPullsThrough_proof
      tUAThetaPullsThrough_proof)
    provenance hBoundary hKernel

/-- Build the flattened source theorem input directly from the remaining
canonical boundary, kernel, and generalized-forces source data.

This is the most source-facing Stage 5 constructor: it assembles the selected
Heisenberg boundary package with canonical readout labels, the selected
Euclidean-ball kernel package with the preferred boundary power-law equality,
and then fills the canonical Hermitian response-channel labels.  The remaining
inputs are precisely the source facts still owned by the boundary chart, the
selected kernel source, and the generalized-forces paper. -/
noncomputable def ofCanonicalBoundaryKernelPowerLaw
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P)
    (chart : ULift.{u} HeisenbergBoundaryPoint ->
      provenance.standardContactResidue.angularData.point)
    (angularFactorFromCrossRatio :
      ULift.{u} HeisenbergBoundaryPoint ->
        ULift.{u} HeisenbergBoundaryPoint -> Prop)
    (angularFactorFromTriple :
      ULift.{u} HeisenbergBoundaryPoint ->
        ULift.{u} HeisenbergBoundaryPoint ->
          ULift.{u} HeisenbergBoundaryPoint -> Prop)
    (crossRatio_angularFactor_compatible :
      ∀ ξ η : ULift.{u} HeisenbergBoundaryPoint,
        angularFactorFromCrossRatio ξ η ->
          provenance.standardContactResidue.angularData.factor (chart ξ) =
            provenance.standardContactResidue.angularData.factor (chart η))
    (triple_angularFactor_compatible :
      ∀ ξ η ζ : ULift.{u} HeisenbergBoundaryPoint,
        angularFactorFromTriple ξ η ζ ->
          provenance.standardContactResidue.angularData.factor (chart ξ) =
            provenance.standardContactResidue.angularData.factor (chart ζ))
    (contactCarrierEquiv :
      provenance.standardContactResidue.angularData.point ≃
        provenance.standardContactResidue.storedStandardContactVolumeData.boundaryCarrier)
    (infinityDensity : ℝ)
    (chart_contactVolumeDensity_eq :
      ∀ ξ : ULift.{u} HeisenbergBoundaryPoint,
        provenance.standardContactResidue.storedStandardContactVolumeData.volumeDensity
          (contactCarrierEquiv (chart ξ)) =
            standardHeisenbergContactVolumeDensityCandidate infinityDensity ξ)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (closedForm_powerLaw_eq_selected :
      closedForm.toBoundaryPowerLawKernelData =
        provenance.boundaryModel.powerLaw)
    (closedForm_dimension_eq_two : closedForm.dimension = 2)
    (intake : GeneralizedForces.GeneralizedForcesIntake.{u})
    (sectorPullThrough :
      GeneralizedForces.SectorPullThroughTarget intake.hierarchy)
    (sectorVocabularyAvailable_proof :
      intake.sectorVocabularyAvailable)
    (responseCalculusAvailable_proof :
      intake.responseCalculusAvailable)
    (noFluidRegularityTheoremClaimed_proof :
      intake.noFluidRegularityTheoremClaimed)
    (hAThetaAvailable_proof :
      intake.phaseRadialBlocks.hAThetaAvailable)
    (tUAThetaAvailable_proof :
      intake.phaseRadialBlocks.tUAThetaAvailable)
    (connectionDirectionSplits_proof :
      sectorPullThrough.connectionDirectionSplits)
    (firstResponsePullsThrough_proof :
      sectorPullThrough.firstResponsePullsThrough)
    (hAThetaPullsThrough_proof :
      sectorPullThrough.hAThetaPullsThrough)
    (tUAThetaPullsThrough_proof :
      sectorPullThrough.tUAThetaPullsThrough) :
    SelectedCH2ClosureCalculusSourceTheoremInput.{u, v} P :=
  ofCanonicalResponseChannels
    provenance
    (SelectedHeisenbergContactAngularFormulaInput.ofCanonicalReadoutLabels
      provenance
      chart
      angularFactorFromCrossRatio
      angularFactorFromTriple
      crossRatio_angularFactor_compatible
      triple_angularFactor_compatible
      contactCarrierEquiv
      infinityDensity
      chart_contactVolumeDensity_eq)
    (SelectedBallLeftNormalizedBranchFormulaInput.ofCanonicalCartanBoundaryPowerLaw
      provenance
      closedForm
      closedForm_powerLaw_eq_selected
      closedForm_dimension_eq_two)
    rfl
    rfl
    intake
    sectorPullThrough
    sectorVocabularyAvailable_proof
    responseCalculusAvailable_proof
    noFluidRegularityTheoremClaimed_proof
    hAThetaAvailable_proof
    tUAThetaAvailable_proof
    connectionDirectionSplits_proof
    firstResponsePullsThrough_proof
    hAThetaPullsThrough_proof
    tUAThetaPullsThrough_proof

/-- The flattened source theorem input builds the integrated branch response
source. -/
noncomputable def toSelectedCH2BranchResponseFormulaInput :
    SelectedCH2BranchResponseFormulaInput.{u, v} P where
  boundaryFormulaSource := I.boundaryFormulaSource
  kernelFormulaSource := I.kernelFormulaSource
  intake := I.intake
  sectorPullThrough := I.sectorPullThrough
  directionAssignment := I.directionAssignment
  directionAssignment_is_standard := I.directionAssignment_is_standard
  pairModulusFeedsRadialContrast :=
    I.pairModulusFeedsRadialContrast
  triplePhaseFeedsAResponse := I.triplePhaseFeedsAResponse
  boundaryContactFeedsResidueResponse :=
    I.boundaryContactFeedsResidueResponse
  sectorVocabularyAvailable_proof :=
    I.sectorVocabularyAvailable_proof
  responseCalculusAvailable_proof :=
    I.responseCalculusAvailable_proof
  noFluidRegularityTheoremClaimed_proof :=
    I.noFluidRegularityTheoremClaimed_proof
  hAThetaAvailable_proof := I.hAThetaAvailable_proof
  tUAThetaAvailable_proof := I.tUAThetaAvailable_proof
  pairModulusFeedsRadialContrast_proof :=
    I.pairModulusFeedsRadialContrast_proof
  triplePhaseFeedsAResponse_proof :=
    I.triplePhaseFeedsAResponse_proof
  boundaryContactFeedsResidueResponse_proof :=
    I.boundaryContactFeedsResidueResponse_proof
  connectionDirectionSplits_proof :=
    I.connectionDirectionSplits_proof
  firstResponsePullsThrough_proof :=
    I.firstResponsePullsThrough_proof
  hAThetaPullsThrough_proof :=
    I.hAThetaPullsThrough_proof
  tUAThetaPullsThrough_proof :=
    I.tUAThetaPullsThrough_proof

/-- The flattened source theorem input builds the single-provenance final
source. -/
noncomputable def toSelectedCH2SingleBranchResponseFormulaInput :
    SelectedCH2SingleBranchResponseFormulaInput.{u, v} P where
  provenance := I.provenance
  response := I.toSelectedCH2BranchResponseFormulaInput
  boundary_provenance_eq := I.boundary_provenance_eq
  kernel_provenance_eq := I.kernel_provenance_eq

/-- The flattened source theorem input produces theorem-facing selected `CH2`
closure-calculus data. -/
noncomputable def toSelectedCH2ClosureCalculusTheoremData :
    SelectedCH2ClosureCalculusTheoremData.{u, v} P :=
  I.toSelectedCH2SingleBranchResponseFormulaInput.toSelectedCH2ClosureCalculusTheoremData

/-- The flattened source theorem input proves the embedded boundary and kernel
formula sources use the same selected FPL branch. -/
theorem boundaryProvenance_eq_kernelProvenance :
    I.boundaryFormulaSource.provenance =
      I.kernelFormulaSource.provenance :=
  I.toSelectedCH2SingleBranchResponseFormulaInput.boundaryProvenance_eq_kernelProvenance

/-- The flattened source theorem input anchors the selected-boundary formula
source in the named single selected FPL branch provenance. -/
theorem boundaryFormulaSource_provenance_eq :
    I.boundaryFormulaSource.provenance = I.provenance :=
  I.boundary_provenance_eq

/-- The flattened source theorem input anchors the selected-kernel formula
source in the named single selected FPL branch provenance. -/
theorem kernelFormulaSource_provenance_eq :
    I.kernelFormulaSource.provenance = I.provenance :=
  I.kernel_provenance_eq

/-- The flattened source theorem input exposes selected response theorem data. -/
noncomputable def toSelectedHermitianResponseTheoremData :
    SelectedHermitianResponseTheoremData.{u, v} P :=
  I.toSelectedCH2ClosureCalculusTheoremData.toSelectedHermitianResponseTheoremData

/-- Attach a filled local pointwise generalized-forces source to the flattened
source theorem endpoint, requiring that it uses exactly the selected Hermitian
response data produced by this endpoint. -/
noncomputable def toSelectedCH2ClosureCalculusLocalPointwiseForcesInput
    (forcesSource :
      HermitianForcesLocalPointwiseSourceInput.{u, v} P)
    (hResponseData :
      forcesSource.responseData =
        I.toSelectedHermitianResponseTheoremData) :
    SelectedCH2ClosureCalculusLocalPointwiseForcesInput.{u, v} P where
  closureData := I.toSelectedCH2ClosureCalculusTheoremData
  forcesSource := forcesSource
  responseData_eq := hResponseData

/-- The flattened source theorem input inherits the `H_ATheta` availability
gate. -/
theorem hAThetaAvailable :
    I.toSelectedHermitianResponseTheoremData.response.blocks.hAThetaAvailable :=
  SelectedCH2ClosureCalculusTheoremData.hAThetaAvailable
    I.toSelectedCH2ClosureCalculusTheoremData

/-- The flattened source theorem input inherits the `T_uATheta` availability
gate. -/
theorem tUAThetaAvailable :
    I.toSelectedHermitianResponseTheoremData.response.blocks.tUAThetaAvailable :=
  SelectedCH2ClosureCalculusTheoremData.tUAThetaAvailable
    I.toSelectedCH2ClosureCalculusTheoremData

/-- The flattened source theorem input records the standard `q,u,A,Theta`
response direction assignment. -/
theorem responseDirectionAssignment_standard :
    I.directionAssignment =
      standardHermitianCH2ResponseDirectionAssignment :=
  I.directionAssignment_is_standard

/-- The flattened source theorem input exposes the generalized-forces sector
vocabulary gate. -/
theorem sectorVocabularyAvailable :
    I.intake.sectorVocabularyAvailable :=
  I.sectorVocabularyAvailable_proof

/-- The flattened source theorem input exposes the generalized-forces
response-calculus gate. -/
theorem responseCalculusAvailable :
    I.intake.responseCalculusAvailable :=
  I.responseCalculusAvailable_proof

/-- The flattened source theorem input records that no fluid-regularity theorem
is claimed at this stage. -/
theorem noFluidRegularityTheoremClaimed :
    I.intake.noFluidRegularityTheoremClaimed :=
  I.noFluidRegularityTheoremClaimed_proof

/-- The flattened source theorem input exposes the connection-direction split
gate. -/
theorem connectionDirectionSplits :
    I.sectorPullThrough.connectionDirectionSplits :=
  I.connectionDirectionSplits_proof

/-- The flattened source theorem input exposes first-response pull-through. -/
theorem firstResponsePullsThrough :
    I.sectorPullThrough.firstResponsePullsThrough :=
  I.firstResponsePullsThrough_proof

/-- The flattened source theorem input exposes `H_ATheta` pull-through. -/
theorem hAThetaPullsThrough :
    I.sectorPullThrough.hAThetaPullsThrough :=
  I.hAThetaPullsThrough_proof

/-- The flattened source theorem input exposes `T_uATheta` pull-through. -/
theorem tUAThetaPullsThrough :
    I.sectorPullThrough.tUAThetaPullsThrough :=
  I.tUAThetaPullsThrough_proof

/-- The flattened source theorem input retains the pair-modulus
radial/contrast-response provenance assertion. -/
theorem pairModulusFeedsRadialContrast_readout :
    I.toSelectedHermitianResponseTheoremData.response.pairModulusFeedsRadialContrast :=
  SelectedCH2ClosureCalculusTheoremData.pairModulusFeedsRadialContrast
    I.toSelectedCH2ClosureCalculusTheoremData

/-- The flattened source theorem input retains the triple-phase `A`-response
provenance assertion. -/
theorem triplePhaseFeedsAResponse_readout :
    I.toSelectedHermitianResponseTheoremData.response.triplePhaseFeedsAResponse :=
  SelectedCH2ClosureCalculusTheoremData.triplePhaseFeedsAResponse
    I.toSelectedCH2ClosureCalculusTheoremData

/-- The flattened source theorem input retains the boundary-contact
residue-response provenance assertion. -/
theorem boundaryContactFeedsResidueResponse_readout :
    I.toSelectedHermitianResponseTheoremData.response.boundaryContactFeedsResidueResponse :=
  SelectedCH2ClosureCalculusTheoremData.boundaryContactFeedsResidueResponse
    I.toSelectedCH2ClosureCalculusTheoremData

/-- After conversion to theorem-facing data, the final endpoint still records
the standard `q,u,A,Theta` response-direction assignment. -/
theorem theoremData_responseDirectionAssignment_standard :
    I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.responseFormulaSource.directionAssignment =
      standardHermitianCH2ResponseDirectionAssignment :=
  SelectedCH2ClosureCalculusTheoremData.responseDirectionAssignment_standard
    I.toSelectedCH2ClosureCalculusTheoremData

/-- After conversion to theorem-facing data, the final endpoint still exposes
the generalized-forces sector-vocabulary gate. -/
theorem theoremData_sectorVocabularyAvailable :
    I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.responseFormulaSource.intake.sectorVocabularyAvailable :=
  SelectedCH2ClosureCalculusTheoremData.sectorVocabularyAvailable
    I.toSelectedCH2ClosureCalculusTheoremData

/-- After conversion to theorem-facing data, the final endpoint still exposes
the generalized-forces response-calculus gate. -/
theorem theoremData_responseCalculusAvailable :
    I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.responseFormulaSource.intake.responseCalculusAvailable :=
  SelectedCH2ClosureCalculusTheoremData.responseCalculusAvailable
    I.toSelectedCH2ClosureCalculusTheoremData

/-- After conversion to theorem-facing data, the final endpoint still records
that no fluid-regularity theorem is claimed at this stage. -/
theorem theoremData_noFluidRegularityTheoremClaimed :
    I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.responseFormulaSource.intake.noFluidRegularityTheoremClaimed :=
  SelectedCH2ClosureCalculusTheoremData.noFluidRegularityTheoremClaimed
    I.toSelectedCH2ClosureCalculusTheoremData

/-- After conversion to theorem-facing data, the final endpoint still exposes
the connection-direction split gate. -/
theorem theoremData_connectionDirectionSplits :
    I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.responseFormulaSource.sectorPullThrough.connectionDirectionSplits :=
  SelectedCH2ClosureCalculusTheoremData.connectionDirectionSplits
    I.toSelectedCH2ClosureCalculusTheoremData

/-- After conversion to theorem-facing data, the final endpoint still exposes
first-response pull-through. -/
theorem theoremData_firstResponsePullsThrough :
    I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.responseFormulaSource.sectorPullThrough.firstResponsePullsThrough :=
  SelectedCH2ClosureCalculusTheoremData.firstResponsePullsThrough
    I.toSelectedCH2ClosureCalculusTheoremData

/-- After conversion to theorem-facing data, the final endpoint still exposes
`H_ATheta` pull-through. -/
theorem theoremData_hAThetaPullsThrough :
    I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.responseFormulaSource.sectorPullThrough.hAThetaPullsThrough :=
  SelectedCH2ClosureCalculusTheoremData.hAThetaPullsThrough
    I.toSelectedCH2ClosureCalculusTheoremData

/-- After conversion to theorem-facing data, the final endpoint still exposes
`T_uATheta` pull-through. -/
theorem theoremData_tUAThetaPullsThrough :
    I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.responseFormulaSource.sectorPullThrough.tUAThetaPullsThrough :=
  SelectedCH2ClosureCalculusTheoremData.tUAThetaPullsThrough
    I.toSelectedCH2ClosureCalculusTheoremData

/-- After conversion to theorem-facing data, the final endpoint still inherits
the `H_ATheta` availability gate. -/
theorem theoremData_hAThetaAvailable :
    I.toSelectedCH2ClosureCalculusTheoremData.toSelectedHermitianResponseTheoremData.response.blocks.hAThetaAvailable :=
  SelectedCH2ClosureCalculusTheoremData.hAThetaAvailable
    I.toSelectedCH2ClosureCalculusTheoremData

/-- After conversion to theorem-facing data, the final endpoint still inherits
the `T_uATheta` availability gate. -/
theorem theoremData_tUAThetaAvailable :
    I.toSelectedCH2ClosureCalculusTheoremData.toSelectedHermitianResponseTheoremData.response.blocks.tUAThetaAvailable :=
  SelectedCH2ClosureCalculusTheoremData.tUAThetaAvailable
    I.toSelectedCH2ClosureCalculusTheoremData

/-- After conversion to theorem-facing data, the final endpoint still retains
the pair-modulus radial/contrast-response provenance assertion. -/
theorem theoremData_pairModulusFeedsRadialContrast :
    I.toSelectedCH2ClosureCalculusTheoremData.toSelectedHermitianResponseTheoremData.response.pairModulusFeedsRadialContrast :=
  SelectedCH2ClosureCalculusTheoremData.pairModulusFeedsRadialContrast
    I.toSelectedCH2ClosureCalculusTheoremData

/-- After conversion to theorem-facing data, the final endpoint still retains
the triple-phase `A`-response provenance assertion. -/
theorem theoremData_triplePhaseFeedsAResponse :
    I.toSelectedCH2ClosureCalculusTheoremData.toSelectedHermitianResponseTheoremData.response.triplePhaseFeedsAResponse :=
  SelectedCH2ClosureCalculusTheoremData.triplePhaseFeedsAResponse
    I.toSelectedCH2ClosureCalculusTheoremData

/-- After conversion to theorem-facing data, the final endpoint still retains
the boundary-contact residue-response provenance assertion. -/
theorem theoremData_boundaryContactFeedsResidueResponse :
    I.toSelectedCH2ClosureCalculusTheoremData.toSelectedHermitianResponseTheoremData.response.boundaryContactFeedsResidueResponse :=
  SelectedCH2ClosureCalculusTheoremData.boundaryContactFeedsResidueResponse
    I.toSelectedCH2ClosureCalculusTheoremData

/-- The flattened source theorem input exposes the selected boundary chart. -/
noncomputable def boundaryChart : BoundaryChartToFPL.{u, v} P :=
  I.toSelectedCH2ClosureCalculusTheoremData.boundaryChart

/-- The flattened source theorem input exposes the selected phase/contrast data.
-/
noncomputable def phaseContrast :
    SelectedBranchHermitianPhaseContrastData P :=
  I.toSelectedCH2ClosureCalculusTheoremData.phaseContrast

/-- The flattened source theorem input exposes the FPL boundary-contact bridge.
-/
noncomputable def boundaryContactBridge :
    BoundaryContactSpreadFPLBridge.{u, v} P :=
  I.toSelectedCH2ClosureCalculusTheoremData.boundaryContactBridge

/-- The flattened source theorem input exposes Euler-cancellation data for a
chosen realized branch. -/
noncomputable def toEulerCancellationData
    (realizedBranch : P.Point -> P.Point -> Prop) :
    NoFreeParameters.EulerCancellationData P :=
  I.toSelectedCH2ClosureCalculusTheoremData.toEulerCancellationData
    realizedBranch

/-- The flattened source theorem input gives pointwise Euler-defect cancellation
on a realized branch. -/
theorem eulerDefect_eq_zero
    (realizedBranch : P.Point -> P.Point -> Prop)
    {z w : P.Point} (hBranch : realizedBranch z w) :
    (I.toEulerCancellationData realizedBranch).eulerDefect z w = 0 :=
  SelectedCH2ClosureCalculusTheoremData.eulerDefect_eq_zero
    I.toSelectedCH2ClosureCalculusTheoremData realizedBranch hBranch

/-- The flattened source theorem input exposes the finite-chart Heisenberg
contact-density normalization. -/
theorem finite_contactVolumeDensity_eq_four
    (p : Complex × ℝ) :
    I.boundaryFormulaSource.toHeisenbergContactAngularSourceInput.heisenbergContactVolumeDensity
      (ULift.up (some p)) = 4 :=
  I.boundaryFormulaSource.finite_contactVolumeDensity_eq_four p

/-- The flattened source theorem input exposes the compactification-point
density convention. -/
theorem infinity_contactVolumeDensity_eq :
    I.boundaryFormulaSource.toHeisenbergContactAngularSourceInput.heisenbergContactVolumeDensity
      (ULift.up (none : HeisenbergBoundaryPoint)) =
        I.boundaryFormulaSource.infinityDensity :=
  I.boundaryFormulaSource.infinity_contactVolumeDensity_eq

/-- The flattened source theorem input exposes the selected-kernel
normalized-overlap factorization. -/
theorem selected_normalizedOverlap_eq_phase_contrast
    (z w : P.Point) :
    I.kernelFormulaSource.toSelectedBranchHermitianPhaseContrastData.overlap.normalizedOverlap z w =
      I.kernelFormulaSource.hermitianPairPhase z w *
        I.kernelFormulaSource.contrastProfile
          (I.kernelFormulaSource.selectedContrast z w) :=
  I.kernelFormulaSource.selected_normalizedOverlap_eq_phase_contrast z w

/-- The flattened source theorem input exposes the canonical left-normalized
power-ratio formula behind the selected-kernel normalized overlap. -/
theorem selected_normalizedOverlap_eq_leftNormalizedPowerRatio
    (z w : P.Point) :
    I.kernelFormulaSource.toSelectedBranchHermitianPhaseContrastData.overlap.normalizedOverlap z w =
      selectedBallLeftNormalizedPowerRatio I.kernelFormulaSource.closedForm z w :=
  I.kernelFormulaSource.selected_normalizedOverlap_eq_leftNormalizedPowerRatio z w

/-- The flattened source theorem input exposes diagonal normalization of the
selected-kernel normalized overlap. -/
theorem selected_normalizedOverlap_self (z : P.Point) :
    I.kernelFormulaSource.toSelectedBranchHermitianPhaseContrastData.overlap.normalizedOverlap
      z z = 1 :=
  I.kernelFormulaSource.selected_normalizedOverlap_self z

/-- The flattened source theorem input exposes center-left normalization of the
selected-kernel normalized overlap. -/
theorem selected_normalizedOverlap_center_left (w : P.Point) :
    I.kernelFormulaSource.toSelectedBranchHermitianPhaseContrastData.overlap.normalizedOverlap
      I.kernelFormulaSource.closedForm.center w = 1 :=
  I.kernelFormulaSource.selected_normalizedOverlap_center_left w

/-- The flattened source theorem input identifies the boundary contact residue
with the named single selected FPL branch. -/
theorem boundaryContactResidue_eq_singleProvenance :
    I.boundaryFormulaSource.toHeisenbergContactAngularSourceInput.contactResidue =
      I.provenance.standardContactResidue :=
  I.toSelectedCH2SingleBranchResponseFormulaInput.boundaryContactResidue_eq_singleProvenance

/-- The flattened source theorem input identifies the selected closed-form
kernel with the named single branch's boundary power-law kernel. -/
theorem closedForm_modelKernel_matches_singleBoundaryPowerLaw :
    I.kernelFormulaSource.closedForm.modelKernel =
      I.provenance.boundaryModel.powerLaw.modelKernel :=
  I.toSelectedCH2SingleBranchResponseFormulaInput.closedForm_modelKernel_matches_singleBoundaryPowerLaw

/-- The flattened source theorem input identifies the selected closed-form
exponent with the named single branch's boundary power-law exponent. -/
theorem closedForm_exponent_matches_singleBoundaryPowerLaw :
    I.kernelFormulaSource.closedForm.exponent =
      I.provenance.boundaryModel.powerLaw.exponent :=
  I.toSelectedCH2SingleBranchResponseFormulaInput.closedForm_exponent_matches_singleBoundaryPowerLaw

/-- The flattened source theorem input packages the selected closed-form
Euclidean ball kernel data as the named single branch's boundary power-law
kernel data. -/
theorem closedForm_toBoundaryPowerLawKernelData_eq_singleBoundaryPowerLaw :
    I.kernelFormulaSource.closedForm.toBoundaryPowerLawKernelData =
      I.provenance.boundaryModel.powerLaw :=
  I.toSelectedCH2SingleBranchResponseFormulaInput.closedForm_toBoundaryPowerLawKernelData_eq_singleBoundaryPowerLaw

/-- The flattened source theorem input exposes that the selected provenance has
canonical complex dimension two. -/
theorem selectedComplexDimension_eq_two :
    I.provenance.canonical.globalIdentification.curvature.complexDimension = 2 :=
  FPLSelectedCH2BranchProvenance.canonical_complexDimension_eq_two
    I.provenance

/-- The flattened source theorem input identifies the selected closed-form ball
dimension with the named single branch's canonical complex dimension. -/
theorem closedForm_dimension_matches_selectedComplexDimension :
    I.kernelFormulaSource.closedForm.dimension =
      I.provenance.canonical.globalIdentification.curvature.complexDimension := by
  calc
    I.kernelFormulaSource.closedForm.dimension =
        I.kernelFormulaSource.provenance.canonical.globalIdentification.curvature.complexDimension :=
      I.kernelFormulaSource.closedForm_dimension_matches_selectedComplexDimension
    _ = I.provenance.canonical.globalIdentification.curvature.complexDimension := by
      rw [I.kernel_provenance_eq]

/-- The flattened source theorem input exposes that the selected closed-form
ball is complex two-dimensional. -/
theorem closedForm_dimension_eq_two :
    I.kernelFormulaSource.closedForm.dimension = 2 := by
  rw [I.closedForm_dimension_matches_selectedComplexDimension]
  exact I.selectedComplexDimension_eq_two

/-- The flattened source theorem input exposes that the selected-boundary chart
is the projectivized standard Heisenberg lift. -/
theorem chart_is_projectivized_standardLift_readout :
    I.boundaryFormulaSource.chart_is_projectivized_standardLift :=
  I.boundaryFormulaSource.chart_is_projectivized_standardLift_readout

/-- The flattened source theorem input exposes that the selected-boundary
cross-ratio channel uses the standard Hermitian pairing. -/
theorem crossRatio_uses_standardPairing_readout :
    I.boundaryFormulaSource.crossRatio_uses_standardPairing :=
  I.boundaryFormulaSource.crossRatio_uses_standardPairing_readout

/-- The flattened source theorem input exposes that the selected-boundary
triple-product channel uses the standard Hermitian pairing. -/
theorem tripleProduct_uses_standardPairing_readout :
    I.boundaryFormulaSource.tripleProduct_uses_standardPairing :=
  I.boundaryFormulaSource.tripleProduct_uses_standardPairing_readout

/-- The flattened source theorem input exposes that the selected-boundary
angular factor is the standard boundary invariant. -/
theorem angularFactor_is_standardBoundaryInvariant_readout :
    I.boundaryFormulaSource.angularFactor_is_standardBoundaryInvariant :=
  I.boundaryFormulaSource.angularFactor_is_standardBoundaryInvariant_readout

/-- The flattened source theorem input exposes that the selected boundary
contact-carrier equivalence matches the stored standard contact-volume carrier. -/
theorem contactCarrierEquiv_matches_standardContactVolume_readout :
    I.boundaryFormulaSource.contactCarrierEquiv_matches_standardContactVolume :=
  I.boundaryFormulaSource.contactCarrierEquiv_matches_standardContactVolume_readout

/-- The flattened source theorem input exposes that the selected contact-density
readout is the analytic `theta wedge dtheta` density. -/
theorem contactDensity_is_theta_wedge_dtheta_readout :
    I.boundaryFormulaSource.contactDensity_is_theta_wedge_dtheta :=
  I.boundaryFormulaSource.contactDensity_is_theta_wedge_dtheta_readout

/-- The flattened source theorem input inherits nonzero selected standard
contact volume. -/
theorem selectedContactResidue_totalVolume_ne_zero :
    I.boundaryFormulaSource.toHeisenbergContactAngularSourceInput.contactResidue.storedStandardContactVolumeData.totalVolume ≠
      0 :=
  I.boundaryFormulaSource.selectedContactResidue_totalVolume_ne_zero

/-- The flattened source theorem input inherits the nonzero leading selected
contact-volume coefficient. -/
theorem selectedContactResidue_coefficient_ne_zero :
    I.boundaryFormulaSource.toHeisenbergContactAngularSourceInput.contactResidue.contactVolume.coefficient ≠
      0 :=
  I.boundaryFormulaSource.selectedContactResidue_coefficient_ne_zero

/-- The flattened source theorem input exposes that the boundary cross-ratio
readout is the standard compactified-Heisenberg cross ratio. -/
theorem boundaryCrossRatio_eq_standard
    (a b c d : ULift.{u} HeisenbergBoundaryPoint) :
    I.boundaryFormulaSource.toHeisenbergContactAngularSourceInput.toHeisenbergCRBoundaryChartData.boundaryCrossRatio
      a b c d =
        standardHeisenbergBoundaryCrossRatioULift a b c d :=
  I.boundaryFormulaSource.boundaryCrossRatio_eq_standard a b c d

/-- The flattened source theorem input exposes that the boundary triple-product
readout is the standard compactified-Heisenberg triple product. -/
theorem boundaryTripleProduct_eq_standard
    (a b c : ULift.{u} HeisenbergBoundaryPoint) :
    I.boundaryFormulaSource.toHeisenbergContactAngularSourceInput.toHeisenbergCRBoundaryChartData.boundaryTripleProduct
      a b c =
        standardHeisenbergBoundaryTripleProductULift a b c :=
  I.boundaryFormulaSource.boundaryTripleProduct_eq_standard a b c

/-- The flattened source theorem input exposes the infinity normalization for
the standard boundary triple product. -/
theorem boundaryTripleProduct_infinity_left
    (p q : Complex × ℝ) :
    I.boundaryFormulaSource.toHeisenbergContactAngularSourceInput.toHeisenbergCRBoundaryChartData.boundaryTripleProduct
      (ULift.up (none : HeisenbergBoundaryPoint))
      (ULift.up (some p)) (ULift.up (some q)) =
        - standardHeisenbergPairing (some p) (some q) := by
  calc
    I.boundaryFormulaSource.toHeisenbergContactAngularSourceInput.toHeisenbergCRBoundaryChartData.boundaryTripleProduct
        (ULift.up (none : HeisenbergBoundaryPoint))
        (ULift.up (some p)) (ULift.up (some q)) =
          standardHeisenbergBoundaryTripleProductULift
            (ULift.up (none : HeisenbergBoundaryPoint))
            (ULift.up (some p)) (ULift.up (some q)) :=
      I.boundaryTripleProduct_eq_standard
        (ULift.up (none : HeisenbergBoundaryPoint))
        (ULift.up (some p)) (ULift.up (some q))
    _ = - standardHeisenbergPairing (some p) (some q) :=
      standardHeisenbergBoundaryTripleProduct_infinity_left p q

/-- The flattened source theorem input exposes the infinity normalization for
the standard boundary cross ratio. -/
theorem boundaryCrossRatio_infinity_first
    (b c d : Complex × ℝ) :
    I.boundaryFormulaSource.toHeisenbergContactAngularSourceInput.toHeisenbergCRBoundaryChartData.boundaryCrossRatio
      (ULift.up (none : HeisenbergBoundaryPoint))
      (ULift.up (some b)) (ULift.up (some c)) (ULift.up (some d)) =
        standardHeisenbergPairing (some d) (some b) /
          standardHeisenbergPairing (some c) (some b) := by
  calc
    I.boundaryFormulaSource.toHeisenbergContactAngularSourceInput.toHeisenbergCRBoundaryChartData.boundaryCrossRatio
        (ULift.up (none : HeisenbergBoundaryPoint))
        (ULift.up (some b)) (ULift.up (some c)) (ULift.up (some d)) =
          standardHeisenbergBoundaryCrossRatioULift
            (ULift.up (none : HeisenbergBoundaryPoint))
            (ULift.up (some b)) (ULift.up (some c)) (ULift.up (some d)) :=
      I.boundaryCrossRatio_eq_standard
        (ULift.up (none : HeisenbergBoundaryPoint))
        (ULift.up (some b)) (ULift.up (some c)) (ULift.up (some d))
    _ = standardHeisenbergPairing (some d) (some b) /
          standardHeisenbergPairing (some c) (some b) :=
      standardHeisenbergBoundaryCrossRatio_infinity_first b c d

/-- The flattened source theorem input exposes the infinity normalization for
the standard boundary triple product in named finite-kernel form. -/
theorem boundaryTripleProduct_infinity_left_finiteKernel
    (p q : Complex × ℝ) :
    I.boundaryFormulaSource.toHeisenbergContactAngularSourceInput.toHeisenbergCRBoundaryChartData.boundaryTripleProduct
      (ULift.up (none : HeisenbergBoundaryPoint))
      (ULift.up (some p)) (ULift.up (some q)) =
        - standardFiniteHeisenbergPairKernel p q := by
  calc
    I.boundaryFormulaSource.toHeisenbergContactAngularSourceInput.toHeisenbergCRBoundaryChartData.boundaryTripleProduct
        (ULift.up (none : HeisenbergBoundaryPoint))
        (ULift.up (some p)) (ULift.up (some q)) =
          standardHeisenbergBoundaryTripleProductULift
            (ULift.up (none : HeisenbergBoundaryPoint))
            (ULift.up (some p)) (ULift.up (some q)) :=
      I.boundaryTripleProduct_eq_standard
        (ULift.up (none : HeisenbergBoundaryPoint))
        (ULift.up (some p)) (ULift.up (some q))
    _ = - standardFiniteHeisenbergPairKernel p q :=
      standardHeisenbergBoundaryTripleProduct_infinity_left_finiteKernel p q

/-- The flattened source theorem input exposes the infinity normalization for
the standard boundary cross ratio in named finite-kernel form. -/
theorem boundaryCrossRatio_infinity_first_finiteKernel
    (b c d : Complex × ℝ) :
    I.boundaryFormulaSource.toHeisenbergContactAngularSourceInput.toHeisenbergCRBoundaryChartData.boundaryCrossRatio
      (ULift.up (none : HeisenbergBoundaryPoint))
      (ULift.up (some b)) (ULift.up (some c)) (ULift.up (some d)) =
        standardFiniteHeisenbergPairKernel d b /
          standardFiniteHeisenbergPairKernel c b := by
  calc
    I.boundaryFormulaSource.toHeisenbergContactAngularSourceInput.toHeisenbergCRBoundaryChartData.boundaryCrossRatio
        (ULift.up (none : HeisenbergBoundaryPoint))
        (ULift.up (some b)) (ULift.up (some c)) (ULift.up (some d)) =
          standardHeisenbergBoundaryCrossRatioULift
            (ULift.up (none : HeisenbergBoundaryPoint))
            (ULift.up (some b)) (ULift.up (some c)) (ULift.up (some d)) :=
      I.boundaryCrossRatio_eq_standard
        (ULift.up (none : HeisenbergBoundaryPoint))
        (ULift.up (some b)) (ULift.up (some c)) (ULift.up (some d))
    _ = standardFiniteHeisenbergPairKernel d b /
          standardFiniteHeisenbergPairKernel c b :=
      standardHeisenbergBoundaryCrossRatio_infinity_first_finiteKernel b c d

/-- After conversion to theorem-facing data, the final endpoint still exposes
the finite-chart Heisenberg contact-density normalization. -/
theorem theoremData_finite_contactVolumeDensity_eq_four
    (p : Complex × ℝ) :
    I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.boundaryNaturalSource.source.heisenbergContactVolumeDensity
      (ULift.up (some p)) = 4 :=
  SelectedCH2ClosureCalculusTheoremData.finite_contactVolumeDensity_eq_four
    I.toSelectedCH2ClosureCalculusTheoremData p

/-- After conversion to theorem-facing data, the final endpoint still exposes
the compactification-point density convention. -/
theorem theoremData_infinity_contactVolumeDensity_eq :
    I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.boundaryNaturalSource.source.heisenbergContactVolumeDensity
      (ULift.up (none : HeisenbergBoundaryPoint)) =
        I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.boundaryNaturalSource.infinityDensity :=
  SelectedCH2ClosureCalculusTheoremData.infinity_contactVolumeDensity_eq
    I.toSelectedCH2ClosureCalculusTheoremData

/-- After conversion to theorem-facing data, the final endpoint still exposes
that the selected-boundary chart is the projectivized standard lift. -/
theorem theoremData_chart_is_projectivized_standardLift_readout :
    I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.boundaryNaturalSource.chart_is_projectivized_standardLift :=
  SelectedCH2ClosureCalculusTheoremData.chart_is_projectivized_standardLift_readout
    I.toSelectedCH2ClosureCalculusTheoremData

/-- After conversion to theorem-facing data, the final endpoint still exposes
that the boundary cross-ratio channel uses the standard Hermitian pairing. -/
theorem theoremData_crossRatio_uses_standardPairing_readout :
    I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.boundaryNaturalSource.crossRatio_uses_standardPairing :=
  SelectedCH2ClosureCalculusTheoremData.crossRatio_uses_standardPairing_readout
    I.toSelectedCH2ClosureCalculusTheoremData

/-- After conversion to theorem-facing data, the final endpoint still exposes
that the boundary triple-product channel uses the standard Hermitian pairing.
-/
theorem theoremData_tripleProduct_uses_standardPairing_readout :
    I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.boundaryNaturalSource.tripleProduct_uses_standardPairing :=
  SelectedCH2ClosureCalculusTheoremData.tripleProduct_uses_standardPairing_readout
    I.toSelectedCH2ClosureCalculusTheoremData

/-- After conversion to theorem-facing data, the final endpoint still exposes
that the selected boundary angular factor is sourced from standard boundary
invariants. -/
theorem theoremData_angularFactor_is_standardBoundaryInvariant_readout :
    I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.boundaryNaturalSource.angularFactor_is_standardBoundaryInvariant :=
  SelectedCH2ClosureCalculusTheoremData.angularFactor_is_standardBoundaryInvariant_readout
    I.toSelectedCH2ClosureCalculusTheoremData

/-- After conversion to theorem-facing data, the final endpoint still exposes
that the contact-carrier equivalence matches the stored standard
contact-volume carrier. -/
theorem theoremData_contactCarrierEquiv_matches_standardContactVolume_readout :
    I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.boundaryNaturalSource.contactCarrierEquiv_matches_standardContactVolume :=
  SelectedCH2ClosureCalculusTheoremData.contactCarrierEquiv_matches_standardContactVolume_readout
    I.toSelectedCH2ClosureCalculusTheoremData

/-- After conversion to theorem-facing data, the final endpoint still exposes
the analytic `theta wedge dtheta` contact-density interpretation. -/
theorem theoremData_contactDensity_is_theta_wedge_dtheta_readout :
    I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.boundaryNaturalSource.contactDensity_is_theta_wedge_dtheta :=
  SelectedCH2ClosureCalculusTheoremData.contactDensity_is_theta_wedge_dtheta_readout
    I.toSelectedCH2ClosureCalculusTheoremData

/-- After conversion to theorem-facing data, the final endpoint still inherits
nonzero selected standard contact volume. -/
theorem theoremData_selectedContactResidue_totalVolume_ne_zero :
    I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.boundaryNaturalSource.source.contactResidue.storedStandardContactVolumeData.totalVolume ≠
      0 :=
  SelectedCH2ClosureCalculusTheoremData.selectedContactResidue_totalVolume_ne_zero
    I.toSelectedCH2ClosureCalculusTheoremData

/-- After conversion to theorem-facing data, the final endpoint still inherits
the nonzero leading selected contact-volume coefficient. -/
theorem theoremData_selectedContactResidue_coefficient_ne_zero :
    I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.boundaryNaturalSource.source.contactResidue.contactVolume.coefficient ≠
      0 :=
  SelectedCH2ClosureCalculusTheoremData.selectedContactResidue_coefficient_ne_zero
    I.toSelectedCH2ClosureCalculusTheoremData

/-- After conversion to theorem-facing data, the final endpoint still exposes
the standard compactified-Heisenberg boundary cross ratio. -/
theorem theoremData_boundaryCrossRatio_eq_standard
    (a b c d : ULift.{u} HeisenbergBoundaryPoint) :
    I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.boundaryNaturalSource.source.toHeisenbergCRBoundaryChartData.boundaryCrossRatio
      a b c d =
        standardHeisenbergBoundaryCrossRatioULift a b c d :=
  SelectedCH2ClosureCalculusTheoremData.boundaryCrossRatio_eq_standard
    I.toSelectedCH2ClosureCalculusTheoremData a b c d

/-- After conversion to theorem-facing data, the final endpoint still exposes
the standard compactified-Heisenberg boundary triple product. -/
theorem theoremData_boundaryTripleProduct_eq_standard
    (a b c : ULift.{u} HeisenbergBoundaryPoint) :
    I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.boundaryNaturalSource.source.toHeisenbergCRBoundaryChartData.boundaryTripleProduct
      a b c =
        standardHeisenbergBoundaryTripleProductULift a b c :=
  SelectedCH2ClosureCalculusTheoremData.boundaryTripleProduct_eq_standard
    I.toSelectedCH2ClosureCalculusTheoremData a b c

/-- After conversion to theorem-facing data, the final endpoint still exposes
the infinity normalization for the standard boundary triple product. -/
theorem theoremData_boundaryTripleProduct_infinity_left
    (p q : Complex × ℝ) :
    I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.boundaryNaturalSource.source.toHeisenbergCRBoundaryChartData.boundaryTripleProduct
      (ULift.up (none : HeisenbergBoundaryPoint))
      (ULift.up (some p)) (ULift.up (some q)) =
        - standardHeisenbergPairing (some p) (some q) :=
  SelectedCH2ClosureCalculusTheoremData.boundaryTripleProduct_infinity_left
    I.toSelectedCH2ClosureCalculusTheoremData p q

/-- After conversion to theorem-facing data, the final endpoint still exposes
the infinity normalization for the standard boundary cross ratio. -/
theorem theoremData_boundaryCrossRatio_infinity_first
    (b c d : Complex × ℝ) :
    I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.boundaryNaturalSource.source.toHeisenbergCRBoundaryChartData.boundaryCrossRatio
      (ULift.up (none : HeisenbergBoundaryPoint))
      (ULift.up (some b)) (ULift.up (some c)) (ULift.up (some d)) =
        standardHeisenbergPairing (some d) (some b) /
          standardHeisenbergPairing (some c) (some b) :=
  SelectedCH2ClosureCalculusTheoremData.boundaryCrossRatio_infinity_first
    I.toSelectedCH2ClosureCalculusTheoremData b c d

/-- After conversion to theorem-facing data, the final endpoint still exposes
the infinity normalization for the standard boundary triple product in named
finite-kernel form. -/
theorem theoremData_boundaryTripleProduct_infinity_left_finiteKernel
    (p q : Complex × ℝ) :
    I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.boundaryNaturalSource.source.toHeisenbergCRBoundaryChartData.boundaryTripleProduct
      (ULift.up (none : HeisenbergBoundaryPoint))
      (ULift.up (some p)) (ULift.up (some q)) =
        - standardFiniteHeisenbergPairKernel p q :=
  SelectedCH2ClosureCalculusTheoremData.boundaryTripleProduct_infinity_left_finiteKernel
    I.toSelectedCH2ClosureCalculusTheoremData p q

/-- After conversion to theorem-facing data, the final endpoint still exposes
the infinity normalization for the standard boundary cross ratio in named
finite-kernel form. -/
theorem theoremData_boundaryCrossRatio_infinity_first_finiteKernel
    (b c d : Complex × ℝ) :
    I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.boundaryNaturalSource.source.toHeisenbergCRBoundaryChartData.boundaryCrossRatio
      (ULift.up (none : HeisenbergBoundaryPoint))
      (ULift.up (some b)) (ULift.up (some c)) (ULift.up (some d)) =
        standardFiniteHeisenbergPairKernel d b /
          standardFiniteHeisenbergPairKernel c b :=
  SelectedCH2ClosureCalculusTheoremData.boundaryCrossRatio_infinity_first_finiteKernel
    I.toSelectedCH2ClosureCalculusTheoremData b c d

/-- The flattened source theorem input exposes the checked nonzero selected-ball
pair base theorem on the open Euclidean ball. -/
theorem pairBase_ne_zero (z w : P.Point) :
    selectedBallHermitianPairBase I.kernelFormulaSource.closedForm z w ≠ 0 :=
  I.kernelFormulaSource.pairBase_ne_zero z w

/-- The flattened source theorem input exposes Hermitian symmetry of the
selected-ball pair base. -/
theorem pairBase_conj_symm (z w : P.Point) :
    selectedBallHermitianPairBase I.kernelFormulaSource.closedForm w z =
      star (selectedBallHermitianPairBase I.kernelFormulaSource.closedForm z w) :=
  selectedBallHermitianPairBase_conj_symm
    I.kernelFormulaSource.closedForm z w

/-- The flattened source theorem input exposes center-left normalization of the
selected-ball pair base. -/
theorem pairBase_center_left (w : P.Point) :
    selectedBallHermitianPairBase I.kernelFormulaSource.closedForm
      I.kernelFormulaSource.closedForm.center w = 1 :=
  selectedBallHermitianPairBase_center_left
    I.kernelFormulaSource.closedForm w

/-- The flattened source theorem input exposes center-right normalization of
the selected-ball pair base. -/
theorem pairBase_center_right (z : P.Point) :
    selectedBallHermitianPairBase I.kernelFormulaSource.closedForm z
      I.kernelFormulaSource.closedForm.center = 1 :=
  selectedBallHermitianPairBase_center_right
    I.kernelFormulaSource.closedForm z

/-- The flattened source theorem input exposes nonzero selected-ball diagonal
bases. -/
theorem diagonalBase_ne_zero (z : P.Point) :
    selectedBallHermitianDiagonalBase I.kernelFormulaSource.closedForm z ≠ 0 :=
  I.kernelFormulaSource.diagonalBase_ne_zero z

/-- The flattened source theorem input exposes center normalization of the
selected-ball diagonal base. -/
theorem diagonalBase_center :
    selectedBallHermitianDiagonalBase I.kernelFormulaSource.closedForm
      I.kernelFormulaSource.closedForm.center = 1 :=
  selectedBallHermitianDiagonalBase_center
    I.kernelFormulaSource.closedForm

/-- The flattened source theorem input exposes that the reproduction kernel is
the selected Euclidean closed-form model kernel. -/
theorem closedForm_kernel_eq_model :
    P.Kernel = I.kernelFormulaSource.closedForm.modelKernel :=
  I.kernelFormulaSource.closedForm_kernel_eq_model

/-- The flattened source theorem input exposes Hermitian symmetry of the
selected Euclidean closed-form model kernel. -/
theorem closedForm_modelKernel_hermitian (z w : P.Point) :
    I.kernelFormulaSource.closedForm.modelKernel w z =
      star (I.kernelFormulaSource.closedForm.modelKernel z w) :=
  I.kernelFormulaSource.closedForm_modelKernel_hermitian z w

/-- The flattened source theorem input exposes left center-normalization of the
selected Euclidean closed-form model kernel. -/
theorem closedForm_modelKernel_center_left (w : P.Point) :
    I.kernelFormulaSource.closedForm.modelKernel
      I.kernelFormulaSource.closedForm.center w = 1 :=
  I.kernelFormulaSource.closedForm_modelKernel_center_left w

/-- The flattened source theorem input exposes right center-normalization of the
selected Euclidean closed-form model kernel. -/
theorem closedForm_modelKernel_center_right (z : P.Point) :
    I.kernelFormulaSource.closedForm.modelKernel z
      I.kernelFormulaSource.closedForm.center = 1 :=
  I.kernelFormulaSource.closedForm_modelKernel_center_right z

/-- The flattened source theorem input exposes nonzero diagonal of the selected
Euclidean closed-form model kernel. -/
theorem closedForm_modelKernel_diag_ne_zero (z : P.Point) :
    I.kernelFormulaSource.closedForm.modelKernel z z ≠ 0 :=
  I.kernelFormulaSource.closedForm_modelKernel_diag_ne_zero z

/-- The flattened source theorem input exposes that the selected Euclidean
closed-form model kernel is the selected-ball pair base raised to the power-law
exponent. -/
theorem closedForm_modelKernel_eq_pairBase_power (z w : P.Point) :
    I.kernelFormulaSource.closedForm.modelKernel z w =
      selectedBallHermitianPairBase I.kernelFormulaSource.closedForm z w ^
        (-(I.kernelFormulaSource.closedForm.exponent : Int)) :=
  I.kernelFormulaSource.closedForm_modelKernel_eq_pairBase_power z w

/-- The flattened source theorem input exposes that the selected Euclidean
closed-form model diagonal is the selected-ball diagonal base raised to the
power-law exponent. -/
theorem closedForm_modelKernel_diag_eq_diagonalBase_power (z : P.Point) :
    I.kernelFormulaSource.closedForm.modelKernel z z =
      selectedBallHermitianDiagonalBase I.kernelFormulaSource.closedForm z ^
        (-(I.kernelFormulaSource.closedForm.exponent : Int)) :=
  I.kernelFormulaSource.closedForm_modelKernel_diag_eq_diagonalBase_power z

/-- The flattened source theorem input exposes diagonal normalization of the
selected-ball left-normalized power ratio. -/
theorem selectedBallLeftNormalizedPowerRatio_self_readout (z : P.Point) :
    selectedBallLeftNormalizedPowerRatio I.kernelFormulaSource.closedForm z z =
      1 :=
  _root_.Drk.UniversalHermitianClosureGeometryCH2.selectedBallLeftNormalizedPowerRatio_self
    I.kernelFormulaSource.closedForm z

/-- The flattened source theorem input exposes center-left normalization of the
selected-ball left-normalized power ratio. -/
theorem selectedBallLeftNormalizedPowerRatio_center_left_readout (w : P.Point) :
    selectedBallLeftNormalizedPowerRatio I.kernelFormulaSource.closedForm
      I.kernelFormulaSource.closedForm.center w = 1 :=
  _root_.Drk.UniversalHermitianClosureGeometryCH2.selectedBallLeftNormalizedPowerRatio_center_left
    I.kernelFormulaSource.closedForm w

/-- The flattened source theorem input exposes that pair modulus is the absolute
selected-ball pair base. -/
theorem pairModulus_is_abs_pairBase_readout :
    I.kernelFormulaSource.pairModulus_is_abs_pairBase :=
  I.kernelFormulaSource.pairModulus_is_abs_pairBase_proof

/-- The flattened source theorem input exposes that the left radial weight is the
selected-ball diagonal base. -/
theorem leftRadialWeight_is_diagonalBase_readout :
    I.kernelFormulaSource.leftRadialWeight_is_diagonalBase :=
  I.kernelFormulaSource.leftRadialWeight_is_diagonalBase_proof

/-- The flattened source theorem input exposes that the selected contrast
coordinate packages pair modulus and left radial weight. -/
theorem selectedContrast_is_pairModulus_div_leftRadial_readout :
    I.kernelFormulaSource.selectedContrast_is_pairModulus_div_leftRadial :=
  I.kernelFormulaSource.selectedContrast_is_pairModulus_div_leftRadial_proof

/-- The flattened source theorem input exposes that pair phase is the unit
selected-ball pair-base power. -/
theorem pairPhase_is_unitPairBase_power_readout :
    I.kernelFormulaSource.pairPhase_is_unitPairBase_power :=
  I.kernelFormulaSource.pairPhase_is_unitPairBase_power_proof

/-- The flattened source theorem input exposes that the selected contrast profile
is the power-law profile. -/
theorem contrastProfile_is_powerLaw_readout :
    I.kernelFormulaSource.contrastProfile_is_powerLaw :=
  I.kernelFormulaSource.contrastProfile_is_powerLaw_proof

/-- The flattened source theorem input exposes that the triple-phase readout is
the Cartan-product readout. -/
theorem triplePhase_is_cartanProduct_readout :
    I.kernelFormulaSource.triplePhase_is_cartanProduct :=
  I.kernelFormulaSource.triplePhase_is_cartanProduct_proof

/-- The flattened source theorem input exposes that the natural kernel
factorization uses the named pair, radial, phase, contrast, and triple readouts. -/
theorem naturalFactorizationUsesTheseReadouts_readout :
    I.kernelFormulaSource.naturalFactorizationUsesTheseReadouts :=
  I.kernelFormulaSource.naturalFactorizationUsesTheseReadouts_proof

/-- After conversion to theorem-facing data, the final endpoint still exposes
nonzero selected-ball pair bases. -/
theorem theoremData_pairBase_ne_zero (z w : P.Point) :
    selectedBallHermitianPairBase
      I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.kernelNaturalSource.formula.closedForm
      z w ≠ 0 :=
  SelectedCH2ClosureCalculusTheoremData.pairBase_ne_zero
    I.toSelectedCH2ClosureCalculusTheoremData z w

/-- After conversion to theorem-facing data, the final endpoint still exposes
conjugate symmetry of the selected-ball pair base. -/
theorem theoremData_pairBase_conj_symm (z w : P.Point) :
    selectedBallHermitianPairBase
      I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.kernelNaturalSource.formula.closedForm
      w z =
        star
          (selectedBallHermitianPairBase
            I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.kernelNaturalSource.formula.closedForm
            z w) :=
  SelectedCH2ClosureCalculusTheoremData.pairBase_conj_symm
    I.toSelectedCH2ClosureCalculusTheoremData z w

/-- After conversion to theorem-facing data, the final endpoint still exposes
center-left normalization of the selected-ball pair base. -/
theorem theoremData_pairBase_center_left (w : P.Point) :
    selectedBallHermitianPairBase
      I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.kernelNaturalSource.formula.closedForm
      I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.kernelNaturalSource.formula.closedForm.center
      w = 1 :=
  SelectedCH2ClosureCalculusTheoremData.pairBase_center_left
    I.toSelectedCH2ClosureCalculusTheoremData w

/-- After conversion to theorem-facing data, the final endpoint still exposes
center-right normalization of the selected-ball pair base. -/
theorem theoremData_pairBase_center_right (z : P.Point) :
    selectedBallHermitianPairBase
      I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.kernelNaturalSource.formula.closedForm
      z
      I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.kernelNaturalSource.formula.closedForm.center =
        1 :=
  SelectedCH2ClosureCalculusTheoremData.pairBase_center_right
    I.toSelectedCH2ClosureCalculusTheoremData z

/-- After conversion to theorem-facing data, the final endpoint still exposes
nonzero selected-ball diagonal bases. -/
theorem theoremData_diagonalBase_ne_zero (z : P.Point) :
    selectedBallHermitianDiagonalBase
      I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.kernelNaturalSource.formula.closedForm
      z ≠ 0 :=
  SelectedCH2ClosureCalculusTheoremData.diagonalBase_ne_zero
    I.toSelectedCH2ClosureCalculusTheoremData z

/-- After conversion to theorem-facing data, the final endpoint still exposes
center normalization of the selected-ball diagonal base. -/
theorem theoremData_diagonalBase_center :
    selectedBallHermitianDiagonalBase
      I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.kernelNaturalSource.formula.closedForm
      I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.kernelNaturalSource.formula.closedForm.center =
        1 :=
  SelectedCH2ClosureCalculusTheoremData.diagonalBase_center
    I.toSelectedCH2ClosureCalculusTheoremData

/-- After conversion to theorem-facing data, the final endpoint still exposes
diagonal normalization of the selected-ball left-normalized power ratio. -/
theorem theoremData_selectedBallLeftNormalizedPowerRatio_self_readout
    (z : P.Point) :
    selectedBallLeftNormalizedPowerRatio
      I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.kernelNaturalSource.formula.closedForm
      z z = 1 :=
  SelectedCH2ClosureCalculusTheoremData.selectedBallLeftNormalizedPowerRatio_self_readout
    I.toSelectedCH2ClosureCalculusTheoremData z

/-- After conversion to theorem-facing data, the final endpoint still exposes
center-left normalization of the selected-ball left-normalized power ratio. -/
theorem theoremData_selectedBallLeftNormalizedPowerRatio_center_left_readout
    (w : P.Point) :
    selectedBallLeftNormalizedPowerRatio
      I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.kernelNaturalSource.formula.closedForm
      I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.kernelNaturalSource.formula.closedForm.center
      w = 1 :=
  SelectedCH2ClosureCalculusTheoremData.selectedBallLeftNormalizedPowerRatio_center_left_readout
    I.toSelectedCH2ClosureCalculusTheoremData w

/-- After conversion to theorem-facing data, the final endpoint still exposes
that pair modulus is the absolute selected-ball pair base. -/
theorem theoremData_pairModulus_is_abs_pairBase_readout :
    I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.kernelNaturalSource.pairModulus_is_abs_pairBase :=
  SelectedCH2ClosureCalculusTheoremData.pairModulus_is_abs_pairBase_readout
    I.toSelectedCH2ClosureCalculusTheoremData

/-- After conversion to theorem-facing data, the final endpoint still exposes
that the left radial weight is the selected-ball diagonal base. -/
theorem theoremData_leftRadialWeight_is_diagonalBase_readout :
    I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.kernelNaturalSource.leftRadialWeight_is_diagonalBase :=
  SelectedCH2ClosureCalculusTheoremData.leftRadialWeight_is_diagonalBase_readout
    I.toSelectedCH2ClosureCalculusTheoremData

/-- After conversion to theorem-facing data, the final endpoint still exposes
that the selected contrast coordinate packages pair modulus and left radial
weight. -/
theorem theoremData_selectedContrast_is_pairModulus_div_leftRadial_readout :
    I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.kernelNaturalSource.selectedContrast_is_pairModulus_div_leftRadial :=
  SelectedCH2ClosureCalculusTheoremData.selectedContrast_is_pairModulus_div_leftRadial_readout
    I.toSelectedCH2ClosureCalculusTheoremData

/-- After conversion to theorem-facing data, the final endpoint still exposes
that pair phase is the unit selected-ball pair-base power. -/
theorem theoremData_pairPhase_is_unitPairBase_power_readout :
    I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.kernelNaturalSource.pairPhase_is_unitPairBase_power :=
  SelectedCH2ClosureCalculusTheoremData.pairPhase_is_unitPairBase_power_readout
    I.toSelectedCH2ClosureCalculusTheoremData

/-- After conversion to theorem-facing data, the final endpoint still exposes
that the selected contrast profile is the power-law profile. -/
theorem theoremData_contrastProfile_is_powerLaw_readout :
    I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.kernelNaturalSource.contrastProfile_is_powerLaw :=
  SelectedCH2ClosureCalculusTheoremData.contrastProfile_is_powerLaw_readout
    I.toSelectedCH2ClosureCalculusTheoremData

/-- After conversion to theorem-facing data, the final endpoint still exposes
that the triple-phase readout is the Cartan-product readout. -/
theorem theoremData_triplePhase_is_cartanProduct_readout :
    I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.kernelNaturalSource.triplePhase_is_cartanProduct :=
  SelectedCH2ClosureCalculusTheoremData.triplePhase_is_cartanProduct_readout
    I.toSelectedCH2ClosureCalculusTheoremData

/-- After conversion to theorem-facing data, the final endpoint still exposes
that the natural kernel factorization uses the named pair, radial, phase,
contrast, and triple readouts. -/
theorem theoremData_naturalFactorizationUsesTheseReadouts_readout :
    I.toSelectedCH2ClosureCalculusTheoremData.naturalSource.kernelNaturalSource.naturalFactorizationUsesTheseReadouts :=
  SelectedCH2ClosureCalculusTheoremData.naturalFactorizationUsesTheseReadouts_readout
    I.toSelectedCH2ClosureCalculusTheoremData

/-- The flattened source theorem input exposes the selected FPL boundary
power-law equality with the reproduction kernel. -/
theorem selectedBoundaryPowerLaw_kernel_eq :
    P.Kernel = I.provenance.boundaryModel.powerLaw.modelKernel :=
  FPLSelectedCH2BranchProvenance.boundaryPowerLaw_kernel_eq I.provenance

/-- The flattened source theorem input exposes that the selected closed-form
model kernel also matches the named selected global Bergman power-law kernel. -/
theorem closedForm_modelKernel_matches_singleGlobalPowerLaw :
    I.kernelFormulaSource.closedForm.modelKernel =
      (FPLSelectedCH2BranchProvenance.globalPowerLaw
        I.provenance).powerLaw.modelKernel := by
  calc
    I.kernelFormulaSource.closedForm.modelKernel =
        (FPLSelectedCH2BranchProvenance.globalPowerLaw
          I.kernelFormulaSource.provenance).powerLaw.modelKernel :=
      I.kernelFormulaSource.closedForm_modelKernel_matches_globalPowerLaw
    _ = (FPLSelectedCH2BranchProvenance.globalPowerLaw
        I.provenance).powerLaw.modelKernel := by
      rw [I.kernel_provenance_eq]

/-- The flattened source theorem input exposes the nonzero selected closed-form
exponent. -/
theorem closedForm_exponent_ne_zero :
    I.kernelFormulaSource.closedForm.exponent ≠ 0 :=
  I.kernelFormulaSource.toProvenancedSelectedBallLeftNormalizedSourceInput.closedForm_exponent_ne_zero

/-- The flattened source theorem input exposes the nonzero selected FPL boundary
power-law exponent. -/
theorem boundaryPowerLaw_exponent_ne_zero :
    I.provenance.boundaryModel.powerLaw.exponent ≠ 0 :=
  FPLSelectedCH2BranchProvenance.boundaryPowerLaw_exponent_ne_zero
    I.provenance

/-- Source theorem endpoint: a filled flattened source input is enough to build
selected `CH2` closure-calculus theorem data. -/
theorem selectedCH2ClosureCalculusTheoremData_exists :
    ∃ T : SelectedCH2ClosureCalculusTheoremData.{u, v} P,
      T = I.toSelectedCH2ClosureCalculusTheoremData :=
  ⟨I.toSelectedCH2ClosureCalculusTheoremData, rfl⟩

end SelectedCH2ClosureCalculusSourceTheoremInput

/-- Boundary-side source certificate for the selected `CH2` source theorem.

This is the boundary part of `SelectedCH2ClosureCalculusSourceCertificate`,
parameterized by the selected FPL provenance so that all chart, carrier, and
density fields are visibly anchored in that one selected branch. -/
structure SelectedCH2BoundarySourceCertificate
    (P : ReproductionProblem.{u})
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P) where
  chart : ULift.{u} HeisenbergBoundaryPoint ->
    provenance.standardContactResidue.angularData.point
  angularFactorFromCrossRatio :
    ULift.{u} HeisenbergBoundaryPoint ->
      ULift.{u} HeisenbergBoundaryPoint -> Prop
  angularFactorFromTriple :
    ULift.{u} HeisenbergBoundaryPoint ->
      ULift.{u} HeisenbergBoundaryPoint ->
        ULift.{u} HeisenbergBoundaryPoint -> Prop
  crossRatio_angularFactor_compatible :
    ∀ ξ η : ULift.{u} HeisenbergBoundaryPoint,
      angularFactorFromCrossRatio ξ η ->
        provenance.standardContactResidue.angularData.factor (chart ξ) =
          provenance.standardContactResidue.angularData.factor (chart η)
  triple_angularFactor_compatible :
    ∀ ξ η ζ : ULift.{u} HeisenbergBoundaryPoint,
      angularFactorFromTriple ξ η ζ ->
        provenance.standardContactResidue.angularData.factor (chart ξ) =
          provenance.standardContactResidue.angularData.factor (chart ζ)
  contactCarrierEquiv :
    provenance.standardContactResidue.angularData.point ≃
      provenance.standardContactResidue.storedStandardContactVolumeData.boundaryCarrier
  infinityDensity : ℝ
  chart_contactVolumeDensity_eq :
    ∀ ξ : ULift.{u} HeisenbergBoundaryPoint,
      provenance.standardContactResidue.storedStandardContactVolumeData.volumeDensity
        (contactCarrierEquiv (chart ξ)) =
          standardHeisenbergContactVolumeDensityCandidate infinityDensity ξ

namespace SelectedCH2BoundarySourceCertificate

variable {P : ReproductionProblem.{u}}
  {provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P}

/-- Build the boundary certificate from the essential selected chart, carrier,
and density data, using equality of the stored selected angular factor as the
canonical cross-ratio/triple angular relation.

This constructor removes a bookkeeping burden from source proofs: if the
source theorem only needs the minimal modular certificate, it may define the
angular relations by the selected factor equality itself.  Stronger sources
can still use `ofSelectedHeisenbergContactAngularFormulaInput` when they have
more semantically refined cross-ratio or triple-product predicates. -/
def ofChartCarrierDensity
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P)
    (chart : ULift.{u} HeisenbergBoundaryPoint ->
      provenance.standardContactResidue.angularData.point)
    (contactCarrierEquiv :
      provenance.standardContactResidue.angularData.point ≃
        provenance.standardContactResidue.storedStandardContactVolumeData.boundaryCarrier)
    (infinityDensity : ℝ)
    (chart_contactVolumeDensity_eq :
      ∀ ξ : ULift.{u} HeisenbergBoundaryPoint,
        provenance.standardContactResidue.storedStandardContactVolumeData.volumeDensity
          (contactCarrierEquiv (chart ξ)) =
            standardHeisenbergContactVolumeDensityCandidate infinityDensity ξ) :
    SelectedCH2BoundarySourceCertificate.{u, v} P provenance where
  chart := chart
  angularFactorFromCrossRatio := fun ξ η =>
    provenance.standardContactResidue.angularData.factor (chart ξ) =
      provenance.standardContactResidue.angularData.factor (chart η)
  angularFactorFromTriple := fun ξ _η ζ =>
    provenance.standardContactResidue.angularData.factor (chart ξ) =
      provenance.standardContactResidue.angularData.factor (chart ζ)
  crossRatio_angularFactor_compatible := by
    intro ξ η h
    exact h
  triple_angularFactor_compatible := by
    intro ξ η ζ h
    exact h
  contactCarrierEquiv := contactCarrierEquiv
  infinityDensity := infinityDensity
  chart_contactVolumeDensity_eq := chart_contactVolumeDensity_eq

/-- A selected-boundary formula source already contains exactly the fields
needed by the modular boundary certificate; the extra readout labels are
forgotten here. -/
def ofSelectedHeisenbergContactAngularFormulaInput
    (I : SelectedHeisenbergContactAngularFormulaInput.{u, v} P) :
    SelectedCH2BoundarySourceCertificate.{u, v} P I.provenance where
  chart := I.chart
  angularFactorFromCrossRatio :=
    I.angularFactorFromCrossRatio
  angularFactorFromTriple :=
    I.angularFactorFromTriple
  crossRatio_angularFactor_compatible :=
    I.crossRatio_angularFactor_compatible
  triple_angularFactor_compatible :=
    I.triple_angularFactor_compatible
  contactCarrierEquiv := I.contactCarrierEquiv
  infinityDensity := I.infinityDensity
  chart_contactVolumeDensity_eq :=
    I.chart_contactVolumeDensity_eq

/-- The flattened Stage 5 source theorem input projects to the modular
boundary certificate, using its boundary provenance anchor. -/
def ofSourceTheoremInput
    (I : SelectedCH2ClosureCalculusSourceTheoremInput.{u, v} P) :
    SelectedCH2BoundarySourceCertificate.{u, v} P I.provenance :=
  cast (by rw [I.boundary_provenance_eq])
    (ofSelectedHeisenbergContactAngularFormulaInput I.boundaryFormulaSource)

variable
  (B : SelectedCH2BoundarySourceCertificate.{u, v} P provenance)

/-- Convert the boundary certificate to the selected-boundary formula source
with canonical readout labels. -/
noncomputable def toSelectedHeisenbergContactAngularFormulaInput :
    SelectedHeisenbergContactAngularFormulaInput.{u, v} P :=
  SelectedHeisenbergContactAngularFormulaInput.ofCanonicalReadoutLabels
    provenance
    B.chart
    B.angularFactorFromCrossRatio
    B.angularFactorFromTriple
    B.crossRatio_angularFactor_compatible
    B.triple_angularFactor_compatible
    B.contactCarrierEquiv
    B.infinityDensity
    B.chart_contactVolumeDensity_eq

/-- The boundary certificate conversion is anchored in the selected FPL
provenance. -/
theorem toSelectedHeisenbergContactAngularFormulaInput_provenance :
    B.toSelectedHeisenbergContactAngularFormulaInput.provenance =
      provenance :=
  rfl

/-- The boundary certificate exposes the finite Heisenberg contact-density
normalization after conversion to the selected-boundary formula source. -/
theorem finite_contactVolumeDensity_eq_four
    (ξ : Complex × ℝ) :
    B.toSelectedHeisenbergContactAngularFormulaInput.toHeisenbergContactAngularSourceInput.heisenbergContactVolumeDensity
      (ULift.up (some ξ)) = 4 :=
  B.toSelectedHeisenbergContactAngularFormulaInput.finite_contactVolumeDensity_eq_four
    ξ

/-- The boundary certificate exposes the compactification-point density
convention after conversion to the selected-boundary formula source. -/
theorem infinity_contactVolumeDensity_eq :
    B.toSelectedHeisenbergContactAngularFormulaInput.toHeisenbergContactAngularSourceInput.heisenbergContactVolumeDensity
      (ULift.up (none : HeisenbergBoundaryPoint)) =
        B.infinityDensity :=
  B.toSelectedHeisenbergContactAngularFormulaInput.infinity_contactVolumeDensity_eq

/-- The boundary certificate conversion exposes that the selected chart is the
projectivized standard Heisenberg lift. -/
theorem chart_is_projectivized_standardLift_readout :
    B.toSelectedHeisenbergContactAngularFormulaInput.chart_is_projectivized_standardLift :=
  B.toSelectedHeisenbergContactAngularFormulaInput.chart_is_projectivized_standardLift_readout

/-- The boundary certificate conversion exposes that the cross-ratio channel
uses the standard Heisenberg pairing. -/
theorem crossRatio_uses_standardPairing_readout :
    B.toSelectedHeisenbergContactAngularFormulaInput.crossRatio_uses_standardPairing :=
  B.toSelectedHeisenbergContactAngularFormulaInput.crossRatio_uses_standardPairing_readout

/-- The boundary certificate conversion exposes that the triple-product
channel uses the standard Heisenberg pairing. -/
theorem tripleProduct_uses_standardPairing_readout :
    B.toSelectedHeisenbergContactAngularFormulaInput.tripleProduct_uses_standardPairing :=
  B.toSelectedHeisenbergContactAngularFormulaInput.tripleProduct_uses_standardPairing_readout

/-- The boundary certificate conversion exposes that angular factors are the
standard selected-boundary invariance gates. -/
theorem angularFactor_is_standardBoundaryInvariant_readout :
    B.toSelectedHeisenbergContactAngularFormulaInput.angularFactor_is_standardBoundaryInvariant :=
  B.toSelectedHeisenbergContactAngularFormulaInput.angularFactor_is_standardBoundaryInvariant_readout

/-- The boundary certificate conversion exposes that the supplied carrier
equivalence matches the stored standard contact-volume carrier. -/
theorem contactCarrierEquiv_matches_standardContactVolume_readout :
    B.toSelectedHeisenbergContactAngularFormulaInput.contactCarrierEquiv_matches_standardContactVolume :=
  B.toSelectedHeisenbergContactAngularFormulaInput.contactCarrierEquiv_matches_standardContactVolume_readout

/-- The boundary certificate conversion exposes the `theta wedge dtheta`
contact-density interpretation. -/
theorem contactDensity_is_theta_wedge_dtheta_readout :
    B.toSelectedHeisenbergContactAngularFormulaInput.contactDensity_is_theta_wedge_dtheta :=
  B.toSelectedHeisenbergContactAngularFormulaInput.contactDensity_is_theta_wedge_dtheta_readout

end SelectedCH2BoundarySourceCertificate

/-- Raw boundary chart/contact-density data for the selected `CH2` source
theorem.

This is the minimal boundary source object: the selected chart into the FPL
angular carrier, the carrier equivalence to the stored contact-volume carrier,
the compactification-point density convention, and the contact-density
identity.  The modular boundary certificate then chooses the canonical angular
relations by equality of the selected angular factor. -/
structure SelectedCH2RawBoundarySourceData
    (P : ReproductionProblem.{u})
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P) where
  chart : ULift.{u} HeisenbergBoundaryPoint ->
    provenance.standardContactResidue.angularData.point
  contactCarrierEquiv :
    provenance.standardContactResidue.angularData.point ≃
      provenance.standardContactResidue.storedStandardContactVolumeData.boundaryCarrier
  infinityDensity : ℝ
  chart_contactVolumeDensity_eq :
    ∀ ξ : ULift.{u} HeisenbergBoundaryPoint,
      provenance.standardContactResidue.storedStandardContactVolumeData.volumeDensity
        (contactCarrierEquiv (chart ξ)) =
          standardHeisenbergContactVolumeDensityCandidate infinityDensity ξ

namespace SelectedCH2RawBoundarySourceData

variable {P : ReproductionProblem.{u}}
  {provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P}

/-- Forget a selected-boundary formula source down to the raw
chart/contact-density data required by the selected `CH2` source theorem. -/
def ofSelectedHeisenbergContactAngularFormulaInput
    (I : SelectedHeisenbergContactAngularFormulaInput.{u, v} P) :
    SelectedCH2RawBoundarySourceData.{u, v} P I.provenance where
  chart := I.chart
  contactCarrierEquiv := I.contactCarrierEquiv
  infinityDensity := I.infinityDensity
  chart_contactVolumeDensity_eq :=
    I.chart_contactVolumeDensity_eq

/-- Forget the flattened Stage 5 source theorem input down to the raw
boundary chart/contact-density data required by the selected `CH2` source
theorem. -/
def ofSourceTheoremInput
    (I : SelectedCH2ClosureCalculusSourceTheoremInput.{u, v} P) :
    SelectedCH2RawBoundarySourceData.{u, v} P I.provenance :=
  cast (by rw [I.boundary_provenance_eq])
    (ofSelectedHeisenbergContactAngularFormulaInput I.boundaryFormulaSource)

/-- Package raw boundary chart/contact-density data as the modular boundary
source certificate. -/
def toBoundarySourceCertificate
    (B : SelectedCH2RawBoundarySourceData.{u, v} P provenance) :
    SelectedCH2BoundarySourceCertificate.{u, v} P provenance :=
  SelectedCH2BoundarySourceCertificate.ofChartCarrierDensity
    provenance
    B.chart
    B.contactCarrierEquiv
    B.infinityDensity
    B.chart_contactVolumeDensity_eq

end SelectedCH2RawBoundarySourceData

namespace SelectedCH2BoundarySourceCertificate

variable {P : ReproductionProblem.{u}}
  {provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P}

/-- Package raw boundary chart/contact-density data as the modular boundary
source certificate. -/
def ofRawBoundarySourceData
    (B : SelectedCH2RawBoundarySourceData.{u, v} P provenance) :
    SelectedCH2BoundarySourceCertificate.{u, v} P provenance :=
  B.toBoundarySourceCertificate

end SelectedCH2BoundarySourceCertificate

/-- Kernel-side source certificate for the selected `CH2` source theorem.

This is the selected-kernel part of `SelectedCH2ClosureCalculusSourceCertificate`.
It isolates the genuinely remaining FPL kernel input: closed-form Euclidean
ball data, equality with the selected boundary power-law package, and complex
dimension two. -/
structure SelectedCH2KernelSourceCertificate
    (P : ReproductionProblem.{u})
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P) where
  closedForm :
    BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P
  closedForm_powerLaw_eq_selected :
    closedForm.toBoundaryPowerLawKernelData =
      provenance.boundaryModel.powerLaw
  closedForm_dimension_eq_two : closedForm.dimension = 2

namespace SelectedCH2KernelSourceCertificate

variable {P : ReproductionProblem.{u}}
  {provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P}

/-- A selected-kernel branch formula source already contains the closed-form
boundary power-law package equality and dimension-two fact required by the
modular kernel certificate; the remaining natural readout labels are forgotten
here. -/
def ofSelectedBallLeftNormalizedBranchFormulaInput
    (I : SelectedBallLeftNormalizedBranchFormulaInput.{u, v} P) :
    SelectedCH2KernelSourceCertificate.{u, v} P I.provenance where
  closedForm := I.closedForm
  closedForm_powerLaw_eq_selected :=
    I.closedForm_toBoundaryPowerLawKernelData_eq_boundaryPowerLaw
  closedForm_dimension_eq_two :=
    I.closedForm_dimension_eq_two

/-- The flattened Stage 5 source theorem input projects to the modular kernel
certificate, using its kernel provenance anchor. -/
def ofSourceTheoremInput
    (I : SelectedCH2ClosureCalculusSourceTheoremInput.{u, v} P) :
    SelectedCH2KernelSourceCertificate.{u, v} P I.provenance :=
  cast (by rw [I.kernel_provenance_eq])
    (ofSelectedBallLeftNormalizedBranchFormulaInput I.kernelFormulaSource)

/-- Build the kernel certificate from fieldwise selected boundary power-law
matches.

This is a slightly weaker source-proof interface than a preassembled package
equality: it asks only that the closed-form Euclidean-ball exponent and model
kernel agree with the selected FPL boundary power-law package, then uses the
checked package extensionality lemma to produce the equality required by the
certificate. -/
noncomputable def ofFieldwiseBoundaryPowerLaw
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (closedForm_modelKernel_eq_selected :
      closedForm.modelKernel =
        provenance.boundaryModel.powerLaw.modelKernel)
    (closedForm_exponent_eq_selected :
      closedForm.exponent =
        provenance.boundaryModel.powerLaw.exponent)
    (closedForm_dimension_eq_two : closedForm.dimension = 2) :
    SelectedCH2KernelSourceCertificate.{u, v} P provenance where
  closedForm := closedForm
  closedForm_powerLaw_eq_selected :=
    ProvenancedSelectedBallLeftNormalizedSourceInput.boundaryPowerLawKernelData_ext
      closedForm_exponent_eq_selected
      closedForm_modelKernel_eq_selected
  closedForm_dimension_eq_two := closedForm_dimension_eq_two

/-- The selected FPL provenance contains a normalized-ball homeomorphism; this
helper extracts its underlying equivalence after installing the stored point
topology. -/
noncomputable def selectedNormalizedBallEquiv
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P) :
    P.Point ≃ Upstream.ComplexEuclideanOpenUnitBall 2 := by
  letI :=
    provenance.canonical.globalIdentification.globalTopology.normalizedBallModel.pointTopology
  exact
    provenance.canonical.globalIdentification.globalTopology.normalizedBallModel.normalizedBallHomeomorph.toEquiv

/-- Build the kernel certificate from the explicit Euclidean-ball formula in
the normalized ball chart already stored by the selected FPL branch.

This is the sharpest kernel-source target: after choosing the selected
provenance, it asks only that the reproduction kernel is the pullback of the
standard complex-ball power-law kernel through the selected normalized-ball
homeomorphism, using the selected boundary power-law exponent. -/
noncomputable def ofSelectedNormalizedBallKernelFormula
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P)
    (kernel_eq_selectedBallFormula :
      P.Kernel =
        BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
          2
          provenance.boundaryModel.powerLaw.exponent
          (selectedNormalizedBallEquiv provenance)) :
    SelectedCH2KernelSourceCertificate.{u, v} P provenance :=
  let closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P := {
    dimension := 2
    exponent := provenance.boundaryModel.powerLaw.exponent
    exponent_ne_zero :=
      FPLSelectedCH2BranchProvenance.boundaryPowerLaw_exponent_ne_zero
        provenance
    identify := selectedNormalizedBallEquiv provenance
    kernel_eq_closedForm := kernel_eq_selectedBallFormula
  }
  have closedForm_modelKernel_eq_selected :
      closedForm.modelKernel =
        provenance.boundaryModel.powerLaw.modelKernel := by
    calc
      closedForm.modelKernel = P.Kernel :=
        closedForm.kernel_eq_model.symm
      _ = provenance.boundaryModel.powerLaw.modelKernel :=
        FPLSelectedCH2BranchProvenance.boundaryPowerLaw_kernel_eq provenance
  ofFieldwiseBoundaryPowerLaw
    (provenance := provenance)
    closedForm
    closedForm_modelKernel_eq_selected
    rfl
    rfl

/-- Build the kernel certificate from the selected boundary power-law
model-kernel formula in the normalized ball chart.

This is often the most natural FPL-facing kernel source theorem: the selected
boundary power-law package already stores `P.Kernel = modelKernel`, so the
remaining analytic formula only has to identify that model kernel with the
pulled-back Euclidean ball power-law kernel. -/
noncomputable def ofSelectedBoundaryPowerLawModelKernelFormula
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P)
    (boundaryPowerLaw_modelKernel_eq_selectedBallFormula :
      provenance.boundaryModel.powerLaw.modelKernel =
        BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
          2
          provenance.boundaryModel.powerLaw.exponent
          (selectedNormalizedBallEquiv provenance)) :
    SelectedCH2KernelSourceCertificate.{u, v} P provenance :=
  ofSelectedNormalizedBallKernelFormula
    (provenance := provenance)
    (by
      calc
        P.Kernel = provenance.boundaryModel.powerLaw.modelKernel :=
          FPLSelectedCH2BranchProvenance.boundaryPowerLaw_kernel_eq provenance
        _ =
            BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
              2
              provenance.boundaryModel.powerLaw.exponent
              (selectedNormalizedBallEquiv provenance) :=
          boundaryPowerLaw_modelKernel_eq_selectedBallFormula)

/-- Build the kernel certificate from the selected global Bergman power-law
model-kernel formula in the normalized ball chart.

The FPL selected branch already proves that the selected boundary power-law
model kernel agrees with the selected global Bergman power-law model kernel;
this constructor lets the source theorem supply the explicit Euclidean-ball
formula at the global-power-law layer instead. -/
noncomputable def ofSelectedGlobalPowerLawModelKernelFormula
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P)
    (globalPowerLaw_modelKernel_eq_selectedBallFormula :
      (FPLSelectedCH2BranchProvenance.globalPowerLaw provenance).powerLaw.modelKernel =
        BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
          2
          provenance.boundaryModel.powerLaw.exponent
          (selectedNormalizedBallEquiv provenance)) :
    SelectedCH2KernelSourceCertificate.{u, v} P provenance :=
  ofSelectedNormalizedBallKernelFormula
    (provenance := provenance)
    (by
      calc
        P.Kernel =
            (FPLSelectedCH2BranchProvenance.globalPowerLaw provenance).powerLaw.modelKernel :=
          FPLSelectedCH2BranchProvenance.globalPowerLaw_kernel_eq provenance
        _ =
            BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
              2
              provenance.boundaryModel.powerLaw.exponent
              (selectedNormalizedBallEquiv provenance) :=
          globalPowerLaw_modelKernel_eq_selectedBallFormula)

variable
  (K : SelectedCH2KernelSourceCertificate.{u, v} P provenance)

/-- Convert the kernel certificate to the selected-kernel formula source with
canonical Cartan/phase/contrast readouts. -/
noncomputable def toSelectedBallLeftNormalizedBranchFormulaInput :
    SelectedBallLeftNormalizedBranchFormulaInput.{u, v} P :=
  SelectedBallLeftNormalizedBranchFormulaInput.ofCanonicalCartanBoundaryPowerLaw
    provenance
    K.closedForm
    K.closedForm_powerLaw_eq_selected
    K.closedForm_dimension_eq_two

/-- The kernel certificate conversion is anchored in the selected FPL
provenance. -/
theorem toSelectedBallLeftNormalizedBranchFormulaInput_provenance :
    K.toSelectedBallLeftNormalizedBranchFormulaInput.provenance =
      provenance :=
  rfl

/-- The kernel certificate stores equality between the closed-form Euclidean
ball power-law package and the selected FPL boundary power law. -/
theorem closedForm_toBoundaryPowerLawKernelData_eq_selected :
    K.closedForm.toBoundaryPowerLawKernelData =
      provenance.boundaryModel.powerLaw :=
  K.closedForm_powerLaw_eq_selected

/-- The kernel certificate stores the complex-dimension-two convention for
the closed-form Euclidean ball. -/
theorem closedForm_dimension_eq_two_readout :
    K.closedForm.dimension = 2 :=
  K.closedForm_dimension_eq_two

/-- After conversion, the kernel certificate still exposes equality with the
selected FPL boundary power-law package. -/
theorem converted_closedForm_toBoundaryPowerLawKernelData_eq_boundaryPowerLaw :
    K.toSelectedBallLeftNormalizedBranchFormulaInput.closedForm.toBoundaryPowerLawKernelData =
      provenance.boundaryModel.powerLaw :=
  K.toSelectedBallLeftNormalizedBranchFormulaInput.closedForm_toBoundaryPowerLawKernelData_eq_boundaryPowerLaw

/-- After conversion, the kernel certificate still exposes complex dimension
two. -/
theorem converted_closedForm_dimension_eq_two :
    K.toSelectedBallLeftNormalizedBranchFormulaInput.closedForm.dimension = 2 :=
  K.toSelectedBallLeftNormalizedBranchFormulaInput.closedForm_dimension_eq_two

end SelectedCH2KernelSourceCertificate

/-- Raw kernel formula data for the selected `CH2` source theorem.

This is the shortest kernel source object: it states that the selected global
Bergman power-law model kernel is the pulled-back complex Euclidean ball
power-law kernel in the selected normalized-ball chart. -/
structure SelectedCH2RawKernelSourceData
    (P : ReproductionProblem.{u})
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P) where
  globalPowerLaw_modelKernel_eq_selectedBallFormula :
    (FPLSelectedCH2BranchProvenance.globalPowerLaw provenance).powerLaw.modelKernel =
      BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
        2
        provenance.boundaryModel.powerLaw.exponent
        (SelectedCH2KernelSourceCertificate.selectedNormalizedBallEquiv
          provenance)

namespace SelectedCH2RawKernelSourceData

variable {P : ReproductionProblem.{u}}
  {provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P}

/-- Build raw kernel source data from the explicit formula for the selected
reproduction kernel in the normalized ball chart. -/
noncomputable def ofSelectedNormalizedBallKernelFormula
    (kernel_eq_selectedBallFormula :
      P.Kernel =
        BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
          2
          provenance.boundaryModel.powerLaw.exponent
          (SelectedCH2KernelSourceCertificate.selectedNormalizedBallEquiv
            provenance)) :
    SelectedCH2RawKernelSourceData.{u, v} P provenance where
  globalPowerLaw_modelKernel_eq_selectedBallFormula := by
    calc
      (FPLSelectedCH2BranchProvenance.globalPowerLaw
          provenance).powerLaw.modelKernel = P.Kernel :=
        (FPLSelectedCH2BranchProvenance.globalPowerLaw_kernel_eq
          provenance).symm
      _ =
          BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
            2
            provenance.boundaryModel.powerLaw.exponent
            (SelectedCH2KernelSourceCertificate.selectedNormalizedBallEquiv
              provenance) :=
        kernel_eq_selectedBallFormula

/-- Build raw kernel source data from the explicit formula for the selected
boundary power-law model kernel in the normalized ball chart. -/
noncomputable def ofSelectedBoundaryPowerLawModelKernelFormula
    (boundaryPowerLaw_modelKernel_eq_selectedBallFormula :
      provenance.boundaryModel.powerLaw.modelKernel =
        BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
          2
          provenance.boundaryModel.powerLaw.exponent
          (SelectedCH2KernelSourceCertificate.selectedNormalizedBallEquiv
            provenance)) :
    SelectedCH2RawKernelSourceData.{u, v} P provenance where
  globalPowerLaw_modelKernel_eq_selectedBallFormula := by
    calc
      (FPLSelectedCH2BranchProvenance.globalPowerLaw
          provenance).powerLaw.modelKernel =
          provenance.boundaryModel.powerLaw.modelKernel :=
        (FPLSelectedCH2BranchProvenance.boundaryPowerLaw_modelKernel_eq_globalPowerLaw_modelKernel
          provenance).symm
      _ =
          BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
            2
            provenance.boundaryModel.powerLaw.exponent
            (SelectedCH2KernelSourceCertificate.selectedNormalizedBallEquiv
              provenance) :=
        boundaryPowerLaw_modelKernel_eq_selectedBallFormula

/-- Build raw kernel source data from the explicit formula for the selected
global Bergman power-law model kernel in the normalized ball chart. -/
noncomputable def ofSelectedGlobalPowerLawModelKernelFormula
    (globalPowerLaw_modelKernel_eq_selectedBallFormula :
      (FPLSelectedCH2BranchProvenance.globalPowerLaw provenance).powerLaw.modelKernel =
        BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
          2
          provenance.boundaryModel.powerLaw.exponent
          (SelectedCH2KernelSourceCertificate.selectedNormalizedBallEquiv
            provenance)) :
    SelectedCH2RawKernelSourceData.{u, v} P provenance where
  globalPowerLaw_modelKernel_eq_selectedBallFormula :=
    globalPowerLaw_modelKernel_eq_selectedBallFormula

/-- Package raw selected normalized-ball kernel formula data as the modular
kernel source certificate. -/
noncomputable def toKernelSourceCertificate
    (K : SelectedCH2RawKernelSourceData.{u, v} P provenance) :
    SelectedCH2KernelSourceCertificate.{u, v} P provenance :=
  SelectedCH2KernelSourceCertificate.ofSelectedGlobalPowerLawModelKernelFormula
    provenance
    K.globalPowerLaw_modelKernel_eq_selectedBallFormula

end SelectedCH2RawKernelSourceData

/-- Generalized-forces-side source certificate for the selected `CH2` source
theorem.

This isolates the non-boundary, non-kernel source gates imported from the
generalized-forces paper: intake availability, no-fluid-regularity scope, and
sector pull-through. -/
structure SelectedCH2ForcesSourceCertificate where
  intake : GeneralizedForces.GeneralizedForcesIntake.{u}
  sectorPullThrough :
    GeneralizedForces.SectorPullThroughTarget intake.hierarchy
  sectorVocabularyAvailable_proof :
    intake.sectorVocabularyAvailable
  responseCalculusAvailable_proof :
    intake.responseCalculusAvailable
  noFluidRegularityTheoremClaimed_proof :
    intake.noFluidRegularityTheoremClaimed
  hAThetaAvailable_proof :
    intake.phaseRadialBlocks.hAThetaAvailable
  tUAThetaAvailable_proof :
    intake.phaseRadialBlocks.tUAThetaAvailable
  connectionDirectionSplits_proof :
    sectorPullThrough.connectionDirectionSplits
  firstResponsePullsThrough_proof :
    sectorPullThrough.firstResponsePullsThrough
  hAThetaPullsThrough_proof :
    sectorPullThrough.hAThetaPullsThrough
  tUAThetaPullsThrough_proof :
    sectorPullThrough.tUAThetaPullsThrough

/-- Raw generalized-forces gates required by the selected `CH2` source theorem.

This is the form closest to an upstream generalized-forces theorem: it names
the intake, the sector pull-through target, and the exact availability and
pull-through proofs, before packaging them as a
`SelectedCH2ForcesSourceCertificate`. -/
structure SelectedCH2RawForcesSourceData where
  intake : GeneralizedForces.GeneralizedForcesIntake.{u}
  sectorPullThrough :
    GeneralizedForces.SectorPullThroughTarget intake.hierarchy
  sectorVocabularyAvailable_proof :
    intake.sectorVocabularyAvailable
  responseCalculusAvailable_proof :
    intake.responseCalculusAvailable
  noFluidRegularityTheoremClaimed_proof :
    intake.noFluidRegularityTheoremClaimed
  hAThetaAvailable_proof :
    intake.phaseRadialBlocks.hAThetaAvailable
  tUAThetaAvailable_proof :
    intake.phaseRadialBlocks.tUAThetaAvailable
  connectionDirectionSplits_proof :
    sectorPullThrough.connectionDirectionSplits
  firstResponsePullsThrough_proof :
    sectorPullThrough.firstResponsePullsThrough
  hAThetaPullsThrough_proof :
    sectorPullThrough.hAThetaPullsThrough
  tUAThetaPullsThrough_proof :
    sectorPullThrough.tUAThetaPullsThrough

namespace SelectedCH2RawForcesSourceData

/-- Package raw generalized-forces gates as the modular forces source
certificate. -/
def toForcesSourceCertificate
    (R : SelectedCH2RawForcesSourceData.{u}) :
    SelectedCH2ForcesSourceCertificate.{u} where
  intake := R.intake
  sectorPullThrough := R.sectorPullThrough
  sectorVocabularyAvailable_proof :=
    R.sectorVocabularyAvailable_proof
  responseCalculusAvailable_proof :=
    R.responseCalculusAvailable_proof
  noFluidRegularityTheoremClaimed_proof :=
    R.noFluidRegularityTheoremClaimed_proof
  hAThetaAvailable_proof := R.hAThetaAvailable_proof
  tUAThetaAvailable_proof := R.tUAThetaAvailable_proof
  connectionDirectionSplits_proof :=
    R.connectionDirectionSplits_proof
  firstResponsePullsThrough_proof :=
    R.firstResponsePullsThrough_proof
  hAThetaPullsThrough_proof :=
    R.hAThetaPullsThrough_proof
  tUAThetaPullsThrough_proof :=
    R.tUAThetaPullsThrough_proof

/-- Forget a filled generalized-forces Hermitian response source down to the
raw forces gates required by the selected `CH2` source theorem. -/
def ofHermitianResponseInput
    {P : ReproductionProblem.{u}}
    (I : GeneralizedForcesHermitianResponseInput.{u, v} P) :
    SelectedCH2RawForcesSourceData.{u} where
  intake := I.intake
  sectorPullThrough := I.sectorPullThrough
  sectorVocabularyAvailable_proof :=
    I.sectorVocabularyAvailable_proof
  responseCalculusAvailable_proof :=
    I.responseCalculusAvailable_proof
  noFluidRegularityTheoremClaimed_proof :=
    I.noFluidRegularityTheoremClaimed_proof
  hAThetaAvailable_proof := I.hAThetaAvailable_proof
  tUAThetaAvailable_proof := I.tUAThetaAvailable_proof
  connectionDirectionSplits_proof :=
    I.connectionDirectionSplits_proof
  firstResponsePullsThrough_proof :=
    I.firstResponsePullsThrough_proof
  hAThetaPullsThrough_proof :=
    I.hAThetaPullsThrough_proof
  tUAThetaPullsThrough_proof :=
    I.tUAThetaPullsThrough_proof

/-- Forget a filled formula-level `CH2` response source down to the raw forces
gates required by the selected `CH2` source theorem. -/
def ofCH2ResponseFormulaInput
    {P : ReproductionProblem.{u}}
    (I : GeneralizedForcesCH2ResponseFormulaInput.{u, v} P) :
    SelectedCH2RawForcesSourceData.{u} where
  intake := I.intake
  sectorPullThrough := I.sectorPullThrough
  sectorVocabularyAvailable_proof :=
    I.sectorVocabularyAvailable_proof
  responseCalculusAvailable_proof :=
    I.responseCalculusAvailable_proof
  noFluidRegularityTheoremClaimed_proof :=
    I.noFluidRegularityTheoremClaimed_proof
  hAThetaAvailable_proof := I.hAThetaAvailable_proof
  tUAThetaAvailable_proof := I.tUAThetaAvailable_proof
  connectionDirectionSplits_proof :=
    I.connectionDirectionSplits_proof
  firstResponsePullsThrough_proof :=
    I.firstResponsePullsThrough_proof
  hAThetaPullsThrough_proof :=
    I.hAThetaPullsThrough_proof
  tUAThetaPullsThrough_proof :=
    I.tUAThetaPullsThrough_proof

/-- Forget a filled branch-level response source down to the raw forces gates
required by the selected `CH2` source theorem. -/
def ofBranchResponseFormulaInput
    {P : ReproductionProblem.{u}}
    (I : SelectedCH2BranchResponseFormulaInput.{u, v} P) :
    SelectedCH2RawForcesSourceData.{u} where
  intake := I.intake
  sectorPullThrough := I.sectorPullThrough
  sectorVocabularyAvailable_proof :=
    I.sectorVocabularyAvailable_proof
  responseCalculusAvailable_proof :=
    I.responseCalculusAvailable_proof
  noFluidRegularityTheoremClaimed_proof :=
    I.noFluidRegularityTheoremClaimed_proof
  hAThetaAvailable_proof := I.hAThetaAvailable_proof
  tUAThetaAvailable_proof := I.tUAThetaAvailable_proof
  connectionDirectionSplits_proof :=
    I.connectionDirectionSplits_proof
  firstResponsePullsThrough_proof :=
    I.firstResponsePullsThrough_proof
  hAThetaPullsThrough_proof :=
    I.hAThetaPullsThrough_proof
  tUAThetaPullsThrough_proof :=
    I.tUAThetaPullsThrough_proof

/-- Forget a single-provenance response source down to the raw forces gates
required by the selected `CH2` source theorem. -/
def ofSingleBranchResponseFormulaInput
    {P : ReproductionProblem.{u}}
    (I : SelectedCH2SingleBranchResponseFormulaInput.{u, v} P) :
    SelectedCH2RawForcesSourceData.{u} :=
  ofBranchResponseFormulaInput I.response

/-- Forget the flattened Stage 5 source theorem input down to the raw forces
gates required by the selected `CH2` source theorem. -/
def ofSourceTheoremInput
    {P : ReproductionProblem.{u}}
    (I : SelectedCH2ClosureCalculusSourceTheoremInput.{u, v} P) :
    SelectedCH2RawForcesSourceData.{u} where
  intake := I.intake
  sectorPullThrough := I.sectorPullThrough
  sectorVocabularyAvailable_proof :=
    I.sectorVocabularyAvailable_proof
  responseCalculusAvailable_proof :=
    I.responseCalculusAvailable_proof
  noFluidRegularityTheoremClaimed_proof :=
    I.noFluidRegularityTheoremClaimed_proof
  hAThetaAvailable_proof := I.hAThetaAvailable_proof
  tUAThetaAvailable_proof := I.tUAThetaAvailable_proof
  connectionDirectionSplits_proof :=
    I.connectionDirectionSplits_proof
  firstResponsePullsThrough_proof :=
    I.firstResponsePullsThrough_proof
  hAThetaPullsThrough_proof :=
    I.hAThetaPullsThrough_proof
  tUAThetaPullsThrough_proof :=
    I.tUAThetaPullsThrough_proof

end SelectedCH2RawForcesSourceData

/-- Boundary source theorem at a fixed selected FPL provenance: the raw
Heisenberg/contact chart, carrier equivalence, infinity convention, and density
identity have been supplied. -/
def SelectedCH2BoundarySourceTheoremAt
    (P : ReproductionProblem.{u})
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P) : Prop :=
  Nonempty (SelectedCH2RawBoundarySourceData.{u, v} P provenance)

/-- Kernel source theorem at a fixed selected FPL provenance: the selected
global Bergman power-law model kernel has been identified with the pulled-back
two-dimensional complex Euclidean ball power-law kernel. -/
def SelectedCH2KernelSourceTheoremAt
    (P : ReproductionProblem.{u})
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P) : Prop :=
  Nonempty (SelectedCH2RawKernelSourceData.{u, v} P provenance)

/-- Generalized-forces source theorem: the raw response availability and sector
pull-through gates required by the selected `CH2` closure calculus have been
supplied. -/
def SelectedCH2ForcesSourceTheorem : Prop :=
  Nonempty (SelectedCH2RawForcesSourceData.{u})

/-- Field-level boundary obligation at fixed selected FPL provenance. -/
def SelectedCH2BoundaryFieldObligationsAt
    (P : ReproductionProblem.{u})
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P) :
    Prop :=
  ∃ chart : ULift.{u} HeisenbergBoundaryPoint ->
      provenance.standardContactResidue.angularData.point,
    ∃ contactCarrierEquiv :
        provenance.standardContactResidue.angularData.point ≃
          provenance.standardContactResidue.storedStandardContactVolumeData.boundaryCarrier,
      ∃ infinityDensity : ℝ,
        ∀ ξ : ULift.{u} HeisenbergBoundaryPoint,
          provenance.standardContactResidue.storedStandardContactVolumeData.volumeDensity
            (contactCarrierEquiv (chart ξ)) =
              standardHeisenbergContactVolumeDensityCandidate infinityDensity ξ

/-- Field-level kernel obligation at fixed selected FPL provenance. -/
def SelectedCH2KernelFieldObligationsAt
    (P : ReproductionProblem.{u})
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P) :
    Prop :=
  (FPLSelectedCH2BranchProvenance.globalPowerLaw provenance).powerLaw.modelKernel =
    BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
      2
      provenance.boundaryModel.powerLaw.exponent
      (SelectedCH2KernelSourceCertificate.selectedNormalizedBallEquiv
        provenance)

/-- Field-level generalized-forces obligation. -/
def SelectedCH2ForcesFieldObligations : Prop :=
  ∃ intake : GeneralizedForces.GeneralizedForcesIntake.{u},
    ∃ sectorPullThrough :
        GeneralizedForces.SectorPullThroughTarget intake.hierarchy,
      intake.sectorVocabularyAvailable ∧
        intake.responseCalculusAvailable ∧
          intake.noFluidRegularityTheoremClaimed ∧
            intake.phaseRadialBlocks.hAThetaAvailable ∧
              intake.phaseRadialBlocks.tUAThetaAvailable ∧
                sectorPullThrough.connectionDirectionSplits ∧
                  sectorPullThrough.firstResponsePullsThrough ∧
                    sectorPullThrough.hAThetaPullsThrough ∧
                      sectorPullThrough.tUAThetaPullsThrough

/-- Field-level raw-source obligations at fixed selected FPL provenance. -/
def SelectedCH2RawSourceFieldObligationsAt
    (P : ReproductionProblem.{u})
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P) :
    Prop :=
  SelectedCH2BoundaryFieldObligationsAt.{u, v} P provenance ∧
    SelectedCH2KernelFieldObligationsAt.{u, v} P provenance ∧
      SelectedCH2ForcesFieldObligations.{u}

/-- Field-level raw-source obligations with the selected FPL provenance exposed
existentially. -/
def SelectedCH2RawSourceFieldObligations
    (P : ReproductionProblem.{u}) : Prop :=
  ∃ provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P,
    SelectedCH2RawSourceFieldObligationsAt.{u, v} P provenance

/-- The boundary source theorem at fixed provenance is exactly the existence of
the chart, contact-carrier equivalence, compactification density convention, and
contact-density identity. -/
theorem selectedCH2BoundarySourceTheoremAt_iff_exists_chartCarrierDensity
    (P : ReproductionProblem.{u})
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P) :
    SelectedCH2BoundarySourceTheoremAt.{u, v} P provenance ↔
      ∃ chart : ULift.{u} HeisenbergBoundaryPoint ->
          provenance.standardContactResidue.angularData.point,
        ∃ contactCarrierEquiv :
            provenance.standardContactResidue.angularData.point ≃
              provenance.standardContactResidue.storedStandardContactVolumeData.boundaryCarrier,
          ∃ infinityDensity : ℝ,
            ∀ ξ : ULift.{u} HeisenbergBoundaryPoint,
              provenance.standardContactResidue.storedStandardContactVolumeData.volumeDensity
                (contactCarrierEquiv (chart ξ)) =
                  standardHeisenbergContactVolumeDensityCandidate infinityDensity ξ := by
  constructor
  · intro h
    rcases h with ⟨B⟩
    exact
      ⟨B.chart, B.contactCarrierEquiv, B.infinityDensity,
        B.chart_contactVolumeDensity_eq⟩
  · intro h
    rcases h with
      ⟨chart, contactCarrierEquiv, infinityDensity,
        chart_contactVolumeDensity_eq⟩
    exact
      ⟨{ chart := chart
         contactCarrierEquiv := contactCarrierEquiv
         infinityDensity := infinityDensity
         chart_contactVolumeDensity_eq := chart_contactVolumeDensity_eq }⟩

/-- Field-obligation normal form of the fixed-provenance boundary source
theorem. -/
theorem selectedCH2BoundarySourceTheoremAt_iff_fieldObligations
    (P : ReproductionProblem.{u})
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P) :
    SelectedCH2BoundarySourceTheoremAt.{u, v} P provenance ↔
      SelectedCH2BoundaryFieldObligationsAt.{u, v} P provenance := by
  exact selectedCH2BoundarySourceTheoremAt_iff_exists_chartCarrierDensity
    P provenance

/-- Raw boundary chart/contact-density data immediately proves the
fixed-provenance boundary source theorem. -/
theorem selectedCH2BoundarySourceTheoremAt_of_rawBoundarySourceData
    {P : ReproductionProblem.{u}}
    {provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P}
    (B : SelectedCH2RawBoundarySourceData.{u, v} P provenance) :
    SelectedCH2BoundarySourceTheoremAt.{u, v} P provenance :=
  ⟨B⟩

/-- A filled selected-boundary formula source immediately proves the
fixed-provenance boundary source theorem. -/
theorem selectedCH2BoundarySourceTheoremAt_of_SelectedHeisenbergContactAngularFormulaInput
    {P : ReproductionProblem.{u}}
    (I : SelectedHeisenbergContactAngularFormulaInput.{u, v} P) :
    SelectedCH2BoundarySourceTheoremAt.{u, v} P I.provenance :=
  ⟨SelectedCH2RawBoundarySourceData.ofSelectedHeisenbergContactAngularFormulaInput
      I⟩

/-- A filled flattened Stage 5 source theorem input immediately proves the
fixed-provenance boundary source theorem. -/
theorem selectedCH2BoundarySourceTheoremAt_of_SourceTheoremInput
    {P : ReproductionProblem.{u}}
    (I : SelectedCH2ClosureCalculusSourceTheoremInput.{u, v} P) :
    SelectedCH2BoundarySourceTheoremAt.{u, v} P I.provenance :=
  ⟨SelectedCH2RawBoundarySourceData.ofSourceTheoremInput I⟩

/-- Formula-source normal form of the fixed-provenance boundary source
theorem: raw chart/contact-density data is equivalent to a selected-boundary
formula package with that provenance. -/
theorem selectedCH2BoundarySourceTheoremAt_iff_exists_formulaSource
    (P : ReproductionProblem.{u})
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P) :
    SelectedCH2BoundarySourceTheoremAt.{u, v} P provenance ↔
      ∃ I : SelectedHeisenbergContactAngularFormulaInput.{u, v} P,
        I.provenance = provenance := by
  constructor
  · intro h
    rcases h with ⟨B⟩
    let C := B.toBoundarySourceCertificate
    exact
      ⟨C.toSelectedHeisenbergContactAngularFormulaInput,
        C.toSelectedHeisenbergContactAngularFormulaInput_provenance⟩
  · rintro ⟨I, hI⟩
    subst provenance
    exact
      selectedCH2BoundarySourceTheoremAt_of_SelectedHeisenbergContactAngularFormulaInput
        I

/-- The kernel source theorem at fixed provenance is exactly the selected
global-power-law normalized-ball model-kernel formula. -/
theorem selectedCH2KernelSourceTheoremAt_iff_globalPowerLaw_modelKernel_eq_selectedBallFormula
    (P : ReproductionProblem.{u})
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P) :
    SelectedCH2KernelSourceTheoremAt.{u, v} P provenance ↔
      (FPLSelectedCH2BranchProvenance.globalPowerLaw provenance).powerLaw.modelKernel =
        BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
          2
          provenance.boundaryModel.powerLaw.exponent
          (SelectedCH2KernelSourceCertificate.selectedNormalizedBallEquiv
            provenance) := by
  constructor
  · intro h
    rcases h with ⟨K⟩
    exact K.globalPowerLaw_modelKernel_eq_selectedBallFormula
  · intro h
    exact
      ⟨{ globalPowerLaw_modelKernel_eq_selectedBallFormula := h }⟩

/-- Equivalent kernel source target using the selected boundary power-law
model-kernel formula. -/
theorem selectedCH2KernelSourceTheoremAt_iff_boundaryPowerLaw_modelKernel_eq_selectedBallFormula
    (P : ReproductionProblem.{u})
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P) :
    SelectedCH2KernelSourceTheoremAt.{u, v} P provenance ↔
      provenance.boundaryModel.powerLaw.modelKernel =
        BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
          2
          provenance.boundaryModel.powerLaw.exponent
          (SelectedCH2KernelSourceCertificate.selectedNormalizedBallEquiv
            provenance) := by
  constructor
  · intro h
    have hglobal :
        (FPLSelectedCH2BranchProvenance.globalPowerLaw
          provenance).powerLaw.modelKernel =
          BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
            2
            provenance.boundaryModel.powerLaw.exponent
            (SelectedCH2KernelSourceCertificate.selectedNormalizedBallEquiv
              provenance) :=
      (selectedCH2KernelSourceTheoremAt_iff_globalPowerLaw_modelKernel_eq_selectedBallFormula
        P provenance).mp h
    calc
      provenance.boundaryModel.powerLaw.modelKernel =
          (FPLSelectedCH2BranchProvenance.globalPowerLaw
            provenance).powerLaw.modelKernel :=
        FPLSelectedCH2BranchProvenance.boundaryPowerLaw_modelKernel_eq_globalPowerLaw_modelKernel
          provenance
      _ =
          BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
            2
            provenance.boundaryModel.powerLaw.exponent
            (SelectedCH2KernelSourceCertificate.selectedNormalizedBallEquiv
              provenance) :=
        hglobal
  · intro h
    exact
      ⟨SelectedCH2RawKernelSourceData.ofSelectedBoundaryPowerLawModelKernelFormula
        (provenance := provenance) h⟩

/-- Equivalent kernel source target using the selected reproduction-kernel
formula directly. -/
theorem selectedCH2KernelSourceTheoremAt_iff_kernel_eq_selectedBallFormula
    (P : ReproductionProblem.{u})
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P) :
    SelectedCH2KernelSourceTheoremAt.{u, v} P provenance ↔
      P.Kernel =
        BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
          2
          provenance.boundaryModel.powerLaw.exponent
          (SelectedCH2KernelSourceCertificate.selectedNormalizedBallEquiv
            provenance) := by
  constructor
  · intro h
    have hglobal :
        (FPLSelectedCH2BranchProvenance.globalPowerLaw
          provenance).powerLaw.modelKernel =
          BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
            2
            provenance.boundaryModel.powerLaw.exponent
            (SelectedCH2KernelSourceCertificate.selectedNormalizedBallEquiv
              provenance) :=
      (selectedCH2KernelSourceTheoremAt_iff_globalPowerLaw_modelKernel_eq_selectedBallFormula
        P provenance).mp h
    calc
      P.Kernel =
          (FPLSelectedCH2BranchProvenance.globalPowerLaw
            provenance).powerLaw.modelKernel :=
        FPLSelectedCH2BranchProvenance.globalPowerLaw_kernel_eq
          provenance
      _ =
          BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
            2
            provenance.boundaryModel.powerLaw.exponent
            (SelectedCH2KernelSourceCertificate.selectedNormalizedBallEquiv
              provenance) :=
        hglobal
  · intro h
    exact
      ⟨SelectedCH2RawKernelSourceData.ofSelectedNormalizedBallKernelFormula
        (provenance := provenance) h⟩

/-- Field-obligation normal form of the fixed-provenance kernel source theorem.
-/
theorem selectedCH2KernelSourceTheoremAt_iff_fieldObligations
    (P : ReproductionProblem.{u})
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P) :
    SelectedCH2KernelSourceTheoremAt.{u, v} P provenance ↔
      SelectedCH2KernelFieldObligationsAt.{u, v} P provenance := by
  exact
    selectedCH2KernelSourceTheoremAt_iff_globalPowerLaw_modelKernel_eq_selectedBallFormula
      P provenance

/-- Raw normalized-ball kernel formula data immediately proves the
fixed-provenance kernel source theorem. -/
theorem selectedCH2KernelSourceTheoremAt_of_rawKernelSourceData
    {P : ReproductionProblem.{u}}
    {provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P}
    (K : SelectedCH2RawKernelSourceData.{u, v} P provenance) :
    SelectedCH2KernelSourceTheoremAt.{u, v} P provenance :=
  ⟨K⟩

/-- The selected global Bergman power-law model-kernel formula immediately
proves the fixed-provenance kernel source theorem. -/
theorem selectedCH2KernelSourceTheoremAt_of_selectedGlobalPowerLawModelKernelFormula
    {P : ReproductionProblem.{u}}
    {provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P}
    (globalPowerLaw_modelKernel_eq_selectedBallFormula :
      (FPLSelectedCH2BranchProvenance.globalPowerLaw provenance).powerLaw.modelKernel =
        BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
          2
          provenance.boundaryModel.powerLaw.exponent
          (SelectedCH2KernelSourceCertificate.selectedNormalizedBallEquiv
            provenance)) :
    SelectedCH2KernelSourceTheoremAt.{u, v} P provenance :=
  ⟨SelectedCH2RawKernelSourceData.ofSelectedGlobalPowerLawModelKernelFormula
      globalPowerLaw_modelKernel_eq_selectedBallFormula⟩

/-- The selected boundary power-law model-kernel formula immediately proves the
fixed-provenance kernel source theorem. -/
theorem selectedCH2KernelSourceTheoremAt_of_selectedBoundaryPowerLawModelKernelFormula
    {P : ReproductionProblem.{u}}
    {provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P}
    (boundaryPowerLaw_modelKernel_eq_selectedBallFormula :
      provenance.boundaryModel.powerLaw.modelKernel =
        BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
          2
          provenance.boundaryModel.powerLaw.exponent
          (SelectedCH2KernelSourceCertificate.selectedNormalizedBallEquiv
            provenance)) :
    SelectedCH2KernelSourceTheoremAt.{u, v} P provenance :=
  ⟨SelectedCH2RawKernelSourceData.ofSelectedBoundaryPowerLawModelKernelFormula
      boundaryPowerLaw_modelKernel_eq_selectedBallFormula⟩

/-- The selected reproduction-kernel formula immediately proves the
fixed-provenance kernel source theorem. -/
theorem selectedCH2KernelSourceTheoremAt_of_selectedNormalizedBallKernelFormula
    {P : ReproductionProblem.{u}}
    {provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P}
    (kernel_eq_selectedBallFormula :
      P.Kernel =
        BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
          2
          provenance.boundaryModel.powerLaw.exponent
          (SelectedCH2KernelSourceCertificate.selectedNormalizedBallEquiv
            provenance)) :
    SelectedCH2KernelSourceTheoremAt.{u, v} P provenance :=
  ⟨SelectedCH2RawKernelSourceData.ofSelectedNormalizedBallKernelFormula
      kernel_eq_selectedBallFormula⟩

/-- The generalized-forces source theorem is exactly the existence of the intake,
sector pull-through target, response availability gates, and pull-through proofs
used by the selected `CH2` calculus. -/
theorem selectedCH2ForcesSourceTheorem_iff_exists_rawGates :
    SelectedCH2ForcesSourceTheorem.{u} ↔
      ∃ intake : GeneralizedForces.GeneralizedForcesIntake.{u},
        ∃ sectorPullThrough :
            GeneralizedForces.SectorPullThroughTarget intake.hierarchy,
          intake.sectorVocabularyAvailable ∧
            intake.responseCalculusAvailable ∧
              intake.noFluidRegularityTheoremClaimed ∧
                intake.phaseRadialBlocks.hAThetaAvailable ∧
                  intake.phaseRadialBlocks.tUAThetaAvailable ∧
                    sectorPullThrough.connectionDirectionSplits ∧
                      sectorPullThrough.firstResponsePullsThrough ∧
                        sectorPullThrough.hAThetaPullsThrough ∧
                          sectorPullThrough.tUAThetaPullsThrough := by
  constructor
  · intro h
    rcases h with ⟨R⟩
    exact
      ⟨R.intake, R.sectorPullThrough,
        R.sectorVocabularyAvailable_proof,
        R.responseCalculusAvailable_proof,
        R.noFluidRegularityTheoremClaimed_proof,
        R.hAThetaAvailable_proof,
        R.tUAThetaAvailable_proof,
        R.connectionDirectionSplits_proof,
        R.firstResponsePullsThrough_proof,
        R.hAThetaPullsThrough_proof,
        R.tUAThetaPullsThrough_proof⟩
  · intro h
    rcases h with
      ⟨intake, sectorPullThrough,
        sectorVocabularyAvailable_proof,
        responseCalculusAvailable_proof,
        noFluidRegularityTheoremClaimed_proof,
        hAThetaAvailable_proof,
        tUAThetaAvailable_proof,
        connectionDirectionSplits_proof,
        firstResponsePullsThrough_proof,
        hAThetaPullsThrough_proof,
        tUAThetaPullsThrough_proof⟩
    exact
      ⟨{ intake := intake
         sectorPullThrough := sectorPullThrough
         sectorVocabularyAvailable_proof :=
          sectorVocabularyAvailable_proof
         responseCalculusAvailable_proof :=
          responseCalculusAvailable_proof
         noFluidRegularityTheoremClaimed_proof :=
          noFluidRegularityTheoremClaimed_proof
         hAThetaAvailable_proof := hAThetaAvailable_proof
         tUAThetaAvailable_proof := tUAThetaAvailable_proof
         connectionDirectionSplits_proof :=
          connectionDirectionSplits_proof
         firstResponsePullsThrough_proof :=
          firstResponsePullsThrough_proof
         hAThetaPullsThrough_proof := hAThetaPullsThrough_proof
         tUAThetaPullsThrough_proof := tUAThetaPullsThrough_proof }⟩

/-- Field-obligation normal form of the generalized-forces source theorem. -/
theorem selectedCH2ForcesSourceTheorem_iff_fieldObligations :
    SelectedCH2ForcesSourceTheorem.{u} ↔
      SelectedCH2ForcesFieldObligations.{u} := by
  exact selectedCH2ForcesSourceTheorem_iff_exists_rawGates

/-- Raw generalized-forces gates immediately prove the generalized-forces
source theorem. -/
theorem selectedCH2ForcesSourceTheorem_of_rawForcesSourceData
    (R : SelectedCH2RawForcesSourceData.{u}) :
    SelectedCH2ForcesSourceTheorem.{u} :=
  ⟨R⟩

/-- A filled generalized-forces Hermitian response source immediately proves
the generalized-forces source theorem. -/
theorem selectedCH2ForcesSourceTheorem_of_HermitianResponseInput
    {P : ReproductionProblem.{u}}
    (I : GeneralizedForcesHermitianResponseInput.{u, v} P) :
    SelectedCH2ForcesSourceTheorem.{u} :=
  ⟨SelectedCH2RawForcesSourceData.ofHermitianResponseInput I⟩

/-- A filled formula-level `CH2` response source immediately proves the
generalized-forces source theorem. -/
theorem selectedCH2ForcesSourceTheorem_of_CH2ResponseFormulaInput
    {P : ReproductionProblem.{u}}
    (I : GeneralizedForcesCH2ResponseFormulaInput.{u, v} P) :
    SelectedCH2ForcesSourceTheorem.{u} :=
  ⟨SelectedCH2RawForcesSourceData.ofCH2ResponseFormulaInput I⟩

/-- A filled branch-level response source immediately proves the
generalized-forces source theorem. -/
theorem selectedCH2ForcesSourceTheorem_of_BranchResponseFormulaInput
    {P : ReproductionProblem.{u}}
    (I : SelectedCH2BranchResponseFormulaInput.{u, v} P) :
    SelectedCH2ForcesSourceTheorem.{u} :=
  ⟨SelectedCH2RawForcesSourceData.ofBranchResponseFormulaInput I⟩

/-- A filled single-provenance branch response source immediately proves the
generalized-forces source theorem. -/
theorem selectedCH2ForcesSourceTheorem_of_SingleBranchResponseFormulaInput
    {P : ReproductionProblem.{u}}
    (I : SelectedCH2SingleBranchResponseFormulaInput.{u, v} P) :
    SelectedCH2ForcesSourceTheorem.{u} :=
  ⟨SelectedCH2RawForcesSourceData.ofSingleBranchResponseFormulaInput I⟩

/-- A filled flattened Stage 5 source theorem input immediately proves the
generalized-forces source theorem. -/
theorem selectedCH2ForcesSourceTheorem_of_SourceTheoremInput
    {P : ReproductionProblem.{u}}
    (I : SelectedCH2ClosureCalculusSourceTheoremInput.{u, v} P) :
    SelectedCH2ForcesSourceTheorem.{u} :=
  ⟨SelectedCH2RawForcesSourceData.ofSourceTheoremInput I⟩

namespace SelectedCH2ForcesSourceCertificate

variable {P : ReproductionProblem.{u}}

/-- Package raw generalized-forces gates as the modular forces source
certificate. -/
def ofRawForcesSourceData
    (R : SelectedCH2RawForcesSourceData.{u}) :
    SelectedCH2ForcesSourceCertificate.{u} :=
  R.toForcesSourceCertificate

/-- Any filled generalized-forces Hermitian response source already supplies
exactly the forces-side gates required by the selected `CH2` source theorem. -/
def ofHermitianResponseInput
    (I : GeneralizedForcesHermitianResponseInput.{u, v} P) :
    SelectedCH2ForcesSourceCertificate.{u} where
  intake := I.intake
  sectorPullThrough := I.sectorPullThrough
  sectorVocabularyAvailable_proof :=
    I.sectorVocabularyAvailable_proof
  responseCalculusAvailable_proof :=
    I.responseCalculusAvailable_proof
  noFluidRegularityTheoremClaimed_proof :=
    I.noFluidRegularityTheoremClaimed_proof
  hAThetaAvailable_proof := I.hAThetaAvailable_proof
  tUAThetaAvailable_proof := I.tUAThetaAvailable_proof
  connectionDirectionSplits_proof :=
    I.connectionDirectionSplits_proof
  firstResponsePullsThrough_proof :=
    I.firstResponsePullsThrough_proof
  hAThetaPullsThrough_proof :=
    I.hAThetaPullsThrough_proof
  tUAThetaPullsThrough_proof :=
    I.tUAThetaPullsThrough_proof

/-- A formula-level `CH2` response source discharges the modular forces
certificate by forgetting the boundary/kernel response labels and retaining
only the generalized-forces intake and pull-through gates. -/
def ofCH2ResponseFormulaInput
    (I : GeneralizedForcesCH2ResponseFormulaInput.{u, v} P) :
    SelectedCH2ForcesSourceCertificate.{u} where
  intake := I.intake
  sectorPullThrough := I.sectorPullThrough
  sectorVocabularyAvailable_proof :=
    I.sectorVocabularyAvailable_proof
  responseCalculusAvailable_proof :=
    I.responseCalculusAvailable_proof
  noFluidRegularityTheoremClaimed_proof :=
    I.noFluidRegularityTheoremClaimed_proof
  hAThetaAvailable_proof := I.hAThetaAvailable_proof
  tUAThetaAvailable_proof := I.tUAThetaAvailable_proof
  connectionDirectionSplits_proof :=
    I.connectionDirectionSplits_proof
  firstResponsePullsThrough_proof :=
    I.firstResponsePullsThrough_proof
  hAThetaPullsThrough_proof :=
    I.hAThetaPullsThrough_proof
  tUAThetaPullsThrough_proof :=
    I.tUAThetaPullsThrough_proof

/-- A branch-level selected response source also contains the complete
forces-side certificate. -/
def ofBranchResponseFormulaInput
    (I : SelectedCH2BranchResponseFormulaInput.{u, v} P) :
    SelectedCH2ForcesSourceCertificate.{u} where
  intake := I.intake
  sectorPullThrough := I.sectorPullThrough
  sectorVocabularyAvailable_proof :=
    I.sectorVocabularyAvailable_proof
  responseCalculusAvailable_proof :=
    I.responseCalculusAvailable_proof
  noFluidRegularityTheoremClaimed_proof :=
    I.noFluidRegularityTheoremClaimed_proof
  hAThetaAvailable_proof := I.hAThetaAvailable_proof
  tUAThetaAvailable_proof := I.tUAThetaAvailable_proof
  connectionDirectionSplits_proof :=
    I.connectionDirectionSplits_proof
  firstResponsePullsThrough_proof :=
    I.firstResponsePullsThrough_proof
  hAThetaPullsThrough_proof :=
    I.hAThetaPullsThrough_proof
  tUAThetaPullsThrough_proof :=
    I.tUAThetaPullsThrough_proof

/-- A single-provenance branch response source discharges the modular
forces-side certificate through its embedded branch response data. -/
def ofSingleBranchResponseFormulaInput
    (I : SelectedCH2SingleBranchResponseFormulaInput.{u, v} P) :
    SelectedCH2ForcesSourceCertificate.{u} :=
  ofBranchResponseFormulaInput I.response

/-- The flattened Stage 5 source theorem input can be projected to the
modular forces-side certificate. -/
def ofSourceTheoremInput
    (I : SelectedCH2ClosureCalculusSourceTheoremInput.{u, v} P) :
    SelectedCH2ForcesSourceCertificate.{u} where
  intake := I.intake
  sectorPullThrough := I.sectorPullThrough
  sectorVocabularyAvailable_proof :=
    I.sectorVocabularyAvailable_proof
  responseCalculusAvailable_proof :=
    I.responseCalculusAvailable_proof
  noFluidRegularityTheoremClaimed_proof :=
    I.noFluidRegularityTheoremClaimed_proof
  hAThetaAvailable_proof := I.hAThetaAvailable_proof
  tUAThetaAvailable_proof := I.tUAThetaAvailable_proof
  connectionDirectionSplits_proof :=
    I.connectionDirectionSplits_proof
  firstResponsePullsThrough_proof :=
    I.firstResponsePullsThrough_proof
  hAThetaPullsThrough_proof :=
    I.hAThetaPullsThrough_proof
  tUAThetaPullsThrough_proof :=
    I.tUAThetaPullsThrough_proof

variable (F : SelectedCH2ForcesSourceCertificate.{u})

/-- The forces certificate exposes the generalized-forces sector vocabulary
gate. -/
theorem sectorVocabularyAvailable :
    F.intake.sectorVocabularyAvailable :=
  F.sectorVocabularyAvailable_proof

/-- The forces certificate exposes the generalized-forces response-calculus
gate. -/
theorem responseCalculusAvailable :
    F.intake.responseCalculusAvailable :=
  F.responseCalculusAvailable_proof

/-- The forces certificate records that this stage does not claim a fluid
regularity theorem. -/
theorem noFluidRegularityTheoremClaimed :
    F.intake.noFluidRegularityTheoremClaimed :=
  F.noFluidRegularityTheoremClaimed_proof

/-- The forces certificate exposes `H_ATheta` availability. -/
theorem hAThetaAvailable :
    F.intake.phaseRadialBlocks.hAThetaAvailable :=
  F.hAThetaAvailable_proof

/-- The forces certificate exposes `T_uATheta` availability. -/
theorem tUAThetaAvailable :
    F.intake.phaseRadialBlocks.tUAThetaAvailable :=
  F.tUAThetaAvailable_proof

/-- The forces certificate exposes connection-direction splitting. -/
theorem connectionDirectionSplits :
    F.sectorPullThrough.connectionDirectionSplits :=
  F.connectionDirectionSplits_proof

/-- The forces certificate exposes first-response pull-through. -/
theorem firstResponsePullsThrough :
    F.sectorPullThrough.firstResponsePullsThrough :=
  F.firstResponsePullsThrough_proof

/-- The forces certificate exposes `H_ATheta` pull-through. -/
theorem hAThetaPullsThrough :
    F.sectorPullThrough.hAThetaPullsThrough :=
  F.hAThetaPullsThrough_proof

/-- The forces certificate exposes `T_uATheta` pull-through. -/
theorem tUAThetaPullsThrough :
    F.sectorPullThrough.tUAThetaPullsThrough :=
  F.tUAThetaPullsThrough_proof

end SelectedCH2ForcesSourceCertificate

/-- Single source-certificate shape for the remaining selected `CH2`
closure-calculus theorem.

This is the narrow source theorem target after Stage 5: it asks for one
selected FPL provenance object, the concrete selected Heisenberg boundary
chart/density compatibility, the selected closed-form Euclidean ball
power-law package, and the generalized-forces intake/pull-through gates.  The
certificate does not add new mathematical assumptions beyond the raw fields
already required by `ofCanonicalBoundaryKernelPowerLaw`; it only packages
them as one reviewable object. -/
structure SelectedCH2ClosureCalculusSourceCertificate
    (P : ReproductionProblem.{u}) where
  provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P
  chart : ULift.{u} HeisenbergBoundaryPoint ->
    provenance.standardContactResidue.angularData.point
  angularFactorFromCrossRatio :
    ULift.{u} HeisenbergBoundaryPoint ->
      ULift.{u} HeisenbergBoundaryPoint -> Prop
  angularFactorFromTriple :
    ULift.{u} HeisenbergBoundaryPoint ->
      ULift.{u} HeisenbergBoundaryPoint ->
        ULift.{u} HeisenbergBoundaryPoint -> Prop
  crossRatio_angularFactor_compatible :
    ∀ ξ η : ULift.{u} HeisenbergBoundaryPoint,
      angularFactorFromCrossRatio ξ η ->
        provenance.standardContactResidue.angularData.factor (chart ξ) =
          provenance.standardContactResidue.angularData.factor (chart η)
  triple_angularFactor_compatible :
    ∀ ξ η ζ : ULift.{u} HeisenbergBoundaryPoint,
      angularFactorFromTriple ξ η ζ ->
        provenance.standardContactResidue.angularData.factor (chart ξ) =
          provenance.standardContactResidue.angularData.factor (chart ζ)
  contactCarrierEquiv :
    provenance.standardContactResidue.angularData.point ≃
      provenance.standardContactResidue.storedStandardContactVolumeData.boundaryCarrier
  infinityDensity : ℝ
  chart_contactVolumeDensity_eq :
    ∀ ξ : ULift.{u} HeisenbergBoundaryPoint,
      provenance.standardContactResidue.storedStandardContactVolumeData.volumeDensity
        (contactCarrierEquiv (chart ξ)) =
          standardHeisenbergContactVolumeDensityCandidate infinityDensity ξ
  closedForm :
    BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P
  closedForm_powerLaw_eq_selected :
    closedForm.toBoundaryPowerLawKernelData =
      provenance.boundaryModel.powerLaw
  closedForm_dimension_eq_two : closedForm.dimension = 2
  intake : GeneralizedForces.GeneralizedForcesIntake.{u}
  sectorPullThrough :
    GeneralizedForces.SectorPullThroughTarget intake.hierarchy
  sectorVocabularyAvailable_proof :
    intake.sectorVocabularyAvailable
  responseCalculusAvailable_proof :
    intake.responseCalculusAvailable
  noFluidRegularityTheoremClaimed_proof :
    intake.noFluidRegularityTheoremClaimed
  hAThetaAvailable_proof :
    intake.phaseRadialBlocks.hAThetaAvailable
  tUAThetaAvailable_proof :
    intake.phaseRadialBlocks.tUAThetaAvailable
  connectionDirectionSplits_proof :
    sectorPullThrough.connectionDirectionSplits
  firstResponsePullsThrough_proof :
    sectorPullThrough.firstResponsePullsThrough
  hAThetaPullsThrough_proof :
    sectorPullThrough.hAThetaPullsThrough
  tUAThetaPullsThrough_proof :
    sectorPullThrough.tUAThetaPullsThrough

namespace SelectedCH2ClosureCalculusSourceCertificate

variable {P : ReproductionProblem.{u}}
  (C : SelectedCH2ClosureCalculusSourceCertificate.{u, v} P)

/-- Assemble the full source certificate from the three modular source
certificates: boundary, kernel, and generalized-forces. -/
noncomputable def ofBoundaryKernelForces
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P)
    (boundary :
      SelectedCH2BoundarySourceCertificate.{u, v} P provenance)
    (kernel :
      SelectedCH2KernelSourceCertificate.{u, v} P provenance)
    (forces : SelectedCH2ForcesSourceCertificate.{u}) :
    SelectedCH2ClosureCalculusSourceCertificate.{u, v} P where
  provenance := provenance
  chart := boundary.chart
  angularFactorFromCrossRatio :=
    boundary.angularFactorFromCrossRatio
  angularFactorFromTriple :=
    boundary.angularFactorFromTriple
  crossRatio_angularFactor_compatible :=
    boundary.crossRatio_angularFactor_compatible
  triple_angularFactor_compatible :=
    boundary.triple_angularFactor_compatible
  contactCarrierEquiv := boundary.contactCarrierEquiv
  infinityDensity := boundary.infinityDensity
  chart_contactVolumeDensity_eq :=
    boundary.chart_contactVolumeDensity_eq
  closedForm := kernel.closedForm
  closedForm_powerLaw_eq_selected :=
    kernel.closedForm_powerLaw_eq_selected
  closedForm_dimension_eq_two :=
    kernel.closedForm_dimension_eq_two
  intake := forces.intake
  sectorPullThrough := forces.sectorPullThrough
  sectorVocabularyAvailable_proof :=
    forces.sectorVocabularyAvailable_proof
  responseCalculusAvailable_proof :=
    forces.responseCalculusAvailable_proof
  noFluidRegularityTheoremClaimed_proof :=
    forces.noFluidRegularityTheoremClaimed_proof
  hAThetaAvailable_proof := forces.hAThetaAvailable_proof
  tUAThetaAvailable_proof := forces.tUAThetaAvailable_proof
  connectionDirectionSplits_proof :=
    forces.connectionDirectionSplits_proof
  firstResponsePullsThrough_proof :=
    forces.firstResponsePullsThrough_proof
  hAThetaPullsThrough_proof :=
    forces.hAThetaPullsThrough_proof
  tUAThetaPullsThrough_proof :=
    forces.tUAThetaPullsThrough_proof

/-- A filled source certificate mechanically produces the flattened Stage 5
source theorem input. -/
noncomputable def toSourceTheoremInput :
    SelectedCH2ClosureCalculusSourceTheoremInput.{u, v} P :=
  SelectedCH2ClosureCalculusSourceTheoremInput.ofCanonicalBoundaryKernelPowerLaw
    C.provenance
    C.chart
    C.angularFactorFromCrossRatio
    C.angularFactorFromTriple
    C.crossRatio_angularFactor_compatible
    C.triple_angularFactor_compatible
    C.contactCarrierEquiv
    C.infinityDensity
    C.chart_contactVolumeDensity_eq
    C.closedForm
    C.closedForm_powerLaw_eq_selected
    C.closedForm_dimension_eq_two
    C.intake
    C.sectorPullThrough
    C.sectorVocabularyAvailable_proof
    C.responseCalculusAvailable_proof
    C.noFluidRegularityTheoremClaimed_proof
    C.hAThetaAvailable_proof
    C.tUAThetaAvailable_proof
    C.connectionDirectionSplits_proof
    C.firstResponsePullsThrough_proof
    C.hAThetaPullsThrough_proof
    C.tUAThetaPullsThrough_proof

/-- The source certificate exposes the selected-boundary formula package built
from its raw Heisenberg chart fields. -/
noncomputable def boundaryFormulaSource :
    SelectedHeisenbergContactAngularFormulaInput.{u, v} P :=
  C.toSourceTheoremInput.boundaryFormulaSource

/-- The source certificate exposes the selected-kernel formula package built
from its raw closed-form Euclidean ball fields. -/
noncomputable def kernelFormulaSource :
    SelectedBallLeftNormalizedBranchFormulaInput.{u, v} P :=
  C.toSourceTheoremInput.kernelFormulaSource

/-- The source certificate exposes the theorem-facing selected `CH2`
closure-calculus data obtained from the flattened source theorem input. -/
noncomputable def toSelectedCH2ClosureCalculusTheoremData :
    SelectedCH2ClosureCalculusTheoremData.{u, v} P :=
  C.toSourceTheoremInput.toSelectedCH2ClosureCalculusTheoremData

/-- The source certificate conversion keeps the named selected FPL
provenance. -/
theorem toSourceTheoremInput_provenance :
    C.toSourceTheoremInput.provenance = C.provenance :=
  rfl

/-- The source certificate conversion builds the selected-boundary package
from the same selected FPL provenance. -/
theorem toSourceTheoremInput_boundary_provenance_eq :
    C.toSourceTheoremInput.boundaryFormulaSource.provenance = C.provenance :=
  C.toSourceTheoremInput.boundary_provenance_eq

/-- The source certificate conversion builds the selected-kernel package from
the same selected FPL provenance. -/
theorem toSourceTheoremInput_kernel_provenance_eq :
    C.toSourceTheoremInput.kernelFormulaSource.provenance = C.provenance :=
  C.toSourceTheoremInput.kernel_provenance_eq

/-- The certificate-level selected-boundary package is anchored in the same
selected FPL provenance. -/
theorem boundaryFormulaSource_provenance_eq :
    C.boundaryFormulaSource.provenance = C.provenance :=
  C.toSourceTheoremInput_boundary_provenance_eq

/-- The certificate-level selected-kernel package is anchored in the same
selected FPL provenance. -/
theorem kernelFormulaSource_provenance_eq :
    C.kernelFormulaSource.provenance = C.provenance :=
  C.toSourceTheoremInput_kernel_provenance_eq

/-- The certificate stores the remaining selected-kernel package equality
needed to identify the closed-form Euclidean ball with the selected FPL
boundary power law. -/
theorem closedForm_toBoundaryPowerLawKernelData_eq_selected :
    C.closedForm.toBoundaryPowerLawKernelData =
      C.provenance.boundaryModel.powerLaw :=
  C.closedForm_powerLaw_eq_selected

/-- The certificate stores the remaining selected-kernel dimension convention:
the closed-form Euclidean ball has complex dimension two. -/
theorem closedForm_dimension_eq_two_readout :
    C.closedForm.dimension = 2 :=
  C.closedForm_dimension_eq_two

/-- The certificate conversion exposes the finite Heisenberg contact-density
normalization. -/
theorem finite_contactVolumeDensity_eq_four
    (ξ : Complex × ℝ) :
    C.toSourceTheoremInput.boundaryFormulaSource.toHeisenbergContactAngularSourceInput.heisenbergContactVolumeDensity
      (ULift.up (some ξ)) = 4 :=
  SelectedCH2ClosureCalculusSourceTheoremInput.finite_contactVolumeDensity_eq_four
    C.toSourceTheoremInput ξ

/-- The certificate conversion exposes the selected closed-form kernel
agreement with the single selected FPL boundary power-law package. -/
theorem closedForm_toBoundaryPowerLawKernelData_eq_singleBoundaryPowerLaw :
    C.toSourceTheoremInput.kernelFormulaSource.closedForm.toBoundaryPowerLawKernelData =
      C.toSourceTheoremInput.provenance.boundaryModel.powerLaw :=
  SelectedCH2ClosureCalculusSourceTheoremInput.closedForm_toBoundaryPowerLawKernelData_eq_singleBoundaryPowerLaw
    C.toSourceTheoremInput

/-- The certificate conversion exposes the standard `q,u,A,Theta` response
direction assignment. -/
theorem responseDirectionAssignment_standard :
    C.toSourceTheoremInput.directionAssignment =
      standardHermitianCH2ResponseDirectionAssignment :=
  SelectedCH2ClosureCalculusSourceTheoremInput.responseDirectionAssignment_standard
    C.toSourceTheoremInput

/-- The certificate conversion exposes the generalized-forces sector
vocabulary gate. -/
theorem sectorVocabularyAvailable :
    C.toSourceTheoremInput.intake.sectorVocabularyAvailable :=
  SelectedCH2ClosureCalculusSourceTheoremInput.sectorVocabularyAvailable
    C.toSourceTheoremInput

/-- The certificate conversion exposes the generalized-forces response
calculus gate. -/
theorem responseCalculusAvailable :
    C.toSourceTheoremInput.intake.responseCalculusAvailable :=
  SelectedCH2ClosureCalculusSourceTheoremInput.responseCalculusAvailable
    C.toSourceTheoremInput

/-- The certificate conversion records that this stage does not claim a fluid
regularity theorem. -/
theorem noFluidRegularityTheoremClaimed :
    C.toSourceTheoremInput.intake.noFluidRegularityTheoremClaimed :=
  SelectedCH2ClosureCalculusSourceTheoremInput.noFluidRegularityTheoremClaimed
    C.toSourceTheoremInput

/-- The certificate conversion exposes connection-direction sector splitting.
-/
theorem connectionDirectionSplits :
    C.toSourceTheoremInput.sectorPullThrough.connectionDirectionSplits :=
  SelectedCH2ClosureCalculusSourceTheoremInput.connectionDirectionSplits
    C.toSourceTheoremInput

/-- The certificate conversion exposes first-response pull-through. -/
theorem firstResponsePullsThrough :
    C.toSourceTheoremInput.sectorPullThrough.firstResponsePullsThrough :=
  SelectedCH2ClosureCalculusSourceTheoremInput.firstResponsePullsThrough
    C.toSourceTheoremInput

/-- The certificate conversion exposes `H_ATheta` pull-through. -/
theorem hAThetaPullsThrough :
    C.toSourceTheoremInput.sectorPullThrough.hAThetaPullsThrough :=
  SelectedCH2ClosureCalculusSourceTheoremInput.hAThetaPullsThrough
    C.toSourceTheoremInput

/-- The certificate conversion exposes `T_uATheta` pull-through. -/
theorem tUAThetaPullsThrough :
    C.toSourceTheoremInput.sectorPullThrough.tUAThetaPullsThrough :=
  SelectedCH2ClosureCalculusSourceTheoremInput.tUAThetaPullsThrough
    C.toSourceTheoremInput

/-- A filled source certificate is already enough to produce theorem-facing
selected `CH2` closure-calculus data. -/
theorem selectedCH2ClosureCalculusTheoremData_exists :
    ∃ T : SelectedCH2ClosureCalculusTheoremData.{u, v} P,
      T = C.toSourceTheoremInput.toSelectedCH2ClosureCalculusTheoremData :=
  SelectedCH2ClosureCalculusSourceTheoremInput.selectedCH2ClosureCalculusTheoremData_exists
    C.toSourceTheoremInput

end SelectedCH2ClosureCalculusSourceCertificate

/-- Modular source-certificate target for the selected `CH2` closure
calculus.

This is the most convenient final source-proof shape: one selected FPL branch
provenance, plus independent boundary, kernel, and generalized-forces
certificates anchored in that branch.  It converts to the flat source
certificate and then to the theorem-facing `CH2` closure-calculus data. -/
structure SelectedCH2ModularSourceCertificate
    (P : ReproductionProblem.{u}) where
  provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P
  boundary : SelectedCH2BoundarySourceCertificate.{u, v} P provenance
  kernel : SelectedCH2KernelSourceCertificate.{u, v} P provenance
  forces : SelectedCH2ForcesSourceCertificate.{u}

namespace SelectedCH2ModularSourceCertificate

variable {P : ReproductionProblem.{u}}

/-- A filled flattened Stage 5 source theorem input contains all three modular
source certificates: selected boundary, selected kernel, and
generalized-forces. -/
def ofSourceTheoremInput
    (I : SelectedCH2ClosureCalculusSourceTheoremInput.{u, v} P) :
    SelectedCH2ModularSourceCertificate.{u, v} P where
  provenance := I.provenance
  boundary :=
    SelectedCH2BoundarySourceCertificate.ofSourceTheoremInput I
  kernel :=
    SelectedCH2KernelSourceCertificate.ofSourceTheoremInput I
  forces :=
    SelectedCH2ForcesSourceCertificate.ofSourceTheoremInput I

variable
  (M : SelectedCH2ModularSourceCertificate.{u, v} P)

/-- Assemble the modular source certificate into the flat source certificate. -/
noncomputable def toSourceCertificate :
    SelectedCH2ClosureCalculusSourceCertificate.{u, v} P :=
  SelectedCH2ClosureCalculusSourceCertificate.ofBoundaryKernelForces
    M.provenance
    M.boundary
    M.kernel
    M.forces

/-- Convert the modular source certificate to the flattened Stage 5 source
theorem input. -/
noncomputable def toSourceTheoremInput :
    SelectedCH2ClosureCalculusSourceTheoremInput.{u, v} P :=
  M.toSourceCertificate.toSourceTheoremInput

/-- Convert the modular source certificate to theorem-facing selected `CH2`
closure-calculus data. -/
noncomputable def toSelectedCH2ClosureCalculusTheoremData :
    SelectedCH2ClosureCalculusTheoremData.{u, v} P :=
  M.toSourceTheoremInput.toSelectedCH2ClosureCalculusTheoremData

/-- The modular certificate's flat source certificate preserves the selected
FPL provenance. -/
theorem toSourceCertificate_provenance :
    M.toSourceCertificate.provenance = M.provenance :=
  rfl

/-- The modular certificate's flattened source theorem input preserves the
selected FPL provenance. -/
theorem toSourceTheoremInput_provenance :
    M.toSourceTheoremInput.provenance = M.provenance :=
  rfl

/-- The modular certificate's boundary package is anchored in the selected FPL
provenance. -/
theorem boundary_provenance_eq :
    M.toSourceTheoremInput.boundaryFormulaSource.provenance =
      M.provenance :=
  M.toSourceTheoremInput.boundary_provenance_eq

/-- The modular certificate's kernel package is anchored in the selected FPL
provenance. -/
theorem kernel_provenance_eq :
    M.toSourceTheoremInput.kernelFormulaSource.provenance =
      M.provenance :=
  M.toSourceTheoremInput.kernel_provenance_eq

/-- A filled modular certificate is enough to produce theorem-facing selected
`CH2` closure-calculus data. -/
theorem selectedCH2ClosureCalculusTheoremData_exists :
    ∃ T : SelectedCH2ClosureCalculusTheoremData.{u, v} P,
      T = M.toSelectedCH2ClosureCalculusTheoremData :=
  ⟨M.toSelectedCH2ClosureCalculusTheoremData, rfl⟩

end SelectedCH2ModularSourceCertificate

/-- Modular source certificate anchored to a concrete FPL selected-ladder
output.

This removes the last existential looseness from the Stage 5 source target:
the boundary and kernel certificates are both parameterized by
`FPLSelectedCH2BranchProvenance.ofSelection selection`, so they are visibly
anchored in the named FPL selection rather than in an arbitrary provenance
object. -/
structure SelectedCH2ModularSourceCertificateForSelection
    (P : ReproductionProblem.{u})
    (selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P) where
  boundary :
    SelectedCH2BoundarySourceCertificate.{u, v} P
      (FPLSelectedCH2BranchProvenance.ofSelection selection)
  kernel :
    SelectedCH2KernelSourceCertificate.{u, v} P
      (FPLSelectedCH2BranchProvenance.ofSelection selection)
  forces : SelectedCH2ForcesSourceCertificate.{u}

namespace SelectedCH2ModularSourceCertificateForSelection

variable {P : ReproductionProblem.{u}}
  {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}
  (M : SelectedCH2ModularSourceCertificateForSelection.{u, v} P selection)

/-- The selected-ladder certificate exposes the concrete selected FPL
provenance it is anchored in. -/
def provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P :=
  FPLSelectedCH2BranchProvenance.ofSelection selection

/-- Forget the explicit selected-ladder anchor to obtain the general modular
source certificate. -/
noncomputable def toModularSourceCertificate :
    SelectedCH2ModularSourceCertificate.{u, v} P where
  provenance := FPLSelectedCH2BranchProvenance.ofSelection selection
  boundary := M.boundary
  kernel := M.kernel
  forces := M.forces

/-- The selected-ladder wrapper converts to a modular source certificate whose
provenance is the selected FPL provenance of that ladder output. -/
theorem toModularSourceCertificate_provenance :
    M.toModularSourceCertificate.provenance =
      FPLSelectedCH2BranchProvenance.ofSelection selection :=
  rfl

/-- The selected-ladder wrapper's flattened source theorem input is anchored
in the selected FPL provenance of the named ladder output. -/
theorem toSourceTheoremInput_provenance :
    M.toModularSourceCertificate.toSourceTheoremInput.provenance =
      FPLSelectedCH2BranchProvenance.ofSelection selection :=
  rfl

/-- Convert the selected-ladder wrapper to the flattened Stage 5 source theorem
input. -/
noncomputable def toSourceTheoremInput :
    SelectedCH2ClosureCalculusSourceTheoremInput.{u, v} P :=
  M.toModularSourceCertificate.toSourceTheoremInput

/-- The selected-ladder wrapper's selected-boundary package is anchored in the
selected FPL provenance of the named ladder output. -/
theorem boundary_provenance_eq :
    M.toSourceTheoremInput.boundaryFormulaSource.provenance =
      FPLSelectedCH2BranchProvenance.ofSelection selection :=
  M.toSourceTheoremInput.boundary_provenance_eq

/-- The selected-ladder wrapper's selected-kernel package is anchored in the
selected FPL provenance of the named ladder output. -/
theorem kernel_provenance_eq :
    M.toSourceTheoremInput.kernelFormulaSource.provenance =
      FPLSelectedCH2BranchProvenance.ofSelection selection :=
  M.toSourceTheoremInput.kernel_provenance_eq

/-- Convert the selected-ladder wrapper to theorem-facing selected `CH2`
closure-calculus data. -/
noncomputable def toSelectedCH2ClosureCalculusTheoremData :
    SelectedCH2ClosureCalculusTheoremData.{u, v} P :=
  M.toModularSourceCertificate.toSelectedCH2ClosureCalculusTheoremData

/-- A filled selected-ladder wrapper is enough to produce theorem-facing
selected `CH2` closure-calculus data. -/
theorem selectedCH2ClosureCalculusTheoremData_exists :
    ∃ T : SelectedCH2ClosureCalculusTheoremData.{u, v} P,
      T = M.toSelectedCH2ClosureCalculusTheoremData :=
  ⟨M.toSelectedCH2ClosureCalculusTheoremData, rfl⟩

end SelectedCH2ModularSourceCertificateForSelection

/-- Final Stage 5 source theorem proposition.

The remaining source theorem is precisely the assertion that the selected FPL
branch has a modular source certificate: boundary chart/contact-density
data, selected-kernel power-law data, and generalized-forces gates. -/
def SelectedCH2ClosureCalculusSourceTheorem
    (P : ReproductionProblem.{u}) : Prop :=
  Nonempty (SelectedCH2ModularSourceCertificate.{u, v} P)

/-- A filled flattened Stage 5 source theorem input proves the modular source
theorem by projecting out boundary, kernel, and generalized-forces
certificates. -/
theorem selectedCH2ClosureCalculusSourceTheorem_of_sourceTheoremInput
    {P : ReproductionProblem.{u}}
    (I : SelectedCH2ClosureCalculusSourceTheoremInput.{u, v} P) :
    SelectedCH2ClosureCalculusSourceTheorem.{u, v} P :=
  ⟨SelectedCH2ModularSourceCertificate.ofSourceTheoremInput I⟩

/-- Build the final Stage 5 source theorem directly from the three modular
source certificates and their shared selected FPL provenance. -/
theorem selectedCH2ClosureCalculusSourceTheorem_of_certificates
    {P : ReproductionProblem.{u}}
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P)
    (boundary : SelectedCH2BoundarySourceCertificate.{u, v} P provenance)
    (kernel : SelectedCH2KernelSourceCertificate.{u, v} P provenance)
    (forces : SelectedCH2ForcesSourceCertificate.{u}) :
    SelectedCH2ClosureCalculusSourceTheorem.{u, v} P :=
  ⟨{ provenance := provenance,
      boundary := boundary,
      kernel := kernel,
      forces := forces }⟩

/-- Build the final Stage 5 source theorem from the essential selected
boundary chart/contact-density data, the selected global Bergman power-law
model-kernel formula, and the generalized-forces certificate.

This is the compact source-theorem target for a modular source proof: the
boundary certificate is generated by the selected chart, carrier equivalence,
and contact-density identity, while the kernel certificate is generated by the
normalized-ball formula for the selected global power-law model kernel. -/
theorem selectedCH2ClosureCalculusSourceTheorem_of_essentialSourceData
    {P : ReproductionProblem.{u}}
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P)
    (chart : ULift.{u} HeisenbergBoundaryPoint ->
      provenance.standardContactResidue.angularData.point)
    (contactCarrierEquiv :
      provenance.standardContactResidue.angularData.point ≃
        provenance.standardContactResidue.storedStandardContactVolumeData.boundaryCarrier)
    (infinityDensity : ℝ)
    (chart_contactVolumeDensity_eq :
      ∀ ξ : ULift.{u} HeisenbergBoundaryPoint,
        provenance.standardContactResidue.storedStandardContactVolumeData.volumeDensity
          (contactCarrierEquiv (chart ξ)) =
            standardHeisenbergContactVolumeDensityCandidate infinityDensity ξ)
    (globalPowerLaw_modelKernel_eq_selectedBallFormula :
      (FPLSelectedCH2BranchProvenance.globalPowerLaw provenance).powerLaw.modelKernel =
        BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
          2
          provenance.boundaryModel.powerLaw.exponent
          (SelectedCH2KernelSourceCertificate.selectedNormalizedBallEquiv
            provenance))
    (forces : SelectedCH2ForcesSourceCertificate.{u}) :
    SelectedCH2ClosureCalculusSourceTheorem.{u, v} P :=
  selectedCH2ClosureCalculusSourceTheorem_of_certificates
    provenance
    (SelectedCH2BoundarySourceCertificate.ofChartCarrierDensity
      provenance
      chart
      contactCarrierEquiv
      infinityDensity
      chart_contactVolumeDensity_eq)
    (SelectedCH2KernelSourceCertificate.ofSelectedGlobalPowerLawModelKernelFormula
      provenance
      globalPowerLaw_modelKernel_eq_selectedBallFormula)
    forces

/-- Essential source data for the modular selected `CH2` source theorem.

This record is the compact downstream object to fill once the selected FPL
branch has been chosen: it contains only the boundary chart/contact-density
data, the selected global power-law normalized-ball kernel formula, and the
generalized-forces certificate. -/
structure SelectedCH2EssentialSourceData
    (P : ReproductionProblem.{u}) where
  provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P
  chart : ULift.{u} HeisenbergBoundaryPoint ->
    provenance.standardContactResidue.angularData.point
  contactCarrierEquiv :
    provenance.standardContactResidue.angularData.point ≃
      provenance.standardContactResidue.storedStandardContactVolumeData.boundaryCarrier
  infinityDensity : ℝ
  chart_contactVolumeDensity_eq :
    ∀ ξ : ULift.{u} HeisenbergBoundaryPoint,
      provenance.standardContactResidue.storedStandardContactVolumeData.volumeDensity
        (contactCarrierEquiv (chart ξ)) =
          standardHeisenbergContactVolumeDensityCandidate infinityDensity ξ
  globalPowerLaw_modelKernel_eq_selectedBallFormula :
    (FPLSelectedCH2BranchProvenance.globalPowerLaw provenance).powerLaw.modelKernel =
      BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
        2
        provenance.boundaryModel.powerLaw.exponent
        (SelectedCH2KernelSourceCertificate.selectedNormalizedBallEquiv
          provenance)
  forces : SelectedCH2ForcesSourceCertificate.{u}

namespace SelectedCH2EssentialSourceData

variable {P : ReproductionProblem.{u}}

/-- Build essential source data from raw boundary and kernel components plus
a prepackaged forces certificate. -/
def ofRawBoundaryKernel
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P)
    (boundary : SelectedCH2RawBoundarySourceData.{u, v} P provenance)
    (kernel : SelectedCH2RawKernelSourceData.{u, v} P provenance)
    (forces : SelectedCH2ForcesSourceCertificate.{u}) :
    SelectedCH2EssentialSourceData.{u, v} P where
  provenance := provenance
  chart := boundary.chart
  contactCarrierEquiv := boundary.contactCarrierEquiv
  infinityDensity := boundary.infinityDensity
  chart_contactVolumeDensity_eq := boundary.chart_contactVolumeDensity_eq
  globalPowerLaw_modelKernel_eq_selectedBallFormula :=
    kernel.globalPowerLaw_modelKernel_eq_selectedBallFormula
  forces := forces

/-- Build essential source data from raw boundary, kernel, and generalized
forces components. -/
def ofRawComponents
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P)
    (boundary : SelectedCH2RawBoundarySourceData.{u, v} P provenance)
    (kernel : SelectedCH2RawKernelSourceData.{u, v} P provenance)
    (rawForces : SelectedCH2RawForcesSourceData.{u}) :
    SelectedCH2EssentialSourceData.{u, v} P :=
  ofRawBoundaryKernel
    provenance
    boundary
    kernel
    rawForces.toForcesSourceCertificate

/-- Build essential source data from raw generalized-forces gates rather than
from a prepackaged forces certificate. -/
def ofRawForces
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P)
    (chart : ULift.{u} HeisenbergBoundaryPoint ->
      provenance.standardContactResidue.angularData.point)
    (contactCarrierEquiv :
      provenance.standardContactResidue.angularData.point ≃
        provenance.standardContactResidue.storedStandardContactVolumeData.boundaryCarrier)
    (infinityDensity : ℝ)
    (chart_contactVolumeDensity_eq :
      ∀ ξ : ULift.{u} HeisenbergBoundaryPoint,
        provenance.standardContactResidue.storedStandardContactVolumeData.volumeDensity
          (contactCarrierEquiv (chart ξ)) =
            standardHeisenbergContactVolumeDensityCandidate infinityDensity ξ)
    (globalPowerLaw_modelKernel_eq_selectedBallFormula :
      (FPLSelectedCH2BranchProvenance.globalPowerLaw provenance).powerLaw.modelKernel =
        BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
          2
          provenance.boundaryModel.powerLaw.exponent
          (SelectedCH2KernelSourceCertificate.selectedNormalizedBallEquiv
            provenance))
    (rawForces : SelectedCH2RawForcesSourceData.{u}) :
    SelectedCH2EssentialSourceData.{u, v} P where
  provenance := provenance
  chart := chart
  contactCarrierEquiv := contactCarrierEquiv
  infinityDensity := infinityDensity
  chart_contactVolumeDensity_eq := chart_contactVolumeDensity_eq
  globalPowerLaw_modelKernel_eq_selectedBallFormula :=
    globalPowerLaw_modelKernel_eq_selectedBallFormula
  forces := rawForces.toForcesSourceCertificate

/-- Extract the raw boundary component stored in essential source data. -/
def toRawBoundarySourceData
    (E : SelectedCH2EssentialSourceData.{u, v} P) :
    SelectedCH2RawBoundarySourceData.{u, v} P E.provenance where
  chart := E.chart
  contactCarrierEquiv := E.contactCarrierEquiv
  infinityDensity := E.infinityDensity
  chart_contactVolumeDensity_eq := E.chart_contactVolumeDensity_eq

/-- Extract the raw kernel component stored in essential source data. -/
def toRawKernelSourceData
    (E : SelectedCH2EssentialSourceData.{u, v} P) :
    SelectedCH2RawKernelSourceData.{u, v} P E.provenance where
  globalPowerLaw_modelKernel_eq_selectedBallFormula :=
    E.globalPowerLaw_modelKernel_eq_selectedBallFormula

/-- Convert essential source data into the selected-boundary source
certificate. -/
def boundaryCertificate
    (E : SelectedCH2EssentialSourceData.{u, v} P) :
    SelectedCH2BoundarySourceCertificate.{u, v} P E.provenance :=
  E.toRawBoundarySourceData.toBoundarySourceCertificate

/-- Convert essential source data into the selected-kernel source certificate.
-/
noncomputable def kernelCertificate
    (E : SelectedCH2EssentialSourceData.{u, v} P) :
    SelectedCH2KernelSourceCertificate.{u, v} P E.provenance :=
  E.toRawKernelSourceData.toKernelSourceCertificate

/-- Convert essential source data into the modular source certificate. -/
noncomputable def toModularSourceCertificate
    (E : SelectedCH2EssentialSourceData.{u, v} P) :
    SelectedCH2ModularSourceCertificate.{u, v} P where
  provenance := E.provenance
  boundary := SelectedCH2EssentialSourceData.boundaryCertificate E
  kernel := SelectedCH2EssentialSourceData.kernelCertificate E
  forces := E.forces

/-- Essential source data proves the general capstone source theorem. -/
theorem sourceTheorem
    (E : SelectedCH2EssentialSourceData.{u, v} P) :
    SelectedCH2ClosureCalculusSourceTheorem.{u, v} P :=
  ⟨SelectedCH2EssentialSourceData.toModularSourceCertificate E⟩

/-- Essential source data produces theorem-facing selected `CH2`
closure-calculus data. -/
noncomputable def toSelectedCH2ClosureCalculusTheoremData
    (E : SelectedCH2EssentialSourceData.{u, v} P) :
    SelectedCH2ClosureCalculusTheoremData.{u, v} P :=
  (SelectedCH2EssentialSourceData.toModularSourceCertificate
    E).toSelectedCH2ClosureCalculusTheoremData

end SelectedCH2EssentialSourceData

/-- The three raw source components for the selected `CH2` capstone.

This is the atomized source theorem shape: one selected FPL provenance, one
raw boundary chart/contact-density component, one raw normalized-ball kernel
formula component, and one raw generalized-forces component. -/
structure SelectedCH2RawSourceComponents
    (P : ReproductionProblem.{u}) where
  provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P
  boundary : SelectedCH2RawBoundarySourceData.{u, v} P provenance
  kernel : SelectedCH2RawKernelSourceData.{u, v} P provenance
  forces : SelectedCH2RawForcesSourceData.{u}

namespace SelectedCH2RawSourceComponents

variable {P : ReproductionProblem.{u}}

/-- Convert raw source components into essential source data. -/
def toEssentialSourceData
    (R : SelectedCH2RawSourceComponents.{u, v} P) :
    SelectedCH2EssentialSourceData.{u, v} P :=
  SelectedCH2EssentialSourceData.ofRawComponents
    R.provenance
    R.boundary
    R.kernel
    R.forces

/-- Convert raw source components into the modular source certificate. -/
noncomputable def toModularSourceCertificate
    (R : SelectedCH2RawSourceComponents.{u, v} P) :
    SelectedCH2ModularSourceCertificate.{u, v} P :=
  R.toEssentialSourceData.toModularSourceCertificate

/-- Raw source components prove the general capstone source theorem. -/
theorem sourceTheorem
    (R : SelectedCH2RawSourceComponents.{u, v} P) :
    SelectedCH2ClosureCalculusSourceTheorem.{u, v} P :=
  R.toEssentialSourceData.sourceTheorem

/-- Raw source components produce theorem-facing selected `CH2`
closure-calculus data. -/
noncomputable def toSelectedCH2ClosureCalculusTheoremData
    (R : SelectedCH2RawSourceComponents.{u, v} P) :
    SelectedCH2ClosureCalculusTheoremData.{u, v} P :=
  R.toEssentialSourceData.toSelectedCH2ClosureCalculusTheoremData

end SelectedCH2RawSourceComponents

/-- Preferred raw-source theorem for the selected `CH2` closure calculus.

This is stronger and more concrete than the modular capstone: it asks for the
single raw source component object whose fields are exactly the remaining
boundary, kernel, and generalized-forces source obligations. -/
def SelectedCH2RawSourceTheorem
    (P : ReproductionProblem.{u}) : Prop :=
  Nonempty (SelectedCH2RawSourceComponents.{u, v} P)

/-- Raw source components prove the preferred raw-source theorem. -/
theorem selectedCH2RawSourceTheorem_of_rawSourceComponents
    {P : ReproductionProblem.{u}}
    (R : SelectedCH2RawSourceComponents.{u, v} P) :
    SelectedCH2RawSourceTheorem.{u, v} P :=
  ⟨R⟩

/-- The preferred raw-source theorem is exactly the existence of one selected
provenance together with raw boundary, kernel, and generalized-forces source
components. -/
theorem selectedCH2RawSourceTheorem_iff_exists_components
    (P : ReproductionProblem.{u}) :
    SelectedCH2RawSourceTheorem.{u, v} P ↔
      ∃ provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P,
        ∃ _boundary : SelectedCH2RawBoundarySourceData.{u, v} P provenance,
          ∃ _kernel : SelectedCH2RawKernelSourceData.{u, v} P provenance,
            ∃ _forces : SelectedCH2RawForcesSourceData.{u}, True := by
  constructor
  · intro h
    rcases h with ⟨R⟩
    exact ⟨R.provenance, R.boundary, R.kernel, R.forces, trivial⟩
  · intro h
    rcases h with ⟨provenance, boundary, kernel, forces, _⟩
    exact
      ⟨{ provenance := provenance
         boundary := boundary
         kernel := kernel
         forces := forces }⟩

/-- The preferred raw-source theorem is exactly a shared selected provenance
plus the three named source theorems: boundary, kernel, and generalized forces.
-/
theorem selectedCH2RawSourceTheorem_iff_sourceTheorems
    (P : ReproductionProblem.{u}) :
    SelectedCH2RawSourceTheorem.{u, v} P ↔
      ∃ provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P,
        SelectedCH2BoundarySourceTheoremAt.{u, v} P provenance ∧
          SelectedCH2KernelSourceTheoremAt.{u, v} P provenance ∧
            SelectedCH2ForcesSourceTheorem.{u} := by
  constructor
  · intro h
    rcases h with ⟨R⟩
    exact
      ⟨R.provenance,
        ⟨⟨R.boundary⟩,
          ⟨⟨R.kernel⟩, ⟨R.forces⟩⟩⟩⟩
  · intro h
    rcases h with ⟨provenance, hb, hk, hf⟩
    rcases hb with ⟨boundary⟩
    rcases hk with ⟨kernel⟩
    rcases hf with ⟨forces⟩
    exact
      ⟨{ provenance := provenance
         boundary := boundary
         kernel := kernel
         forces := forces }⟩

/-- The preferred raw-source theorem is exactly the fully expanded
field-obligation checklist with the selected provenance exposed
existentially. -/
theorem selectedCH2RawSourceTheorem_iff_fieldObligations
    (P : ReproductionProblem.{u}) :
    SelectedCH2RawSourceTheorem.{u, v} P ↔
      SelectedCH2RawSourceFieldObligations.{u, v} P := by
  constructor
  · intro h
    rcases h with ⟨R⟩
    exact
      ⟨R.provenance,
        (selectedCH2BoundarySourceTheoremAt_iff_fieldObligations
          P R.provenance).mp ⟨R.boundary⟩,
        (selectedCH2KernelSourceTheoremAt_iff_fieldObligations
          P R.provenance).mp ⟨R.kernel⟩,
        (selectedCH2ForcesSourceTheorem_iff_fieldObligations).mp
          ⟨R.forces⟩⟩
  · intro h
    rcases h with ⟨provenance, hb, hk, hf⟩
    exact
      (selectedCH2RawSourceTheorem_iff_sourceTheorems P).mpr
        ⟨provenance,
          (selectedCH2BoundarySourceTheoremAt_iff_fieldObligations
            P provenance).mpr hb,
          (selectedCH2KernelSourceTheoremAt_iff_fieldObligations
            P provenance).mpr hk,
          (selectedCH2ForcesSourceTheorem_iff_fieldObligations).mpr hf⟩

/-- Package fully expanded general field obligations as the preferred raw-source
theorem. -/
theorem selectedCH2RawSourceTheorem_of_fieldObligations
    {P : ReproductionProblem.{u}}
    (h : SelectedCH2RawSourceFieldObligations.{u, v} P) :
    SelectedCH2RawSourceTheorem.{u, v} P :=
  (selectedCH2RawSourceTheorem_iff_fieldObligations P).mpr h

/-- Extract the fully expanded general field obligations from the preferred
raw-source theorem. -/
theorem selectedCH2RawSourceFieldObligations_of_rawSourceTheorem
    {P : ReproductionProblem.{u}}
    (h : SelectedCH2RawSourceTheorem.{u, v} P) :
    SelectedCH2RawSourceFieldObligations.{u, v} P :=
  (selectedCH2RawSourceTheorem_iff_fieldObligations P).mp h

/-- The preferred raw-source theorem implies the modular capstone source
theorem. -/
theorem sourceTheorem_of_rawSourceTheorem
    {P : ReproductionProblem.{u}}
    (h : SelectedCH2RawSourceTheorem.{u, v} P) :
    SelectedCH2ClosureCalculusSourceTheorem.{u, v} P := by
  rcases h with ⟨R⟩
  exact R.sourceTheorem

/-- The three named source theorems, anchored in one selected FPL provenance,
imply the modular capstone source theorem. -/
theorem sourceTheorem_of_sourceTheorems
    {P : ReproductionProblem.{u}}
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P)
    (boundary : SelectedCH2BoundarySourceTheoremAt.{u, v} P provenance)
    (kernel : SelectedCH2KernelSourceTheoremAt.{u, v} P provenance)
    (forces : SelectedCH2ForcesSourceTheorem.{u}) :
    SelectedCH2ClosureCalculusSourceTheorem.{u, v} P :=
  sourceTheorem_of_rawSourceTheorem
    ((selectedCH2RawSourceTheorem_iff_sourceTheorems P).mpr
      ⟨provenance, boundary, kernel, forces⟩)

/-- Fully expanded general field obligations imply the modular capstone source
theorem. -/
theorem sourceTheorem_of_fieldObligations
    {P : ReproductionProblem.{u}}
    (h : SelectedCH2RawSourceFieldObligations.{u, v} P) :
    SelectedCH2ClosureCalculusSourceTheorem.{u, v} P :=
  sourceTheorem_of_rawSourceTheorem
    (selectedCH2RawSourceTheorem_of_fieldObligations h)

/-- The preferred raw-source theorem produces theorem-facing selected `CH2`
closure-calculus data. -/
theorem selectedCH2ClosureCalculusTheoremData_nonempty_of_rawSourceTheorem
    {P : ReproductionProblem.{u}}
    (h : SelectedCH2RawSourceTheorem.{u, v} P) :
    Nonempty (SelectedCH2ClosureCalculusTheoremData.{u, v} P) := by
  rcases h with ⟨R⟩
  exact ⟨R.toSelectedCH2ClosureCalculusTheoremData⟩

/-- The three named source theorems, anchored in one selected FPL provenance,
produce theorem-facing selected `CH2` closure-calculus data. -/
theorem selectedCH2ClosureCalculusTheoremData_nonempty_of_sourceTheorems
    {P : ReproductionProblem.{u}}
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P)
    (boundary : SelectedCH2BoundarySourceTheoremAt.{u, v} P provenance)
    (kernel : SelectedCH2KernelSourceTheoremAt.{u, v} P provenance)
    (forces : SelectedCH2ForcesSourceTheorem.{u}) :
    Nonempty (SelectedCH2ClosureCalculusTheoremData.{u, v} P) :=
  selectedCH2ClosureCalculusTheoremData_nonempty_of_rawSourceTheorem
    ((selectedCH2RawSourceTheorem_iff_sourceTheorems P).mpr
      ⟨provenance, boundary, kernel, forces⟩)

/-- Fully expanded general field obligations produce theorem-facing selected
`CH2` closure-calculus data. -/
theorem selectedCH2ClosureCalculusTheoremData_nonempty_of_fieldObligations
    {P : ReproductionProblem.{u}}
    (h : SelectedCH2RawSourceFieldObligations.{u, v} P) :
    Nonempty (SelectedCH2ClosureCalculusTheoremData.{u, v} P) :=
  selectedCH2ClosureCalculusTheoremData_nonempty_of_rawSourceTheorem
    (selectedCH2RawSourceTheorem_of_fieldObligations h)

/-- Stronger raw-source theorem readout: the produced theorem data is
definitionally converted from the raw source component object. -/
theorem selectedCH2ClosureCalculusTheoremData_exists_with_rawSource
    {P : ReproductionProblem.{u}}
    (h : SelectedCH2RawSourceTheorem.{u, v} P) :
    ∃ R : SelectedCH2RawSourceComponents.{u, v} P,
      ∃ T : SelectedCH2ClosureCalculusTheoremData.{u, v} P,
        T = R.toSelectedCH2ClosureCalculusTheoremData := by
  rcases h with ⟨R⟩
  exact ⟨R, R.toSelectedCH2ClosureCalculusTheoremData, rfl⟩

/-- Stronger theorem-data readout from fully expanded general field
obligations. -/
theorem selectedCH2ClosureCalculusTheoremData_exists_with_fieldObligations
    {P : ReproductionProblem.{u}}
    (h : SelectedCH2RawSourceFieldObligations.{u, v} P) :
    ∃ R : SelectedCH2RawSourceComponents.{u, v} P,
      ∃ T : SelectedCH2ClosureCalculusTheoremData.{u, v} P,
        T = R.toSelectedCH2ClosureCalculusTheoremData :=
  selectedCH2ClosureCalculusTheoremData_exists_with_rawSource
    (selectedCH2RawSourceTheorem_of_fieldObligations h)

/-- Object-form version of
`selectedCH2ClosureCalculusSourceTheorem_of_essentialSourceData`. -/
theorem selectedCH2ClosureCalculusSourceTheorem_of_essentialSourceDataObject
    {P : ReproductionProblem.{u}}
    (E : SelectedCH2EssentialSourceData.{u, v} P) :
    SelectedCH2ClosureCalculusSourceTheorem.{u, v} P :=
  SelectedCH2EssentialSourceData.sourceTheorem E

/-- Direct capstone constructor from essential boundary/kernel data plus raw
generalized-forces gates. -/
theorem selectedCH2ClosureCalculusSourceTheorem_of_essentialRawForcesData
    {P : ReproductionProblem.{u}}
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P)
    (chart : ULift.{u} HeisenbergBoundaryPoint ->
      provenance.standardContactResidue.angularData.point)
    (contactCarrierEquiv :
      provenance.standardContactResidue.angularData.point ≃
        provenance.standardContactResidue.storedStandardContactVolumeData.boundaryCarrier)
    (infinityDensity : ℝ)
    (chart_contactVolumeDensity_eq :
      ∀ ξ : ULift.{u} HeisenbergBoundaryPoint,
        provenance.standardContactResidue.storedStandardContactVolumeData.volumeDensity
          (contactCarrierEquiv (chart ξ)) =
            standardHeisenbergContactVolumeDensityCandidate infinityDensity ξ)
    (globalPowerLaw_modelKernel_eq_selectedBallFormula :
      (FPLSelectedCH2BranchProvenance.globalPowerLaw provenance).powerLaw.modelKernel =
        BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
          2
          provenance.boundaryModel.powerLaw.exponent
          (SelectedCH2KernelSourceCertificate.selectedNormalizedBallEquiv
            provenance))
    (rawForces : SelectedCH2RawForcesSourceData.{u}) :
    SelectedCH2ClosureCalculusSourceTheorem.{u, v} P :=
  SelectedCH2EssentialSourceData.sourceTheorem
    (SelectedCH2EssentialSourceData.ofRawForces
      provenance
      chart
      contactCarrierEquiv
      infinityDensity
      chart_contactVolumeDensity_eq
      globalPowerLaw_modelKernel_eq_selectedBallFormula
      rawForces)

/-- Direct capstone constructor from raw boundary, kernel, and generalized
forces components. -/
theorem selectedCH2ClosureCalculusSourceTheorem_of_rawComponents
    {P : ReproductionProblem.{u}}
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P)
    (boundary : SelectedCH2RawBoundarySourceData.{u, v} P provenance)
    (kernel : SelectedCH2RawKernelSourceData.{u, v} P provenance)
    (rawForces : SelectedCH2RawForcesSourceData.{u}) :
    SelectedCH2ClosureCalculusSourceTheorem.{u, v} P :=
  SelectedCH2EssentialSourceData.sourceTheorem
    (SelectedCH2EssentialSourceData.ofRawComponents
      provenance
      boundary
      kernel
      rawForces)

/-- Object-form capstone constructor from the three raw source components. -/
theorem selectedCH2ClosureCalculusSourceTheorem_of_rawSourceComponentsObject
    {P : ReproductionProblem.{u}}
    (R : SelectedCH2RawSourceComponents.{u, v} P) :
    SelectedCH2ClosureCalculusSourceTheorem.{u, v} P :=
  R.sourceTheorem

/-- The final Stage 5 source theorem is exactly the existence of one selected
FPL provenance with boundary, kernel, and generalized-forces certificates
anchored in it. -/
theorem selectedCH2ClosureCalculusSourceTheorem_iff_exists_certificates
    {P : ReproductionProblem.{u}} :
    SelectedCH2ClosureCalculusSourceTheorem.{u, v} P ↔
      ∃ provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P,
        ∃ _ : SelectedCH2BoundarySourceCertificate.{u, v} P provenance,
          ∃ _ : SelectedCH2KernelSourceCertificate.{u, v} P provenance,
            ∃ _ : SelectedCH2ForcesSourceCertificate.{u}, True := by
  constructor
  · intro h
    rcases h with ⟨M⟩
    exact ⟨M.provenance, M.boundary, M.kernel, M.forces, trivial⟩
  · rintro ⟨provenance, boundary, kernel, forces, _⟩
    exact selectedCH2ClosureCalculusSourceTheorem_of_certificates
      provenance boundary kernel forces

/-- A proof of the final Stage 5 source theorem produces theorem-facing
selected `CH2` closure-calculus data. -/
theorem selectedCH2ClosureCalculusTheoremData_nonempty_of_sourceTheorem
    {P : ReproductionProblem.{u}}
    (h : SelectedCH2ClosureCalculusSourceTheorem.{u, v} P) :
    Nonempty (SelectedCH2ClosureCalculusTheoremData.{u, v} P) := by
  rcases h with ⟨M⟩
  exact ⟨M.toSelectedCH2ClosureCalculusTheoremData⟩

/-- Stronger version of the final Stage 5 theorem: the produced theorem data
is definitionally the data converted from the selected modular certificate. -/
theorem selectedCH2ClosureCalculusTheoremData_exists_with_source
    {P : ReproductionProblem.{u}}
    (h : SelectedCH2ClosureCalculusSourceTheorem.{u, v} P) :
    ∃ M : SelectedCH2ModularSourceCertificate.{u, v} P,
      ∃ T : SelectedCH2ClosureCalculusTheoremData.{u, v} P,
        T = M.toSelectedCH2ClosureCalculusTheoremData := by
  rcases h with ⟨M⟩
  exact ⟨M, M.toSelectedCH2ClosureCalculusTheoremData, rfl⟩

/-- Final Stage 5 source theorem proposition anchored to a concrete selected
FPL ladder output. -/
def SelectedCH2ClosureCalculusSourceTheoremForSelection
    {P : ReproductionProblem.{u}}
    (selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P) :
    Prop :=
  Nonempty (SelectedCH2ModularSourceCertificateForSelection.{u, v} P selection)

/-- Build the selected-ladder Stage 5 source theorem directly from the three
source certificates anchored in the named FPL selected-ladder output. -/
theorem selectedCH2ClosureCalculusSourceTheoremForSelection_of_certificates
    {P : ReproductionProblem.{u}}
    {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}
    (boundary : SelectedCH2BoundarySourceCertificate.{u, v} P
      (FPLSelectedCH2BranchProvenance.ofSelection selection))
    (kernel : SelectedCH2KernelSourceCertificate.{u, v} P
      (FPLSelectedCH2BranchProvenance.ofSelection selection))
    (forces : SelectedCH2ForcesSourceCertificate.{u}) :
    SelectedCH2ClosureCalculusSourceTheoremForSelection.{u, v} selection :=
  ⟨{ boundary := boundary,
      kernel := kernel,
      forces := forces }⟩

/-- Build the selected-ladder Stage 5 source theorem from the essential
selected-boundary chart/contact-density data, the selected global Bergman
power-law model-kernel formula, and the generalized-forces certificate.

This is the most concrete FPL-facing source target: every boundary and kernel
field is anchored in `FPLSelectedCH2BranchProvenance.ofSelection selection`,
so a source proof for the chosen ladder output can avoid first assembling the
modular certificates by hand. -/
theorem
    selectedCH2ClosureCalculusSourceTheoremForSelection_of_essentialSourceData
    {P : ReproductionProblem.{u}}
    (selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P)
    (chart : ULift.{u} HeisenbergBoundaryPoint ->
      (FPLSelectedCH2BranchProvenance.ofSelection
        selection).standardContactResidue.angularData.point)
    (contactCarrierEquiv :
      (FPLSelectedCH2BranchProvenance.ofSelection
        selection).standardContactResidue.angularData.point ≃
        (FPLSelectedCH2BranchProvenance.ofSelection
          selection).standardContactResidue.storedStandardContactVolumeData.boundaryCarrier)
    (infinityDensity : ℝ)
    (chart_contactVolumeDensity_eq :
      ∀ ξ : ULift.{u} HeisenbergBoundaryPoint,
        (FPLSelectedCH2BranchProvenance.ofSelection
          selection).standardContactResidue.storedStandardContactVolumeData.volumeDensity
          (contactCarrierEquiv (chart ξ)) =
            standardHeisenbergContactVolumeDensityCandidate infinityDensity ξ)
    (globalPowerLaw_modelKernel_eq_selectedBallFormula :
      (FPLSelectedCH2BranchProvenance.globalPowerLaw
        (FPLSelectedCH2BranchProvenance.ofSelection selection)).powerLaw.modelKernel =
        BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
          2
          (FPLSelectedCH2BranchProvenance.ofSelection
            selection).boundaryModel.powerLaw.exponent
          (SelectedCH2KernelSourceCertificate.selectedNormalizedBallEquiv
            (FPLSelectedCH2BranchProvenance.ofSelection selection)))
    (forces : SelectedCH2ForcesSourceCertificate.{u}) :
    SelectedCH2ClosureCalculusSourceTheoremForSelection.{u, v} selection :=
  selectedCH2ClosureCalculusSourceTheoremForSelection_of_certificates
    (SelectedCH2BoundarySourceCertificate.ofChartCarrierDensity
      (FPLSelectedCH2BranchProvenance.ofSelection selection)
      chart
      contactCarrierEquiv
      infinityDensity
      chart_contactVolumeDensity_eq)
    (SelectedCH2KernelSourceCertificate.ofSelectedGlobalPowerLawModelKernelFormula
      (FPLSelectedCH2BranchProvenance.ofSelection selection)
      globalPowerLaw_modelKernel_eq_selectedBallFormula)
    forces

/-- Essential source data anchored to a concrete FPL selected-ladder output.

This is the selected-ladder version of `SelectedCH2EssentialSourceData`: the
provenance is fixed to `FPLSelectedCH2BranchProvenance.ofSelection selection`
by the type of every boundary and kernel field. -/
structure SelectedCH2EssentialSourceDataForSelection
    (P : ReproductionProblem.{u})
    (selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P) where
  chart : ULift.{u} HeisenbergBoundaryPoint ->
    (FPLSelectedCH2BranchProvenance.ofSelection
      selection).standardContactResidue.angularData.point
  contactCarrierEquiv :
    (FPLSelectedCH2BranchProvenance.ofSelection
      selection).standardContactResidue.angularData.point ≃
      (FPLSelectedCH2BranchProvenance.ofSelection
        selection).standardContactResidue.storedStandardContactVolumeData.boundaryCarrier
  infinityDensity : ℝ
  chart_contactVolumeDensity_eq :
    ∀ ξ : ULift.{u} HeisenbergBoundaryPoint,
      (FPLSelectedCH2BranchProvenance.ofSelection
        selection).standardContactResidue.storedStandardContactVolumeData.volumeDensity
        (contactCarrierEquiv (chart ξ)) =
          standardHeisenbergContactVolumeDensityCandidate infinityDensity ξ
  globalPowerLaw_modelKernel_eq_selectedBallFormula :
    (FPLSelectedCH2BranchProvenance.globalPowerLaw
      (FPLSelectedCH2BranchProvenance.ofSelection selection)).powerLaw.modelKernel =
      BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
        2
        (FPLSelectedCH2BranchProvenance.ofSelection
          selection).boundaryModel.powerLaw.exponent
        (SelectedCH2KernelSourceCertificate.selectedNormalizedBallEquiv
          (FPLSelectedCH2BranchProvenance.ofSelection selection))
  forces : SelectedCH2ForcesSourceCertificate.{u}

namespace SelectedCH2EssentialSourceDataForSelection

variable {P : ReproductionProblem.{u}}
  {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}

/-- Build selected-ladder essential source data from raw boundary and kernel
components plus a prepackaged forces certificate. -/
def ofRawBoundaryKernel
    (boundary : SelectedCH2RawBoundarySourceData.{u, v} P
      (FPLSelectedCH2BranchProvenance.ofSelection selection))
    (kernel : SelectedCH2RawKernelSourceData.{u, v} P
      (FPLSelectedCH2BranchProvenance.ofSelection selection))
    (forces : SelectedCH2ForcesSourceCertificate.{u}) :
    SelectedCH2EssentialSourceDataForSelection.{u, v} P selection where
  chart := boundary.chart
  contactCarrierEquiv := boundary.contactCarrierEquiv
  infinityDensity := boundary.infinityDensity
  chart_contactVolumeDensity_eq := boundary.chart_contactVolumeDensity_eq
  globalPowerLaw_modelKernel_eq_selectedBallFormula :=
    kernel.globalPowerLaw_modelKernel_eq_selectedBallFormula
  forces := forces

/-- Build selected-ladder essential source data from raw boundary, kernel, and
generalized-forces components. -/
def ofRawComponents
    (boundary : SelectedCH2RawBoundarySourceData.{u, v} P
      (FPLSelectedCH2BranchProvenance.ofSelection selection))
    (kernel : SelectedCH2RawKernelSourceData.{u, v} P
      (FPLSelectedCH2BranchProvenance.ofSelection selection))
    (rawForces : SelectedCH2RawForcesSourceData.{u}) :
    SelectedCH2EssentialSourceDataForSelection.{u, v} P selection :=
  ofRawBoundaryKernel
    boundary
    kernel
    rawForces.toForcesSourceCertificate

/-- Build selected-ladder essential source data from raw generalized-forces
gates rather than from a prepackaged forces certificate. -/
def ofRawForces
    (chart : ULift.{u} HeisenbergBoundaryPoint ->
      (FPLSelectedCH2BranchProvenance.ofSelection
        selection).standardContactResidue.angularData.point)
    (contactCarrierEquiv :
      (FPLSelectedCH2BranchProvenance.ofSelection
        selection).standardContactResidue.angularData.point ≃
        (FPLSelectedCH2BranchProvenance.ofSelection
          selection).standardContactResidue.storedStandardContactVolumeData.boundaryCarrier)
    (infinityDensity : ℝ)
    (chart_contactVolumeDensity_eq :
      ∀ ξ : ULift.{u} HeisenbergBoundaryPoint,
        (FPLSelectedCH2BranchProvenance.ofSelection
          selection).standardContactResidue.storedStandardContactVolumeData.volumeDensity
          (contactCarrierEquiv (chart ξ)) =
            standardHeisenbergContactVolumeDensityCandidate infinityDensity ξ)
    (globalPowerLaw_modelKernel_eq_selectedBallFormula :
      (FPLSelectedCH2BranchProvenance.globalPowerLaw
        (FPLSelectedCH2BranchProvenance.ofSelection selection)).powerLaw.modelKernel =
        BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
          2
          (FPLSelectedCH2BranchProvenance.ofSelection
            selection).boundaryModel.powerLaw.exponent
          (SelectedCH2KernelSourceCertificate.selectedNormalizedBallEquiv
            (FPLSelectedCH2BranchProvenance.ofSelection selection)))
    (rawForces : SelectedCH2RawForcesSourceData.{u}) :
    SelectedCH2EssentialSourceDataForSelection.{u, v} P selection where
  chart := chart
  contactCarrierEquiv := contactCarrierEquiv
  infinityDensity := infinityDensity
  chart_contactVolumeDensity_eq := chart_contactVolumeDensity_eq
  globalPowerLaw_modelKernel_eq_selectedBallFormula :=
    globalPowerLaw_modelKernel_eq_selectedBallFormula
  forces := rawForces.toForcesSourceCertificate

/-- Extract the raw selected-ladder boundary component stored in essential
source data. -/
def toRawBoundarySourceData
    (E : SelectedCH2EssentialSourceDataForSelection.{u, v} P selection) :
    SelectedCH2RawBoundarySourceData.{u, v} P
      (FPLSelectedCH2BranchProvenance.ofSelection selection) where
  chart := E.chart
  contactCarrierEquiv := E.contactCarrierEquiv
  infinityDensity := E.infinityDensity
  chart_contactVolumeDensity_eq := E.chart_contactVolumeDensity_eq

/-- Extract the raw selected-ladder kernel component stored in essential
source data. -/
def toRawKernelSourceData
    (E : SelectedCH2EssentialSourceDataForSelection.{u, v} P selection) :
    SelectedCH2RawKernelSourceData.{u, v} P
      (FPLSelectedCH2BranchProvenance.ofSelection selection) where
  globalPowerLaw_modelKernel_eq_selectedBallFormula :=
    E.globalPowerLaw_modelKernel_eq_selectedBallFormula

/-- Convert selected-ladder essential source data into the general essential
source-data object. -/
def toEssentialSourceData
    (E : SelectedCH2EssentialSourceDataForSelection.{u, v} P selection) :
    SelectedCH2EssentialSourceData.{u, v} P where
  provenance := FPLSelectedCH2BranchProvenance.ofSelection selection
  chart := E.chart
  contactCarrierEquiv := E.contactCarrierEquiv
  infinityDensity := E.infinityDensity
  chart_contactVolumeDensity_eq := E.chart_contactVolumeDensity_eq
  globalPowerLaw_modelKernel_eq_selectedBallFormula :=
    E.globalPowerLaw_modelKernel_eq_selectedBallFormula
  forces := E.forces

/-- Convert selected-ladder essential source data into the selected-ladder
modular source certificate. -/
noncomputable def toModularSourceCertificateForSelection
    (E : SelectedCH2EssentialSourceDataForSelection.{u, v} P selection) :
    SelectedCH2ModularSourceCertificateForSelection.{u, v} P selection where
  boundary :=
    E.toRawBoundarySourceData.toBoundarySourceCertificate
  kernel :=
    E.toRawKernelSourceData.toKernelSourceCertificate
  forces := E.forces

/-- Selected-ladder essential source data proves the selected-ladder capstone
source theorem. -/
theorem sourceTheoremForSelection
    (E : SelectedCH2EssentialSourceDataForSelection.{u, v} P selection) :
    SelectedCH2ClosureCalculusSourceTheoremForSelection.{u, v} selection :=
  ⟨SelectedCH2EssentialSourceDataForSelection.toModularSourceCertificateForSelection
    E⟩

/-- Selected-ladder essential source data proves the general capstone source
theorem after forgetting the explicit ladder anchor. -/
theorem sourceTheorem
    (E : SelectedCH2EssentialSourceDataForSelection.{u, v} P selection) :
    SelectedCH2ClosureCalculusSourceTheorem.{u, v} P :=
  SelectedCH2EssentialSourceData.sourceTheorem
    (SelectedCH2EssentialSourceDataForSelection.toEssentialSourceData E)

end SelectedCH2EssentialSourceDataForSelection

/-- The three raw source components anchored to a concrete selected FPL ladder
output. -/
structure SelectedCH2RawSourceComponentsForSelection
    (P : ReproductionProblem.{u})
    (selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P) where
  boundary : SelectedCH2RawBoundarySourceData.{u, v} P
    (FPLSelectedCH2BranchProvenance.ofSelection selection)
  kernel : SelectedCH2RawKernelSourceData.{u, v} P
    (FPLSelectedCH2BranchProvenance.ofSelection selection)
  forces : SelectedCH2RawForcesSourceData.{u}

namespace SelectedCH2RawSourceComponentsForSelection

variable {P : ReproductionProblem.{u}}
  {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}

/-- Convert selected-ladder raw source components into selected-ladder
essential source data. -/
def toEssentialSourceDataForSelection
    (R : SelectedCH2RawSourceComponentsForSelection.{u, v} P selection) :
    SelectedCH2EssentialSourceDataForSelection.{u, v} P selection :=
  SelectedCH2EssentialSourceDataForSelection.ofRawComponents
    R.boundary
    R.kernel
    R.forces

/-- Forget the explicit selected-ladder anchor and keep the selected
provenance as part of the general raw source component object. -/
def toRawSourceComponents
    (R : SelectedCH2RawSourceComponentsForSelection.{u, v} P selection) :
    SelectedCH2RawSourceComponents.{u, v} P where
  provenance := FPLSelectedCH2BranchProvenance.ofSelection selection
  boundary := R.boundary
  kernel := R.kernel
  forces := R.forces

/-- Convert selected-ladder raw source components into the selected-ladder
modular source certificate. -/
noncomputable def toModularSourceCertificateForSelection
    (R : SelectedCH2RawSourceComponentsForSelection.{u, v} P selection) :
    SelectedCH2ModularSourceCertificateForSelection.{u, v} P selection :=
  R.toEssentialSourceDataForSelection.toModularSourceCertificateForSelection

/-- Selected-ladder raw source components prove the selected-ladder capstone
source theorem. -/
theorem sourceTheoremForSelection
    (R : SelectedCH2RawSourceComponentsForSelection.{u, v} P selection) :
    SelectedCH2ClosureCalculusSourceTheoremForSelection.{u, v} selection :=
  R.toEssentialSourceDataForSelection.sourceTheoremForSelection

/-- Selected-ladder raw source components prove the general capstone source
theorem after forgetting the explicit ladder anchor. -/
theorem sourceTheorem
    (R : SelectedCH2RawSourceComponentsForSelection.{u, v} P selection) :
    SelectedCH2ClosureCalculusSourceTheorem.{u, v} P :=
  R.toRawSourceComponents.sourceTheorem

end SelectedCH2RawSourceComponentsForSelection

/-- Preferred raw-source theorem anchored to a concrete selected FPL ladder
output. -/
def SelectedCH2RawSourceTheoremForSelection
    {P : ReproductionProblem.{u}}
    (selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P) :
    Prop :=
  Nonempty (SelectedCH2RawSourceComponentsForSelection.{u, v} P selection)

/-- Boundary source theorem anchored to a concrete selected FPL ladder output. -/
def SelectedCH2BoundarySourceTheoremForSelection
    {P : ReproductionProblem.{u}}
    (selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P) :
    Prop :=
  SelectedCH2BoundarySourceTheoremAt.{u, v} P
    (FPLSelectedCH2BranchProvenance.ofSelection selection)

/-- Kernel source theorem anchored to a concrete selected FPL ladder output. -/
def SelectedCH2KernelSourceTheoremForSelection
    {P : ReproductionProblem.{u}}
    (selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P) :
    Prop :=
  SelectedCH2KernelSourceTheoremAt.{u, v} P
    (FPLSelectedCH2BranchProvenance.ofSelection selection)

/-- Field-level boundary obligation anchored to a concrete selected FPL ladder
output. -/
def SelectedCH2BoundaryFieldObligationsForSelection
    {P : ReproductionProblem.{u}}
    (selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P) :
    Prop :=
  SelectedCH2BoundaryFieldObligationsAt.{u, v} P
    (FPLSelectedCH2BranchProvenance.ofSelection selection)

/-- Field-level kernel obligation anchored to a concrete selected FPL ladder
output. -/
def SelectedCH2KernelFieldObligationsForSelection
    {P : ReproductionProblem.{u}}
    (selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P) :
    Prop :=
  SelectedCH2KernelFieldObligationsAt.{u, v} P
    (FPLSelectedCH2BranchProvenance.ofSelection selection)

/-- The selected-ladder boundary source theorem is exactly the selected chart,
contact-carrier equivalence, compactification density convention, and
contact-density identity. -/
theorem selectedCH2BoundarySourceTheoremForSelection_iff_exists_chartCarrierDensity
    {P : ReproductionProblem.{u}}
    (selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P) :
    SelectedCH2BoundarySourceTheoremForSelection.{u, v} selection ↔
      ∃ chart : ULift.{u} HeisenbergBoundaryPoint ->
          (FPLSelectedCH2BranchProvenance.ofSelection
            selection).standardContactResidue.angularData.point,
        ∃ contactCarrierEquiv :
            (FPLSelectedCH2BranchProvenance.ofSelection
              selection).standardContactResidue.angularData.point ≃
              (FPLSelectedCH2BranchProvenance.ofSelection
                selection).standardContactResidue.storedStandardContactVolumeData.boundaryCarrier,
          ∃ infinityDensity : ℝ,
            ∀ ξ : ULift.{u} HeisenbergBoundaryPoint,
              (FPLSelectedCH2BranchProvenance.ofSelection
                selection).standardContactResidue.storedStandardContactVolumeData.volumeDensity
                (contactCarrierEquiv (chart ξ)) =
                  standardHeisenbergContactVolumeDensityCandidate infinityDensity ξ := by
  unfold SelectedCH2BoundarySourceTheoremForSelection
  exact
    selectedCH2BoundarySourceTheoremAt_iff_exists_chartCarrierDensity
      P
      (FPLSelectedCH2BranchProvenance.ofSelection selection)

/-- Field-obligation normal form of the selected-ladder boundary source
theorem. -/
theorem selectedCH2BoundarySourceTheoremForSelection_iff_fieldObligations
    {P : ReproductionProblem.{u}}
    (selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P) :
    SelectedCH2BoundarySourceTheoremForSelection.{u, v} selection ↔
      SelectedCH2BoundaryFieldObligationsForSelection.{u, v}
        selection := by
  unfold SelectedCH2BoundarySourceTheoremForSelection
  unfold SelectedCH2BoundaryFieldObligationsForSelection
  exact
    selectedCH2BoundarySourceTheoremAt_iff_fieldObligations
      P
      (FPLSelectedCH2BranchProvenance.ofSelection selection)

/-- Raw boundary chart/contact-density data immediately proves the
selected-ladder boundary source theorem. -/
theorem selectedCH2BoundarySourceTheoremForSelection_of_rawBoundarySourceData
    {P : ReproductionProblem.{u}}
    {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}
    (B : SelectedCH2RawBoundarySourceData.{u, v} P
      (FPLSelectedCH2BranchProvenance.ofSelection selection)) :
    SelectedCH2BoundarySourceTheoremForSelection.{u, v} selection :=
  selectedCH2BoundarySourceTheoremAt_of_rawBoundarySourceData B

/-- Formula-source normal form of the selected-ladder boundary source theorem.
-/
theorem selectedCH2BoundarySourceTheoremForSelection_iff_exists_formulaSource
    {P : ReproductionProblem.{u}}
    (selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P) :
    SelectedCH2BoundarySourceTheoremForSelection.{u, v} selection ↔
      ∃ I : SelectedHeisenbergContactAngularFormulaInput.{u, v} P,
        I.provenance =
          FPLSelectedCH2BranchProvenance.ofSelection selection := by
  unfold SelectedCH2BoundarySourceTheoremForSelection
  exact
    selectedCH2BoundarySourceTheoremAt_iff_exists_formulaSource
      P
      (FPLSelectedCH2BranchProvenance.ofSelection selection)

/-- The selected-ladder kernel source theorem is exactly the selected global
power-law normalized-ball model-kernel formula. -/
theorem selectedCH2KernelSourceTheoremForSelection_iff_globalPowerLaw_modelKernel_eq_selectedBallFormula
    {P : ReproductionProblem.{u}}
    (selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P) :
    SelectedCH2KernelSourceTheoremForSelection.{u, v} selection ↔
      (FPLSelectedCH2BranchProvenance.globalPowerLaw
        (FPLSelectedCH2BranchProvenance.ofSelection selection)).powerLaw.modelKernel =
        BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
          2
          (FPLSelectedCH2BranchProvenance.ofSelection
            selection).boundaryModel.powerLaw.exponent
          (SelectedCH2KernelSourceCertificate.selectedNormalizedBallEquiv
            (FPLSelectedCH2BranchProvenance.ofSelection selection)) := by
  unfold SelectedCH2KernelSourceTheoremForSelection
  exact
    selectedCH2KernelSourceTheoremAt_iff_globalPowerLaw_modelKernel_eq_selectedBallFormula
      P
      (FPLSelectedCH2BranchProvenance.ofSelection selection)

/-- Selected-ladder kernel source theorem, equivalently stated at the selected
boundary power-law model-kernel layer. -/
theorem selectedCH2KernelSourceTheoremForSelection_iff_boundaryPowerLaw_modelKernel_eq_selectedBallFormula
    {P : ReproductionProblem.{u}}
    (selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P) :
    SelectedCH2KernelSourceTheoremForSelection.{u, v} selection ↔
      (FPLSelectedCH2BranchProvenance.ofSelection
        selection).boundaryModel.powerLaw.modelKernel =
        BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
          2
          (FPLSelectedCH2BranchProvenance.ofSelection
            selection).boundaryModel.powerLaw.exponent
          (SelectedCH2KernelSourceCertificate.selectedNormalizedBallEquiv
            (FPLSelectedCH2BranchProvenance.ofSelection selection)) := by
  unfold SelectedCH2KernelSourceTheoremForSelection
  exact
    selectedCH2KernelSourceTheoremAt_iff_boundaryPowerLaw_modelKernel_eq_selectedBallFormula
      P
      (FPLSelectedCH2BranchProvenance.ofSelection selection)

/-- Selected-ladder kernel source theorem, equivalently stated directly as a
selected reproduction-kernel formula. -/
theorem selectedCH2KernelSourceTheoremForSelection_iff_kernel_eq_selectedBallFormula
    {P : ReproductionProblem.{u}}
    (selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P) :
    SelectedCH2KernelSourceTheoremForSelection.{u, v} selection ↔
      P.Kernel =
        BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
          2
          (FPLSelectedCH2BranchProvenance.ofSelection
            selection).boundaryModel.powerLaw.exponent
          (SelectedCH2KernelSourceCertificate.selectedNormalizedBallEquiv
            (FPLSelectedCH2BranchProvenance.ofSelection selection)) := by
  unfold SelectedCH2KernelSourceTheoremForSelection
  exact
    selectedCH2KernelSourceTheoremAt_iff_kernel_eq_selectedBallFormula
      P
      (FPLSelectedCH2BranchProvenance.ofSelection selection)

/-- Field-obligation normal form of the selected-ladder kernel source theorem.
-/
theorem selectedCH2KernelSourceTheoremForSelection_iff_fieldObligations
    {P : ReproductionProblem.{u}}
    (selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P) :
    SelectedCH2KernelSourceTheoremForSelection.{u, v} selection ↔
      SelectedCH2KernelFieldObligationsForSelection.{u, v}
        selection := by
  unfold SelectedCH2KernelSourceTheoremForSelection
  unfold SelectedCH2KernelFieldObligationsForSelection
  exact
    selectedCH2KernelSourceTheoremAt_iff_fieldObligations
      P
      (FPLSelectedCH2BranchProvenance.ofSelection selection)

/-- Raw normalized-ball kernel formula data immediately proves the
selected-ladder kernel source theorem. -/
theorem selectedCH2KernelSourceTheoremForSelection_of_rawKernelSourceData
    {P : ReproductionProblem.{u}}
    {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}
    (K : SelectedCH2RawKernelSourceData.{u, v} P
      (FPLSelectedCH2BranchProvenance.ofSelection selection)) :
    SelectedCH2KernelSourceTheoremForSelection.{u, v} selection :=
  selectedCH2KernelSourceTheoremAt_of_rawKernelSourceData K

/-- The selected-ladder global Bergman power-law model-kernel formula
immediately proves the selected-ladder kernel source theorem. -/
theorem selectedCH2KernelSourceTheoremForSelection_of_selectedGlobalPowerLawModelKernelFormula
    {P : ReproductionProblem.{u}}
    {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}
    (globalPowerLaw_modelKernel_eq_selectedBallFormula :
      (FPLSelectedCH2BranchProvenance.globalPowerLaw
        (FPLSelectedCH2BranchProvenance.ofSelection selection)).powerLaw.modelKernel =
        BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
          2
          (FPLSelectedCH2BranchProvenance.ofSelection
            selection).boundaryModel.powerLaw.exponent
          (SelectedCH2KernelSourceCertificate.selectedNormalizedBallEquiv
            (FPLSelectedCH2BranchProvenance.ofSelection selection))) :
    SelectedCH2KernelSourceTheoremForSelection.{u, v} selection :=
  selectedCH2KernelSourceTheoremAt_of_selectedGlobalPowerLawModelKernelFormula
    globalPowerLaw_modelKernel_eq_selectedBallFormula

/-- The selected-ladder boundary power-law model-kernel formula immediately
proves the selected-ladder kernel source theorem. -/
theorem selectedCH2KernelSourceTheoremForSelection_of_selectedBoundaryPowerLawModelKernelFormula
    {P : ReproductionProblem.{u}}
    {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}
    (boundaryPowerLaw_modelKernel_eq_selectedBallFormula :
      (FPLSelectedCH2BranchProvenance.ofSelection
        selection).boundaryModel.powerLaw.modelKernel =
        BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
          2
          (FPLSelectedCH2BranchProvenance.ofSelection
            selection).boundaryModel.powerLaw.exponent
          (SelectedCH2KernelSourceCertificate.selectedNormalizedBallEquiv
            (FPLSelectedCH2BranchProvenance.ofSelection selection))) :
    SelectedCH2KernelSourceTheoremForSelection.{u, v} selection :=
  selectedCH2KernelSourceTheoremAt_of_selectedBoundaryPowerLawModelKernelFormula
    boundaryPowerLaw_modelKernel_eq_selectedBallFormula

/-- The selected-ladder reproduction-kernel formula immediately proves the
selected-ladder kernel source theorem. -/
theorem selectedCH2KernelSourceTheoremForSelection_of_selectedNormalizedBallKernelFormula
    {P : ReproductionProblem.{u}}
    {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}
    (kernel_eq_selectedBallFormula :
      P.Kernel =
        BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
          2
          (FPLSelectedCH2BranchProvenance.ofSelection
            selection).boundaryModel.powerLaw.exponent
          (SelectedCH2KernelSourceCertificate.selectedNormalizedBallEquiv
            (FPLSelectedCH2BranchProvenance.ofSelection selection))) :
    SelectedCH2KernelSourceTheoremForSelection.{u, v} selection :=
  selectedCH2KernelSourceTheoremAt_of_selectedNormalizedBallKernelFormula
    kernel_eq_selectedBallFormula

/-- Fully expanded selected-ladder raw-source field obligations.

This is the one-stop checklist for the remaining source theorem: selected
boundary chart/carrier/density data, selected normalized-ball kernel formula,
and generalized-forces intake/pull-through gates. -/
def SelectedCH2RawSourceFieldObligationsForSelection
    {P : ReproductionProblem.{u}}
    (selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P) :
    Prop :=
  (∃ chart : ULift.{u} HeisenbergBoundaryPoint ->
      (FPLSelectedCH2BranchProvenance.ofSelection
        selection).standardContactResidue.angularData.point,
    ∃ contactCarrierEquiv :
        (FPLSelectedCH2BranchProvenance.ofSelection
          selection).standardContactResidue.angularData.point ≃
          (FPLSelectedCH2BranchProvenance.ofSelection
            selection).standardContactResidue.storedStandardContactVolumeData.boundaryCarrier,
      ∃ infinityDensity : ℝ,
        ∀ ξ : ULift.{u} HeisenbergBoundaryPoint,
          (FPLSelectedCH2BranchProvenance.ofSelection
            selection).standardContactResidue.storedStandardContactVolumeData.volumeDensity
            (contactCarrierEquiv (chart ξ)) =
              standardHeisenbergContactVolumeDensityCandidate infinityDensity ξ) ∧
    ((FPLSelectedCH2BranchProvenance.globalPowerLaw
      (FPLSelectedCH2BranchProvenance.ofSelection selection)).powerLaw.modelKernel =
      BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
        2
        (FPLSelectedCH2BranchProvenance.ofSelection
          selection).boundaryModel.powerLaw.exponent
        (SelectedCH2KernelSourceCertificate.selectedNormalizedBallEquiv
          (FPLSelectedCH2BranchProvenance.ofSelection selection))) ∧
    (∃ intake : GeneralizedForces.GeneralizedForcesIntake.{u},
      ∃ sectorPullThrough :
          GeneralizedForces.SectorPullThroughTarget intake.hierarchy,
        intake.sectorVocabularyAvailable ∧
          intake.responseCalculusAvailable ∧
            intake.noFluidRegularityTheoremClaimed ∧
              intake.phaseRadialBlocks.hAThetaAvailable ∧
                intake.phaseRadialBlocks.tUAThetaAvailable ∧
                  sectorPullThrough.connectionDirectionSplits ∧
                    sectorPullThrough.firstResponsePullsThrough ∧
                      sectorPullThrough.hAThetaPullsThrough ∧
                        sectorPullThrough.tUAThetaPullsThrough)

/-- The fully expanded selected-ladder checklist is definitionally the three
named field-obligation blocks. -/
theorem selectedCH2RawSourceFieldObligationsForSelection_iff_parts
    {P : ReproductionProblem.{u}}
    (selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P) :
    SelectedCH2RawSourceFieldObligationsForSelection.{u, v} selection ↔
      SelectedCH2BoundaryFieldObligationsForSelection.{u, v} selection ∧
        SelectedCH2KernelFieldObligationsForSelection.{u, v} selection ∧
          SelectedCH2ForcesFieldObligations.{u} := by
  rfl

/-- Selected-ladder raw source components prove the preferred selected-ladder
raw-source theorem. -/
theorem selectedCH2RawSourceTheoremForSelection_of_rawSourceComponents
    {P : ReproductionProblem.{u}}
    {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}
    (R : SelectedCH2RawSourceComponentsForSelection.{u, v} P selection) :
    SelectedCH2RawSourceTheoremForSelection.{u, v} selection :=
  ⟨R⟩

/-- The selected-ladder raw-source theorem is exactly the existence of raw
boundary, kernel, and generalized-forces source components for that selected
FPL ladder output. -/
theorem selectedCH2RawSourceTheoremForSelection_iff_exists_components
    {P : ReproductionProblem.{u}}
    (selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P) :
    SelectedCH2RawSourceTheoremForSelection.{u, v} selection ↔
      ∃ _boundary : SelectedCH2RawBoundarySourceData.{u, v} P
          (FPLSelectedCH2BranchProvenance.ofSelection selection),
        ∃ _kernel : SelectedCH2RawKernelSourceData.{u, v} P
            (FPLSelectedCH2BranchProvenance.ofSelection selection),
          ∃ _forces : SelectedCH2RawForcesSourceData.{u}, True := by
  constructor
  · intro h
    rcases h with ⟨R⟩
    exact ⟨R.boundary, R.kernel, R.forces, trivial⟩
  · intro h
    rcases h with ⟨boundary, kernel, forces, _⟩
    exact
      ⟨{ boundary := boundary
         kernel := kernel
         forces := forces }⟩

/-- The selected-ladder raw-source theorem is exactly the fully expanded field
obligation checklist. -/
theorem selectedCH2RawSourceTheoremForSelection_iff_fieldObligations
    {P : ReproductionProblem.{u}}
    (selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P) :
    SelectedCH2RawSourceTheoremForSelection.{u, v} selection ↔
      SelectedCH2RawSourceFieldObligationsForSelection.{u, v} selection := by
  constructor
  · intro h
    rcases h with ⟨R⟩
    exact
      ⟨⟨R.boundary.chart,
          R.boundary.contactCarrierEquiv,
          R.boundary.infinityDensity,
          R.boundary.chart_contactVolumeDensity_eq⟩,
        R.kernel.globalPowerLaw_modelKernel_eq_selectedBallFormula,
        ⟨R.forces.intake,
          R.forces.sectorPullThrough,
          R.forces.sectorVocabularyAvailable_proof,
          R.forces.responseCalculusAvailable_proof,
          R.forces.noFluidRegularityTheoremClaimed_proof,
          R.forces.hAThetaAvailable_proof,
          R.forces.tUAThetaAvailable_proof,
          R.forces.connectionDirectionSplits_proof,
          R.forces.firstResponsePullsThrough_proof,
          R.forces.hAThetaPullsThrough_proof,
          R.forces.tUAThetaPullsThrough_proof⟩⟩
  · intro h
    rcases h with ⟨hb, hk, hf⟩
    rcases hb with
      ⟨chart, contactCarrierEquiv, infinityDensity,
        chart_contactVolumeDensity_eq⟩
    rcases hf with
      ⟨intake, sectorPullThrough,
        sectorVocabularyAvailable_proof,
        responseCalculusAvailable_proof,
        noFluidRegularityTheoremClaimed_proof,
        hAThetaAvailable_proof,
        tUAThetaAvailable_proof,
        connectionDirectionSplits_proof,
        firstResponsePullsThrough_proof,
        hAThetaPullsThrough_proof,
        tUAThetaPullsThrough_proof⟩
    exact
      ⟨{ boundary := {
           chart := chart
           contactCarrierEquiv := contactCarrierEquiv
           infinityDensity := infinityDensity
           chart_contactVolumeDensity_eq := chart_contactVolumeDensity_eq }
         kernel := {
           globalPowerLaw_modelKernel_eq_selectedBallFormula := hk }
         forces := {
           intake := intake
           sectorPullThrough := sectorPullThrough
           sectorVocabularyAvailable_proof :=
            sectorVocabularyAvailable_proof
           responseCalculusAvailable_proof :=
            responseCalculusAvailable_proof
           noFluidRegularityTheoremClaimed_proof :=
            noFluidRegularityTheoremClaimed_proof
           hAThetaAvailable_proof := hAThetaAvailable_proof
           tUAThetaAvailable_proof := tUAThetaAvailable_proof
           connectionDirectionSplits_proof :=
            connectionDirectionSplits_proof
           firstResponsePullsThrough_proof :=
            firstResponsePullsThrough_proof
           hAThetaPullsThrough_proof := hAThetaPullsThrough_proof
           tUAThetaPullsThrough_proof := tUAThetaPullsThrough_proof } }⟩

/-- The selected-ladder raw-source theorem is equivalently the three named
field-obligation blocks: boundary/contact, selected kernel, and generalized
forces. -/
theorem selectedCH2RawSourceTheoremForSelection_iff_partObligations
    {P : ReproductionProblem.{u}}
    (selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P) :
    SelectedCH2RawSourceTheoremForSelection.{u, v} selection ↔
      SelectedCH2BoundaryFieldObligationsForSelection.{u, v} selection ∧
        SelectedCH2KernelFieldObligationsForSelection.{u, v} selection ∧
          SelectedCH2ForcesFieldObligations.{u} :=
  (selectedCH2RawSourceTheoremForSelection_iff_fieldObligations
    selection).trans
      (selectedCH2RawSourceFieldObligationsForSelection_iff_parts
        selection)

/-- Package the three named selected-ladder field-obligation blocks as the
preferred selected-ladder raw-source theorem. -/
theorem selectedCH2RawSourceTheoremForSelection_of_partObligations
    {P : ReproductionProblem.{u}}
    {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}
    (boundary : SelectedCH2BoundaryFieldObligationsForSelection.{u, v}
      selection)
    (kernel : SelectedCH2KernelFieldObligationsForSelection.{u, v}
      selection)
    (forces : SelectedCH2ForcesFieldObligations.{u}) :
    SelectedCH2RawSourceTheoremForSelection.{u, v} selection :=
  (selectedCH2RawSourceTheoremForSelection_iff_partObligations
    selection).mpr
      ⟨boundary, kernel, forces⟩

/-- Extract the three named selected-ladder field-obligation blocks from the
preferred selected-ladder raw-source theorem. -/
theorem selectedCH2PartObligations_of_rawSourceTheoremForSelection
    {P : ReproductionProblem.{u}}
    {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}
    (h : SelectedCH2RawSourceTheoremForSelection.{u, v} selection) :
    SelectedCH2BoundaryFieldObligationsForSelection.{u, v} selection ∧
      SelectedCH2KernelFieldObligationsForSelection.{u, v} selection ∧
        SelectedCH2ForcesFieldObligations.{u} :=
  (selectedCH2RawSourceTheoremForSelection_iff_partObligations
    selection).mp h

/-- The selected-ladder raw-source theorem is exactly the conjunction of the
three selected-ladder source theorems: boundary, kernel, and generalized forces.
-/
theorem selectedCH2RawSourceTheoremForSelection_iff_sourceTheorems
    {P : ReproductionProblem.{u}}
    (selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P) :
    SelectedCH2RawSourceTheoremForSelection.{u, v} selection ↔
      SelectedCH2BoundarySourceTheoremForSelection.{u, v} selection ∧
        SelectedCH2KernelSourceTheoremForSelection.{u, v} selection ∧
          SelectedCH2ForcesSourceTheorem.{u} := by
  constructor
  · intro h
    rcases h with ⟨R⟩
    exact
      ⟨⟨R.boundary⟩,
        ⟨⟨R.kernel⟩, ⟨R.forces⟩⟩⟩
  · intro h
    rcases h with ⟨hb, hk, hf⟩
    rcases hb with ⟨boundary⟩
    rcases hk with ⟨kernel⟩
    rcases hf with ⟨forces⟩
    exact
      ⟨{ boundary := boundary
         kernel := kernel
         forces := forces }⟩

/-- The preferred selected-ladder raw-source theorem implies the
selected-ladder modular capstone source theorem. -/
theorem sourceTheoremForSelection_of_rawSourceTheoremForSelection
    {P : ReproductionProblem.{u}}
    {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}
    (h : SelectedCH2RawSourceTheoremForSelection.{u, v} selection) :
    SelectedCH2ClosureCalculusSourceTheoremForSelection.{u, v} selection := by
  rcases h with ⟨R⟩
  exact R.sourceTheoremForSelection

/-- The three named selected-ladder source theorems imply the selected-ladder
modular capstone source theorem. -/
theorem sourceTheoremForSelection_of_sourceTheorems
    {P : ReproductionProblem.{u}}
    {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}
    (boundary : SelectedCH2BoundarySourceTheoremForSelection.{u, v}
      selection)
    (kernel : SelectedCH2KernelSourceTheoremForSelection.{u, v}
      selection)
    (forces : SelectedCH2ForcesSourceTheorem.{u}) :
    SelectedCH2ClosureCalculusSourceTheoremForSelection.{u, v} selection :=
  sourceTheoremForSelection_of_rawSourceTheoremForSelection
    ((selectedCH2RawSourceTheoremForSelection_iff_sourceTheorems
      selection).mpr
        ⟨boundary, kernel, forces⟩)

/-- The three named selected-ladder field-obligation blocks imply the
selected-ladder modular capstone source theorem. -/
theorem sourceTheoremForSelection_of_partObligations
    {P : ReproductionProblem.{u}}
    {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}
    (boundary : SelectedCH2BoundaryFieldObligationsForSelection.{u, v}
      selection)
    (kernel : SelectedCH2KernelFieldObligationsForSelection.{u, v}
      selection)
    (forces : SelectedCH2ForcesFieldObligations.{u}) :
    SelectedCH2ClosureCalculusSourceTheoremForSelection.{u, v} selection :=
  sourceTheoremForSelection_of_rawSourceTheoremForSelection
    (selectedCH2RawSourceTheoremForSelection_of_partObligations
      boundary
      kernel
      forces)

/-- The preferred selected-ladder raw-source theorem implies the general
preferred raw-source theorem after forgetting the explicit ladder anchor. -/
theorem rawSourceTheorem_of_rawSourceTheoremForSelection
    {P : ReproductionProblem.{u}}
    {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}
    (h : SelectedCH2RawSourceTheoremForSelection.{u, v} selection) :
    SelectedCH2RawSourceTheorem.{u, v} P := by
  rcases h with ⟨R⟩
  exact ⟨R.toRawSourceComponents⟩

/-- The preferred selected-ladder raw-source theorem produces theorem-facing
selected `CH2` closure-calculus data. -/
theorem selectedCH2ClosureCalculusTheoremData_nonempty_of_rawSourceTheoremForSelection
    {P : ReproductionProblem.{u}}
    {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}
    (h : SelectedCH2RawSourceTheoremForSelection.{u, v} selection) :
    Nonempty (SelectedCH2ClosureCalculusTheoremData.{u, v} P) :=
  selectedCH2ClosureCalculusTheoremData_nonempty_of_rawSourceTheorem
    (rawSourceTheorem_of_rawSourceTheoremForSelection h)

/-- The three named selected-ladder source theorems produce theorem-facing
selected `CH2` closure-calculus data. -/
theorem
    selectedCH2ClosureCalculusTheoremData_nonempty_of_sourceTheoremsForSelection
    {P : ReproductionProblem.{u}}
    {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}
    (boundary : SelectedCH2BoundarySourceTheoremForSelection.{u, v}
      selection)
    (kernel : SelectedCH2KernelSourceTheoremForSelection.{u, v}
      selection)
    (forces : SelectedCH2ForcesSourceTheorem.{u}) :
    Nonempty (SelectedCH2ClosureCalculusTheoremData.{u, v} P) :=
  selectedCH2ClosureCalculusTheoremData_nonempty_of_rawSourceTheoremForSelection
    ((selectedCH2RawSourceTheoremForSelection_iff_sourceTheorems
      selection).mpr
        ⟨boundary, kernel, forces⟩)

/-- The three named selected-ladder field-obligation blocks produce
theorem-facing selected `CH2` closure-calculus data. -/
theorem selectedCH2ClosureCalculusTheoremData_nonempty_of_partObligations
    {P : ReproductionProblem.{u}}
    {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}
    (boundary : SelectedCH2BoundaryFieldObligationsForSelection.{u, v}
      selection)
    (kernel : SelectedCH2KernelFieldObligationsForSelection.{u, v}
      selection)
    (forces : SelectedCH2ForcesFieldObligations.{u}) :
    Nonempty (SelectedCH2ClosureCalculusTheoremData.{u, v} P) :=
  selectedCH2ClosureCalculusTheoremData_nonempty_of_rawSourceTheoremForSelection
    (selectedCH2RawSourceTheoremForSelection_of_partObligations
      boundary
      kernel
      forces)

/-- Stronger selected-ladder raw-source theorem readout: the produced theorem
data is definitionally converted from the selected-ladder raw component object.
-/
theorem selectedCH2ClosureCalculusTheoremData_exists_with_rawSourceForSelection
    {P : ReproductionProblem.{u}}
    {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}
    (h : SelectedCH2RawSourceTheoremForSelection.{u, v} selection) :
    ∃ R : SelectedCH2RawSourceComponentsForSelection.{u, v} P selection,
      ∃ T : SelectedCH2ClosureCalculusTheoremData.{u, v} P,
        T =
          R.toRawSourceComponents.toSelectedCH2ClosureCalculusTheoremData := by
  rcases h with ⟨R⟩
  exact
    ⟨R,
      R.toRawSourceComponents.toSelectedCH2ClosureCalculusTheoremData,
      rfl⟩

/-- Stronger theorem-data readout from the three named selected-ladder
field-obligation blocks. -/
theorem selectedCH2ClosureCalculusTheoremData_exists_with_partObligations
    {P : ReproductionProblem.{u}}
    {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}
    (boundary : SelectedCH2BoundaryFieldObligationsForSelection.{u, v}
      selection)
    (kernel : SelectedCH2KernelFieldObligationsForSelection.{u, v}
      selection)
    (forces : SelectedCH2ForcesFieldObligations.{u}) :
    ∃ R : SelectedCH2RawSourceComponentsForSelection.{u, v} P selection,
      ∃ T : SelectedCH2ClosureCalculusTheoremData.{u, v} P,
        T =
          R.toRawSourceComponents.toSelectedCH2ClosureCalculusTheoremData :=
  selectedCH2ClosureCalculusTheoremData_exists_with_rawSourceForSelection
    (selectedCH2RawSourceTheoremForSelection_of_partObligations
      boundary
      kernel
      forces)

/-- Object-form version of
`selectedCH2ClosureCalculusSourceTheoremForSelection_of_essentialSourceData`.
-/
theorem
    selectedCH2ClosureCalculusSourceTheoremForSelection_of_essentialSourceDataObject
    {P : ReproductionProblem.{u}}
    {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}
    (E : SelectedCH2EssentialSourceDataForSelection.{u, v} P selection) :
    SelectedCH2ClosureCalculusSourceTheoremForSelection.{u, v} selection :=
  SelectedCH2EssentialSourceDataForSelection.sourceTheoremForSelection E

/-- Direct selected-ladder capstone constructor from essential boundary/kernel
data plus raw generalized-forces gates. -/
theorem
    selectedCH2ClosureCalculusSourceTheoremForSelection_of_essentialRawForcesData
    {P : ReproductionProblem.{u}}
    {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}
    (chart : ULift.{u} HeisenbergBoundaryPoint ->
      (FPLSelectedCH2BranchProvenance.ofSelection
        selection).standardContactResidue.angularData.point)
    (contactCarrierEquiv :
      (FPLSelectedCH2BranchProvenance.ofSelection
        selection).standardContactResidue.angularData.point ≃
        (FPLSelectedCH2BranchProvenance.ofSelection
          selection).standardContactResidue.storedStandardContactVolumeData.boundaryCarrier)
    (infinityDensity : ℝ)
    (chart_contactVolumeDensity_eq :
      ∀ ξ : ULift.{u} HeisenbergBoundaryPoint,
        (FPLSelectedCH2BranchProvenance.ofSelection
          selection).standardContactResidue.storedStandardContactVolumeData.volumeDensity
          (contactCarrierEquiv (chart ξ)) =
            standardHeisenbergContactVolumeDensityCandidate infinityDensity ξ)
    (globalPowerLaw_modelKernel_eq_selectedBallFormula :
      (FPLSelectedCH2BranchProvenance.globalPowerLaw
        (FPLSelectedCH2BranchProvenance.ofSelection selection)).powerLaw.modelKernel =
        BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
          2
          (FPLSelectedCH2BranchProvenance.ofSelection
            selection).boundaryModel.powerLaw.exponent
          (SelectedCH2KernelSourceCertificate.selectedNormalizedBallEquiv
            (FPLSelectedCH2BranchProvenance.ofSelection selection)))
    (rawForces : SelectedCH2RawForcesSourceData.{u}) :
    SelectedCH2ClosureCalculusSourceTheoremForSelection.{u, v} selection :=
  SelectedCH2EssentialSourceDataForSelection.sourceTheoremForSelection
    (SelectedCH2EssentialSourceDataForSelection.ofRawForces
      chart
      contactCarrierEquiv
      infinityDensity
      chart_contactVolumeDensity_eq
      globalPowerLaw_modelKernel_eq_selectedBallFormula
      rawForces)

/-- Direct selected-ladder capstone constructor from raw boundary, kernel, and
generalized-forces components. -/
theorem
    selectedCH2ClosureCalculusSourceTheoremForSelection_of_rawComponents
    {P : ReproductionProblem.{u}}
    {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}
    (boundary : SelectedCH2RawBoundarySourceData.{u, v} P
      (FPLSelectedCH2BranchProvenance.ofSelection selection))
    (kernel : SelectedCH2RawKernelSourceData.{u, v} P
      (FPLSelectedCH2BranchProvenance.ofSelection selection))
    (rawForces : SelectedCH2RawForcesSourceData.{u}) :
    SelectedCH2ClosureCalculusSourceTheoremForSelection.{u, v} selection :=
  SelectedCH2EssentialSourceDataForSelection.sourceTheoremForSelection
    (SelectedCH2EssentialSourceDataForSelection.ofRawComponents
      boundary
      kernel
      rawForces)

/-- Object-form selected-ladder capstone constructor from the three raw source
components. -/
theorem
    selectedCH2ClosureCalculusSourceTheoremForSelection_of_rawSourceComponentsObject
    {P : ReproductionProblem.{u}}
    {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}
    (R : SelectedCH2RawSourceComponentsForSelection.{u, v} P selection) :
    SelectedCH2ClosureCalculusSourceTheoremForSelection.{u, v} selection :=
  R.sourceTheoremForSelection

/-- The selected-ladder Stage 5 source theorem is exactly the existence of the
three source certificates anchored in that named FPL selected-ladder output. -/
theorem selectedCH2ClosureCalculusSourceTheoremForSelection_iff_exists_certificates
    {P : ReproductionProblem.{u}}
    {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P} :
    SelectedCH2ClosureCalculusSourceTheoremForSelection.{u, v} selection ↔
      ∃ _ : SelectedCH2BoundarySourceCertificate.{u, v} P
          (FPLSelectedCH2BranchProvenance.ofSelection selection),
        ∃ _ : SelectedCH2KernelSourceCertificate.{u, v} P
            (FPLSelectedCH2BranchProvenance.ofSelection selection),
          ∃ _ : SelectedCH2ForcesSourceCertificate.{u}, True := by
  constructor
  · intro h
    rcases h with ⟨M⟩
    exact ⟨M.boundary, M.kernel, M.forces, trivial⟩
  · rintro ⟨boundary, kernel, forces, _⟩
    exact selectedCH2ClosureCalculusSourceTheoremForSelection_of_certificates
      boundary kernel forces

/-- A source theorem for a concrete selected FPL ladder output implies the
general selected `CH2` source theorem. -/
theorem sourceTheorem_of_sourceTheoremForSelection
    {P : ReproductionProblem.{u}}
    {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}
    (h : SelectedCH2ClosureCalculusSourceTheoremForSelection.{u, v}
      selection) :
    SelectedCH2ClosureCalculusSourceTheorem.{u, v} P := by
  rcases h with ⟨M⟩
  exact ⟨M.toModularSourceCertificate⟩

/-- A source theorem for a concrete selected FPL ladder output produces
theorem-facing selected `CH2` closure-calculus data. -/
theorem selectedCH2ClosureCalculusTheoremData_exists_of_sourceTheoremForSelection
    {P : ReproductionProblem.{u}}
    {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}
    (h : SelectedCH2ClosureCalculusSourceTheoremForSelection.{u, v}
      selection) :
    Nonempty (SelectedCH2ClosureCalculusTheoremData.{u, v} P) :=
  selectedCH2ClosureCalculusTheoremData_nonempty_of_sourceTheorem
    (sourceTheorem_of_sourceTheoremForSelection h)

/-- Stronger selected-ladder version of the final Stage 5 theorem: the
produced theorem data is definitionally converted from the source certificate
anchored in the named FPL selected-ladder output. -/
theorem selectedCH2ClosureCalculusTheoremData_exists_with_sourceForSelection
    {P : ReproductionProblem.{u}}
    {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}
    (h : SelectedCH2ClosureCalculusSourceTheoremForSelection.{u, v}
      selection) :
    ∃ M : SelectedCH2ModularSourceCertificateForSelection.{u, v} P selection,
      ∃ T : SelectedCH2ClosureCalculusTheoremData.{u, v} P,
        T = M.toSelectedCH2ClosureCalculusTheoremData := by
  rcases h with ⟨M⟩
  exact ⟨M, M.toSelectedCH2ClosureCalculusTheoremData, rfl⟩

end UniversalHermitianClosureGeometryCH2
end Drk
