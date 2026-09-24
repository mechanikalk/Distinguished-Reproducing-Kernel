import Stage5SourceTheoremTarget

/-!
# Stage 6 Source Certificate Packet

This file gives the remaining selected `CH2` source theorem a paper-facing
packet shape.  Stage 5 reduces completion to three checked field-obligation
blocks: boundary/contact, selected normalized-ball kernel, and generalized
forces.  Stage 6 packages exactly those three blocks into one source object and
checks that the packet routes to the raw source theorem, the modular capstone,
and theorem-facing closure-calculus data.

The packet is intentionally not a proof that the source obligations are already
available in FPL.  It is the canonical Lean handoff object for the source papers
that will provide those obligations.
-/

namespace Drk
namespace UniversalHermitianClosureGeometryCH2

universe u v

/-- Paper-facing source certificate packet at a fixed selected FPL provenance.

The three fields are the exact remaining source-paper blocks: the selected
boundary chart/contact-density obligation, the selected normalized-ball kernel
formula obligation, and the generalized-forces availability/pull-through
obligation. -/
structure SelectedCH2SourceCertificatePacketAt
    (P : ReproductionProblem.{u})
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P) where
  boundary : SelectedCH2BoundaryFieldObligationsAt.{u, v} P provenance
  kernel : SelectedCH2KernelFieldObligationsAt.{u, v} P provenance
  forces : SelectedCH2ForcesFieldObligations.{u}

namespace SelectedCH2SourceCertificatePacketAt

variable {P : ReproductionProblem.{u}}
  {provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P}

/-- Forget the packet to the fixed-provenance raw-source field obligations. -/
def toRawSourceFieldObligationsAt
    (S : SelectedCH2SourceCertificatePacketAt.{u, v} P provenance) :
    SelectedCH2RawSourceFieldObligationsAt.{u, v} P provenance :=
  ⟨S.boundary, S.kernel, S.forces⟩

/-- Forget the packet to the provenance-exposing raw-source field obligations.
-/
def toRawSourceFieldObligations
    (S : SelectedCH2SourceCertificatePacketAt.{u, v} P provenance) :
    SelectedCH2RawSourceFieldObligations.{u, v} P :=
  ⟨provenance, S.boundary, S.kernel, S.forces⟩

/-- A fixed-provenance packet proves the preferred raw-source theorem. -/
theorem rawSourceTheorem
    (S : SelectedCH2SourceCertificatePacketAt.{u, v} P provenance) :
    SelectedCH2RawSourceTheorem.{u, v} P :=
  selectedCH2RawSourceTheorem_of_fieldObligations
    (toRawSourceFieldObligations S)

/-- A fixed-provenance packet proves the modular capstone source theorem. -/
theorem sourceTheorem
    (S : SelectedCH2SourceCertificatePacketAt.{u, v} P provenance) :
    SelectedCH2ClosureCalculusSourceTheorem.{u, v} P :=
  sourceTheorem_of_fieldObligations (toRawSourceFieldObligations S)

/-- A fixed-provenance packet produces theorem-facing closure-calculus data. -/
theorem theoremData_nonempty
    (S : SelectedCH2SourceCertificatePacketAt.{u, v} P provenance) :
    Nonempty (SelectedCH2ClosureCalculusTheoremData.{u, v} P) :=
  selectedCH2ClosureCalculusTheoremData_nonempty_of_fieldObligations
    (toRawSourceFieldObligations S)

/-- Strong theorem-data readout from a fixed-provenance packet. -/
theorem theoremData_exists_with_rawSource
    (S : SelectedCH2SourceCertificatePacketAt.{u, v} P provenance) :
    ∃ R : SelectedCH2RawSourceComponents.{u, v} P,
      ∃ T : SelectedCH2ClosureCalculusTheoremData.{u, v} P,
        T = R.toSelectedCH2ClosureCalculusTheoremData :=
  selectedCH2ClosureCalculusTheoremData_exists_with_fieldObligations
    (toRawSourceFieldObligations S)

end SelectedCH2SourceCertificatePacketAt

/-- Existence of a fixed-provenance packet is exactly the fixed-provenance
field-obligation checklist. -/
theorem selectedCH2SourceCertificatePacketAt_iff_fieldObligationsAt
    (P : ReproductionProblem.{u})
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P) :
    Nonempty (SelectedCH2SourceCertificatePacketAt.{u, v} P provenance) ↔
      SelectedCH2RawSourceFieldObligationsAt.{u, v} P provenance := by
  constructor
  · intro h
    rcases h with ⟨S⟩
    exact
      SelectedCH2SourceCertificatePacketAt.toRawSourceFieldObligationsAt S
  · intro h
    exact ⟨{ boundary := h.1, kernel := h.2.1, forces := h.2.2 }⟩

/-- Paper-facing source certificate packet for a concrete selected FPL ladder
output. -/
structure SelectedCH2SourceCertificatePacketForSelection
    {P : ReproductionProblem.{u}}
    (selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P) where
  boundary : SelectedCH2BoundaryFieldObligationsForSelection.{u, v} selection
  kernel : SelectedCH2KernelFieldObligationsForSelection.{u, v} selection
  forces : SelectedCH2ForcesFieldObligations.{u}

namespace SelectedCH2SourceCertificatePacketForSelection

variable {P : ReproductionProblem.{u}}
  {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}

/-- Forget the selected-ladder packet to the fixed-provenance packet. -/
def toPacketAt
    (S : SelectedCH2SourceCertificatePacketForSelection.{u, v} selection) :
    SelectedCH2SourceCertificatePacketAt.{u, v} P
      (FPLSelectedCH2BranchProvenance.ofSelection selection) where
  boundary := S.boundary
  kernel := S.kernel
  forces := S.forces

/-- Forget the selected-ladder packet to the named part-obligation blocks. -/
def toPartObligations
    (S : SelectedCH2SourceCertificatePacketForSelection.{u, v} selection) :
    SelectedCH2BoundaryFieldObligationsForSelection.{u, v} selection ∧
      SelectedCH2KernelFieldObligationsForSelection.{u, v} selection ∧
        SelectedCH2ForcesFieldObligations.{u} :=
  ⟨S.boundary, S.kernel, S.forces⟩

/-- Forget the selected-ladder packet to the expanded selected-ladder field
checklist. -/
def toRawSourceFieldObligationsForSelection
    (S : SelectedCH2SourceCertificatePacketForSelection.{u, v} selection) :
    SelectedCH2RawSourceFieldObligationsForSelection.{u, v} selection :=
  (selectedCH2RawSourceFieldObligationsForSelection_iff_parts
    selection).mpr
      (toPartObligations S)

/-- Build a selected-ladder packet directly from the three named
field-obligation blocks. -/
def ofPartObligations
    (boundary : SelectedCH2BoundaryFieldObligationsForSelection.{u, v}
      selection)
    (kernel : SelectedCH2KernelFieldObligationsForSelection.{u, v}
      selection)
    (forces : SelectedCH2ForcesFieldObligations.{u}) :
    SelectedCH2SourceCertificatePacketForSelection.{u, v} selection where
  boundary := boundary
  kernel := kernel
  forces := forces

/-- Build a selected-ladder packet from the three named selected-ladder source
theorems. -/
def ofSourceTheorems
    (boundary : SelectedCH2BoundarySourceTheoremForSelection.{u, v}
      selection)
    (kernel : SelectedCH2KernelSourceTheoremForSelection.{u, v}
      selection)
    (forces : SelectedCH2ForcesSourceTheorem.{u}) :
    SelectedCH2SourceCertificatePacketForSelection.{u, v} selection where
  boundary :=
    (selectedCH2BoundarySourceTheoremForSelection_iff_fieldObligations
      selection).mp boundary
  kernel :=
    (selectedCH2KernelSourceTheoremForSelection_iff_fieldObligations
      selection).mp kernel
  forces :=
    (selectedCH2ForcesSourceTheorem_iff_fieldObligations).mp forces

/-- Build a selected-ladder packet from the raw source component object. -/
def ofRawSourceComponents
    (R : SelectedCH2RawSourceComponentsForSelection.{u, v} P selection) :
    SelectedCH2SourceCertificatePacketForSelection.{u, v} selection where
  boundary :=
    ⟨R.boundary.chart,
      R.boundary.contactCarrierEquiv,
      R.boundary.infinityDensity,
      R.boundary.chart_contactVolumeDensity_eq⟩
  kernel := R.kernel.globalPowerLaw_modelKernel_eq_selectedBallFormula
  forces :=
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
      R.forces.tUAThetaPullsThrough_proof⟩

/-- A selected-ladder packet proves the preferred selected-ladder raw-source
theorem. -/
theorem rawSourceTheoremForSelection
    (S : SelectedCH2SourceCertificatePacketForSelection.{u, v} selection) :
    SelectedCH2RawSourceTheoremForSelection.{u, v} selection :=
  selectedCH2RawSourceTheoremForSelection_of_partObligations
    S.boundary
    S.kernel
    S.forces

/-- A selected-ladder packet proves the selected-ladder modular capstone. -/
theorem sourceTheoremForSelection
    (S : SelectedCH2SourceCertificatePacketForSelection.{u, v} selection) :
    SelectedCH2ClosureCalculusSourceTheoremForSelection.{u, v} selection :=
  sourceTheoremForSelection_of_partObligations
    S.boundary
    S.kernel
    S.forces

/-- A selected-ladder packet proves the provenance-agnostic raw-source theorem.
-/
theorem rawSourceTheorem
    (S : SelectedCH2SourceCertificatePacketForSelection.{u, v} selection) :
    SelectedCH2RawSourceTheorem.{u, v} P :=
  rawSourceTheorem_of_rawSourceTheoremForSelection
    (rawSourceTheoremForSelection S)

/-- A selected-ladder packet proves the provenance-agnostic modular capstone.
-/
theorem sourceTheorem
    (S : SelectedCH2SourceCertificatePacketForSelection.{u, v} selection) :
    SelectedCH2ClosureCalculusSourceTheorem.{u, v} P :=
  sourceTheorem_of_sourceTheoremForSelection
    (sourceTheoremForSelection S)

/-- A selected-ladder packet produces theorem-facing closure-calculus data. -/
theorem theoremData_nonempty
    (S : SelectedCH2SourceCertificatePacketForSelection.{u, v} selection) :
    Nonempty (SelectedCH2ClosureCalculusTheoremData.{u, v} P) :=
  selectedCH2ClosureCalculusTheoremData_nonempty_of_partObligations
    S.boundary
    S.kernel
    S.forces

/-- Strong selected-ladder theorem-data readout from a source packet. -/
theorem theoremData_exists_with_rawSourceForSelection
    (S : SelectedCH2SourceCertificatePacketForSelection.{u, v} selection) :
    ∃ R : SelectedCH2RawSourceComponentsForSelection.{u, v} P selection,
      ∃ T : SelectedCH2ClosureCalculusTheoremData.{u, v} P,
        T =
          R.toRawSourceComponents.toSelectedCH2ClosureCalculusTheoremData :=
  selectedCH2ClosureCalculusTheoremData_exists_with_partObligations
    S.boundary
    S.kernel
    S.forces

end SelectedCH2SourceCertificatePacketForSelection

/-- Existence of a selected-ladder source packet is exactly the named
boundary/kernel/forces part-obligation split. -/
theorem selectedCH2SourceCertificatePacketForSelection_iff_partObligations
    {P : ReproductionProblem.{u}}
    (selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P) :
    Nonempty
      (SelectedCH2SourceCertificatePacketForSelection.{u, v} selection) ↔
      SelectedCH2BoundaryFieldObligationsForSelection.{u, v} selection ∧
        SelectedCH2KernelFieldObligationsForSelection.{u, v} selection ∧
          SelectedCH2ForcesFieldObligations.{u} := by
  constructor
  · intro h
    rcases h with ⟨S⟩
    exact
      SelectedCH2SourceCertificatePacketForSelection.toPartObligations S
  · intro h
    exact ⟨{ boundary := h.1, kernel := h.2.1, forces := h.2.2 }⟩

/-- Boundary-side source packet for a concrete selected FPL ladder output.

This is the independent source-paper handoff for the selected Heisenberg chart,
contact-carrier equivalence, infinity-density convention, and contact-density
identity. -/
structure SelectedCH2BoundarySourcePacketForSelection
    {P : ReproductionProblem.{u}}
    (selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P) where
  fieldObligations :
    SelectedCH2BoundaryFieldObligationsForSelection.{u, v} selection

namespace SelectedCH2BoundarySourcePacketForSelection

variable {P : ReproductionProblem.{u}}
  {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}

/-- Extract the selected Heisenberg chart supplied by the boundary packet. -/
noncomputable def chart
    (B : SelectedCH2BoundarySourcePacketForSelection.{u, v} selection) :
    ULift.{u} HeisenbergBoundaryPoint ->
      (FPLSelectedCH2BranchProvenance.ofSelection
        selection).standardContactResidue.angularData.point :=
  Classical.choose B.fieldObligations

/-- Extract the contact-carrier equivalence supplied by the boundary packet. -/
noncomputable def contactCarrierEquiv
    (B : SelectedCH2BoundarySourcePacketForSelection.{u, v} selection) :
    (FPLSelectedCH2BranchProvenance.ofSelection
      selection).standardContactResidue.angularData.point ≃
      (FPLSelectedCH2BranchProvenance.ofSelection
        selection).standardContactResidue.storedStandardContactVolumeData.boundaryCarrier :=
  Classical.choose (Classical.choose_spec B.fieldObligations)

/-- Extract the compactification-point density convention supplied by the
boundary packet. -/
noncomputable def infinityDensity
    (B : SelectedCH2BoundarySourcePacketForSelection.{u, v} selection) :
    ℝ :=
  Classical.choose
    (Classical.choose_spec (Classical.choose_spec B.fieldObligations))

/-- The boundary packet exposes the selected contact-density identity. -/
theorem chart_contactVolumeDensity_eq
    (B : SelectedCH2BoundarySourcePacketForSelection.{u, v} selection) :
    ∀ ξ : ULift.{u} HeisenbergBoundaryPoint,
      (FPLSelectedCH2BranchProvenance.ofSelection
        selection).standardContactResidue.storedStandardContactVolumeData.volumeDensity
        (B.contactCarrierEquiv (B.chart ξ)) =
          standardHeisenbergContactVolumeDensityCandidate
            B.infinityDensity ξ :=
  Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec B.fieldObligations))

/-- Package boundary field obligations as a boundary source packet. -/
def ofFieldObligations
    (boundary : SelectedCH2BoundaryFieldObligationsForSelection.{u, v}
      selection) :
    SelectedCH2BoundarySourcePacketForSelection.{u, v} selection where
  fieldObligations := boundary

/-- Package the selected-ladder boundary source theorem as a boundary packet.
-/
def ofSourceTheorem
    (boundary : SelectedCH2BoundarySourceTheoremForSelection.{u, v}
      selection) :
    SelectedCH2BoundarySourcePacketForSelection.{u, v} selection where
  fieldObligations :=
    (selectedCH2BoundarySourceTheoremForSelection_iff_fieldObligations
      selection).mp boundary

/-- Package raw selected-boundary chart/contact-density data as a boundary
source packet. -/
def ofRawBoundarySourceData
    (B : SelectedCH2RawBoundarySourceData.{u, v} P
      (FPLSelectedCH2BranchProvenance.ofSelection selection)) :
    SelectedCH2BoundarySourcePacketForSelection.{u, v} selection :=
  ofSourceTheorem
    (selectedCH2BoundarySourceTheoremForSelection_of_rawBoundarySourceData B)

/-- A boundary source packet proves the selected-ladder boundary source
theorem. -/
theorem sourceTheorem
    (B : SelectedCH2BoundarySourcePacketForSelection.{u, v} selection) :
    SelectedCH2BoundarySourceTheoremForSelection.{u, v} selection :=
  (selectedCH2BoundarySourceTheoremForSelection_iff_fieldObligations
    selection).mpr B.fieldObligations

end SelectedCH2BoundarySourcePacketForSelection

/-- Kernel-side source packet for a concrete selected FPL ladder output.

This is the independent source-paper handoff for the selected normalized-ball
kernel formula. -/
structure SelectedCH2KernelSourcePacketForSelection
    {P : ReproductionProblem.{u}}
    (selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P) where
  fieldObligations :
    SelectedCH2KernelFieldObligationsForSelection.{u, v} selection

namespace SelectedCH2KernelSourcePacketForSelection

variable {P : ReproductionProblem.{u}}
  {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}

/-- The kernel packet exposes the selected normalized-ball model-kernel
formula. -/
theorem globalPowerLaw_modelKernel_eq_selectedBallFormula
    (K : SelectedCH2KernelSourcePacketForSelection.{u, v} selection) :
    (FPLSelectedCH2BranchProvenance.globalPowerLaw
      (FPLSelectedCH2BranchProvenance.ofSelection selection)).powerLaw.modelKernel =
      BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
        2
        (FPLSelectedCH2BranchProvenance.ofSelection
          selection).boundaryModel.powerLaw.exponent
        (SelectedCH2KernelSourceCertificate.selectedNormalizedBallEquiv
          (FPLSelectedCH2BranchProvenance.ofSelection selection)) :=
  K.fieldObligations

/-- Package kernel field obligations as a kernel source packet. -/
def ofFieldObligations
    (kernel : SelectedCH2KernelFieldObligationsForSelection.{u, v}
      selection) :
    SelectedCH2KernelSourcePacketForSelection.{u, v} selection where
  fieldObligations := kernel

/-- Package the selected-ladder kernel source theorem as a kernel packet. -/
def ofSourceTheorem
    (kernel : SelectedCH2KernelSourceTheoremForSelection.{u, v}
      selection) :
    SelectedCH2KernelSourcePacketForSelection.{u, v} selection where
  fieldObligations :=
    (selectedCH2KernelSourceTheoremForSelection_iff_fieldObligations
      selection).mp kernel

/-- Package raw selected normalized-ball kernel data as a kernel source packet.
-/
def ofRawKernelSourceData
    (K : SelectedCH2RawKernelSourceData.{u, v} P
      (FPLSelectedCH2BranchProvenance.ofSelection selection)) :
    SelectedCH2KernelSourcePacketForSelection.{u, v} selection :=
  ofSourceTheorem
    (selectedCH2KernelSourceTheoremForSelection_of_rawKernelSourceData K)

/-- A kernel source packet proves the selected-ladder kernel source theorem. -/
theorem sourceTheorem
    (K : SelectedCH2KernelSourcePacketForSelection.{u, v} selection) :
    SelectedCH2KernelSourceTheoremForSelection.{u, v} selection :=
  (selectedCH2KernelSourceTheoremForSelection_iff_fieldObligations
    selection).mpr K.fieldObligations

end SelectedCH2KernelSourcePacketForSelection

/-- Forces-side source packet.

This is the independent source-paper handoff for the generalized-forces intake,
availability, and pull-through gates. -/
structure SelectedCH2ForcesSourcePacket where
  fieldObligations : SelectedCH2ForcesFieldObligations.{u}

namespace SelectedCH2ForcesSourcePacket

/-- Extract the generalized-forces intake supplied by the forces packet. -/
noncomputable def intake
    (F : SelectedCH2ForcesSourcePacket.{u}) :
    GeneralizedForces.GeneralizedForcesIntake.{u} :=
  Classical.choose F.fieldObligations

/-- Extract the sector pull-through target supplied by the forces packet. -/
noncomputable def sectorPullThrough
    (F : SelectedCH2ForcesSourcePacket.{u}) :
    GeneralizedForces.SectorPullThroughTarget F.intake.hierarchy :=
  Classical.choose (Classical.choose_spec F.fieldObligations)

/-- The forces packet exposes the sector vocabulary gate. -/
theorem sectorVocabularyAvailable
    (F : SelectedCH2ForcesSourcePacket.{u}) :
    F.intake.sectorVocabularyAvailable :=
  (Classical.choose_spec
    (Classical.choose_spec F.fieldObligations)).1

/-- The forces packet exposes the response calculus gate. -/
theorem responseCalculusAvailable
    (F : SelectedCH2ForcesSourcePacket.{u}) :
    F.intake.responseCalculusAvailable :=
  (Classical.choose_spec
    (Classical.choose_spec F.fieldObligations)).2.1

/-- The forces packet preserves the no-fluid-regularity scope gate. -/
theorem noFluidRegularityTheoremClaimed
    (F : SelectedCH2ForcesSourcePacket.{u}) :
    F.intake.noFluidRegularityTheoremClaimed :=
  (Classical.choose_spec
    (Classical.choose_spec F.fieldObligations)).2.2.1

/-- The forces packet exposes the `H_ATheta` availability gate. -/
theorem hAThetaAvailable
    (F : SelectedCH2ForcesSourcePacket.{u}) :
    F.intake.phaseRadialBlocks.hAThetaAvailable :=
  (Classical.choose_spec
    (Classical.choose_spec F.fieldObligations)).2.2.2.1

/-- The forces packet exposes the `T_uATheta` availability gate. -/
theorem tUAThetaAvailable
    (F : SelectedCH2ForcesSourcePacket.{u}) :
    F.intake.phaseRadialBlocks.tUAThetaAvailable :=
  (Classical.choose_spec
    (Classical.choose_spec F.fieldObligations)).2.2.2.2.1

/-- The forces packet exposes the connection-direction split gate. -/
theorem connectionDirectionSplits
    (F : SelectedCH2ForcesSourcePacket.{u}) :
    F.sectorPullThrough.connectionDirectionSplits :=
  (Classical.choose_spec
    (Classical.choose_spec F.fieldObligations)).2.2.2.2.2.1

/-- The forces packet exposes the first-response pull-through gate. -/
theorem firstResponsePullsThrough
    (F : SelectedCH2ForcesSourcePacket.{u}) :
    F.sectorPullThrough.firstResponsePullsThrough :=
  (Classical.choose_spec
    (Classical.choose_spec F.fieldObligations)).2.2.2.2.2.2.1

/-- The forces packet exposes the `H_ATheta` pull-through gate. -/
theorem hAThetaPullsThrough
    (F : SelectedCH2ForcesSourcePacket.{u}) :
    F.sectorPullThrough.hAThetaPullsThrough :=
  (Classical.choose_spec
    (Classical.choose_spec F.fieldObligations)).2.2.2.2.2.2.2.1

/-- The forces packet exposes the `T_uATheta` pull-through gate. -/
theorem tUAThetaPullsThrough
    (F : SelectedCH2ForcesSourcePacket.{u}) :
    F.sectorPullThrough.tUAThetaPullsThrough :=
  (Classical.choose_spec
    (Classical.choose_spec F.fieldObligations)).2.2.2.2.2.2.2.2

/-- Package forces field obligations as a forces source packet. -/
def ofFieldObligations
    (forces : SelectedCH2ForcesFieldObligations.{u}) :
    SelectedCH2ForcesSourcePacket.{u} where
  fieldObligations := forces

/-- Package the generalized-forces source theorem as a forces packet. -/
def ofSourceTheorem
    (forces : SelectedCH2ForcesSourceTheorem.{u}) :
    SelectedCH2ForcesSourcePacket.{u} where
  fieldObligations :=
    (selectedCH2ForcesSourceTheorem_iff_fieldObligations).mp forces

/-- Package raw generalized-forces data as a forces source packet. -/
def ofRawForcesSourceData
    (F : SelectedCH2RawForcesSourceData.{u}) :
    SelectedCH2ForcesSourcePacket.{u} :=
  ofSourceTheorem
    (selectedCH2ForcesSourceTheorem_of_rawForcesSourceData F)

/-- A forces source packet proves the generalized-forces source theorem. -/
theorem sourceTheorem
    (F : SelectedCH2ForcesSourcePacket.{u}) :
    SelectedCH2ForcesSourceTheorem.{u} :=
  (selectedCH2ForcesSourceTheorem_iff_fieldObligations).mpr
    F.fieldObligations

end SelectedCH2ForcesSourcePacket

namespace SelectedCH2SourceCertificatePacketForSelection

variable {P : ReproductionProblem.{u}}
  {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}

/-- Assemble the final selected-ladder packet from the three independently
reviewable source-side packets. -/
def ofSubpackets
    (boundary : SelectedCH2BoundarySourcePacketForSelection.{u, v}
      selection)
    (kernel : SelectedCH2KernelSourcePacketForSelection.{u, v}
      selection)
    (forces : SelectedCH2ForcesSourcePacket.{u}) :
    SelectedCH2SourceCertificatePacketForSelection.{u, v} selection :=
  ofPartObligations
    boundary.fieldObligations
    kernel.fieldObligations
    forces.fieldObligations

end SelectedCH2SourceCertificatePacketForSelection

/-- Existence of a selected-ladder source packet is exactly the existence of
the three independently reviewable source subpackets. -/
theorem selectedCH2SourceCertificatePacketForSelection_iff_exists_subpackets
    {P : ReproductionProblem.{u}}
    (selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P) :
    Nonempty
      (SelectedCH2SourceCertificatePacketForSelection.{u, v} selection) ↔
      ∃ _boundary :
          SelectedCH2BoundarySourcePacketForSelection.{u, v} selection,
        ∃ _kernel :
            SelectedCH2KernelSourcePacketForSelection.{u, v} selection,
          ∃ _forces : SelectedCH2ForcesSourcePacket.{u}, True := by
  constructor
  · intro h
    rcases h with ⟨S⟩
    exact
      ⟨SelectedCH2BoundarySourcePacketForSelection.ofFieldObligations
          S.boundary,
        SelectedCH2KernelSourcePacketForSelection.ofFieldObligations
          S.kernel,
        SelectedCH2ForcesSourcePacket.ofFieldObligations S.forces,
        trivial⟩
  · intro h
    rcases h with ⟨boundary, kernel, forces, _⟩
    exact
      ⟨SelectedCH2SourceCertificatePacketForSelection.ofSubpackets
        boundary
        kernel
        forces⟩

/-- The selected-ladder raw-source theorem is exactly the existence of one
paper-facing selected-ladder source packet. -/
theorem selectedCH2RawSourceTheoremForSelection_iff_sourceCertificatePacket
    {P : ReproductionProblem.{u}}
    (selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P) :
    SelectedCH2RawSourceTheoremForSelection.{u, v} selection ↔
      Nonempty
        (SelectedCH2SourceCertificatePacketForSelection.{u, v} selection) := by
  constructor
  · intro h
    have parts :=
      selectedCH2PartObligations_of_rawSourceTheoremForSelection h
    exact
      ⟨{ boundary := parts.1
         kernel := parts.2.1
         forces := parts.2.2 }⟩
  · intro h
    rcases h with ⟨S⟩
    exact
      SelectedCH2SourceCertificatePacketForSelection.rawSourceTheoremForSelection S

/-- Direct selected-ladder raw-source constructor from a paper-facing source
packet. -/
theorem selectedCH2RawSourceTheoremForSelection_of_sourceCertificatePacket
    {P : ReproductionProblem.{u}}
    {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}
    (S : SelectedCH2SourceCertificatePacketForSelection.{u, v} selection) :
    SelectedCH2RawSourceTheoremForSelection.{u, v} selection :=
  SelectedCH2SourceCertificatePacketForSelection.rawSourceTheoremForSelection S

/-- Direct selected-ladder capstone constructor from a paper-facing source
packet. -/
theorem sourceTheoremForSelection_of_sourceCertificatePacket
    {P : ReproductionProblem.{u}}
    {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}
    (S : SelectedCH2SourceCertificatePacketForSelection.{u, v} selection) :
    SelectedCH2ClosureCalculusSourceTheoremForSelection.{u, v} selection :=
  SelectedCH2SourceCertificatePacketForSelection.sourceTheoremForSelection S

/-- Direct theorem-data constructor from a paper-facing source packet. -/
theorem selectedCH2ClosureCalculusTheoremData_nonempty_of_sourceCertificatePacket
    {P : ReproductionProblem.{u}}
    {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}
    (S : SelectedCH2SourceCertificatePacketForSelection.{u, v} selection) :
    Nonempty (SelectedCH2ClosureCalculusTheoremData.{u, v} P) :=
  SelectedCH2SourceCertificatePacketForSelection.theoremData_nonempty S

/-- Direct selected-ladder raw-source constructor from the three source
subpackets. -/
theorem selectedCH2RawSourceTheoremForSelection_of_sourceSubpackets
    {P : ReproductionProblem.{u}}
    {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}
    (boundary : SelectedCH2BoundarySourcePacketForSelection.{u, v}
      selection)
    (kernel : SelectedCH2KernelSourcePacketForSelection.{u, v}
      selection)
    (forces : SelectedCH2ForcesSourcePacket.{u}) :
    SelectedCH2RawSourceTheoremForSelection.{u, v} selection :=
  selectedCH2RawSourceTheoremForSelection_of_sourceCertificatePacket
    (SelectedCH2SourceCertificatePacketForSelection.ofSubpackets
      boundary
      kernel
      forces)

/-- Direct selected-ladder capstone constructor from the three source
subpackets. -/
theorem sourceTheoremForSelection_of_sourceSubpackets
    {P : ReproductionProblem.{u}}
    {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}
    (boundary : SelectedCH2BoundarySourcePacketForSelection.{u, v}
      selection)
    (kernel : SelectedCH2KernelSourcePacketForSelection.{u, v}
      selection)
    (forces : SelectedCH2ForcesSourcePacket.{u}) :
    SelectedCH2ClosureCalculusSourceTheoremForSelection.{u, v} selection :=
  sourceTheoremForSelection_of_sourceCertificatePacket
    (SelectedCH2SourceCertificatePacketForSelection.ofSubpackets
      boundary
      kernel
      forces)

/-- Direct theorem-data constructor from the three source subpackets. -/
theorem selectedCH2ClosureCalculusTheoremData_nonempty_of_sourceSubpackets
    {P : ReproductionProblem.{u}}
    {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}
    (boundary : SelectedCH2BoundarySourcePacketForSelection.{u, v}
      selection)
    (kernel : SelectedCH2KernelSourcePacketForSelection.{u, v}
      selection)
    (forces : SelectedCH2ForcesSourcePacket.{u}) :
    Nonempty (SelectedCH2ClosureCalculusTheoremData.{u, v} P) :=
  selectedCH2ClosureCalculusTheoremData_nonempty_of_sourceCertificatePacket
    (SelectedCH2SourceCertificatePacketForSelection.ofSubpackets
      boundary
      kernel
      forces)

/-- Review-facing package of the three independent source subpackets for one
selected FPL ladder output.

This is the direct handoff shape for the three source papers: boundary/contact,
selected normalized-ball kernel, and generalized-forces pull-through. -/
structure SelectedCH2SourceSubpacketTripleForSelection
    {P : ReproductionProblem.{u}}
    (selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P) where
  boundary :
    SelectedCH2BoundarySourcePacketForSelection.{u, v} selection
  kernel :
    SelectedCH2KernelSourcePacketForSelection.{u, v} selection
  forces : SelectedCH2ForcesSourcePacket.{u}

namespace SelectedCH2SourceSubpacketTripleForSelection

variable {P : ReproductionProblem.{u}}
  {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}

/-- Assemble the three source subpackets into the Stage 6 paper-facing packet. -/
def toSourceCertificatePacket
    (S : SelectedCH2SourceSubpacketTripleForSelection.{u, v}
      selection) :
    SelectedCH2SourceCertificatePacketForSelection.{u, v} selection :=
  SelectedCH2SourceCertificatePacketForSelection.ofSubpackets
    S.boundary
    S.kernel
    S.forces

/-- A filled source-subpacket triple proves the selected-ladder raw-source
theorem. -/
theorem rawSourceTheoremForSelection
    (S : SelectedCH2SourceSubpacketTripleForSelection.{u, v}
      selection) :
    SelectedCH2RawSourceTheoremForSelection.{u, v} selection :=
  selectedCH2RawSourceTheoremForSelection_of_sourceCertificatePacket
    S.toSourceCertificatePacket

/-- A filled source-subpacket triple proves the selected-ladder capstone. -/
theorem sourceTheoremForSelection
    (S : SelectedCH2SourceSubpacketTripleForSelection.{u, v}
      selection) :
    SelectedCH2ClosureCalculusSourceTheoremForSelection.{u, v}
      selection :=
  sourceTheoremForSelection_of_sourceCertificatePacket
    S.toSourceCertificatePacket

/-- A filled source-subpacket triple produces theorem-facing selected `CH2`
closure-calculus data. -/
theorem theoremData_nonempty
    (S : SelectedCH2SourceSubpacketTripleForSelection.{u, v}
      selection) :
    Nonempty (SelectedCH2ClosureCalculusTheoremData.{u, v} P) :=
  selectedCH2ClosureCalculusTheoremData_nonempty_of_sourceCertificatePacket
    S.toSourceCertificatePacket

end SelectedCH2SourceSubpacketTripleForSelection

/-- A source-subpacket triple is equivalent to the Stage 6 paper-facing source
packet. -/
theorem selectedCH2SourceSubpacketTripleForSelection_iff_sourceCertificatePacket
    {P : ReproductionProblem.{u}}
    (selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P) :
    Nonempty
      (SelectedCH2SourceSubpacketTripleForSelection.{u, v}
        selection) ↔
      Nonempty
        (SelectedCH2SourceCertificatePacketForSelection.{u, v}
          selection) := by
  constructor
  · intro h
    rcases h with ⟨S⟩
    exact ⟨S.toSourceCertificatePacket⟩
  · intro h
    have subpackets :=
      (selectedCH2SourceCertificatePacketForSelection_iff_exists_subpackets
        selection).mp h
    rcases subpackets with ⟨boundary, kernel, forces, _⟩
    exact ⟨{ boundary := boundary, kernel := kernel, forces := forces }⟩

/-- The selected-ladder raw-source theorem is exactly the existence of the
three review-facing source subpackets. -/
theorem selectedCH2RawSourceTheoremForSelection_iff_sourceSubpacketTriple
    {P : ReproductionProblem.{u}}
    (selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P) :
    SelectedCH2RawSourceTheoremForSelection.{u, v} selection ↔
      Nonempty
        (SelectedCH2SourceSubpacketTripleForSelection.{u, v}
          selection) := by
  constructor
  · intro h
    have packet :=
      (selectedCH2RawSourceTheoremForSelection_iff_sourceCertificatePacket
        selection).mp h
    exact
      (selectedCH2SourceSubpacketTripleForSelection_iff_sourceCertificatePacket
        selection).mpr packet
  · intro h
    have packet :=
      (selectedCH2SourceSubpacketTripleForSelection_iff_sourceCertificatePacket
        selection).mp h
    exact
      (selectedCH2RawSourceTheoremForSelection_iff_sourceCertificatePacket
        selection).mpr packet

/-- Direct selected-ladder raw-source constructor from one review-facing
source-subpacket triple. -/
theorem selectedCH2RawSourceTheoremForSelection_of_sourceSubpacketTriple
    {P : ReproductionProblem.{u}}
    {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}
    (S : SelectedCH2SourceSubpacketTripleForSelection.{u, v}
      selection) :
    SelectedCH2RawSourceTheoremForSelection.{u, v} selection :=
  S.rawSourceTheoremForSelection

/-- Direct selected-ladder capstone constructor from one review-facing
source-subpacket triple. -/
theorem sourceTheoremForSelection_of_sourceSubpacketTriple
    {P : ReproductionProblem.{u}}
    {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}
    (S : SelectedCH2SourceSubpacketTripleForSelection.{u, v}
      selection) :
    SelectedCH2ClosureCalculusSourceTheoremForSelection.{u, v}
      selection :=
  S.sourceTheoremForSelection

/-- Direct theorem-data constructor from one review-facing source-subpacket
triple. -/
theorem selectedCH2ClosureCalculusTheoremData_nonempty_of_sourceSubpacketTriple
    {P : ReproductionProblem.{u}}
    {selection : NoFreeParameters.SelectionFromLadderData.{u, v, u} P}
    (S : SelectedCH2SourceSubpacketTripleForSelection.{u, v}
      selection) :
    Nonempty (SelectedCH2ClosureCalculusTheoremData.{u, v} P) :=
  S.theoremData_nonempty

end UniversalHermitianClosureGeometryCH2
end Drk
