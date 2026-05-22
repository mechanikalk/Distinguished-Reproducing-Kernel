import Drk.Papers.NoFreeParameters.Channels
import Drk.Papers.NoFreeParameters.ContactResidue
import Drk.Papers.NoFreeParameters.IntrinsicRadial
import Drk.Papers.NoFreeParameters.Normalization

/-!
# No Free Parameters: Theorem Ladder

This file records the first formal version of the proof dependency ladder. At
this stage, the heavy analytic inputs are explicit hypotheses rather than hidden
informal assumptions.
-/

namespace Drk
namespace NoFreeParameters

universe u v w

variable {P : ReproductionProblem}
variable {ι : Type w}

theorem exact_of_nonProjectiveExact
    (h : NonProjectiveExact P) : ExactFixedPoint P :=
  h.exactFixedPoint

theorem not_projectivelyClosed_of_nonProjectiveExact
    (h : NonProjectiveExact P) : ¬ ProjectivelyClosed P :=
  h.not_projectivelyClosed

/-- Source data for the Section 8 exterior-absorption side of the FPL ladder.

This separates the reusable library input from the paper-facing route names:
any construction that supplies a channel selection and exterior absorption data
can feed the same final-selection theorem. -/
structure ExteriorAbsorptionSource (P : ReproductionProblem) where
  channelSelection : ChannelSelection P
  exteriorAbsorption : ExteriorAbsorptionData P

namespace ExteriorAbsorptionSource

variable {P : ReproductionProblem}

/-- Package already-constructed channel-selection and exterior-absorption
data as a reusable ladder source. -/
def ofData
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P) :
    ExteriorAbsorptionSource P where
  channelSelection := channelSelection
  exteriorAbsorption := exteriorAbsorption

/-- The source keeps the exterior-absorption form. -/
def form (S : ExteriorAbsorptionSource P) : SectionAbsorptionForm P :=
  S.exteriorAbsorption.form

/-- Section 8 compatibility hypotheses provide an exterior-absorption source. -/
noncomputable def ofExteriorAbsorptionHypotheses
    {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A) :
    ExteriorAbsorptionSource P :=
  ofData hAbs.singleChannel.selection hAbs.toExteriorAbsorptionData

/-- A Hermitian positive kernel with its Section 8 witnesses provides an
exterior-absorption source. -/
noncomputable def ofHermitianKernel
    (K : Upstream.HermitianKernel P.Point)
    (hdiag : K.HasStrictlyPositiveDiagonal)
    (hK : P.Kernel = K)
    (channelSelection : ChannelSelection P)
    (absorber : SectionAbsorber P)
    (absorber_channel_eq : absorber.channel = channelSelection.channel)
    (complexDimension boundaryContactDegree : Nat)
    (boundaryContactDegree_eq_absorber :
      boundaryContactDegree = absorber.boundaryContactDegree)
    (contactCompatible :
      (SectionAbsorptionForm.ofHermitianKernel K hdiag hK
        channelSelection.channel absorber absorber_channel_eq
        complexDimension boundaryContactDegree
        boundaryContactDegree_eq_absorber).BoundaryContactCompatible)
    (rankOneExterior :
      RankOneExteriorData
        (SectionAbsorptionForm.ofHermitianKernel K hdiag hK
          channelSelection.channel absorber absorber_channel_eq
          complexDimension boundaryContactDegree
          boundaryContactDegree_eq_absorber)) :
    ExteriorAbsorptionSource P :=
  ofData channelSelection
    (ExteriorAbsorptionData.ofHermitianKernel K hdiag hK
      channelSelection.channel absorber absorber_channel_eq
      complexDimension boundaryContactDegree boundaryContactDegree_eq_absorber
      contactCompatible rankOneExterior)

end ExteriorAbsorptionSource

/-- The paper-level theorem ladder as explicit named data.

The analytic and geometric work is still represented by fields here, but the
top-level selection theorem composes the named FPL theorem outputs directly
rather than hiding steps behind an arbitrary implication.
-/
structure PaperLadder (P : ReproductionProblem) where
  exteriorSource : ExteriorAbsorptionSource P
  globalSource : GlobalPowerLawSource P
  globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P

namespace PaperLadder

variable {P : ReproductionProblem}

/-- The ladder's selected reproduction channel. -/
def channelSelection (L : PaperLadder P) : ChannelSelection P :=
  L.exteriorSource.channelSelection

/-- The ladder's Section 8 exterior-absorption source. -/
def exteriorAbsorption (L : PaperLadder P) : ExteriorAbsorptionData P :=
  L.exteriorSource.exteriorAbsorption

/-- The ladder's global Bergman power-law source. -/
def globalPowerLaw (L : PaperLadder P) :
    GlobalBergmanRigidity.GlobalBergmanPowerLaw P :=
  L.globalSource.globalPowerLaw

end PaperLadder

/-- Canonical constructor for the source-record paper ladder. -/
def paper_ladder_of_sources
    {P : ReproductionProblem}
    (exteriorSource : ExteriorAbsorptionSource P)
    (globalSource : GlobalPowerLawSource P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P) :
    PaperLadder P where
  exteriorSource := exteriorSource
  globalSource := globalSource
  globalTopology := globalTopology

/-- Compatibility constructor for callers that still provide the two sources as
raw channel/exterior data plus a raw global power-law package. -/
def paper_ladder_of_globalPowerLaw
    {P : ReproductionProblem}
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (globalPowerLaw : GlobalBergmanRigidity.GlobalBergmanPowerLaw P) :
    PaperLadder P :=
  paper_ladder_of_sources
    (ExteriorAbsorptionSource.ofData channelSelection exteriorAbsorption)
    (GlobalPowerLawSource.ofGlobalPowerLaw globalPowerLaw)
    globalTopology

/-- Assemble the paper ladder from the Section 8 exterior-absorption
hypothesis package.  The selected channel is extracted from the single-channel
witness already stored in those hypotheses. -/
noncomputable def paper_ladder_of_exterior_absorption_hypotheses
    {P : ReproductionProblem} {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalPowerLaw : GlobalBergmanRigidity.GlobalBergmanPowerLaw P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P) :
    PaperLadder P :=
  paper_ladder_of_sources
    (ExteriorAbsorptionSource.ofExteriorAbsorptionHypotheses hAbs)
    (GlobalPowerLawSource.ofGlobalPowerLaw globalPowerLaw)
    globalTopology

/-- Assemble the paper ladder from the norm-compatible Euclidean closed-form
complex-ball power-law package.  This routes the global power-law field through
the GBR constructor instead of requiring it as a separately assembled input. -/
noncomputable def paper_ladder_of_closedFormEuclideanBall
    {P : ReproductionProblem}
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    PaperLadder P :=
  paper_ladder_of_sources
    (ExteriorAbsorptionSource.ofData channelSelection exteriorAbsorption)
    (GlobalPowerLawSource.ofClosedFormEuclideanBall closedForm)
    globalTopology

/-- Assemble the paper ladder from a Hermitian positive kernel and the
Section 8 exterior-absorption witnesses it induces. -/
noncomputable def paper_ladder_of_hermitianKernelExteriorAbsorption
    {P : ReproductionProblem}
    (K : Upstream.HermitianKernel P.Point)
    (hdiag : K.HasStrictlyPositiveDiagonal)
    (hK : P.Kernel = K)
    (channelSelection : ChannelSelection P)
    (absorber : SectionAbsorber P)
    (absorber_channel_eq : absorber.channel = channelSelection.channel)
    (complexDimension boundaryContactDegree : Nat)
    (boundaryContactDegree_eq_absorber :
      boundaryContactDegree = absorber.boundaryContactDegree)
    (contactCompatible :
      (SectionAbsorptionForm.ofHermitianKernel K hdiag hK
        channelSelection.channel absorber absorber_channel_eq
        complexDimension boundaryContactDegree
        boundaryContactDegree_eq_absorber).BoundaryContactCompatible)
    (rankOneExterior :
      RankOneExteriorData
        (SectionAbsorptionForm.ofHermitianKernel K hdiag hK
          channelSelection.channel absorber absorber_channel_eq
          complexDimension boundaryContactDegree
          boundaryContactDegree_eq_absorber))
    (globalPowerLaw : GlobalBergmanRigidity.GlobalBergmanPowerLaw P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P) :
    PaperLadder P :=
  paper_ladder_of_sources
    (ExteriorAbsorptionSource.ofHermitianKernel K hdiag hK channelSelection
      absorber absorber_channel_eq complexDimension boundaryContactDegree
      boundaryContactDegree_eq_absorber contactCompatible rankOneExterior)
    (GlobalPowerLawSource.ofGlobalPowerLaw globalPowerLaw)
    globalTopology

/-- Assemble the paper ladder from Section 8 exterior-absorption hypotheses and
the norm-compatible Euclidean closed-form complex-ball power-law package. -/
noncomputable def paper_ladder_of_exterior_absorption_closedFormEuclideanBall
    {P : ReproductionProblem} {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    PaperLadder P :=
  paper_ladder_of_exterior_absorption_hypotheses hAbs
    (GlobalBergmanRigidity.GlobalBergmanPowerLaw.ofClosedFormEuclideanBall
      closedForm)
    globalTopology

/-- Structured output of the paper-level theorem ladder.

The final `CH²` normalization is kept together with the intermediate formal
objects that produced it.  In particular, the exact closed-state consequences
remain available after the geometric classification step instead of being erased
by the final projection to `CanonicallyNormalizedCH2`.
-/
structure SelectionFromLadderData (P : ReproductionProblem) where
  unified : UnifiedExactNormalizationData.{u, v} P
  geometry : ReproductionGeometry P
  singleChannel : SingleNormalizationChannel P
  exteriorAbsorptionData : ExteriorAbsorptionData P
  geometry_eq_exteriorAbsorptionData_form :
    geometry = exteriorAbsorptionData.form.geometry
  exteriorAbsorption : SingleChannelExteriorAbsorption
  exteriorAbsorption_eq_data_projection :
    exteriorAbsorption = exteriorAbsorptionData.toSingleChannelExteriorAbsorption
  dimension_eq_two : exteriorAbsorption.complexDimension = 2
  curvature : CurvatureNormalized P
  globalIdentification : GloballyIdentifiedCH2.{u, v} P
  canonical : CanonicallyNormalizedCH2.{u, v} P
  curvature_complexDimension_eq :
    curvature.complexDimension = exteriorAbsorption.complexDimension
  globalIdentification_curvature_eq : globalIdentification.curvature = curvature
  globalIdentification_geometry_eq : globalIdentification.geometry = geometry
  canonical_globalIdentification_eq :
    canonical.globalIdentification = globalIdentification

namespace SelectionFromLadderData

variable {P : ReproductionProblem} (D : SelectionFromLadderData.{u, v} P)

include D

/-- The unified normalization proposition represented by the stored data. -/
theorem unifiedExactNormalization :
    UnifiedExactNormalization.{u, v} P := by
  exact ⟨D.unified⟩

/-- The ladder output preserves the primitive exact fixed-point law. -/
theorem exactFixedPoint : ExactFixedPoint P := by
  exact D.unified.nonProjectiveExact.1

/-- The ladder output still rules out projective scalar closure. -/
theorem not_projectivelyClosed : ¬ ProjectivelyClosed P := by
  exact D.unified.nonProjectiveExact.2

/-- The ladder output excludes residual scalar closure. -/
theorem rejectsResidualScalarClosure : ¬ ResidualScalarClosure P :=
  D.unified.rejectsResidualScalarClosure

/-- The ladder output excludes data-carrying residual scalar closures. -/
theorem rejectsResidualScalarClosureData
    (R : ResidualScalarClosureData P) : False :=
  D.unified.rejectsResidualScalarClosureData R

/-- The ladder output rejects intrinsic-radial divergence, since such a
divergence produces the forbidden residual scalar closure. -/
theorem rejectsIntrinsicRadialDivergence
    {l : Filter ι} (h : IntrinsicRadialDivergence P l) : False :=
  D.rejectsResidualScalarClosureData h.residualScalarClosureData

/-- The ladder output retains the scalar-only boundary obstruction used in the
normalization collapse. -/
theorem scalarOnlyObstruction :
    ScalarOnlyObstruction.{u, v} P :=
  D.unified.scalarOnly

/-- The ladder output says every boundary/contact residue is scalar. -/
theorem boundaryResidue_scalar
    (R : BoundaryScalarObstruction.BoundaryContactResidue.{u, v} P) :
    R.IsScalar :=
  D.scalarOnlyObstruction.boundaryResidue_scalar R

/-- The ladder output rules out non-radial boundary/contact residue witnesses. -/
theorem noNonRadialBoundaryResidue
    (R : BoundaryScalarObstruction.BoundaryContactResidue.{u, v} P) :
    ¬ R.HasNonRadialWitness :=
  D.scalarOnlyObstruction.noNonRadialBoundaryResidue R

omit D

/-- The concrete Section 5 contact residue is scalar. -/
theorem contactResidue_scalar
    {ι : Type w} {l : Filter ι} (C : ContactResidueData P l) :
    C.contactResidue.IsScalar :=
  C.contactResidue_isScalar

/-- The concrete Section 5 contact residue has no non-radial witness. -/
theorem contactResidue_noNonRadialWitness
    {ι : Type w} {l : Filter ι} (C : ContactResidueData P l) :
    ¬ C.contactResidue.HasNonRadialWitness :=
  C.contactResidue_noNonRadialWitness

/-- The Section 5 proof gives standard contact volume for the produced contact
residue. -/
theorem contactResidue_standardContactVolume
    {ι : Type w} {l : Filter ι} (C : ContactResidueData P l) :
    C.contactResidue.HasStandardContactVolume :=
  C.residue_as_boundary_contact_volume

/-- The Section 5 proof gives a nonzero coefficient for the produced contact
residue. -/
theorem contactResidue_coefficient_ne_zero
    {ι : Type w} {l : Filter ι} (C : ContactResidueData P l) :
    C.contactResidue.contactVolume.coefficient ≠ 0 :=
  C.contactResidue_coefficient_ne_zero

include D

/-- The ladder output forces boundary deformation factors to be constant once
boundary factorization data is available. -/
theorem deformationConstant_of_factorization
    (F : BoundaryScalarObstruction.BoundaryFactorizationData.{u, v} P) :
    BoundaryScalarObstruction.BoundaryDeformationFactorConstant.{u, v} P :=
  D.scalarOnlyObstruction.deformationConstant_of_factorization F

/-- The ladder output rejects holomorphic nonconstant boundary deformations
once boundary factorization is available. -/
theorem rejectsHolomorphicNonconstantDeformation
    (F : BoundaryScalarObstruction.BoundaryFactorizationData.{u, v} P)
    (H : BoundaryScalarObstruction.HolomorphicBoundaryDeformation.{u, v} P) :
    False :=
  D.scalarOnlyObstruction.rejectsHolomorphicNonconstantDeformation F H

/-- The ladder output retains the FPL hyperbolic Bergman class assembled from
the companion papers. -/
theorem hyperbolicBergman :
    HyperbolicBergmanClass.{u, v} P :=
  D.globalIdentification.hyperbolicBergman

/-- The ladder output retains the boundary power-law companion output. -/
theorem boundaryPowerLaw :
    BoundaryScalarObstruction.BoundaryBergmanPowerLawClass.{u, v} P :=
  D.hyperbolicBergman.boundaryPowerLaw

/-- The ladder output exposes the selected boundary power-law model. -/
noncomputable def boundaryPowerLawModel :
    BoundaryScalarObstruction.BoundaryBergmanPowerLawModel.{u, v} P :=
  D.hyperbolicBergman.boundaryPowerLawModel

/-- The ladder output exposes the boundary-selected kernel equality. -/
theorem boundaryKernel_eq_powerLaw :
    P.Kernel = D.boundaryPowerLawModel.powerLaw.modelKernel :=
  D.hyperbolicBergman.boundaryKernel_eq_powerLaw

/-- The ladder output retains standard contact-volume normalization of the
selected boundary contact residue. -/
theorem boundaryContactResidue_standard :
    D.boundaryPowerLawModel.standardContactResidue.HasStandardContactVolume :=
  D.hyperbolicBergman.boundaryContactResidue_standard

/-- The ladder output includes boundary deformation constancy from the BSO
companion output. -/
theorem boundaryDeformationConstant :
    BoundaryScalarObstruction.BoundaryDeformationFactorConstant.{u, v} P :=
  D.hyperbolicBergman.boundaryDeformationConstant

/-- The ladder output rejects holomorphic nonconstant boundary deformations. -/
theorem rejectsHolomorphicBoundaryDeformation
    (H : BoundaryScalarObstruction.HolomorphicBoundaryDeformation.{u, v} P) :
    False :=
  D.hyperbolicBergman.rejectsHolomorphicBoundaryDeformation H

/-- The ladder output retains the local scalar-obstruction rigidity companion
output. -/
theorem localScalarRigidity :
    ScalarObstructionRigidity.LocalScalarObstructionRigidity P :=
  D.hyperbolicBergman.localScalarRigidity

/-- The ladder output rejects constant first variation at the first nonzero
mode of a nontrivial perturbation. -/
theorem rejectsConstantFirstVariation
    (perturbation :
      ScalarObstructionRigidity.NontrivialHolomorphicPerturbation P) :
    ¬ ScalarObstructionRigidity.ConstantFirstVariationAtLowestMode perturbation :=
  D.hyperbolicBergman.rejectsConstantFirstVariation perturbation

/-- The Kähler potential retained by the ladder's geometric realization. -/
noncomputable def potential : Upstream.KahlerPotential P.Point :=
  D.geometry.potential

/-- The retained potential agrees with the Bergman-kernel logarithmic
potential supplied by the geometric realization. -/
theorem potential_eq_bergman (z : P.Point) :
    D.potential z =
      (Upstream.KahlerPotential.fromBergmanKernel D.geometry.bergmanKernel) z :=
  D.geometry.potential_eq_bergman_apply z

/-- The retained potential is the logarithmic potential of the reproduction
kernel diagonal. -/
theorem potential_eq_log_kernel_diagonal (z : P.Point) :
    D.potential z = Real.log (Complex.re (P.Kernel z z)) :=
  D.geometry.potential_eq_log_kernel_diagonal z

/-- The maintained kernel component closes exactly back to the original kernel. -/
theorem closure_kernel_component_eq :
    P.Closure P.Kernel = P.Kernel :=
  ExactFixedPoint.closure_kernel_component_eq
    (SelectionFromLadderData.exactFixedPoint D)

/-- The final ladder output retains the selected exact closed-state witness
from unified normalization. -/
noncomputable def exactClosedState : ExactClosedState P :=
  D.unified.exactClosedState

/-- The ladder output retains the primitive state-transform form
`T_K(Σ) = (K, Σ')`. -/
theorem stateClosure_inputState_eq_kernel_closedState :
    ∃ S : ExactClosedState P,
      S.stateClosure S.inputState = (P.Kernel, S.closedState) :=
  ExactFixedPoint.stateClosure_inputState_eq_kernel_closedState
    (SelectionFromLadderData.exactFixedPoint D)

/-- The ladder output keeps the primitive state-transform output and strict
state containment on the same closed-state witness. -/
theorem stateClosure_inputState_eq_kernel_closedState_and_kernelProperSubstate :
    ∃ S : ExactClosedState P,
      S.stateClosure S.inputState = (P.Kernel, S.closedState) ∧
        S.kernelSubstate ⊂ S.closedState :=
  D.unified.nonProjectiveExact.stateClosure_inputState_eq_kernel_closedState_and_kernel_properSubstate

/-- The ladder output retains the full exact-closure pair output `(K, Σ')`. -/
theorem closureOutput_eq_kernel_closedState :
    ∃ S : ExactClosedState P, S.closureOutput = (P.Kernel, S.closedState) :=
  ExactFixedPoint.closure_output_eq_kernel_closedState
    (SelectionFromLadderData.exactFixedPoint D)

/-- The ladder output starts from an input state containing the maintained-kernel
part. -/
theorem kernelMemInputState :
    ∃ S : ExactClosedState P, S.kernelPart ∈ S.inputState :=
  ExactFixedPoint.kernel_mem_inputState
    (SelectionFromLadderData.exactFixedPoint D)

/-- Exact closure keeps the maintained kernel as a proper substate of `Σ'`. -/
theorem kernelProperSubstate :
    ∃ S : ExactClosedState P, S.kernelSubstate ⊂ S.closedState :=
  ExactFixedPoint.kernel_properSubstate
    (SelectionFromLadderData.exactFixedPoint D)

/-- The ladder output keeps the exact pair output and strict state containment
on the same closed-state witness. -/
theorem closureOutput_eq_kernel_closedState_and_kernelProperSubstate :
    ∃ S : ExactClosedState P,
      S.closureOutput = (P.Kernel, S.closedState) ∧
        S.kernelSubstate ⊂ S.closedState :=
  ExactFixedPoint.closure_output_eq_kernel_closedState_and_kernel_properSubstate
    (SelectionFromLadderData.exactFixedPoint D)

/-- The ladder output does not identify the maintained kernel with the whole
closed state. -/
theorem kernelDoesNotExhaustClosedState :
    ∃ S : ExactClosedState P, S.kernelSubstate ≠ S.closedState :=
  ExactFixedPoint.kernel_does_not_exhaust_closedState
    (SelectionFromLadderData.exactFixedPoint D)

/-- The ladder output contains a concrete closed-state witness outside the
maintained-kernel substate. -/
theorem closedStateHasExtraState :
    ∃ S : ExactClosedState P,
      ∃ x : S.State, x ∈ S.closedState ∧ x ∉ S.kernelSubstate :=
  ExactFixedPoint.closedState_has_extra_state
    (SelectionFromLadderData.exactFixedPoint D)

/-- The ladder output keeps the primitive state-transform output and a concrete
extra closed-state witness on the same closed state. -/
theorem stateClosure_inputState_eq_kernel_closedState_and_closedStateHasExtraState :
    ∃ S : ExactClosedState P,
      S.stateClosure S.inputState = (P.Kernel, S.closedState) ∧
        ∃ x : S.State, x ∈ S.closedState ∧ x ∉ S.kernelSubstate :=
  D.unified.nonProjectiveExact.stateClosure_inputState_eq_kernel_closedState_and_closedState_has_extra_state

/-- The ladder output keeps the exact pair output and a concrete extra
closed-state witness on the same closed state. -/
theorem closureOutput_eq_kernel_closedState_and_closedStateHasExtraState :
    ∃ S : ExactClosedState P,
      S.closureOutput = (P.Kernel, S.closedState) ∧
        ∃ x : S.State, x ∈ S.closedState ∧ x ∉ S.kernelSubstate :=
  ExactFixedPoint.closure_output_eq_kernel_closedState_and_closedState_has_extra_state
    (SelectionFromLadderData.exactFixedPoint D)

/-- The selected reproduction channel carried by the unified normalization
inside the final ladder output. -/
noncomputable def selectedChannel : ReproductionChannel P :=
  D.unified.selectedChannel

/-- Every reproduction channel agrees with the ladder-selected channel. -/
theorem allChannels_eq_selected (channel : ReproductionChannel P) :
    channel = D.selectedChannel :=
  D.unified.allChannels_eq_selected channel

/-- The ladder-selected channel closes exactly back to the problem kernel. -/
theorem selectedChannel_exact :
    P.Closure D.selectedChannel.normalizedKernel = P.Kernel :=
  D.unified.selectedChannel_exact

/-- The single-channel proposition stored in the ladder output has the same
selected-channel exactness property. -/
theorem singleChannel_selectedChannel_exact :
    P.Closure D.singleChannel.selectedChannel.normalizedKernel = P.Kernel :=
  D.singleChannel.selectedChannel_exact

/-- Package the final ladder's concrete channel selection and exterior
absorption data with supplied hyperbolic Bergman data, retaining the full
Section 8.6 data-carrying route at the top FPL layer. -/
def singleChannelExteriorAbsorptionData
    (hyperbolicData : HyperbolicBergmanClassData.{u, v} P) :
    SingleChannelExteriorAbsorptionData.{u, v} P :=
  single_channel_exterior_absorption_data D.exteriorAbsorptionData
    D.unified.selection hyperbolicData

/-- The final ladder output retains the original Section 8 exterior absorption
form. -/
def exteriorAbsorptionForm : SectionAbsorptionForm P :=
  D.exteriorAbsorptionData.form

/-- The retained Section 8 exterior absorption form uses the ladder-selected
channel. -/
theorem exteriorAbsorptionFormChannel_eq_selectedChannel :
    D.exteriorAbsorptionForm.channel = D.selectedChannel :=
  D.allChannels_eq_selected D.exteriorAbsorptionForm.channel

/-- The retained Section 8 exterior absorber uses the ladder-selected channel. -/
theorem exteriorAbsorptionAbsorberChannel_eq_selectedChannel :
    D.exteriorAbsorptionForm.absorber.channel = D.selectedChannel :=
  D.exteriorAbsorptionForm.absorberChannel_eq_channel.trans
    D.exteriorAbsorptionFormChannel_eq_selectedChannel

/-- The retained geometry is the geometry carried by the Section 8 exterior
absorption form. -/
theorem geometry_eq_exteriorAbsorptionGeometry :
    D.geometry = D.exteriorAbsorptionForm.geometry :=
  D.geometry_eq_exteriorAbsorptionData_form

/-- The retained Section 8 exterior absorption form carries the ladder's
geometry. -/
theorem exteriorAbsorptionGeometry_eq :
    D.exteriorAbsorptionForm.geometry = D.geometry :=
  D.geometry_eq_exteriorAbsorptionGeometry.symm

/-- The final ladder output records that its projected single-channel exterior
absorption package comes from the full Section 8 exterior absorption data. -/
theorem exteriorAbsorption_eq_dataProjection :
    D.exteriorAbsorption =
      D.exteriorAbsorptionData.toSingleChannelExteriorAbsorption :=
  D.exteriorAbsorption_eq_data_projection

/-- The final ladder output retains the Section 8 contact-degree compatibility
relation. -/
theorem exteriorAbsorptionContactCompatible :
    D.exteriorAbsorptionForm.complexDimension - 1 =
      D.exteriorAbsorptionForm.boundaryContactDegree :=
  D.exteriorAbsorptionData.contactCompatible_holds

/-- The final ladder output retains rank-one exterior nilpotence. -/
theorem exteriorAbsorptionRankOneExteriorNilpotent :
    D.exteriorAbsorptionForm.RankOneExteriorNilpotent :=
  D.exteriorAbsorptionData.rankOneExteriorNilpotent

/-- The final ladder output retains the absorber boundary-contact degree
recorded by the Section 8 exterior form. -/
theorem exteriorAbsorptionBoundaryContactDegree_eq_absorberDegree :
    D.exteriorAbsorptionForm.boundaryContactDegree =
      D.exteriorAbsorptionForm.absorber.boundaryContactDegree :=
  D.exteriorAbsorptionForm.boundaryContactDegree_eq_absorberDegree

/-- The final ladder output identifies the retained form's boundary contact
degree as one. -/
theorem exteriorAbsorptionFormBoundaryContactDegree_eq_one :
    D.exteriorAbsorptionForm.boundaryContactDegree = 1 :=
  D.exteriorAbsorptionData.formBoundaryContactDegree_eq_one

/-- The final ladder output identifies the retained absorber's boundary
contact degree as one. -/
theorem exteriorAbsorptionAbsorberBoundaryContactDegree_eq_one :
    D.exteriorAbsorptionForm.absorber.boundaryContactDegree = 1 :=
  D.exteriorAbsorptionData.absorberBoundaryContactDegree_eq_one

/-- The final ladder output identifies the absorber's exterior rank as one. -/
theorem exteriorAbsorptionAbsorberExteriorRank_eq_one :
    D.exteriorAbsorptionForm.absorber.exteriorRank = 1 :=
  D.exteriorAbsorptionData.absorber_exteriorRank_eq_one

/-- The final ladder output keeps the numerical absorption relation
`n - 1 = 1`. -/
theorem exteriorAbsorptionBoundaryContactDegree_eq_one :
    D.exteriorAbsorptionForm.complexDimension - 1 = 1 :=
  D.exteriorAbsorptionData.boundaryContactDegree_eq_one

/-- The canonical model produced by the ladder has four real dimensions. -/
theorem canonicalRealDimension_eq_four :
    D.canonical.realDimension = 4 :=
  D.canonical.realDimension_eq_four

/-- The stored curvature dimension is the dimension forced by exterior
absorption. -/
theorem curvatureComplexDimension_eq :
    D.curvature.complexDimension = D.exteriorAbsorption.complexDimension :=
  D.curvature_complexDimension_eq

/-- The exterior absorption stage in the ladder forces complex dimension two. -/
theorem exteriorAbsorptionDimension_eq_two :
    D.exteriorAbsorption.complexDimension = 2 :=
  D.dimension_eq_two

/-- The retained full Section 8 exterior absorption data also forces complex
dimension two. -/
theorem exteriorAbsorptionDataDimension_eq_two :
    D.exteriorAbsorptionForm.complexDimension = 2 :=
  D.exteriorAbsorptionData.complexDimension_eq_two

/-- The stored curvature normalization also has complex dimension two. -/
theorem curvatureComplexDimension_eq_two :
    D.curvature.complexDimension = 2 := by
  rw [D.curvatureComplexDimension_eq, D.exteriorAbsorptionDimension_eq_two]

/-- The ladder output fixes the curvature scale. -/
theorem curvatureScale_forced :
    D.curvature.curvatureScale = (2 : ℝ) / 3 :=
  D.curvature.curvatureScale_forced

/-- The ladder output fixes holomorphic sectional curvature `-1`. -/
theorem holomorphicSectionalCurvature_forced :
    D.curvature.holomorphicSectionalCurvature = -1 :=
  D.curvature.holomorphicSectionalCurvature_forced

/-- The ladder output retains the GBR-selected global power-law package. -/
def globalPowerLaw :
    GlobalBergmanRigidity.GlobalBergmanPowerLaw P :=
  D.curvature.globalPowerLaw

/-- The ladder output retains the kernel equality to the GBR global
power-law model. -/
theorem globalKernel_eq_powerLaw :
    P.Kernel = D.globalPowerLaw.powerLaw.modelKernel :=
  D.curvature.kernel_eq_powerLaw

/-- The ladder output retains Hermitian symmetry inherited from the GBR global
power-law package. -/
theorem globalKernel_hermitian (z w : P.Point) :
    P.Kernel w z = star (P.Kernel z w) :=
  D.curvature.kernel_hermitian z w

/-- The stored global identification uses the stored curvature normalization. -/
theorem globalIdentificationCurvature_eq :
    D.globalIdentification.curvature = D.curvature :=
  D.globalIdentification_curvature_eq

/-- The stored global identification uses the geometric realization retained by
the ladder. -/
theorem globalIdentificationGeometry_eq :
    D.globalIdentification.geometry = D.geometry :=
  D.globalIdentification_geometry_eq

/-- The stored canonical normalization is built on the stored global
identification. -/
theorem canonicalGlobalIdentification_eq :
    D.canonical.globalIdentification = D.globalIdentification :=
  D.canonical_globalIdentification_eq

/-- The final canonical model keeps the global power-law kernel equality. -/
theorem canonicalKernel_eq_powerLaw :
    P.Kernel =
      D.canonical.globalIdentification.curvature.globalPowerLaw.powerLaw.modelKernel :=
  D.canonical.kernel_eq_powerLaw

/-- The final canonical model retains the ladder's geometric realization. -/
theorem canonicalGeometry_eq :
    D.canonical.globalIdentification.geometry = D.geometry := by
  rw [D.canonicalGlobalIdentification_eq]
  exact D.globalIdentificationGeometry_eq

/-- The final canonical model retains the boundary power-law companion
output. -/
theorem canonicalBoundaryPowerLaw :
    BoundaryScalarObstruction.BoundaryBergmanPowerLawClass.{u, v} P :=
  GlobalCH2IdentificationData.boundaryPowerLaw D.canonical.globalIdentification

/-- The final canonical model exposes the selected boundary power-law model. -/
noncomputable def canonicalBoundaryPowerLawModel :
    BoundaryScalarObstruction.BoundaryBergmanPowerLawModel.{u, v} P :=
  D.canonical.globalIdentification.boundaryPowerLawModel

/-- The final canonical model exposes the boundary-selected kernel equality. -/
theorem canonicalBoundaryKernel_eq_powerLaw :
    P.Kernel = D.canonicalBoundaryPowerLawModel.powerLaw.modelKernel :=
  GlobalCH2IdentificationData.boundaryKernel_eq_powerLaw
    D.canonical.globalIdentification

/-- The final canonical model retains standard contact-volume normalization of
the selected boundary contact residue. -/
theorem canonicalBoundaryContactResidue_standard :
    D.canonicalBoundaryPowerLawModel.standardContactResidue.HasStandardContactVolume :=
  GlobalCH2IdentificationData.boundaryContactResidue_standard
    D.canonical.globalIdentification

/-- The final canonical model retains boundary deformation constancy from the
BSO companion output. -/
theorem canonicalBoundaryDeformationConstant :
    BoundaryScalarObstruction.BoundaryDeformationFactorConstant.{u, v} P :=
  GlobalCH2IdentificationData.boundaryDeformationConstant
    D.canonical.globalIdentification

/-- The final canonical model rejects holomorphic nonconstant boundary
deformations. -/
theorem canonicalRejectsHolomorphicBoundaryDeformation
    (H : BoundaryScalarObstruction.HolomorphicBoundaryDeformation.{u, v} P) :
    False :=
  GlobalCH2IdentificationData.rejectsHolomorphicBoundaryDeformation
    D.canonical.globalIdentification H

/-- The final canonical model retains the local scalar-obstruction rigidity
companion output. -/
theorem canonicalLocalScalarRigidity :
    ScalarObstructionRigidity.LocalScalarObstructionRigidity P :=
  GlobalCH2IdentificationData.localScalarRigidity
    D.canonical.globalIdentification

/-- The final canonical model rejects constant first variation at the first
nonzero mode of a nontrivial perturbation. -/
theorem canonicalRejectsConstantFirstVariation
    (perturbation :
      ScalarObstructionRigidity.NontrivialHolomorphicPerturbation P) :
    ¬ ScalarObstructionRigidity.ConstantFirstVariationAtLowestMode perturbation :=
  GlobalCH2IdentificationData.rejectsConstantFirstVariation
    D.canonical.globalIdentification perturbation

/-- The final canonical model retains the logarithmic Bergman potential. -/
theorem canonicalPotential_eq_log_kernel_diagonal (z : P.Point) :
    D.canonical.potential z = Real.log (Complex.re (P.Kernel z z)) := by
  exact D.canonical.potential_eq_log_kernel_diagonal z

/-- The global identification retained by the ladder is complete. -/
theorem complete :
    D.globalIdentification.globalTopology.complete :=
  D.globalIdentification.complete

/-- The global identification retained by the ladder exposes the concrete
complete global model supplied by GBR. -/
def completeModel :
    GlobalBergmanRigidity.CompleteGlobalModel P :=
  D.globalIdentification.completeModel

/-- The global identification retained by the ladder is complete as a
mathlib-class witness. -/
theorem completeSpace :
    @CompleteSpace P.Point
      D.globalIdentification.globalTopology.completeModel.pointUniformity :=
  D.globalIdentification.completeSpace

/-- The retained concrete complete model carries the mathlib completeness
witness. -/
theorem completeModel_completeSpace :
    @CompleteSpace P.Point D.completeModel.pointUniformity :=
  D.globalIdentification.completeModel_completeSpace

/-- The global identification retained by the ladder is simply connected. -/
theorem simplyConnected :
    D.globalIdentification.globalTopology.simplyConnected :=
  D.globalIdentification.simplyConnected

/-- The global identification retained by the ladder exposes the concrete
simply connected global model supplied by GBR. -/
def simplyConnectedModel :
    GlobalBergmanRigidity.SimplyConnectedGlobalModel P :=
  D.globalIdentification.simplyConnectedModel

/-- The global identification retained by the ladder is simply connected as a
mathlib-class witness. -/
theorem simplyConnectedSpace :
    @SimplyConnectedSpace P.Point
      D.globalIdentification.globalTopology.simplyConnectedModel.pointTopology :=
  D.globalIdentification.simplyConnectedSpace

/-- The retained concrete simply connected model carries the mathlib
simple-connectedness witness. -/
theorem simplyConnectedModel_simplyConnectedSpace :
    @SimplyConnectedSpace P.Point D.simplyConnectedModel.pointTopology :=
  D.globalIdentification.simplyConnectedModel_simplyConnectedSpace

/-- The normalized global domain retained by the ladder is the Euclidean unit
ball. -/
theorem normalizedDomainIsBall :
    D.globalIdentification.globalTopology.normalizedDomainIsBall :=
  D.globalIdentification.normalizedDomainIsBall

/-- The global identification retained by the ladder exposes the concrete
normalized Euclidean-ball model supplied by GBR. -/
def normalizedBallModel :
    GlobalBergmanRigidity.NormalizedBallModel P :=
  D.globalIdentification.normalizedBallModel

/-- The normalized Euclidean-ball coordinate map retained by the ladder. -/
noncomputable def normalizedBallMap :
    P.Point -> Upstream.ComplexEuclideanOpenUnitBall 2 :=
  D.globalIdentification.normalizedBallMap

/-- The normalized Euclidean-ball homeomorphism retained by the ladder. -/
noncomputable def normalizedBallHomeomorph :
    @Homeomorph P.Point (Upstream.ComplexEuclideanOpenUnitBall 2)
      D.globalIdentification.globalTopology.normalizedBallModel.pointTopology
      inferInstance :=
  D.globalIdentification.normalizedBallHomeomorph

/-- The normalized-ball homeomorphism has the retained normalized coordinate
map as its forward function. -/
theorem normalizedBallHomeomorph_toFun :
    (D.normalizedBallHomeomorph :
      P.Point -> Upstream.ComplexEuclideanOpenUnitBall 2) =
      D.normalizedBallMap :=
  rfl

/-- The inverse normalized Euclidean-ball coordinate map retained by the
ladder. -/
noncomputable def normalizedBallInverse :
    Upstream.ComplexEuclideanOpenUnitBall 2 -> P.Point :=
  GlobalCH2IdentificationData.normalizedBallInverse D.globalIdentification

/-- The retained normalized ball coordinate map has its recorded left inverse. -/
theorem normalizedBall_left_inv :
    Function.LeftInverse D.normalizedBallInverse D.normalizedBallMap :=
  D.globalIdentification.normalizedBall_left_inv

/-- The retained normalized ball coordinate map has its recorded right inverse. -/
theorem normalizedBall_right_inv :
    Function.RightInverse D.normalizedBallInverse D.normalizedBallMap :=
  D.globalIdentification.normalizedBall_right_inv

/-- The retained normalized ball coordinate map is bijective. -/
theorem normalizedBallMap_bijective :
    Function.Bijective D.normalizedBallMap :=
  D.globalIdentification.normalizedBallMap_bijective

/-- The retained normalized ball coordinate map is continuous. -/
theorem normalizedBallMap_continuous :
    @Continuous P.Point (Upstream.ComplexEuclideanOpenUnitBall 2)
      D.globalIdentification.globalTopology.normalizedBallModel.pointTopology
      inferInstance D.normalizedBallMap :=
  D.globalIdentification.normalizedBallMap_continuous

/-- The retained inverse normalized ball coordinate map is continuous. -/
theorem normalizedBallInverse_continuous :
    @Continuous (Upstream.ComplexEuclideanOpenUnitBall 2) P.Point
      inferInstance
      D.globalIdentification.globalTopology.normalizedBallModel.pointTopology
      D.normalizedBallInverse :=
  D.globalIdentification.normalizedBallInverse_continuous

end SelectionFromLadderData

/-- The current top-level selection theorem.

This is now a genuine composition proof: every nontrivial paper step is an
explicit field of `PaperLadder`, and the dimension-forcing arithmetic theorem is
used in the middle of the chain.
-/
noncomputable def selection_from_ladder_data_core
    (L : PaperLadder P)
    (hUnifiedData : UnifiedExactNormalizationData.{u, v} P)
    (hHyperbolic : HyperbolicBergmanClass.{u, v} P) :
    SelectionFromLadderData.{u, v} P := by
  let hSingle := reproduction_channel_uniqueness hUnifiedData.channelUnique
  let hAbs := L.exteriorAbsorption.toSingleChannelExteriorAbsorption
  let hDim2 := hAbs.complexDimension_eq_two
  let hCurv := curvature_normalization_of_global_powerLaw
    L.globalPowerLaw hAbs.complexDimension hDim2
  let hGlobal := global_ch2_identification.{u, v} hCurv hHyperbolic
    L.globalTopology L.exteriorAbsorption.form.geometry
  exact
    { unified := hUnifiedData
      geometry := L.exteriorAbsorption.form.geometry
      singleChannel := hSingle
      exteriorAbsorptionData := L.exteriorAbsorption
      geometry_eq_exteriorAbsorptionData_form := rfl
      exteriorAbsorption := hAbs
      exteriorAbsorption_eq_data_projection := rfl
      dimension_eq_two := hDim2
      curvature := hCurv
      globalIdentification := hGlobal
      canonical := canonical_ch2_normalization hGlobal
      curvature_complexDimension_eq := rfl
      globalIdentification_curvature_eq := rfl
      globalIdentification_geometry_eq := rfl
      canonical_globalIdentification_eq := rfl }

/-- The current top-level selection theorem.

This is now a genuine composition proof: every nontrivial paper step is an
explicit field of `PaperLadder`, and the dimension-forcing arithmetic theorem is
used in the middle of the chain.
-/
noncomputable def selection_from_ladder_data
    (L : PaperLadder P) (h : SelectionHypotheses.{u, v} P) :
    SelectionFromLadderData.{u, v} P :=
  selection_from_ladder_data_core L
    (unified_exact_normalization_data h.nonProjectiveExact h.scalarOnly
      L.channelSelection)
    h.hyperbolicBergman

/-- The paper-facing final theorem, projected from the structured ladder output. -/
noncomputable def selection_from_ladder
    (L : PaperLadder P) (h : SelectionHypotheses.{u, v} P) :
    CanonicallyNormalizedCH2 P :=
  (selection_from_ladder_data L h).canonical

/-- Library-style final selection from the two reusable source records. -/
noncomputable def selection_from_sources_data
    (exteriorSource : ExteriorAbsorptionSource P)
    (globalSource : GlobalPowerLawSource P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (h : SelectionHypotheses.{u, v} P) :
    SelectionFromLadderData.{u, v} P :=
  selection_from_ladder_data
    (paper_ladder_of_sources exteriorSource globalSource globalTopology) h

/-- Paper-facing canonical normalization from reusable source records. -/
noncomputable def selection_from_sources
    (exteriorSource : ExteriorAbsorptionSource P)
    (globalSource : GlobalPowerLawSource P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (h : SelectionHypotheses.{u, v} P) :
    CanonicallyNormalizedCH2 P :=
  (selection_from_sources_data exteriorSource globalSource globalTopology h).canonical

/-- The structured final-selection output keeps the global power-law package
stored in the theorem ladder. -/
theorem selection_from_ladder_data_globalPowerLaw
    (L : PaperLadder P) (h : SelectionHypotheses.{u, v} P) :
    (selection_from_ladder_data L h).globalPowerLaw = L.globalPowerLaw :=
  rfl

/-- Data-preserving final-selection route from concrete selection-hypothesis
data. -/
noncomputable def selection_from_ladder_data_of_hypothesesData
    (L : PaperLadder P) (h : SelectionHypothesesData.{u, v} P) :
    SelectionFromLadderData.{u, v} P :=
  selection_from_ladder_data_core L
    (h.toUnifiedExactNormalizationData L.channelSelection)
    h.hyperbolicData.toHyperbolicBergmanClass

/-- The data-preserving final-selection route builds unified normalization
directly from concrete selection-hypothesis data and the ladder channel. -/
theorem selection_from_ladder_data_of_hypothesesData_unified
    (L : PaperLadder P) (h : SelectionHypothesesData.{u, v} P) :
    (selection_from_ladder_data_of_hypothesesData L h).unified =
      h.toUnifiedExactNormalizationData L.channelSelection :=
  rfl

/-- The data-preserving final-selection output keeps the global power-law
package stored in the theorem ladder. -/
theorem selection_from_ladder_data_of_hypothesesData_globalPowerLaw
    (L : PaperLadder P) (h : SelectionHypothesesData.{u, v} P) :
    (selection_from_ladder_data_of_hypothesesData L h).globalPowerLaw =
      L.globalPowerLaw :=
  rfl

/-- The data-preserving final-selection route retains the hyperbolic Bergman
data stored in the concrete selection-hypothesis package. -/
theorem selection_from_ladder_data_of_hypothesesData_section8_hyperbolicBergman
    (L : PaperLadder P) (h : SelectionHypothesesData.{u, v} P) :
    ((selection_from_ladder_data_of_hypothesesData L h).singleChannelExteriorAbsorptionData
      h.hyperbolicData).hyperbolicBergman =
      h.hyperbolicData :=
  rfl

/-- Paper-facing canonical `CH²` normalization from concrete
selection-hypothesis data. -/
noncomputable def selection_from_ladder_of_hypothesesData
    (L : PaperLadder P) (h : SelectionHypothesesData.{u, v} P) :
    CanonicallyNormalizedCH2 P :=
  (selection_from_ladder_data_of_hypothesesData L h).canonical

/-- Library-style final selection from reusable source records and concrete
selection-hypothesis data. -/
noncomputable def selection_from_sources_data_of_hypothesesData
    (exteriorSource : ExteriorAbsorptionSource P)
    (globalSource : GlobalPowerLawSource P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (h : SelectionHypothesesData.{u, v} P) :
    SelectionFromLadderData.{u, v} P :=
  selection_from_ladder_data_of_hypothesesData
    (paper_ladder_of_sources exteriorSource globalSource globalTopology) h

/-- Paper-facing canonical normalization from reusable source records and
concrete selection-hypothesis data. -/
noncomputable def selection_from_sources_of_hypothesesData
    (exteriorSource : ExteriorAbsorptionSource P)
    (globalSource : GlobalPowerLawSource P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (h : SelectionHypothesesData.{u, v} P) :
    CanonicallyNormalizedCH2 P :=
  (selection_from_sources_data_of_hypothesesData exteriorSource globalSource
    globalTopology h).canonical

/-- Hermitian-kernel Section 8 route to the structured final selection data. -/
noncomputable def selection_from_hermitianKernelExteriorAbsorption_data
    (K : Upstream.HermitianKernel P.Point)
    (hdiag : K.HasStrictlyPositiveDiagonal)
    (hK : P.Kernel = K)
    (channelSelection : ChannelSelection P)
    (absorber : SectionAbsorber P)
    (absorber_channel_eq : absorber.channel = channelSelection.channel)
    (complexDimension boundaryContactDegree : Nat)
    (boundaryContactDegree_eq_absorber :
      boundaryContactDegree = absorber.boundaryContactDegree)
    (contactCompatible :
      (SectionAbsorptionForm.ofHermitianKernel K hdiag hK
        channelSelection.channel absorber absorber_channel_eq
        complexDimension boundaryContactDegree
        boundaryContactDegree_eq_absorber).BoundaryContactCompatible)
    (rankOneExterior :
      RankOneExteriorData
        (SectionAbsorptionForm.ofHermitianKernel K hdiag hK
          channelSelection.channel absorber absorber_channel_eq
          complexDimension boundaryContactDegree
          boundaryContactDegree_eq_absorber))
    (globalPowerLaw : GlobalBergmanRigidity.GlobalBergmanPowerLaw P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (h : SelectionHypotheses.{u, v} P) :
    SelectionFromLadderData.{u, v} P :=
  selection_from_sources_data
    (ExteriorAbsorptionSource.ofHermitianKernel K hdiag hK channelSelection
      absorber absorber_channel_eq complexDimension boundaryContactDegree
      boundaryContactDegree_eq_absorber contactCompatible rankOneExterior)
    (GlobalPowerLawSource.ofGlobalPowerLaw globalPowerLaw)
    globalTopology h

/-- Hermitian-kernel Section 8 route to the paper-facing canonical `CH²`
normalization. -/
noncomputable def selection_from_hermitianKernelExteriorAbsorption
    (K : Upstream.HermitianKernel P.Point)
    (hdiag : K.HasStrictlyPositiveDiagonal)
    (hK : P.Kernel = K)
    (channelSelection : ChannelSelection P)
    (absorber : SectionAbsorber P)
    (absorber_channel_eq : absorber.channel = channelSelection.channel)
    (complexDimension boundaryContactDegree : Nat)
    (boundaryContactDegree_eq_absorber :
      boundaryContactDegree = absorber.boundaryContactDegree)
    (contactCompatible :
      (SectionAbsorptionForm.ofHermitianKernel K hdiag hK
        channelSelection.channel absorber absorber_channel_eq
        complexDimension boundaryContactDegree
        boundaryContactDegree_eq_absorber).BoundaryContactCompatible)
    (rankOneExterior :
      RankOneExteriorData
        (SectionAbsorptionForm.ofHermitianKernel K hdiag hK
          channelSelection.channel absorber absorber_channel_eq
          complexDimension boundaryContactDegree
          boundaryContactDegree_eq_absorber))
    (globalPowerLaw : GlobalBergmanRigidity.GlobalBergmanPowerLaw P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (h : SelectionHypotheses.{u, v} P) :
    CanonicallyNormalizedCH2 P :=
  (selection_from_hermitianKernelExteriorAbsorption_data K hdiag hK
    channelSelection absorber absorber_channel_eq complexDimension
    boundaryContactDegree boundaryContactDegree_eq_absorber contactCompatible
    rankOneExterior globalPowerLaw globalTopology h).canonical

/-- The Hermitian-kernel final-selection route retains the log-diagonal
potential formula through the Section 8 geometry. -/
theorem selection_from_hermitianKernelExteriorAbsorption_potential_eq_log_kernel_diagonal
    (K : Upstream.HermitianKernel P.Point)
    (hdiag : K.HasStrictlyPositiveDiagonal)
    (hK : P.Kernel = K)
    (channelSelection : ChannelSelection P)
    (absorber : SectionAbsorber P)
    (absorber_channel_eq : absorber.channel = channelSelection.channel)
    (complexDimension boundaryContactDegree : Nat)
    (boundaryContactDegree_eq_absorber :
      boundaryContactDegree = absorber.boundaryContactDegree)
    (contactCompatible :
      (SectionAbsorptionForm.ofHermitianKernel K hdiag hK
        channelSelection.channel absorber absorber_channel_eq
        complexDimension boundaryContactDegree
        boundaryContactDegree_eq_absorber).BoundaryContactCompatible)
    (rankOneExterior :
      RankOneExteriorData
        (SectionAbsorptionForm.ofHermitianKernel K hdiag hK
          channelSelection.channel absorber absorber_channel_eq
          complexDimension boundaryContactDegree
          boundaryContactDegree_eq_absorber))
    (globalPowerLaw : GlobalBergmanRigidity.GlobalBergmanPowerLaw P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (h : SelectionHypotheses.{u, v} P) (z : P.Point) :
    (selection_from_hermitianKernelExteriorAbsorption_data K hdiag hK
      channelSelection absorber absorber_channel_eq complexDimension
      boundaryContactDegree boundaryContactDegree_eq_absorber
      contactCompatible rankOneExterior globalPowerLaw globalTopology h).geometry.potential z =
      Real.log (Complex.re (P.Kernel z z)) := by
  simpa [selection_from_hermitianKernelExteriorAbsorption_data,
    selection_from_ladder_data,
    paper_ladder_of_hermitianKernelExteriorAbsorption] using
    ExteriorAbsorptionData.ofHermitianKernel_potential_eq_log_kernel_diagonal
      K hdiag hK channelSelection.channel absorber absorber_channel_eq
      complexDimension boundaryContactDegree boundaryContactDegree_eq_absorber
      contactCompatible rankOneExterior z

end NoFreeParameters
end Drk
