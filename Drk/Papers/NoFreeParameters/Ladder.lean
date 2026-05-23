import Drk.Papers.NoFreeParameters.Channels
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
  let form :=
    SectionAbsorptionForm.ofHermitianKernel K hdiag hK
      channelSelection.channel absorber absorber_channel_eq
      complexDimension boundaryContactDegree boundaryContactDegree_eq_absorber
  ofData channelSelection
    (ExteriorAbsorptionData.ofSectionAbsorptionForm form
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

/-- The ladder output rejects intrinsic-radial divergence, since such a
divergence produces the forbidden residual scalar closure. -/
theorem rejectsIntrinsicRadialDivergence
    {l : Filter ι} (h : IntrinsicRadialDivergence P l) : False :=
  D.unified.rejectsResidualScalarClosureData h.residualScalarClosureData

/-- The maintained kernel component closes exactly back to the original kernel. -/
theorem closure_kernel_component_eq :
    P.Closure P.Kernel = P.Kernel :=
  ExactFixedPoint.closure_kernel_component_eq
    D.unified.nonProjectiveExact.exactFixedPoint

/-- The final ladder output retains the selected exact closed-state witness
from unified normalization. -/
noncomputable def exactClosedState : ExactClosedState P :=
  D.unified.exactClosedState

/-- The canonical model produced by the ladder has four real dimensions. -/
theorem canonicalRealDimension_eq_four :
    D.canonical.realDimension = 4 :=
  D.canonical.realDimension_eq_four

/-- The exterior absorption stage in the ladder forces complex dimension two. -/
theorem exteriorAbsorptionDimension_eq_two :
    D.exteriorAbsorption.complexDimension = 2 :=
  D.dimension_eq_two

/-- The retained full Section 8 exterior absorption data also forces complex
dimension two. -/
theorem exteriorAbsorptionDataDimension_eq_two :
    D.exteriorAbsorptionData.form.complexDimension = 2 :=
  D.exteriorAbsorptionData.complexDimension_eq_two

/-- The stored curvature normalization also has complex dimension two. -/
theorem curvatureComplexDimension_eq_two :
    D.curvature.complexDimension = 2 := by
  rw [D.curvature_complexDimension_eq, D.dimension_eq_two]

/-- The ladder output fixes the curvature scale. -/
theorem curvatureScale_forced :
    D.curvature.curvatureScale = (2 : ℝ) / 3 :=
  D.curvature.curvatureScale_forced

/-- The ladder output fixes holomorphic sectional curvature `-1`. -/
theorem holomorphicSectionalCurvature_forced :
    D.curvature.holomorphicSectionalCurvature = -1 :=
  D.curvature.holomorphicSectionalCurvature_forced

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
  let hSingle := reproduction_channel_uniqueness
    hUnifiedData.selection.toReproductionChannelUnique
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

/-- Data-preserving final-selection route from concrete selection-hypothesis
data. -/
noncomputable def selection_from_ladder_data_of_hypothesesData
    (L : PaperLadder P) (h : SelectionHypothesesData.{u, v} P) :
    SelectionFromLadderData.{u, v} P :=
  selection_from_ladder_data_core L
    (h.toUnifiedExactNormalizationData L.channelSelection)
    h.hyperbolicData.toHyperbolicBergmanClass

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

end NoFreeParameters
end Drk
