import Drk.Papers.NoFreeParameters.Channels
import Drk.Papers.NoFreeParameters.Normalization

/-!
# No Free Parameters: Theorem Ladder

This file records the first formal version of the proof dependency ladder. At
this stage, the heavy analytic inputs are explicit hypotheses rather than hidden
informal assumptions.
-/

namespace Drk
namespace NoFreeParameters

universe u v

variable {P : ReproductionProblem}

theorem exact_of_nonProjectiveExact
    (h : NonProjectiveExact P) : ExactFixedPoint P :=
  h.exactFixedPoint

theorem not_projectivelyClosed_of_nonProjectiveExact
    (h : NonProjectiveExact P) : ¬ ProjectivelyClosed P :=
  h.not_projectivelyClosed

/-- The paper-level theorem ladder as explicit named data.

The analytic and geometric work is still represented by fields here, but the
top-level selection theorem composes the named FPL theorem outputs directly
rather than hiding steps behind an arbitrary implication.
-/
structure PaperLadder (P : ReproductionProblem) where
  channelSelection : ChannelSelection P
  exteriorAbsorption : ExteriorAbsorptionData P
  globalPowerLaw : GlobalBergmanRigidity.GlobalBergmanPowerLaw P
  globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P

/-- Structured output of the paper-level theorem ladder.

The final `CH²` normalization is kept together with the intermediate formal
objects that produced it.  In particular, the exact closed-state consequences
remain available after the geometric classification step instead of being erased
by the final projection to `CanonicallyNormalizedCH2`.
-/
structure SelectionFromLadderData (P : ReproductionProblem) where
  unified : UnifiedExactNormalizationData.{u, v} P
  singleChannel : SingleNormalizationChannel P
  exteriorAbsorption : SingleChannelExteriorAbsorption
  dimension_eq_two : exteriorAbsorption.complexDimension = 2
  curvature : CurvatureNormalized P
  globalIdentification : GloballyIdentifiedCH2.{u, v} P
  canonical : CanonicallyNormalizedCH2.{u, v} P
  curvature_complexDimension_eq :
    curvature.complexDimension = exteriorAbsorption.complexDimension
  globalIdentification_curvature_eq : globalIdentification.curvature = curvature
  canonical_globalIdentification_eq :
    canonical.globalIdentification = globalIdentification

namespace SelectionFromLadderData

variable {P : ReproductionProblem} (D : SelectionFromLadderData.{u, v} P)

include D

/-- The unified normalization proposition represented by the stored data. -/
theorem unifiedExactNormalization :
    UnifiedExactNormalization.{u, v} P := by
  rcases D with ⟨unified, _singleChannel, _exteriorAbsorption, _dimension_eq_two,
    _curvature, _globalIdentification, _canonical, _curvature_complexDimension_eq,
    _globalIdentification_curvature_eq, _canonical_globalIdentification_eq⟩
  exact ⟨unified⟩

/-- The ladder output preserves the primitive exact fixed-point law. -/
theorem exactFixedPoint : ExactFixedPoint P := by
  rcases D with ⟨unified, _singleChannel, _exteriorAbsorption, _dimension_eq_two,
    _curvature, _globalIdentification, _canonical, _curvature_complexDimension_eq,
    _globalIdentification_curvature_eq, _canonical_globalIdentification_eq⟩
  exact unified.nonProjectiveExact.1

/-- The ladder output still rules out projective scalar closure. -/
theorem not_projectivelyClosed : ¬ ProjectivelyClosed P := by
  rcases D with ⟨unified, _singleChannel, _exteriorAbsorption, _dimension_eq_two,
    _curvature, _globalIdentification, _canonical, _curvature_complexDimension_eq,
    _globalIdentification_curvature_eq, _canonical_globalIdentification_eq⟩
  exact unified.nonProjectiveExact.2

/-- The ladder output excludes residual scalar closure. -/
theorem rejectsResidualScalarClosure : ¬ ResidualScalarClosure P :=
  D.unified.rejectsResidualScalarClosure

/-- The ladder output excludes data-carrying residual scalar closures. -/
theorem rejectsResidualScalarClosureData
    (R : ResidualScalarClosureData P) : False :=
  D.unified.rejectsResidualScalarClosureData R

/-- The maintained kernel component closes exactly back to the original kernel. -/
theorem closure_kernel_component_eq :
    P.Closure P.Kernel = P.Kernel :=
  ExactFixedPoint.closure_kernel_component_eq
    (SelectionFromLadderData.exactFixedPoint D)

/-- The ladder output retains the primitive state-transform form
`T_K(Σ) = (K, Σ')`. -/
theorem stateClosure_inputState_eq_kernel_closedState :
    ∃ S : ExactClosedState P,
      S.stateClosure S.inputState = (P.Kernel, S.closedState) :=
  ExactFixedPoint.stateClosure_inputState_eq_kernel_closedState
    (SelectionFromLadderData.exactFixedPoint D)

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

/-- The stored global identification uses the stored curvature normalization. -/
theorem globalIdentificationCurvature_eq :
    D.globalIdentification.curvature = D.curvature :=
  D.globalIdentification_curvature_eq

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

/-- The global identification retained by the ladder is complete. -/
theorem completeSpace :
    @CompleteSpace P.Point
      D.globalIdentification.globalTopology.completeModel.pointUniformity :=
  D.globalIdentification.completeSpace

/-- The global identification retained by the ladder is simply connected. -/
theorem simplyConnectedSpace :
    @SimplyConnectedSpace P.Point
      D.globalIdentification.globalTopology.simplyConnectedModel.pointTopology :=
  D.globalIdentification.simplyConnectedSpace

/-- The normalized Euclidean-ball coordinate map retained by the ladder. -/
noncomputable def normalizedBallMap :
    P.Point -> Upstream.ComplexEuclideanOpenUnitBall 2 :=
  D.globalIdentification.normalizedBallMap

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
noncomputable def selection_from_ladder_data
    (L : PaperLadder P) (h : SelectionHypotheses.{u, v} P) :
    SelectionFromLadderData.{u, v} P := by
  let hUnifiedData : UnifiedExactNormalizationData.{u, v} P :=
    unified_exact_normalization_data h.nonProjectiveExact h.scalarOnly
      L.channelSelection
  let hSingle := reproduction_channel_uniqueness hUnifiedData.channelUnique
  let hAbs := single_channel_exterior_absorption_from_data.{u, v}
    L.exteriorAbsorption hSingle h.hyperbolicBergman
  let hDim2 := hAbs.complexDimension_eq_two
  let hCurv := curvature_normalization_of_global_powerLaw
    L.globalPowerLaw hAbs.complexDimension hDim2
  let hGlobal := global_ch2_identification.{u, v} hCurv h.hyperbolicBergman
    L.globalTopology
  exact
    { unified := hUnifiedData
      singleChannel := hSingle
      exteriorAbsorption := hAbs
      dimension_eq_two := hDim2
      curvature := hCurv
      globalIdentification := hGlobal
      canonical := canonical_ch2_normalization hGlobal
      curvature_complexDimension_eq := rfl
      globalIdentification_curvature_eq := rfl
      canonical_globalIdentification_eq := rfl }

/-- The paper-facing final theorem, projected from the structured ladder output. -/
noncomputable def selection_from_ladder
    (L : PaperLadder P) (h : SelectionHypotheses.{u, v} P) :
    CanonicallyNormalizedCH2 P :=
  (selection_from_ladder_data L h).canonical

end NoFreeParameters
end Drk
