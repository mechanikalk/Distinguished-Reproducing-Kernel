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
objects that produced it.  The ladder stores the reusable inputs directly,
while derived geometric stages are exposed as computed projections instead of
stored again with definitional equality witnesses.
-/
structure SelectionFromLadderData (P : ReproductionProblem) : Type _ where
  unified : UnifiedExactNormalizationData.{u, v} P
  ladder : PaperLadder P
  hyperbolicData : HyperbolicBergmanClassData.{u, v} P
  canonical : CanonicalCH2NormalizationData.{u, v} P

namespace SelectionFromLadderData

variable {P : ReproductionProblem} (D : SelectionFromLadderData P)

include D

/-- The ladder output rejects intrinsic-radial divergence, since such a
divergence produces the forbidden residual scalar closure. -/
theorem rejectsIntrinsicRadialDivergence
    {l : Filter ι} (h : IntrinsicRadialDivergence P l) : False :=
  h.contradictsNonProjectiveExact D.unified.nonProjectiveExact

/-- The maintained kernel component closes exactly back to the original kernel. -/
theorem closure_kernel_component_eq :
    P.Closure P.Kernel = P.Kernel :=
  ExactFixedPoint.closure_kernel_component_eq
    D.unified.nonProjectiveExact.exactFixedPoint

end SelectionFromLadderData

/-- The current top-level selection theorem.

This is now a genuine composition proof: every nontrivial paper step is an
explicit field of `PaperLadder`, and the dimension-forcing arithmetic theorem is
used in the middle of the chain.
-/
noncomputable def selection_from_ladder_data_core
    (L : PaperLadder P)
    (hUnifiedData : UnifiedExactNormalizationData.{u, v} P)
    (hHyperbolic : HyperbolicBergmanClassData.{u, v} P) :
    SelectionFromLadderData P := by
  let hAbs := L.exteriorAbsorption.toSingleChannelExteriorAbsorption
  let hDim2 := hAbs.complexDimension_eq_two
  let hCurv := curvature_normalization_of_global_powerLaw
    L.globalPowerLaw hAbs.complexDimension hDim2
  let hGlobal := global_ch2_identification hCurv hHyperbolic
    L.globalTopology L.exteriorAbsorption.form.geometry
  exact
    { unified := hUnifiedData
      ladder := L
      hyperbolicData := hHyperbolic
      canonical := canonical_ch2_normalization hGlobal }

/-- Data-preserving final-selection route from concrete selection-hypothesis
data. -/
noncomputable def selection_from_ladder_data_of_hypothesesData
    (L : PaperLadder P) (h : SelectionHypothesesData.{u, v} P) :
    SelectionFromLadderData P :=
  selection_from_ladder_data_core L
    (h.toUnifiedExactNormalizationData L.channelSelection)
    h.hyperbolicData

end NoFreeParameters
end Drk
