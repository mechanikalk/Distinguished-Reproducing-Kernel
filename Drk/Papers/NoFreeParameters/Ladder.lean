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

variable {P : ReproductionProblem.{u}}
variable {ι : Type w}

/-- The paper-level theorem ladder as explicit named data.

The analytic and geometric work is still represented by fields here, but the
top-level selection theorem composes the named FPL theorem outputs directly
rather than hiding steps behind an arbitrary implication.
-/
structure PaperLadder (P : ReproductionProblem.{u}) where
  channelSelection : ChannelSelection P
  rankOneGeometry : ClosureRankOneGeometryData.{u, v} P
  exteriorAbsorption : ExteriorAbsorptionData P
  globalPowerLaw : GlobalBergmanRigidity.GlobalBergmanPowerLaw P
  globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P

/-- Structured output of the paper-level theorem ladder.

The final `CH²` normalization is kept together with the intermediate formal
objects that produced it.  The ladder stores the reusable inputs directly,
while derived geometric stages are exposed as computed projections instead of
stored again with definitional equality witnesses.
-/
structure SelectionFromLadderData (P : ReproductionProblem.{u}) : Type _ where
  unified : UnifiedExactNormalizationData.{u, v} P
  ladder : PaperLadder.{u, v} P
  hyperbolicData : HyperbolicBergmanClassData.{u, v} P
  canonical : CanonicalCH2NormalizationData.{u, v} P

namespace SelectionFromLadderData

variable {P : ReproductionProblem.{u}} (D : SelectionFromLadderData.{u, v} P)

include D

/-- The final ladder carries the rank-one geometry theorem forced by closure,
so constant-curvature geometry is not an independent final-selection axiom. -/
theorem rankOneRealization :
    D.ladder.rankOneGeometry.bridge.IsRankOneRealization :=
  RankOneResidueBridgeData.rankOne_of_closureResidueScalarity
    D.ladder.rankOneGeometry.bridge
    D.ladder.rankOneGeometry.scalarity

/-- The final ladder carries the constant holomorphic sectional curvature
consequence of the forced rank-one bounded-symmetric branch. -/
theorem constantHolomorphicSectionalCurvature :
    D.ladder.rankOneGeometry.bridge.ConstantHolomorphicSectionalCurvature :=
  RankOneResidueBridgeData.constantHolomorphicSectionalCurvature_of_closureResidueScalarity
    D.ladder.rankOneGeometry.bridge
    D.ladder.rankOneGeometry.scalarity

/-- The final ladder carries the complex-ball realization of the forced
rank-one bounded-symmetric branch. -/
theorem ballRealization :
    D.ladder.rankOneGeometry.bridge.BallRealization :=
  RankOneResidueBridgeData.ballRealization_of_closureResidueScalarity
    D.ladder.rankOneGeometry.bridge
    D.ladder.rankOneGeometry.scalarity

/-- The final ladder carries the A2 bridge: exact closure exhausts the whole
admissible boundary response space by the selected rank-one absorber. -/
theorem boundaryResponse_exhausted :
    D.ladder.exteriorAbsorption.boundaryResponseExhaustion.boundaryResponseDimension =
      D.ladder.exteriorAbsorption.rankOneExterior.exteriorRank :=
  D.ladder.exteriorAbsorption.boundaryResponse_exhausted

/-- The final ladder carries the resulting complex dimension-two conclusion. -/
theorem selectedComplexDimension_eq_two :
    D.ladder.exteriorAbsorption.form.complexDimension = 2 :=
  D.ladder.exteriorAbsorption.complexDimension_eq_two

/-- The ladder output rejects intrinsic-radial divergence, since such a
divergence produces the forbidden residual scalar closure. -/
theorem rejectsIntrinsicRadialDivergence
    {l : Filter ι} (h : IntrinsicRadialDivergence P l) : False :=
  h.contradictsNonProjectiveExact D.unified.nonProjectiveExact

end SelectionFromLadderData

/-- The current top-level selection theorem.

This is now a genuine composition proof: every nontrivial paper step is an
explicit field of `PaperLadder`, and the dimension-forcing arithmetic theorem is
used in the middle of the chain.
-/
noncomputable def selection_from_ladder_data_core
    (L : PaperLadder.{u, v} P)
    (hUnifiedData : UnifiedExactNormalizationData.{u, v} P)
    (hHyperbolic : HyperbolicBergmanClassData.{u, v} P) :
    SelectionFromLadderData.{u, v} P := by
  let hDim2 := L.exteriorAbsorption.complexDimension_eq_two
  let hCurv := curvature_normalization_of_global_powerLaw
    L.globalPowerLaw L.exteriorAbsorption.form.complexDimension hDim2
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
    (L : PaperLadder.{u, v} P) (h : SelectionHypothesesData.{u, v} P) :
    SelectionFromLadderData.{u, v} P :=
  selection_from_ladder_data_core L
    (h.toUnifiedExactNormalizationData L.channelSelection)
    h.hyperbolicData

end NoFreeParameters
end Drk
