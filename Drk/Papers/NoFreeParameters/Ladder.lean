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

/-- Structured output of the paper-level theorem ladder.

The final `CH²` normalization is kept together with the intermediate formal
objects that produced it.  The reusable source records remain public, while
derived geometric stages are exposed as computed projections instead of stored
again with definitional equality witnesses.
-/
structure SelectionFromLadderData (P : ReproductionProblem) where
  unified : UnifiedExactNormalizationData.{u, v} P
  ladder : PaperLadder P
  hyperbolicBergman : HyperbolicBergmanClass.{u, v} P
  canonical : CanonicallyNormalizedCH2.{u, v} P

namespace SelectionFromLadderData

variable {P : ReproductionProblem} (D : SelectionFromLadderData.{u, v} P)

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
    (hHyperbolic : HyperbolicBergmanClass.{u, v} P) :
    SelectionFromLadderData.{u, v} P := by
  let hAbs := L.exteriorAbsorption.toSingleChannelExteriorAbsorption
  let hDim2 := hAbs.complexDimension_eq_two
  let hCurv := curvature_normalization_of_global_powerLaw
    L.globalPowerLaw hAbs.complexDimension hDim2
  let hGlobal := global_ch2_identification.{u, v} hCurv hHyperbolic
    L.globalTopology L.exteriorAbsorption.form.geometry
  exact
    { unified := hUnifiedData
      ladder := L
      hyperbolicBergman := hHyperbolic
      canonical := canonical_ch2_normalization hGlobal }

/-- Data-preserving final-selection route from concrete selection-hypothesis
data. -/
noncomputable def selection_from_ladder_data_of_hypothesesData
    (L : PaperLadder P) (h : SelectionHypothesesData.{u, v} P) :
    SelectionFromLadderData.{u, v} P :=
  selection_from_ladder_data_core L
    (h.toUnifiedExactNormalizationData L.channelSelection)
    h.hyperbolicData.toHyperbolicBergmanClass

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
