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

/-- Source data for the global Bergman power-law side of the FPL ladder.

Closed-form, radial-weight, and Taylor-path routes all reduce to this common
object before the final FPL selection theorem is applied. -/
structure GlobalPowerLawSource (P : ReproductionProblem) where
  globalPowerLaw : GlobalBergmanRigidity.GlobalBergmanPowerLaw P

namespace GlobalPowerLawSource

variable {P : ReproductionProblem}

/-- Package an already-constructed global Bergman power law as a source. -/
def ofGlobalPowerLaw
    (globalPowerLaw : GlobalBergmanRigidity.GlobalBergmanPowerLaw P) :
    GlobalPowerLawSource P where
  globalPowerLaw := globalPowerLaw

/-- Closed-form Euclidean ball data provides a global power-law source. -/
noncomputable def ofClosedFormEuclideanBall
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    GlobalPowerLawSource P :=
  ofGlobalPowerLaw
    (GlobalBergmanRigidity.GlobalBergmanPowerLaw.ofClosedFormEuclideanBall
      closedForm)

/-- GBR radial-weight rigidity provides a global power-law source. -/
def ofGlobalRadialWeight
    (globalWeight : GlobalBergmanRigidity.GlobalRadialWeight P) :
    GlobalPowerLawSource P :=
  ofGlobalPowerLaw
    (GlobalBergmanRigidity.global_radial_weight_rigidity globalWeight)

/-- GBR radial-weight proof data carries a global power-law source. -/
def ofRadialWeightRigidityProofData
    (radialData : GlobalBergmanRigidity.RadialWeightRigidityProofData P) :
    GlobalPowerLawSource P :=
  ofGlobalPowerLaw radialData.globalPowerLaw

/-- GBR Taylor-path rigidity provides a global power-law source. -/
def ofTaylorPathGlobalBergmanRigidity
    (taylorPath :
      GlobalBergmanRigidity.TaylorPathInductionHypotheses.{u, v} P) :
    GlobalPowerLawSource P :=
  ofGlobalPowerLaw
    (GlobalBergmanRigidity.taylor_path_global_bergman_rigidity taylorPath)

/-- GBR Taylor-path proof data carries a global power-law source. -/
def ofTaylorPathRigidityProofData
    (taylorData :
      GlobalBergmanRigidity.TaylorPathRigidityProofData.{u, v} P) :
    GlobalPowerLawSource P :=
  ofGlobalPowerLaw taylorData.globalPowerLaw

/-- The selected global power-law source supplies the kernel equality needed by
the final ladder. -/
theorem kernel_eq_powerLaw (S : GlobalPowerLawSource P) :
    P.Kernel = S.globalPowerLaw.powerLaw.modelKernel :=
  S.globalPowerLaw.kernel_eq_powerLaw

/-- The selected global power-law source supplies Hermitian symmetry of the
model kernel. -/
theorem kernel_hermitian (S : GlobalPowerLawSource P) (z w : P.Point) :
    P.Kernel w z = star (P.Kernel z w) :=
  S.globalPowerLaw.kernel_hermitian z w

end GlobalPowerLawSource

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

/-- The source-record ladder constructor stores the supplied global power-law
source. -/
@[simp]
theorem paper_ladder_of_sources_globalPowerLaw
    {P : ReproductionProblem}
    (exteriorSource : ExteriorAbsorptionSource P)
    (globalSource : GlobalPowerLawSource P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P) :
    (paper_ladder_of_sources exteriorSource globalSource
      globalTopology).globalPowerLaw = globalSource.globalPowerLaw :=
  rfl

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

/-- The compatibility four-input ladder constructor stores the supplied global
power-law package. -/
@[simp]
theorem paper_ladder_of_globalPowerLaw_globalPowerLaw
    {P : ReproductionProblem}
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (globalPowerLaw : GlobalBergmanRigidity.GlobalBergmanPowerLaw P) :
    (paper_ladder_of_globalPowerLaw channelSelection exteriorAbsorption
      globalTopology globalPowerLaw).globalPowerLaw = globalPowerLaw :=
  rfl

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

/-- The Section 8 ladder constructor uses the selected channel determined by
the single-channel witness in the exterior-absorption hypotheses. -/
theorem paper_ladder_of_exterior_absorption_hypotheses_channelSelection
    {P : ReproductionProblem} {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalPowerLaw : GlobalBergmanRigidity.GlobalBergmanPowerLaw P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P) :
    (paper_ladder_of_exterior_absorption_hypotheses hAbs globalPowerLaw
      globalTopology).channelSelection = hAbs.singleChannel.selection :=
  rfl

/-- The Section 8 ladder constructor keeps the exterior-absorption data
projected from the compatibility hypotheses. -/
theorem paper_ladder_of_exterior_absorption_hypotheses_exteriorAbsorption
    {P : ReproductionProblem} {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalPowerLaw : GlobalBergmanRigidity.GlobalBergmanPowerLaw P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P) :
    (paper_ladder_of_exterior_absorption_hypotheses hAbs globalPowerLaw
      globalTopology).exteriorAbsorption = hAbs.toExteriorAbsorptionData :=
  rfl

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

/-- The closed-form Euclidean ball ladder constructor uses the GBR closed-form
global power-law package as its global power-law field. -/
theorem paper_ladder_of_closedFormEuclideanBall_globalPowerLaw
    {P : ReproductionProblem}
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    (paper_ladder_of_closedFormEuclideanBall channelSelection
      exteriorAbsorption globalTopology closedForm).globalPowerLaw =
      GlobalBergmanRigidity.GlobalBergmanPowerLaw.ofClosedFormEuclideanBall
        closedForm :=
  rfl

/-- Assemble the paper ladder from the GBR global radial-weight package.  This
routes the global power-law field through the companion theorem instead of
requiring it as a separately assembled input. -/
def paper_ladder_of_globalRadialWeight
    {P : ReproductionProblem}
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (globalWeight : GlobalBergmanRigidity.GlobalRadialWeight P) :
    PaperLadder P :=
  paper_ladder_of_sources
    (ExteriorAbsorptionSource.ofData channelSelection exteriorAbsorption)
    (GlobalPowerLawSource.ofGlobalRadialWeight globalWeight)
    globalTopology

/-- The radial-weight ladder constructor uses GBR.1 as its global power-law
field. -/
theorem paper_ladder_of_globalRadialWeight_globalPowerLaw
    {P : ReproductionProblem}
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (globalWeight : GlobalBergmanRigidity.GlobalRadialWeight P) :
    (paper_ladder_of_globalRadialWeight channelSelection exteriorAbsorption
      globalTopology globalWeight).globalPowerLaw =
      GlobalBergmanRigidity.global_radial_weight_rigidity globalWeight :=
  rfl

/-- Assemble the paper ladder from the data-carrying GBR.1 radial-weight proof
package. -/
def paper_ladder_of_radialWeightRigidityProofData
    {P : ReproductionProblem}
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (radialData : GlobalBergmanRigidity.RadialWeightRigidityProofData P) :
    PaperLadder P :=
  paper_ladder_of_sources
    (ExteriorAbsorptionSource.ofData channelSelection exteriorAbsorption)
    (GlobalPowerLawSource.ofRadialWeightRigidityProofData radialData)
    globalTopology

/-- The data-carrying radial-weight ladder constructor stores the GBR.1
power-law package retained by the proof data. -/
theorem paper_ladder_of_radialWeightRigidityProofData_globalPowerLaw
    {P : ReproductionProblem}
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (radialData : GlobalBergmanRigidity.RadialWeightRigidityProofData P) :
    (paper_ladder_of_radialWeightRigidityProofData channelSelection
      exteriorAbsorption globalTopology radialData).globalPowerLaw =
      radialData.globalPowerLaw :=
  rfl

/-- Assemble the paper ladder from the GBR Taylor-path induction package. -/
def paper_ladder_of_taylorPathGlobalBergmanRigidity
    {P : ReproductionProblem}
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorPath :
      GlobalBergmanRigidity.TaylorPathInductionHypotheses.{u, v} P) :
    PaperLadder P :=
  paper_ladder_of_sources
    (ExteriorAbsorptionSource.ofData channelSelection exteriorAbsorption)
    (GlobalPowerLawSource.ofTaylorPathGlobalBergmanRigidity taylorPath)
    globalTopology

/-- The Taylor-path ladder constructor uses GBR.6 as its global power-law
field. -/
theorem paper_ladder_of_taylorPathGlobalBergmanRigidity_globalPowerLaw
    {P : ReproductionProblem}
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorPath :
      GlobalBergmanRigidity.TaylorPathInductionHypotheses.{u, v} P) :
    (paper_ladder_of_taylorPathGlobalBergmanRigidity channelSelection
      exteriorAbsorption globalTopology taylorPath).globalPowerLaw =
      GlobalBergmanRigidity.taylor_path_global_bergman_rigidity taylorPath :=
  rfl

/-- Assemble the paper ladder from the data-carrying GBR Taylor-path proof
package. -/
def paper_ladder_of_taylorPathRigidityProofData
    {P : ReproductionProblem}
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorData :
      GlobalBergmanRigidity.TaylorPathRigidityProofData.{u, v} P) :
    PaperLadder P :=
  paper_ladder_of_sources
    (ExteriorAbsorptionSource.ofData channelSelection exteriorAbsorption)
    (GlobalPowerLawSource.ofTaylorPathRigidityProofData taylorData)
    globalTopology

/-- The data-carrying Taylor-path ladder constructor stores the GBR.6
power-law package retained by the proof data. -/
theorem paper_ladder_of_taylorPathRigidityProofData_globalPowerLaw
    {P : ReproductionProblem}
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorData :
      GlobalBergmanRigidity.TaylorPathRigidityProofData.{u, v} P) :
    (paper_ladder_of_taylorPathRigidityProofData channelSelection
      exteriorAbsorption globalTopology taylorData).globalPowerLaw =
      taylorData.globalPowerLaw :=
  rfl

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

/-- The Hermitian-kernel ladder constructor keeps the induced exterior
absorption package as its exterior-absorption field. -/
theorem paper_ladder_of_hermitianKernelExteriorAbsorption_exteriorAbsorption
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
    (paper_ladder_of_hermitianKernelExteriorAbsorption K hdiag hK
      channelSelection absorber absorber_channel_eq complexDimension
      boundaryContactDegree boundaryContactDegree_eq_absorber
      contactCompatible rankOneExterior globalPowerLaw globalTopology).exteriorAbsorption =
      ExteriorAbsorptionData.ofHermitianKernel K hdiag hK
        channelSelection.channel absorber absorber_channel_eq
        complexDimension boundaryContactDegree boundaryContactDegree_eq_absorber
        contactCompatible rankOneExterior :=
  rfl

/-- The Hermitian-kernel ladder constructor retains the supplied global
power-law package. -/
theorem paper_ladder_of_hermitianKernelExteriorAbsorption_globalPowerLaw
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
    (paper_ladder_of_hermitianKernelExteriorAbsorption K hdiag hK
      channelSelection absorber absorber_channel_eq complexDimension
      boundaryContactDegree boundaryContactDegree_eq_absorber
      contactCompatible rankOneExterior globalPowerLaw globalTopology).globalPowerLaw =
      globalPowerLaw :=
  rfl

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

/-- The Section 8 plus closed-form ladder constructor uses the GBR closed-form
global power-law package as its global power-law field. -/
theorem paper_ladder_of_exterior_absorption_closedFormEuclideanBall_globalPowerLaw
    {P : ReproductionProblem} {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    (paper_ladder_of_exterior_absorption_closedFormEuclideanBall hAbs
      globalTopology closedForm).globalPowerLaw =
      GlobalBergmanRigidity.GlobalBergmanPowerLaw.ofClosedFormEuclideanBall
        closedForm :=
  rfl

/-- Assemble the paper ladder from Section 8 exterior-absorption hypotheses and
the GBR radial-weight package. -/
noncomputable def paper_ladder_of_exterior_absorption_globalRadialWeight
    {P : ReproductionProblem} {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (globalWeight : GlobalBergmanRigidity.GlobalRadialWeight P) :
    PaperLadder P :=
  paper_ladder_of_exterior_absorption_hypotheses hAbs
    (GlobalBergmanRigidity.global_radial_weight_rigidity globalWeight)
    globalTopology

/-- The Section 8 plus radial-weight ladder constructor uses GBR.1 as its
global power-law field. -/
theorem paper_ladder_of_exterior_absorption_globalRadialWeight_globalPowerLaw
    {P : ReproductionProblem} {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (globalWeight : GlobalBergmanRigidity.GlobalRadialWeight P) :
    (paper_ladder_of_exterior_absorption_globalRadialWeight hAbs
      globalTopology globalWeight).globalPowerLaw =
      GlobalBergmanRigidity.global_radial_weight_rigidity globalWeight :=
  rfl

/-- Assemble the paper ladder from Section 8 exterior-absorption hypotheses
and the data-carrying GBR.1 radial-weight proof package. -/
noncomputable def
    paper_ladder_of_exterior_absorption_radialWeightRigidityProofData
    {P : ReproductionProblem} {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (radialData : GlobalBergmanRigidity.RadialWeightRigidityProofData P) :
    PaperLadder P :=
  paper_ladder_of_exterior_absorption_hypotheses hAbs
    radialData.globalPowerLaw globalTopology

/-- The Section 8 plus radial-weight proof-data ladder constructor stores the
GBR.1 power-law package retained by the proof data. -/
theorem
    paper_ladder_of_exterior_absorption_radialWeightRigidityProofData_globalPowerLaw
    {P : ReproductionProblem} {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (radialData : GlobalBergmanRigidity.RadialWeightRigidityProofData P) :
    (paper_ladder_of_exterior_absorption_radialWeightRigidityProofData hAbs
      globalTopology radialData).globalPowerLaw = radialData.globalPowerLaw :=
  rfl

/-- Assemble the paper ladder from Section 8 exterior-absorption hypotheses and
the GBR Taylor-path induction package. -/
noncomputable def paper_ladder_of_exterior_absorption_taylorPathGlobalBergmanRigidity
    {P : ReproductionProblem} {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorPath :
      GlobalBergmanRigidity.TaylorPathInductionHypotheses.{u, v} P) :
    PaperLadder P :=
  paper_ladder_of_exterior_absorption_hypotheses hAbs
    (GlobalBergmanRigidity.taylor_path_global_bergman_rigidity taylorPath)
    globalTopology

/-- The Section 8 plus Taylor-path ladder constructor uses GBR.6 as its global
power-law field. -/
theorem
    paper_ladder_of_exterior_absorption_taylorPathGlobalBergmanRigidity_globalPowerLaw
    {P : ReproductionProblem} {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorPath :
      GlobalBergmanRigidity.TaylorPathInductionHypotheses.{u, v} P) :
    (paper_ladder_of_exterior_absorption_taylorPathGlobalBergmanRigidity hAbs
      globalTopology taylorPath).globalPowerLaw =
      GlobalBergmanRigidity.taylor_path_global_bergman_rigidity taylorPath :=
  rfl

/-- Assemble the paper ladder from Section 8 exterior-absorption hypotheses
and the data-carrying GBR Taylor-path proof package. -/
noncomputable def
    paper_ladder_of_exterior_absorption_taylorPathRigidityProofData
    {P : ReproductionProblem} {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorData :
      GlobalBergmanRigidity.TaylorPathRigidityProofData.{u, v} P) :
    PaperLadder P :=
  paper_ladder_of_exterior_absorption_hypotheses hAbs
    taylorData.globalPowerLaw globalTopology

/-- The Section 8 plus Taylor-path proof-data ladder constructor stores the
GBR.6 power-law package retained by the proof data. -/
theorem
    paper_ladder_of_exterior_absorption_taylorPathRigidityProofData_globalPowerLaw
    {P : ReproductionProblem} {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorData :
      GlobalBergmanRigidity.TaylorPathRigidityProofData.{u, v} P) :
    (paper_ladder_of_exterior_absorption_taylorPathRigidityProofData hAbs
      globalTopology taylorData).globalPowerLaw =
      taylorData.globalPowerLaw :=
  rfl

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

/-- The selected exact closed-state witness has the primitive state-transform
form `T_K(Σ) = (K, Σ')`. -/
theorem exactClosedState_stateClosure_inputState_eq_kernel_closedState :
    D.exactClosedState.stateClosure D.exactClosedState.inputState =
      (P.Kernel, D.exactClosedState.closedState) :=
  D.unified.nonProjectiveExact.data_stateClosure_inputState_eq_kernel_closedState

/-- The selected exact closed-state witness has primitive state-transform
output `(K, Σ')` and strict maintained-kernel containment. -/
theorem exactClosedState_stateClosure_inputState_eq_kernel_closedState_and_kernelProperSubstate :
    D.exactClosedState.stateClosure D.exactClosedState.inputState =
        (P.Kernel, D.exactClosedState.closedState) ∧
      D.exactClosedState.kernelSubstate ⊂ D.exactClosedState.closedState :=
  D.unified.nonProjectiveExact.data_stateClosure_inputState_eq_kernel_closedState_and_kernelProperSubstate

/-- The selected exact closed-state witness has pair output `(K, Σ')`. -/
theorem exactClosedState_closureOutput_eq_kernel_closedState :
    D.exactClosedState.closureOutput =
      (P.Kernel, D.exactClosedState.closedState) :=
  D.unified.nonProjectiveExact.data_closureOutput_eq_kernel_closedState

/-- The selected exact closed-state witness keeps the maintained kernel as a
proper substate of the closed state. -/
theorem exactClosedState_kernelSubstate_ssubset_closedState :
    D.exactClosedState.kernelSubstate ⊂ D.exactClosedState.closedState :=
  D.unified.nonProjectiveExact.data_kernelSubstate_ssubset_closedState

/-- The selected exact closed-state witness does not identify the maintained
kernel with the whole closed state. -/
theorem exactClosedState_kernelSubstate_ne_closedState :
    D.exactClosedState.kernelSubstate ≠ D.exactClosedState.closedState :=
  D.unified.nonProjectiveExact.data_kernelSubstate_ne_closedState

/-- The selected exact closed-state witness contains content outside the
maintained-kernel substate. -/
theorem exactClosedState_has_extra_state :
    ∃ x : D.exactClosedState.State,
      x ∈ D.exactClosedState.closedState ∧
        x ∉ D.exactClosedState.kernelSubstate :=
  D.unified.nonProjectiveExact.data_has_extra_state

/-- The selected exact closed-state witness has primitive state-transform
output `(K, Σ')` and a concrete extra closed-state element. -/
theorem exactClosedState_stateClosure_inputState_eq_kernel_closedState_and_has_extra_state :
    D.exactClosedState.stateClosure D.exactClosedState.inputState =
        (P.Kernel, D.exactClosedState.closedState) ∧
      ∃ x : D.exactClosedState.State,
        x ∈ D.exactClosedState.closedState ∧
          x ∉ D.exactClosedState.kernelSubstate :=
  D.unified.nonProjectiveExact.data_stateClosure_inputState_eq_kernel_closedState_and_has_extra_state

/-- The selected exact closed-state witness simultaneously has pair output
`(K, Σ')` and strict maintained-kernel containment. -/
theorem exactClosedState_closureOutput_eq_kernel_closedState_and_kernelProperSubstate :
    D.exactClosedState.closureOutput =
        (P.Kernel, D.exactClosedState.closedState) ∧
      D.exactClosedState.kernelSubstate ⊂ D.exactClosedState.closedState :=
  D.unified.nonProjectiveExact.data_closureOutput_eq_kernel_closedState_and_kernelProperSubstate

/-- The selected exact closed-state witness simultaneously has pair output
`(K, Σ')` and a concrete extra closed-state element. -/
theorem exactClosedState_closureOutput_eq_kernel_closedState_and_has_extra_state :
    D.exactClosedState.closureOutput =
        (P.Kernel, D.exactClosedState.closedState) ∧
      ∃ x : D.exactClosedState.State,
        x ∈ D.exactClosedState.closedState ∧
          x ∉ D.exactClosedState.kernelSubstate :=
  D.unified.nonProjectiveExact.data_closureOutput_eq_kernel_closedState_and_has_extra_state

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

/-- The ladder-level Section 8.6 package stores the ladder's exterior
absorption data unchanged. -/
theorem singleChannelExteriorAbsorptionData_exteriorAbsorption
    (hyperbolicData : HyperbolicBergmanClassData.{u, v} P) :
    (D.singleChannelExteriorAbsorptionData hyperbolicData).exteriorAbsorption =
      D.exteriorAbsorptionData :=
  rfl

/-- The ladder-level Section 8.6 package stores the unified channel selection
unchanged. -/
theorem singleChannelExteriorAbsorptionData_selection
    (hyperbolicData : HyperbolicBergmanClassData.{u, v} P) :
    (D.singleChannelExteriorAbsorptionData hyperbolicData).selection =
      D.unified.selection :=
  rfl

/-- The ladder-level Section 8.6 package stores the supplied hyperbolic
Bergman data unchanged. -/
theorem singleChannelExteriorAbsorptionData_hyperbolicBergman
    (hyperbolicData : HyperbolicBergmanClassData.{u, v} P) :
    (D.singleChannelExteriorAbsorptionData hyperbolicData).hyperbolicBergman =
      hyperbolicData :=
  rfl

/-- The ladder-level Section 8.6 package uses the same selected channel as the
final unified normalization data. -/
theorem singleChannelExteriorAbsorptionData_selectedChannel
    (hyperbolicData : HyperbolicBergmanClassData.{u, v} P) :
    (D.singleChannelExteriorAbsorptionData hyperbolicData).selectedChannel =
      D.selectedChannel :=
  rfl

/-- The selected channel in the ladder-level Section 8.6 package closes
exactly back to the problem kernel. -/
theorem singleChannelExteriorAbsorptionData_selectedChannel_exact
    (hyperbolicData : HyperbolicBergmanClassData.{u, v} P) :
    P.Closure
      (D.singleChannelExteriorAbsorptionData
        hyperbolicData).selectedChannel.normalizedKernel = P.Kernel :=
  (D.singleChannelExteriorAbsorptionData hyperbolicData).selectedChannel_exact

/-- The ladder-level Section 8.6 package uses the selected channel in its
retained exterior absorption form. -/
theorem singleChannelExteriorAbsorptionData_formChannel_eq_selectedChannel
    (hyperbolicData : HyperbolicBergmanClassData.{u, v} P) :
    (D.singleChannelExteriorAbsorptionData hyperbolicData).form.channel =
      D.selectedChannel :=
  (D.singleChannelExteriorAbsorptionData hyperbolicData).form_channel_eq_selectedChannel

/-- The ladder-level Section 8.6 package uses the selected channel in its
retained exterior absorber. -/
theorem singleChannelExteriorAbsorptionData_formAbsorberChannel_eq_selectedChannel
    (hyperbolicData : HyperbolicBergmanClassData.{u, v} P) :
    (D.singleChannelExteriorAbsorptionData hyperbolicData).form.absorber.channel =
      D.selectedChannel :=
  (D.singleChannelExteriorAbsorptionData
    hyperbolicData).form_absorberChannel_eq_selectedChannel

/-- The ladder-level Section 8.6 package projects to the same
single-channel exterior absorption object retained by the ladder. -/
theorem singleChannelExteriorAbsorptionData_toSingleChannelExteriorAbsorption
    (hyperbolicData : HyperbolicBergmanClassData.{u, v} P) :
    (D.singleChannelExteriorAbsorptionData
      hyperbolicData).toSingleChannelExteriorAbsorption =
      D.exteriorAbsorption :=
  D.exteriorAbsorption_eq_data_projection.symm

/-- The ladder-level Section 8.6 package supplies the proposition-level
single-channel normalization output. -/
theorem singleChannelExteriorAbsorptionData_toSingleNormalizationChannel
    (hyperbolicData : HyperbolicBergmanClassData.{u, v} P) :
    SingleNormalizationChannel P :=
  SingleChannelExteriorAbsorptionData.toSingleNormalizationChannel
    (D.singleChannelExteriorAbsorptionData hyperbolicData)

/-- The ladder-level Section 8.6 package supplies the proposition-level
hyperbolic Bergman class output from its retained hyperbolic data. -/
theorem singleChannelExteriorAbsorptionData_toHyperbolicBergmanClass
    (hyperbolicData : HyperbolicBergmanClassData.{u, v} P) :
    HyperbolicBergmanClass.{u, v} P :=
  SingleChannelExteriorAbsorptionData.toHyperbolicBergmanClass
    (D.singleChannelExteriorAbsorptionData hyperbolicData)

/-- The ladder-level Section 8.6 package retains the supplied boundary
power-law kernel equality. -/
theorem singleChannelExteriorAbsorptionData_boundaryKernel_eq_powerLaw
    (hyperbolicData : HyperbolicBergmanClassData.{u, v} P) :
    P.Kernel = hyperbolicData.boundaryPowerLawModel.powerLaw.modelKernel :=
  (D.singleChannelExteriorAbsorptionData
    hyperbolicData).boundaryKernel_eq_powerLaw

/-- The ladder-level Section 8.6 package has the same exterior absorption form
as the retained exterior absorption data. -/
theorem singleChannelExteriorAbsorptionData_form
    (hyperbolicData : HyperbolicBergmanClassData.{u, v} P) :
    (D.singleChannelExteriorAbsorptionData hyperbolicData).form =
      D.exteriorAbsorptionData.form :=
  rfl

/-- The ladder-level Section 8.6 package carries the same forced complex
dimension two conclusion as the retained exterior absorption data. -/
theorem singleChannelExteriorAbsorptionData_complexDimension_eq_two
    (hyperbolicData : HyperbolicBergmanClassData.{u, v} P) :
    (D.singleChannelExteriorAbsorptionData hyperbolicData).form.complexDimension =
      2 :=
  (D.singleChannelExteriorAbsorptionData hyperbolicData).complexDimension_eq_two

/-- The ladder-level Section 8.6 package identifies the retained form's
boundary contact degree as one. -/
theorem singleChannelExteriorAbsorptionData_formBoundaryContactDegree_eq_one
    (hyperbolicData : HyperbolicBergmanClassData.{u, v} P) :
    (D.singleChannelExteriorAbsorptionData
      hyperbolicData).form.boundaryContactDegree = 1 :=
  (D.singleChannelExteriorAbsorptionData
    hyperbolicData).formBoundaryContactDegree_eq_one

/-- The ladder-level Section 8.6 package identifies the retained absorber's
boundary contact degree as one. -/
theorem singleChannelExteriorAbsorptionData_absorberBoundaryContactDegree_eq_one
    (hyperbolicData : HyperbolicBergmanClassData.{u, v} P) :
    (D.singleChannelExteriorAbsorptionData
      hyperbolicData).form.absorber.boundaryContactDegree = 1 :=
  (D.singleChannelExteriorAbsorptionData
    hyperbolicData).absorberBoundaryContactDegree_eq_one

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
  CanonicalCH2NormalizationData.boundaryPowerLaw D.canonical

/-- The final canonical model exposes the selected boundary power-law model. -/
noncomputable def canonicalBoundaryPowerLawModel :
    BoundaryScalarObstruction.BoundaryBergmanPowerLawModel.{u, v} P :=
  D.canonical.boundaryPowerLawModel

/-- The final canonical model exposes the boundary-selected kernel equality. -/
theorem canonicalBoundaryKernel_eq_powerLaw :
    P.Kernel = D.canonicalBoundaryPowerLawModel.powerLaw.modelKernel :=
  CanonicalCH2NormalizationData.boundaryKernel_eq_powerLaw D.canonical

/-- The final canonical model retains standard contact-volume normalization of
the selected boundary contact residue. -/
theorem canonicalBoundaryContactResidue_standard :
    D.canonicalBoundaryPowerLawModel.standardContactResidue.HasStandardContactVolume :=
  CanonicalCH2NormalizationData.boundaryContactResidue_standard D.canonical

/-- The final canonical model retains boundary deformation constancy from the
BSO companion output. -/
theorem canonicalBoundaryDeformationConstant :
    BoundaryScalarObstruction.BoundaryDeformationFactorConstant.{u, v} P :=
  CanonicalCH2NormalizationData.boundaryDeformationConstant D.canonical

/-- The final canonical model rejects holomorphic nonconstant boundary
deformations. -/
theorem canonicalRejectsHolomorphicBoundaryDeformation
    (H : BoundaryScalarObstruction.HolomorphicBoundaryDeformation.{u, v} P) :
    False :=
  CanonicalCH2NormalizationData.rejectsHolomorphicBoundaryDeformation
    D.canonical H

/-- The final canonical model retains the local scalar-obstruction rigidity
companion output. -/
theorem canonicalLocalScalarRigidity :
    ScalarObstructionRigidity.LocalScalarObstructionRigidity P :=
  CanonicalCH2NormalizationData.localScalarRigidity D.canonical

/-- The final canonical model rejects constant first variation at the first
nonzero mode of a nontrivial perturbation. -/
theorem canonicalRejectsConstantFirstVariation
    (perturbation :
      ScalarObstructionRigidity.NontrivialHolomorphicPerturbation P) :
    ¬ ScalarObstructionRigidity.ConstantFirstVariationAtLowestMode perturbation :=
  CanonicalCH2NormalizationData.rejectsConstantFirstVariation
    D.canonical perturbation

/-- The final canonical model retains the logarithmic Bergman potential. -/
theorem canonicalPotential_eq_log_kernel_diagonal (z : P.Point) :
    D.canonical.potential z = Real.log (Complex.re (P.Kernel z z)) := by
  exact D.canonical.potential_eq_log_kernel_diagonal z

/-- The final canonical model retained by the ladder is complete. -/
theorem canonicalComplete :
    D.canonical.globalIdentification.globalTopology.complete :=
  D.canonical.complete

/-- The final canonical model retained by the ladder exposes the concrete
complete global model supplied by GBR. -/
def canonicalCompleteModel :
    GlobalBergmanRigidity.CompleteGlobalModel P :=
  D.canonical.completeModel

/-- The final canonical model retained by the ladder is complete as a
mathlib-class witness. -/
theorem canonicalCompleteSpace :
    @CompleteSpace P.Point
      D.canonical.globalIdentification.globalTopology.completeModel.pointUniformity :=
  D.canonical.completeSpace

/-- The final canonical model's concrete complete model carries the mathlib
completeness witness. -/
theorem canonicalCompleteModel_completeSpace :
    @CompleteSpace P.Point D.canonicalCompleteModel.pointUniformity :=
  D.canonical.completeModel_completeSpace

/-- The final canonical model retained by the ladder is simply connected. -/
theorem canonicalSimplyConnected :
    D.canonical.globalIdentification.globalTopology.simplyConnected :=
  D.canonical.simplyConnected

/-- The final canonical model retained by the ladder exposes the concrete
simply connected global model supplied by GBR. -/
def canonicalSimplyConnectedModel :
    GlobalBergmanRigidity.SimplyConnectedGlobalModel P :=
  D.canonical.simplyConnectedModel

/-- The final canonical model retained by the ladder is simply connected as a
mathlib-class witness. -/
theorem canonicalSimplyConnectedSpace :
    @SimplyConnectedSpace P.Point
      D.canonical.globalIdentification.globalTopology.simplyConnectedModel.pointTopology :=
  D.canonical.simplyConnectedSpace

/-- The final canonical model's concrete simply connected model carries the
mathlib simple-connectedness witness. -/
theorem canonicalSimplyConnectedModel_simplyConnectedSpace :
    @SimplyConnectedSpace P.Point D.canonicalSimplyConnectedModel.pointTopology :=
  D.canonical.simplyConnectedModel_simplyConnectedSpace

/-- The final canonical model retained by the ladder has normalized global
domain identified with the Euclidean unit ball. -/
theorem canonicalNormalizedDomainIsBall :
    D.canonical.globalIdentification.globalTopology.normalizedDomainIsBall :=
  D.canonical.normalizedDomainIsBall

/-- The final canonical model retained by the ladder exposes the concrete
normalized Euclidean-ball model supplied by GBR. -/
def canonicalNormalizedBallModel :
    GlobalBergmanRigidity.NormalizedBallModel P :=
  D.canonical.normalizedBallModel

/-- The canonical normalized Euclidean-ball coordinate map retained by the
ladder. -/
noncomputable def canonicalNormalizedBallMap :
    P.Point -> Upstream.ComplexEuclideanOpenUnitBall 2 :=
  CanonicalCH2NormalizationData.normalizedBallMap D.canonical

/-- The canonical normalized Euclidean-ball homeomorphism retained by the
ladder. -/
noncomputable def canonicalNormalizedBallHomeomorph :
    @Homeomorph P.Point (Upstream.ComplexEuclideanOpenUnitBall 2)
      D.canonical.globalIdentification.globalTopology.normalizedBallModel.pointTopology
      inferInstance :=
  CanonicalCH2NormalizationData.normalizedBallHomeomorph D.canonical

/-- The canonical normalized-ball homeomorphism has the retained canonical map
as its forward function. -/
theorem canonicalNormalizedBallHomeomorph_toFun :
    (D.canonicalNormalizedBallHomeomorph :
      P.Point -> Upstream.ComplexEuclideanOpenUnitBall 2) =
      D.canonicalNormalizedBallMap :=
  rfl

/-- The inverse canonical normalized Euclidean-ball coordinate map retained by
the ladder. -/
noncomputable def canonicalNormalizedBallInverse :
    Upstream.ComplexEuclideanOpenUnitBall 2 -> P.Point :=
  CanonicalCH2NormalizationData.normalizedBallInverse D.canonical

/-- The canonical normalized ball coordinate map retained by the ladder has its
recorded left inverse. -/
theorem canonicalNormalizedBall_left_inv :
    Function.LeftInverse
      D.canonicalNormalizedBallInverse D.canonicalNormalizedBallMap :=
  D.canonical.normalizedBall_left_inv

/-- The canonical normalized ball coordinate map retained by the ladder has its
recorded right inverse. -/
theorem canonicalNormalizedBall_right_inv :
    Function.RightInverse
      D.canonicalNormalizedBallInverse D.canonicalNormalizedBallMap :=
  D.canonical.normalizedBall_right_inv

/-- The canonical normalized ball coordinate map retained by the ladder is
bijective. -/
theorem canonicalNormalizedBallMap_bijective :
    Function.Bijective D.canonicalNormalizedBallMap :=
  D.canonical.normalizedBallMap_bijective

/-- The canonical normalized ball coordinate map retained by the ladder is
continuous. -/
theorem canonicalNormalizedBallMap_continuous :
    @Continuous P.Point (Upstream.ComplexEuclideanOpenUnitBall 2)
      D.canonical.globalIdentification.globalTopology.normalizedBallModel.pointTopology
      inferInstance D.canonicalNormalizedBallMap :=
  D.canonical.normalizedBallMap_continuous

/-- The inverse canonical normalized ball coordinate map retained by the ladder
is continuous. -/
theorem canonicalNormalizedBallInverse_continuous :
    @Continuous (Upstream.ComplexEuclideanOpenUnitBall 2) P.Point
      inferInstance
      D.canonical.globalIdentification.globalTopology.normalizedBallModel.pointTopology
      D.canonicalNormalizedBallInverse :=
  D.canonical.normalizedBallInverse_continuous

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
  let hAbs := single_channel_exterior_absorption_from_data.{u, v}
    L.exteriorAbsorption hSingle hHyperbolic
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

/-- Data-preserving final-selection route from a concrete hyperbolic Bergman
package.  This avoids first hiding the BSO-selected boundary model behind the
proposition-only selection-hypothesis wrapper. -/
noncomputable def selection_from_ladder_data_of_hyperbolicBergmanData
    (L : PaperLadder P)
    (hExact : NonProjectiveExact P)
    (hScalar : ScalarOnlyObstruction.{u, v} P)
    (hyperbolicData : HyperbolicBergmanClassData.{u, v} P) :
    SelectionFromLadderData.{u, v} P :=
  selection_from_ladder_data_of_hypothesesData L
    (selection_hypotheses_data_of_hyperbolicBergmanData hExact hScalar
      hyperbolicData)

/-- The data-preserving final-selection route retains the supplied hyperbolic
Bergman data in its ladder-level Section 8.6 package. -/
theorem
    selection_from_ladder_data_of_hyperbolicBergmanData_section8_hyperbolicBergman
    (L : PaperLadder P)
    (hExact : NonProjectiveExact P)
    (hScalar : ScalarOnlyObstruction.{u, v} P)
    (hyperbolicData : HyperbolicBergmanClassData.{u, v} P) :
    ((selection_from_ladder_data_of_hyperbolicBergmanData L hExact hScalar
      hyperbolicData).singleChannelExteriorAbsorptionData
        hyperbolicData).hyperbolicBergman = hyperbolicData :=
  rfl

/-- The data-preserving final-selection route exposes the supplied
boundary-power-law kernel equality through the ladder-level Section 8.6
package. -/
theorem
    selection_from_ladder_data_of_hyperbolicBergmanData_boundaryKernel_eq_powerLaw
    (_L : PaperLadder P)
    (_hExact : NonProjectiveExact P)
    (_hScalar : ScalarOnlyObstruction.{u, v} P)
    (hyperbolicData : HyperbolicBergmanClassData.{u, v} P) :
    P.Kernel = hyperbolicData.boundaryPowerLawModel.powerLaw.modelKernel :=
  hyperbolicData.boundaryKernel_eq_powerLaw

/-- Paper-facing canonical `CH²` normalization from concrete hyperbolic
Bergman data. -/
noncomputable def selection_from_ladder_of_hyperbolicBergmanData
    (L : PaperLadder P)
    (hExact : NonProjectiveExact P)
    (hScalar : ScalarOnlyObstruction.{u, v} P)
    (hyperbolicData : HyperbolicBergmanClassData.{u, v} P) :
    CanonicallyNormalizedCH2 P :=
  (selection_from_ladder_data_of_hyperbolicBergmanData L hExact hScalar
    hyperbolicData).canonical

/-- Final-selection route directly from BSO boundary rigidity and SOR local
rigidity data. -/
noncomputable def selection_from_ladder_data_of_boundary_rigidity
    (L : PaperLadder P)
    (hExact : NonProjectiveExact P)
    (hBoundary :
      BoundaryScalarObstruction.BoundaryRigidityHypotheses.{u, v} P)
    (hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P) :
    SelectionFromLadderData.{u, v} P :=
  selection_from_ladder_data_of_hypothesesData L
    (selection_hypotheses_data_of_boundary_rigidity hExact hBoundary hLocal)

/-- Final-selection route directly from BSO boundary rigidity and the full SOR
monomial-rigidity proof package. -/
noncomputable def selection_from_ladder_data_of_boundary_rigidity_monomialRigidityProofData
    (L : PaperLadder P)
    (hExact : NonProjectiveExact P)
    (hBoundary :
      BoundaryScalarObstruction.BoundaryRigidityHypotheses.{u, v} P)
    (sorData : ScalarObstructionRigidity.MonomialRigidityProofData P) :
    SelectionFromLadderData.{u, v} P :=
  selection_from_ladder_data_of_hypothesesData L
    (selection_hypotheses_data_of_boundary_rigidity_monomialRigidityProofData
      hExact hBoundary sorData)

/-- The BSO/SOR final-selection route exposes the boundary-rigidity
power-law kernel equality through the ladder-level Section 8.6 package. -/
theorem selection_from_ladder_data_of_boundary_rigidity_boundaryKernel_eq_powerLaw
    (L : PaperLadder P)
    (hExact : NonProjectiveExact P)
    (hBoundary :
      BoundaryScalarObstruction.BoundaryRigidityHypotheses.{u, v} P)
    (hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P) :
    P.Kernel =
      (hyperbolic_bergman_class_data_of_boundary_rigidity
        hBoundary hLocal).boundaryPowerLawModel.powerLaw.modelKernel :=
  selection_from_ladder_data_of_hyperbolicBergmanData_boundaryKernel_eq_powerLaw
    L hExact hBoundary.scalarBoundary
    (hyperbolic_bergman_class_data_of_boundary_rigidity hBoundary hLocal)

/-- The packaged BSO/SOR final-selection route exposes the boundary-rigidity
power-law kernel equality through the retained hyperbolic Bergman data. -/
theorem
    selection_from_ladder_data_of_boundary_rigidity_monomialRigidityProofData_boundaryKernel_eq_powerLaw
    (L : PaperLadder P)
    (hExact : NonProjectiveExact P)
    (hBoundary :
      BoundaryScalarObstruction.BoundaryRigidityHypotheses.{u, v} P)
    (sorData : ScalarObstructionRigidity.MonomialRigidityProofData P) :
    P.Kernel =
      (hyperbolic_bergman_class_data_of_boundary_rigidity_monomialRigidityProofData
        hBoundary sorData).boundaryPowerLawModel.powerLaw.modelKernel :=
  selection_from_ladder_data_of_hyperbolicBergmanData_boundaryKernel_eq_powerLaw
    L hExact hBoundary.scalarBoundary
    (hyperbolic_bergman_class_data_of_boundary_rigidity_monomialRigidityProofData
      hBoundary sorData)

/-- The packaged BSO/SOR final-selection route rejects constant first
variation through the retained SOR monomial-rigidity proof data. -/
theorem
    selection_from_ladder_data_of_boundary_rigidity_monomialRigidityProofData_rejectsConstantFirstVariation
    (_L : PaperLadder P)
    (_hExact : NonProjectiveExact P)
    (_hBoundary :
      BoundaryScalarObstruction.BoundaryRigidityHypotheses.{u, v} P)
    (sorData : ScalarObstructionRigidity.MonomialRigidityProofData P)
    (perturbation :
      ScalarObstructionRigidity.NontrivialHolomorphicPerturbation P) :
    ¬ ScalarObstructionRigidity.ConstantFirstVariationAtLowestMode perturbation :=
  ScalarObstructionRigidity.MonomialRigidityProofData.rejectsConstantFirstVariationAtLowestMode
    sorData perturbation

/-- Paper-facing canonical `CH²` normalization directly from BSO boundary
rigidity and SOR local rigidity data. -/
noncomputable def selection_from_ladder_of_boundary_rigidity
    (L : PaperLadder P)
    (hExact : NonProjectiveExact P)
    (hBoundary :
      BoundaryScalarObstruction.BoundaryRigidityHypotheses.{u, v} P)
    (hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P) :
    CanonicallyNormalizedCH2 P :=
  (selection_from_ladder_data_of_boundary_rigidity L hExact hBoundary
    hLocal).canonical

/-- Paper-facing canonical `CH²` normalization directly from BSO boundary
rigidity and the full SOR monomial-rigidity proof package. -/
noncomputable def selection_from_ladder_of_boundary_rigidity_monomialRigidityProofData
    (L : PaperLadder P)
    (hExact : NonProjectiveExact P)
    (hBoundary :
      BoundaryScalarObstruction.BoundaryRigidityHypotheses.{u, v} P)
    (sorData : ScalarObstructionRigidity.MonomialRigidityProofData P) :
    CanonicallyNormalizedCH2 P :=
  (selection_from_ladder_data_of_boundary_rigidity_monomialRigidityProofData
    L hExact hBoundary sorData).canonical

/-- Final-selection route directly from data-carrying BSO boundary-rigidity
proof data and SOR local rigidity. -/
noncomputable def selection_from_ladder_data_of_boundaryRigidityProofData
    (L : PaperLadder P)
    (hExact : NonProjectiveExact P)
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P) :
    SelectionFromLadderData.{u, v} P :=
  selection_from_ladder_data_of_hypothesesData L
    (selection_hypotheses_data_of_boundaryRigidityProofData hExact bsoData
      hLocal)

/-- Final-selection route directly from data-carrying BSO and SOR proof
packages. -/
noncomputable def
    selection_from_ladder_data_of_boundaryRigidityProofData_monomialRigidityProofData
    (L : PaperLadder P)
    (hExact : NonProjectiveExact P)
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (sorData : ScalarObstructionRigidity.MonomialRigidityProofData P) :
    SelectionFromLadderData.{u, v} P :=
  selection_from_ladder_data_of_hypothesesData L
    (selection_hypotheses_data_of_boundaryRigidityProofData_monomialRigidityProofData
      hExact bsoData sorData)

/-- The BSO-proof-data final-selection route exposes the retained BSO boundary
model kernel equality. -/
theorem selection_from_ladder_data_of_boundaryRigidityProofData_boundaryKernel_eq_powerLaw
    (_L : PaperLadder P)
    (_hExact : NonProjectiveExact P)
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (_hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P) :
    P.Kernel = bsoData.boundaryModel.powerLaw.modelKernel :=
  bsoData.boundaryModel.kernel_eq_powerLaw

/-- The BSO-proof-data final-selection route rejects holomorphic nonconstant
boundary deformations through the retained BSO proof data. -/
theorem
    selection_from_ladder_data_of_boundaryRigidityProofData_rejectsHolomorphicBoundaryDeformation
    (_L : PaperLadder P)
    (_hExact : NonProjectiveExact P)
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (_hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P)
    (H : BoundaryScalarObstruction.HolomorphicBoundaryDeformation.{u, v} P) :
    False :=
  bsoData.boundaryModel_rejectsHolomorphicBoundaryDeformation H

/-- The BSO-proof-data final-selection route keeps the supplied SOR local
rigidity rejection of constant first variations. -/
theorem
    selection_from_ladder_data_of_boundaryRigidityProofData_rejectsConstantFirstVariation
    (_L : PaperLadder P)
    (_hExact : NonProjectiveExact P)
    (_bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P)
    (perturbation :
      ScalarObstructionRigidity.NontrivialHolomorphicPerturbation P) :
    ¬ ScalarObstructionRigidity.ConstantFirstVariationAtLowestMode perturbation :=
  hLocal.rejectsConstantFirstVariation perturbation

/-- The fully packaged BSO/SOR final-selection route exposes the retained BSO
boundary model kernel equality. -/
theorem
    selection_from_ladder_data_of_boundaryRigidityProofData_monomialRigidityProofData_boundaryKernel_eq_powerLaw
    (_L : PaperLadder P)
    (_hExact : NonProjectiveExact P)
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (_sorData : ScalarObstructionRigidity.MonomialRigidityProofData P) :
    P.Kernel = bsoData.boundaryModel.powerLaw.modelKernel :=
  bsoData.boundaryModel.kernel_eq_powerLaw

/-- The fully packaged BSO/SOR final-selection route rejects holomorphic
nonconstant boundary deformations through the retained BSO proof data. -/
theorem
    selection_from_ladder_data_of_boundaryRigidityProofData_monomialRigidityProofData_rejectsHolomorphicBoundaryDeformation
    (_L : PaperLadder P)
    (_hExact : NonProjectiveExact P)
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (_sorData : ScalarObstructionRigidity.MonomialRigidityProofData P)
    (H : BoundaryScalarObstruction.HolomorphicBoundaryDeformation.{u, v} P) :
    False :=
  bsoData.boundaryModel_rejectsHolomorphicBoundaryDeformation H

/-- Paper-facing canonical `CH²` normalization directly from data-carrying BSO
boundary-rigidity proof data and SOR local rigidity. -/
noncomputable def selection_from_ladder_of_boundaryRigidityProofData
    (L : PaperLadder P)
    (hExact : NonProjectiveExact P)
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P) :
    CanonicallyNormalizedCH2 P :=
  (selection_from_ladder_data_of_boundaryRigidityProofData L hExact bsoData
    hLocal).canonical

/-- Paper-facing canonical `CH²` normalization directly from data-carrying BSO
and SOR proof packages. -/
noncomputable def
    selection_from_ladder_of_boundaryRigidityProofData_monomialRigidityProofData
    (L : PaperLadder P)
    (hExact : NonProjectiveExact P)
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (sorData : ScalarObstructionRigidity.MonomialRigidityProofData P) :
    CanonicallyNormalizedCH2 P :=
  (selection_from_ladder_data_of_boundaryRigidityProofData_monomialRigidityProofData
    L hExact bsoData sorData).canonical

/-- GBR radial-weight route to the structured final selection data. -/
noncomputable def selection_from_globalRadialWeight_data
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (globalWeight : GlobalBergmanRigidity.GlobalRadialWeight P)
    (h : SelectionHypotheses.{u, v} P) :
    SelectionFromLadderData.{u, v} P :=
  selection_from_sources_data
    (ExteriorAbsorptionSource.ofData channelSelection exteriorAbsorption)
    (GlobalPowerLawSource.ofGlobalRadialWeight globalWeight)
    globalTopology h

/-- GBR radial-weight route to the paper-facing canonical `CH²`
normalization. -/
noncomputable def selection_from_globalRadialWeight
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (globalWeight : GlobalBergmanRigidity.GlobalRadialWeight P)
    (h : SelectionHypotheses.{u, v} P) :
    CanonicallyNormalizedCH2 P :=
  (selection_from_globalRadialWeight_data channelSelection exteriorAbsorption
    globalTopology globalWeight h).canonical

/-- The direct GBR radial-weight final-selection route keeps the global
power-law package selected by GBR.1. -/
theorem selection_from_globalRadialWeight_data_globalPowerLaw
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (globalWeight : GlobalBergmanRigidity.GlobalRadialWeight P)
    (h : SelectionHypotheses.{u, v} P) :
    (selection_from_globalRadialWeight_data channelSelection exteriorAbsorption
      globalTopology globalWeight h).globalPowerLaw =
      GlobalBergmanRigidity.global_radial_weight_rigidity globalWeight :=
  rfl

/-- The direct GBR radial-weight final-selection route keeps the selected
radial-weight power-law data. -/
theorem selection_from_globalRadialWeight_data_globalPowerLaw_powerLaw
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (globalWeight : GlobalBergmanRigidity.GlobalRadialWeight P)
    (h : SelectionHypotheses.{u, v} P) :
    (selection_from_globalRadialWeight_data channelSelection exteriorAbsorption
      globalTopology globalWeight h).globalPowerLaw.powerLaw =
      globalWeight.radialWeight.powerLaw := by
  rw [selection_from_globalRadialWeight_data_globalPowerLaw]
  rfl

/-- The direct GBR radial-weight final-selection route exposes the selected
power-law kernel equality. -/
theorem selection_from_globalRadialWeight_data_kernel_eq_powerLaw
    (_channelSelection : ChannelSelection P)
    (_exteriorAbsorption : ExteriorAbsorptionData P)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (globalWeight : GlobalBergmanRigidity.GlobalRadialWeight P)
    (_h : SelectionHypotheses.{u, v} P) :
    P.Kernel =
      (GlobalBergmanRigidity.global_radial_weight_rigidity
        globalWeight).powerLaw.modelKernel :=
  (GlobalBergmanRigidity.global_radial_weight_rigidity
    globalWeight).kernel_eq_powerLaw

/-- The direct GBR radial-weight final-selection route exposes Hermitian
symmetry of the selected reproduction kernel. -/
theorem selection_from_globalRadialWeight_data_kernel_hermitian
    (_channelSelection : ChannelSelection P)
    (_exteriorAbsorption : ExteriorAbsorptionData P)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (globalWeight : GlobalBergmanRigidity.GlobalRadialWeight P)
    (_h : SelectionHypotheses.{u, v} P) (z w : P.Point) :
    P.Kernel w z = star (P.Kernel z w) :=
  GlobalBergmanRigidity.GlobalBergmanPowerLaw.kernel_hermitian
    (GlobalBergmanRigidity.global_radial_weight_rigidity globalWeight) z w

/-- Data-carrying GBR.1 radial-weight proof route to the structured final
selection data. -/
noncomputable def selection_from_radialWeightRigidityProofData_data
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (radialData : GlobalBergmanRigidity.RadialWeightRigidityProofData P)
    (h : SelectionHypotheses.{u, v} P) :
    SelectionFromLadderData.{u, v} P :=
  selection_from_sources_data
    (ExteriorAbsorptionSource.ofData channelSelection exteriorAbsorption)
    (GlobalPowerLawSource.ofRadialWeightRigidityProofData radialData)
    globalTopology h

/-- Data-carrying GBR.1 radial-weight proof route to the paper-facing canonical
`CH²` normalization. -/
noncomputable def selection_from_radialWeightRigidityProofData
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (radialData : GlobalBergmanRigidity.RadialWeightRigidityProofData P)
    (h : SelectionHypotheses.{u, v} P) :
    CanonicallyNormalizedCH2 P :=
  (selection_from_radialWeightRigidityProofData_data channelSelection
    exteriorAbsorption globalTopology radialData h).canonical

/-- The data-carrying GBR radial-weight final-selection route keeps the global
power-law package retained by the GBR proof data. -/
theorem selection_from_radialWeightRigidityProofData_data_globalPowerLaw
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (radialData : GlobalBergmanRigidity.RadialWeightRigidityProofData P)
    (h : SelectionHypotheses.{u, v} P) :
    (selection_from_radialWeightRigidityProofData_data channelSelection
      exteriorAbsorption globalTopology radialData h).globalPowerLaw =
      radialData.globalPowerLaw :=
  rfl

/-- The data-carrying GBR radial-weight final-selection route keeps the
radial-weight power law as the selected global power-law data. -/
theorem selection_from_radialWeightRigidityProofData_data_globalPowerLaw_powerLaw
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (radialData : GlobalBergmanRigidity.RadialWeightRigidityProofData P)
    (h : SelectionHypotheses.{u, v} P) :
    (selection_from_radialWeightRigidityProofData_data channelSelection
      exteriorAbsorption globalTopology radialData h).globalPowerLaw.powerLaw =
      radialData.radialWeight.powerLaw := by
  rw [selection_from_radialWeightRigidityProofData_data_globalPowerLaw,
    radialData.globalPowerLaw_powerLaw]

/-- The data-carrying GBR radial-weight final-selection route exposes the
kernel equality selected by the radial-weight rigidity proof. -/
theorem selection_from_radialWeightRigidityProofData_data_kernel_eq_powerLaw
    (_channelSelection : ChannelSelection P)
    (_exteriorAbsorption : ExteriorAbsorptionData P)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (radialData : GlobalBergmanRigidity.RadialWeightRigidityProofData P)
    (_h : SelectionHypotheses.{u, v} P) :
    P.Kernel = radialData.globalPowerLaw.powerLaw.modelKernel :=
  radialData.kernel_eq_powerLaw

/-- The data-carrying GBR radial-weight final-selection route exposes
Hermitian symmetry of the selected reproduction kernel. -/
theorem selection_from_radialWeightRigidityProofData_data_kernel_hermitian
    (_channelSelection : ChannelSelection P)
    (_exteriorAbsorption : ExteriorAbsorptionData P)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (radialData : GlobalBergmanRigidity.RadialWeightRigidityProofData P)
    (_h : SelectionHypotheses.{u, v} P) (z w : P.Point) :
    P.Kernel w z = star (P.Kernel z w) :=
  radialData.kernel_hermitian z w

/-- GBR Taylor-path route to the structured final selection data. -/
noncomputable def selection_from_taylorPathGlobalBergmanRigidity_data
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorPath :
      GlobalBergmanRigidity.TaylorPathInductionHypotheses.{u, v} P)
    (h : SelectionHypotheses.{u, v} P) :
    SelectionFromLadderData.{u, v} P :=
  selection_from_sources_data
    (ExteriorAbsorptionSource.ofData channelSelection exteriorAbsorption)
    (GlobalPowerLawSource.ofTaylorPathGlobalBergmanRigidity taylorPath)
    globalTopology h

/-- GBR Taylor-path route to the paper-facing canonical `CH²` normalization. -/
noncomputable def selection_from_taylorPathGlobalBergmanRigidity
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorPath :
      GlobalBergmanRigidity.TaylorPathInductionHypotheses.{u, v} P)
    (h : SelectionHypotheses.{u, v} P) :
    CanonicallyNormalizedCH2 P :=
  (selection_from_taylorPathGlobalBergmanRigidity_data channelSelection
    exteriorAbsorption globalTopology taylorPath h).canonical

/-- The direct GBR Taylor-path final-selection route keeps the global
power-law package selected by GBR.6. -/
theorem selection_from_taylorPathGlobalBergmanRigidity_data_globalPowerLaw
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorPath :
      GlobalBergmanRigidity.TaylorPathInductionHypotheses.{u, v} P)
    (h : SelectionHypotheses.{u, v} P) :
    (selection_from_taylorPathGlobalBergmanRigidity_data channelSelection
      exteriorAbsorption globalTopology taylorPath h).globalPowerLaw =
      GlobalBergmanRigidity.taylor_path_global_bergman_rigidity taylorPath :=
  rfl

/-- The direct GBR Taylor-path final-selection route keeps the Taylor
base power-law as the selected global power-law data. -/
theorem selection_from_taylorPathGlobalBergmanRigidity_data_globalPowerLaw_powerLaw
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorPath :
      GlobalBergmanRigidity.TaylorPathInductionHypotheses.{u, v} P)
    (h : SelectionHypotheses.{u, v} P) :
    (selection_from_taylorPathGlobalBergmanRigidity_data channelSelection
      exteriorAbsorption globalTopology taylorPath h).globalPowerLaw.powerLaw =
      taylorPath.expansion.basePowerLaw := by
  rw [selection_from_taylorPathGlobalBergmanRigidity_data_globalPowerLaw]
  rfl

/-- The direct GBR Taylor-path final-selection route exposes the kernel
equality obtained after all Taylor corrections vanish. -/
theorem selection_from_taylorPathGlobalBergmanRigidity_data_kernel_eq_basePowerLaw
    (_channelSelection : ChannelSelection P)
    (_exteriorAbsorption : ExteriorAbsorptionData P)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorPath :
      GlobalBergmanRigidity.TaylorPathInductionHypotheses.{u, v} P)
    (_h : SelectionHypotheses.{u, v} P) :
    P.Kernel = taylorPath.expansion.basePowerLaw.modelKernel :=
  taylorPath.kernel_eq_basePowerLaw

/-- The direct GBR Taylor-path final-selection route exposes the selected
global power-law kernel equality. -/
theorem selection_from_taylorPathGlobalBergmanRigidity_data_kernel_eq_powerLaw
    (_channelSelection : ChannelSelection P)
    (_exteriorAbsorption : ExteriorAbsorptionData P)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorPath :
      GlobalBergmanRigidity.TaylorPathInductionHypotheses.{u, v} P)
    (_h : SelectionHypotheses.{u, v} P) :
    P.Kernel =
      (GlobalBergmanRigidity.taylor_path_global_bergman_rigidity
        taylorPath).powerLaw.modelKernel :=
  taylorPath.toGlobalBergmanPowerLaw_kernel_eq_powerLaw

/-- The direct GBR Taylor-path final-selection route exposes Hermitian
symmetry of the selected reproduction kernel. -/
theorem selection_from_taylorPathGlobalBergmanRigidity_data_kernel_hermitian
    (_channelSelection : ChannelSelection P)
    (_exteriorAbsorption : ExteriorAbsorptionData P)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorPath :
      GlobalBergmanRigidity.TaylorPathInductionHypotheses.{u, v} P)
    (_h : SelectionHypotheses.{u, v} P) (z w : P.Point) :
    P.Kernel w z = star (P.Kernel z w) :=
  GlobalBergmanRigidity.GlobalBergmanPowerLaw.kernel_hermitian
    (GlobalBergmanRigidity.taylor_path_global_bergman_rigidity taylorPath) z w

/-- The direct GBR Taylor-path final-selection route keeps the pointwise
Taylor-correction vanishing theorem. -/
theorem selection_from_taylorPathGlobalBergmanRigidity_data_correctionAt_eq_zero
    (_channelSelection : ChannelSelection P)
    (_exteriorAbsorption : ExteriorAbsorptionData P)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorPath :
      GlobalBergmanRigidity.TaylorPathInductionHypotheses.{u, v} P)
    (_h : SelectionHypotheses.{u, v} P) (J : Nat) :
    taylorPath.expansion.correctionAt J = 0 :=
  taylorPath.correctionAt_eq_zero J

/-- Data-carrying GBR Taylor-path proof route to the structured final
selection data. -/
noncomputable def selection_from_taylorPathRigidityProofData_data
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorData :
      GlobalBergmanRigidity.TaylorPathRigidityProofData.{u, v} P)
    (h : SelectionHypotheses.{u, v} P) :
    SelectionFromLadderData.{u, v} P :=
  selection_from_sources_data
    (ExteriorAbsorptionSource.ofData channelSelection exteriorAbsorption)
    (GlobalPowerLawSource.ofTaylorPathRigidityProofData taylorData)
    globalTopology h

/-- Data-carrying GBR Taylor-path proof route to the paper-facing canonical
`CH²` normalization. -/
noncomputable def selection_from_taylorPathRigidityProofData
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorData :
      GlobalBergmanRigidity.TaylorPathRigidityProofData.{u, v} P)
    (h : SelectionHypotheses.{u, v} P) :
    CanonicallyNormalizedCH2 P :=
  (selection_from_taylorPathRigidityProofData_data channelSelection
    exteriorAbsorption globalTopology taylorData h).canonical

/-- The data-carrying GBR Taylor-path final-selection route keeps the global
power-law package retained by the GBR proof data. -/
theorem selection_from_taylorPathRigidityProofData_data_globalPowerLaw
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorData :
      GlobalBergmanRigidity.TaylorPathRigidityProofData.{u, v} P)
    (h : SelectionHypotheses.{u, v} P) :
    (selection_from_taylorPathRigidityProofData_data channelSelection
      exteriorAbsorption globalTopology taylorData h).globalPowerLaw =
      taylorData.globalPowerLaw :=
  rfl

/-- The data-carrying GBR Taylor-path final-selection route keeps the Taylor
base power-law as the selected global power-law data. -/
theorem selection_from_taylorPathRigidityProofData_data_globalPowerLaw_powerLaw
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorData :
      GlobalBergmanRigidity.TaylorPathRigidityProofData.{u, v} P)
    (h : SelectionHypotheses.{u, v} P) :
    (selection_from_taylorPathRigidityProofData_data channelSelection
      exteriorAbsorption globalTopology taylorData h).globalPowerLaw.powerLaw =
      taylorData.inputs.expansion.basePowerLaw := by
  rw [selection_from_taylorPathRigidityProofData_data_globalPowerLaw,
    taylorData.globalPowerLaw_powerLaw]

/-- The data-carrying GBR Taylor-path final-selection route exposes the kernel
equality obtained after all Taylor corrections vanish. -/
theorem selection_from_taylorPathRigidityProofData_data_kernel_eq_basePowerLaw
    (_channelSelection : ChannelSelection P)
    (_exteriorAbsorption : ExteriorAbsorptionData P)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorData :
      GlobalBergmanRigidity.TaylorPathRigidityProofData.{u, v} P)
    (_h : SelectionHypotheses.{u, v} P) :
    P.Kernel = taylorData.inputs.expansion.basePowerLaw.modelKernel :=
  taylorData.kernel_eq_basePowerLaw

/-- The data-carrying GBR Taylor-path final-selection route exposes the
selected global power-law kernel equality. -/
theorem selection_from_taylorPathRigidityProofData_data_kernel_eq_powerLaw
    (_channelSelection : ChannelSelection P)
    (_exteriorAbsorption : ExteriorAbsorptionData P)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorData :
      GlobalBergmanRigidity.TaylorPathRigidityProofData.{u, v} P)
    (_h : SelectionHypotheses.{u, v} P) :
    P.Kernel = taylorData.globalPowerLaw.powerLaw.modelKernel :=
  taylorData.globalPowerLaw_kernel_eq_powerLaw

/-- The data-carrying GBR Taylor-path final-selection route exposes Hermitian
symmetry of the selected reproduction kernel. -/
theorem selection_from_taylorPathRigidityProofData_data_kernel_hermitian
    (_channelSelection : ChannelSelection P)
    (_exteriorAbsorption : ExteriorAbsorptionData P)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorData :
      GlobalBergmanRigidity.TaylorPathRigidityProofData.{u, v} P)
    (_h : SelectionHypotheses.{u, v} P) (z w : P.Point) :
    P.Kernel w z = star (P.Kernel z w) :=
  GlobalBergmanRigidity.GlobalBergmanPowerLaw.kernel_hermitian
    taylorData.globalPowerLaw z w

/-- The data-carrying GBR Taylor-path final-selection route keeps the pointwise
Taylor-correction vanishing theorem. -/
theorem selection_from_taylorPathRigidityProofData_data_correctionAt_eq_zero
    (_channelSelection : ChannelSelection P)
    (_exteriorAbsorption : ExteriorAbsorptionData P)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorData :
      GlobalBergmanRigidity.TaylorPathRigidityProofData.{u, v} P)
    (_h : SelectionHypotheses.{u, v} P) (J : Nat) :
    taylorData.inputs.expansion.correctionAt J = 0 :=
  taylorData.correctionAt_eq_zero J

/-- Section 8 exterior-absorption plus GBR radial-weight route to structured
final selection data. -/
noncomputable def selection_from_exterior_absorption_globalRadialWeight_data
    {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (globalWeight : GlobalBergmanRigidity.GlobalRadialWeight P)
    (h : SelectionHypotheses.{u, v} P) :
    SelectionFromLadderData.{u, v} P :=
  selection_from_sources_data
    (ExteriorAbsorptionSource.ofExteriorAbsorptionHypotheses hAbs)
    (GlobalPowerLawSource.ofGlobalRadialWeight globalWeight)
    globalTopology h

/-- Section 8 exterior-absorption plus GBR radial-weight route to the
paper-facing canonical `CH²` normalization. -/
noncomputable def selection_from_exterior_absorption_globalRadialWeight
    {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (globalWeight : GlobalBergmanRigidity.GlobalRadialWeight P)
    (h : SelectionHypotheses.{u, v} P) :
    CanonicallyNormalizedCH2 P :=
  (selection_from_exterior_absorption_globalRadialWeight_data hAbs
    globalTopology globalWeight h).canonical

/-- The Section 8 plus direct GBR radial-weight route keeps the global
power-law package selected by GBR.1. -/
theorem selection_from_exterior_absorption_globalRadialWeight_data_globalPowerLaw
    {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (globalWeight : GlobalBergmanRigidity.GlobalRadialWeight P)
    (h : SelectionHypotheses.{u, v} P) :
    (selection_from_exterior_absorption_globalRadialWeight_data hAbs
      globalTopology globalWeight h).globalPowerLaw =
      GlobalBergmanRigidity.global_radial_weight_rigidity globalWeight :=
  rfl

/-- The Section 8 plus direct GBR radial-weight route keeps the selected
radial-weight power-law data. -/
theorem
    selection_from_exterior_absorption_globalRadialWeight_data_globalPowerLaw_powerLaw
    {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (globalWeight : GlobalBergmanRigidity.GlobalRadialWeight P)
    (h : SelectionHypotheses.{u, v} P) :
    (selection_from_exterior_absorption_globalRadialWeight_data hAbs
      globalTopology globalWeight h).globalPowerLaw.powerLaw =
      globalWeight.radialWeight.powerLaw := by
  rw [selection_from_exterior_absorption_globalRadialWeight_data_globalPowerLaw]
  rfl

/-- The Section 8 plus direct GBR radial-weight route exposes the selected
power-law kernel equality. -/
theorem selection_from_exterior_absorption_globalRadialWeight_data_kernel_eq_powerLaw
    {A : SectionAbsorptionForm P}
    (_hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (globalWeight : GlobalBergmanRigidity.GlobalRadialWeight P)
    (_h : SelectionHypotheses.{u, v} P) :
    P.Kernel =
      (GlobalBergmanRigidity.global_radial_weight_rigidity
        globalWeight).powerLaw.modelKernel :=
  (GlobalBergmanRigidity.global_radial_weight_rigidity
    globalWeight).kernel_eq_powerLaw

/-- The Section 8 plus direct GBR radial-weight route exposes Hermitian
symmetry of the selected reproduction kernel. -/
theorem selection_from_exterior_absorption_globalRadialWeight_data_kernel_hermitian
    {A : SectionAbsorptionForm P}
    (_hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (globalWeight : GlobalBergmanRigidity.GlobalRadialWeight P)
    (_h : SelectionHypotheses.{u, v} P) (z w : P.Point) :
    P.Kernel w z = star (P.Kernel z w) :=
  GlobalBergmanRigidity.GlobalBergmanPowerLaw.kernel_hermitian
    (GlobalBergmanRigidity.global_radial_weight_rigidity globalWeight) z w

/-- Section 8 exterior-absorption plus data-carrying GBR.1 radial-weight proof
route to structured final selection data. -/
noncomputable def
    selection_from_exterior_absorption_radialWeightRigidityProofData_data
    {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (radialData : GlobalBergmanRigidity.RadialWeightRigidityProofData P)
    (h : SelectionHypotheses.{u, v} P) :
    SelectionFromLadderData.{u, v} P :=
  selection_from_sources_data
    (ExteriorAbsorptionSource.ofExteriorAbsorptionHypotheses hAbs)
    (GlobalPowerLawSource.ofRadialWeightRigidityProofData radialData)
    globalTopology h

/-- Section 8 exterior-absorption plus data-carrying GBR.1 radial-weight proof
route to the paper-facing canonical `CH²` normalization. -/
noncomputable def
    selection_from_exterior_absorption_radialWeightRigidityProofData
    {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (radialData : GlobalBergmanRigidity.RadialWeightRigidityProofData P)
    (h : SelectionHypotheses.{u, v} P) :
    CanonicallyNormalizedCH2 P :=
  (selection_from_exterior_absorption_radialWeightRigidityProofData_data hAbs
    globalTopology radialData h).canonical

/-- The Section 8 plus data-carrying GBR radial-weight route keeps the global
power-law package retained by the GBR proof data. -/
theorem
    selection_from_exterior_absorption_radialWeightRigidityProofData_data_globalPowerLaw
    {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (radialData : GlobalBergmanRigidity.RadialWeightRigidityProofData P)
    (h : SelectionHypotheses.{u, v} P) :
    (selection_from_exterior_absorption_radialWeightRigidityProofData_data hAbs
      globalTopology radialData h).globalPowerLaw =
      radialData.globalPowerLaw :=
  rfl

/-- The Section 8 plus data-carrying GBR radial-weight route keeps the
radial-weight power law as the selected global power-law data. -/
theorem
    selection_from_exterior_absorption_radialWeightRigidityProofData_data_globalPowerLaw_powerLaw
    {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (radialData : GlobalBergmanRigidity.RadialWeightRigidityProofData P)
    (h : SelectionHypotheses.{u, v} P) :
    (selection_from_exterior_absorption_radialWeightRigidityProofData_data hAbs
      globalTopology radialData h).globalPowerLaw.powerLaw =
      radialData.radialWeight.powerLaw := by
  rw [selection_from_exterior_absorption_radialWeightRigidityProofData_data_globalPowerLaw,
    radialData.globalPowerLaw_powerLaw]

/-- The Section 8 plus data-carrying GBR radial-weight route exposes the
kernel equality selected by the radial-weight rigidity proof. -/
theorem
    selection_from_exterior_absorption_radialWeightRigidityProofData_data_kernel_eq_powerLaw
    {A : SectionAbsorptionForm P}
    (_hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (radialData : GlobalBergmanRigidity.RadialWeightRigidityProofData P)
    (_h : SelectionHypotheses.{u, v} P) :
    P.Kernel = radialData.globalPowerLaw.powerLaw.modelKernel :=
  radialData.kernel_eq_powerLaw

/-- The Section 8 plus data-carrying GBR radial-weight route exposes
Hermitian symmetry of the selected reproduction kernel. -/
theorem
    selection_from_exterior_absorption_radialWeightRigidityProofData_data_kernel_hermitian
    {A : SectionAbsorptionForm P}
    (_hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (radialData : GlobalBergmanRigidity.RadialWeightRigidityProofData P)
    (_h : SelectionHypotheses.{u, v} P) (z w : P.Point) :
    P.Kernel w z = star (P.Kernel z w) :=
  radialData.kernel_hermitian z w

/-- Section 8 exterior-absorption plus GBR Taylor-path route to structured
final selection data. -/
noncomputable def
    selection_from_exterior_absorption_taylorPathGlobalBergmanRigidity_data
    {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorPath :
      GlobalBergmanRigidity.TaylorPathInductionHypotheses.{u, v} P)
    (h : SelectionHypotheses.{u, v} P) :
    SelectionFromLadderData.{u, v} P :=
  selection_from_sources_data
    (ExteriorAbsorptionSource.ofExteriorAbsorptionHypotheses hAbs)
    (GlobalPowerLawSource.ofTaylorPathGlobalBergmanRigidity taylorPath)
    globalTopology h

/-- Section 8 exterior-absorption plus GBR Taylor-path route to the
paper-facing canonical `CH²` normalization. -/
noncomputable def
    selection_from_exterior_absorption_taylorPathGlobalBergmanRigidity
    {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorPath :
      GlobalBergmanRigidity.TaylorPathInductionHypotheses.{u, v} P)
    (h : SelectionHypotheses.{u, v} P) :
    CanonicallyNormalizedCH2 P :=
  (selection_from_exterior_absorption_taylorPathGlobalBergmanRigidity_data hAbs
    globalTopology taylorPath h).canonical

/-- The Section 8 plus direct GBR Taylor-path route keeps the global power-law
package selected by GBR.6. -/
theorem
    selection_from_exterior_absorption_taylorPathGlobalBergmanRigidity_data_globalPowerLaw
    {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorPath :
      GlobalBergmanRigidity.TaylorPathInductionHypotheses.{u, v} P)
    (h : SelectionHypotheses.{u, v} P) :
    (selection_from_exterior_absorption_taylorPathGlobalBergmanRigidity_data hAbs
      globalTopology taylorPath h).globalPowerLaw =
      GlobalBergmanRigidity.taylor_path_global_bergman_rigidity taylorPath :=
  rfl

/-- The Section 8 plus direct GBR Taylor-path route keeps the Taylor base
power-law as the selected global power-law data. -/
theorem
    selection_from_exterior_absorption_taylorPathGlobalBergmanRigidity_data_globalPowerLaw_powerLaw
    {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorPath :
      GlobalBergmanRigidity.TaylorPathInductionHypotheses.{u, v} P)
    (h : SelectionHypotheses.{u, v} P) :
    (selection_from_exterior_absorption_taylorPathGlobalBergmanRigidity_data hAbs
      globalTopology taylorPath h).globalPowerLaw.powerLaw =
      taylorPath.expansion.basePowerLaw := by
  rw [selection_from_exterior_absorption_taylorPathGlobalBergmanRigidity_data_globalPowerLaw]
  rfl

/-- The Section 8 plus direct GBR Taylor-path route exposes the kernel
equality obtained after all Taylor corrections vanish. -/
theorem
    selection_from_exterior_absorption_taylorPathGlobalBergmanRigidity_data_kernel_eq_basePowerLaw
    {A : SectionAbsorptionForm P}
    (_hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorPath :
      GlobalBergmanRigidity.TaylorPathInductionHypotheses.{u, v} P)
    (_h : SelectionHypotheses.{u, v} P) :
    P.Kernel = taylorPath.expansion.basePowerLaw.modelKernel :=
  taylorPath.kernel_eq_basePowerLaw

/-- The Section 8 plus direct GBR Taylor-path route exposes the selected
global power-law kernel equality. -/
theorem
    selection_from_exterior_absorption_taylorPathGlobalBergmanRigidity_data_kernel_eq_powerLaw
    {A : SectionAbsorptionForm P}
    (_hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorPath :
      GlobalBergmanRigidity.TaylorPathInductionHypotheses.{u, v} P)
    (_h : SelectionHypotheses.{u, v} P) :
    P.Kernel =
      (GlobalBergmanRigidity.taylor_path_global_bergman_rigidity
        taylorPath).powerLaw.modelKernel :=
  taylorPath.toGlobalBergmanPowerLaw_kernel_eq_powerLaw

/-- The Section 8 plus direct GBR Taylor-path route exposes Hermitian symmetry
of the selected reproduction kernel. -/
theorem
    selection_from_exterior_absorption_taylorPathGlobalBergmanRigidity_data_kernel_hermitian
    {A : SectionAbsorptionForm P}
    (_hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorPath :
      GlobalBergmanRigidity.TaylorPathInductionHypotheses.{u, v} P)
    (_h : SelectionHypotheses.{u, v} P) (z w : P.Point) :
    P.Kernel w z = star (P.Kernel z w) :=
  GlobalBergmanRigidity.GlobalBergmanPowerLaw.kernel_hermitian
    (GlobalBergmanRigidity.taylor_path_global_bergman_rigidity taylorPath) z w

/-- The Section 8 plus direct GBR Taylor-path route keeps the pointwise
Taylor-correction vanishing theorem. -/
theorem
    selection_from_exterior_absorption_taylorPathGlobalBergmanRigidity_data_correctionAt_eq_zero
    {A : SectionAbsorptionForm P}
    (_hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorPath :
      GlobalBergmanRigidity.TaylorPathInductionHypotheses.{u, v} P)
    (_h : SelectionHypotheses.{u, v} P) (J : Nat) :
    taylorPath.expansion.correctionAt J = 0 :=
  taylorPath.correctionAt_eq_zero J

/-- Section 8 exterior-absorption plus data-carrying GBR Taylor-path proof
route to structured final selection data. -/
noncomputable def
    selection_from_exterior_absorption_taylorPathRigidityProofData_data
    {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorData :
      GlobalBergmanRigidity.TaylorPathRigidityProofData.{u, v} P)
    (h : SelectionHypotheses.{u, v} P) :
    SelectionFromLadderData.{u, v} P :=
  selection_from_sources_data
    (ExteriorAbsorptionSource.ofExteriorAbsorptionHypotheses hAbs)
    (GlobalPowerLawSource.ofTaylorPathRigidityProofData taylorData)
    globalTopology h

/-- Section 8 exterior-absorption plus data-carrying GBR Taylor-path proof
route to the paper-facing canonical `CH²` normalization. -/
noncomputable def
    selection_from_exterior_absorption_taylorPathRigidityProofData
    {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorData :
      GlobalBergmanRigidity.TaylorPathRigidityProofData.{u, v} P)
    (h : SelectionHypotheses.{u, v} P) :
    CanonicallyNormalizedCH2 P :=
  (selection_from_exterior_absorption_taylorPathRigidityProofData_data hAbs
    globalTopology taylorData h).canonical

/-- The Section 8 plus data-carrying GBR Taylor-path route keeps the global
power-law package retained by the GBR proof data. -/
theorem
    selection_from_exterior_absorption_taylorPathRigidityProofData_data_globalPowerLaw
    {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorData :
      GlobalBergmanRigidity.TaylorPathRigidityProofData.{u, v} P)
    (h : SelectionHypotheses.{u, v} P) :
    (selection_from_exterior_absorption_taylorPathRigidityProofData_data hAbs
      globalTopology taylorData h).globalPowerLaw =
      taylorData.globalPowerLaw :=
  rfl

/-- The Section 8 plus data-carrying GBR Taylor-path route keeps the Taylor
base power-law as the selected global power-law data. -/
theorem
    selection_from_exterior_absorption_taylorPathRigidityProofData_data_globalPowerLaw_powerLaw
    {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorData :
      GlobalBergmanRigidity.TaylorPathRigidityProofData.{u, v} P)
    (h : SelectionHypotheses.{u, v} P) :
    (selection_from_exterior_absorption_taylorPathRigidityProofData_data hAbs
      globalTopology taylorData h).globalPowerLaw.powerLaw =
      taylorData.inputs.expansion.basePowerLaw := by
  rw [selection_from_exterior_absorption_taylorPathRigidityProofData_data_globalPowerLaw,
    taylorData.globalPowerLaw_powerLaw]

/-- The Section 8 plus data-carrying GBR Taylor-path route exposes the kernel
equality obtained after all Taylor corrections vanish. -/
theorem
    selection_from_exterior_absorption_taylorPathRigidityProofData_data_kernel_eq_basePowerLaw
    {A : SectionAbsorptionForm P}
    (_hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorData :
      GlobalBergmanRigidity.TaylorPathRigidityProofData.{u, v} P)
    (_h : SelectionHypotheses.{u, v} P) :
    P.Kernel = taylorData.inputs.expansion.basePowerLaw.modelKernel :=
  taylorData.kernel_eq_basePowerLaw

/-- The Section 8 plus data-carrying GBR Taylor-path route exposes the
selected global power-law kernel equality. -/
theorem
    selection_from_exterior_absorption_taylorPathRigidityProofData_data_kernel_eq_powerLaw
    {A : SectionAbsorptionForm P}
    (_hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorData :
      GlobalBergmanRigidity.TaylorPathRigidityProofData.{u, v} P)
    (_h : SelectionHypotheses.{u, v} P) :
    P.Kernel = taylorData.globalPowerLaw.powerLaw.modelKernel :=
  taylorData.globalPowerLaw_kernel_eq_powerLaw

/-- The Section 8 plus data-carrying GBR Taylor-path route exposes Hermitian
symmetry of the selected reproduction kernel. -/
theorem
    selection_from_exterior_absorption_taylorPathRigidityProofData_data_kernel_hermitian
    {A : SectionAbsorptionForm P}
    (_hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorData :
      GlobalBergmanRigidity.TaylorPathRigidityProofData.{u, v} P)
    (_h : SelectionHypotheses.{u, v} P) (z w : P.Point) :
    P.Kernel w z = star (P.Kernel z w) :=
  GlobalBergmanRigidity.GlobalBergmanPowerLaw.kernel_hermitian
    taylorData.globalPowerLaw z w

/-- The Section 8 plus data-carrying GBR Taylor-path route keeps the pointwise
Taylor-correction vanishing theorem. -/
theorem
    selection_from_exterior_absorption_taylorPathRigidityProofData_data_correctionAt_eq_zero
    {A : SectionAbsorptionForm P}
    (_hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (taylorData :
      GlobalBergmanRigidity.TaylorPathRigidityProofData.{u, v} P)
    (_h : SelectionHypotheses.{u, v} P) (J : Nat) :
    taylorData.inputs.expansion.correctionAt J = 0 :=
  taylorData.correctionAt_eq_zero J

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

/-- Closed-form Euclidean-ball route to the structured final selection data. -/
noncomputable def selection_from_closedFormEuclideanBall_data
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (h : SelectionHypotheses.{u, v} P) :
    SelectionFromLadderData.{u, v} P :=
  selection_from_sources_data
    (ExteriorAbsorptionSource.ofData channelSelection exteriorAbsorption)
    (GlobalPowerLawSource.ofClosedFormEuclideanBall closedForm)
    globalTopology h

/-- Closed-form Euclidean-ball route to the paper-facing canonical `CH²`
normalization. -/
noncomputable def selection_from_closedFormEuclideanBall
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (h : SelectionHypotheses.{u, v} P) :
    CanonicallyNormalizedCH2 P :=
  (selection_from_closedFormEuclideanBall_data channelSelection
    exteriorAbsorption globalTopology closedForm h).canonical

/-- The closed-form Euclidean-ball final-selection route keeps the GBR global
power-law package imported from the closed-form kernel. -/
theorem selection_from_closedFormEuclideanBall_data_globalPowerLaw
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (h : SelectionHypotheses.{u, v} P) :
    (selection_from_closedFormEuclideanBall_data channelSelection
      exteriorAbsorption globalTopology closedForm h).globalPowerLaw =
      GlobalBergmanRigidity.GlobalBergmanPowerLaw.ofClosedFormEuclideanBall
        closedForm :=
  rfl

/-- The closed-form Euclidean-ball final-selection route keeps the closed-form
power-law data selected by GBR. -/
theorem selection_from_closedFormEuclideanBall_data_globalPowerLaw_powerLaw
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (h : SelectionHypotheses.{u, v} P) :
    (selection_from_closedFormEuclideanBall_data channelSelection
      exteriorAbsorption globalTopology closedForm h).globalPowerLaw.powerLaw =
      GlobalBergmanRigidity.BergmanPowerLawData.ofClosedFormEuclideanBall
        closedForm := by
  rw [selection_from_closedFormEuclideanBall_data_globalPowerLaw]
  rfl

/-- The closed-form Euclidean-ball final-selection route exposes the selected
global power-law kernel equality. -/
theorem selection_from_closedFormEuclideanBall_data_kernel_eq_powerLaw
    (_channelSelection : ChannelSelection P)
    (_exteriorAbsorption : ExteriorAbsorptionData P)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (_h : SelectionHypotheses.{u, v} P) :
    P.Kernel =
      (GlobalBergmanRigidity.GlobalBergmanPowerLaw.ofClosedFormEuclideanBall
        closedForm).powerLaw.modelKernel :=
  (GlobalBergmanRigidity.GlobalBergmanPowerLaw.ofClosedFormEuclideanBall
    closedForm).kernel_eq_powerLaw

/-- The closed-form Euclidean-ball final-selection route exposes Hermitian
symmetry of the selected reproduction kernel. -/
theorem selection_from_closedFormEuclideanBall_data_kernel_hermitian
    (_channelSelection : ChannelSelection P)
    (_exteriorAbsorption : ExteriorAbsorptionData P)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (_h : SelectionHypotheses.{u, v} P) (z w : P.Point) :
    P.Kernel w z = star (P.Kernel z w) :=
  GlobalBergmanRigidity.GlobalBergmanPowerLaw.kernel_hermitian
    (GlobalBergmanRigidity.GlobalBergmanPowerLaw.ofClosedFormEuclideanBall
      closedForm) z w

/-- The closed-form Euclidean-ball final-selection route retains nonvanishing
of the kernel diagonal. -/
theorem selection_from_closedFormEuclideanBall_data_kernel_diag_ne_zero
    (_channelSelection : ChannelSelection P)
    (_exteriorAbsorption : ExteriorAbsorptionData P)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (_h : SelectionHypotheses.{u, v} P) (z : P.Point) :
    P.Kernel z z ≠ 0 :=
  BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData.kernel_diag_ne_zero
    closedForm z

/-- The closed-form Euclidean-ball final-selection route retains the Section 6
Hermitian-contrast kernel formula. -/
theorem selection_from_closedFormEuclideanBall_kernel_eq_complexContrastProfile
    (_channelSelection : ChannelSelection P)
    (_exteriorAbsorption : ExteriorAbsorptionData P)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (_h : SelectionHypotheses.{u, v} P) (z w : P.Point) :
    P.Kernel z w =
      ((1 : Complex) -
          BoundaryScalarObstruction.complexEuclideanBallHermitian
            closedForm.dimension (closedForm.identify z) (closedForm.identify w)) ^
        (-(closedForm.exponent : Int)) :=
  closedFormEuclideanBall_kernel_eq_complexContrastProfile closedForm z w

/-- The closed-form Euclidean-ball final-selection route retains the Section 6
diagonal intrinsic-radius kernel formula. -/
theorem selection_from_closedFormEuclideanBall_kernel_diag_eq_intrinsicRadiusProfile
    (_channelSelection : ChannelSelection P)
    (_exteriorAbsorption : ExteriorAbsorptionData P)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (_h : SelectionHypotheses.{u, v} P) (z : P.Point) :
    P.Kernel z z =
      ((1 : Complex) -
          ((intrinsicRadius closedForm.dimension (closedForm.identify z) ^ 2 : ℝ) :
            Complex)) ^
        (-(closedForm.exponent : Int)) :=
  closedFormEuclideanBall_kernel_diag_eq_intrinsicRadiusProfile closedForm z

/-- Closed-form Euclidean-ball route from BSO boundary rigidity and SOR local
rigidity directly to the structured final selection data. -/
noncomputable def selection_from_boundary_rigidity_closedFormEuclideanBall_data
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (hExact : NonProjectiveExact P)
    (hBoundary :
      BoundaryScalarObstruction.BoundaryRigidityHypotheses.{u, v} P)
    (hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P) :
    SelectionFromLadderData.{u, v} P :=
  selection_from_closedFormEuclideanBall_data channelSelection
    exteriorAbsorption globalTopology closedForm
    (selection_hypotheses_of_boundary_rigidity hExact hBoundary hLocal)

/-- Closed-form Euclidean-ball route from BSO boundary rigidity and the full
SOR monomial-rigidity proof package to the structured final selection data. -/
noncomputable def
    selection_from_boundary_rigidity_closedFormEuclideanBall_data_of_monomialRigidityProofData
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (hExact : NonProjectiveExact P)
    (hBoundary :
      BoundaryScalarObstruction.BoundaryRigidityHypotheses.{u, v} P)
    (sorData : ScalarObstructionRigidity.MonomialRigidityProofData P) :
    SelectionFromLadderData.{u, v} P :=
  selection_from_closedFormEuclideanBall_data channelSelection
    exteriorAbsorption globalTopology closedForm
    (selection_hypotheses_of_boundary_rigidity_monomialRigidityProofData
      hExact hBoundary sorData)

/-- Closed-form Euclidean-ball route from BSO boundary rigidity and SOR local
rigidity directly to the paper-facing canonical `CH²` normalization. -/
noncomputable def selection_from_boundary_rigidity_closedFormEuclideanBall
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (hExact : NonProjectiveExact P)
    (hBoundary :
      BoundaryScalarObstruction.BoundaryRigidityHypotheses.{u, v} P)
    (hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P) :
    CanonicallyNormalizedCH2 P :=
  (selection_from_boundary_rigidity_closedFormEuclideanBall_data
    channelSelection exteriorAbsorption globalTopology closedForm hExact
    hBoundary hLocal).canonical

/-- Closed-form Euclidean-ball route from BSO boundary rigidity and the full
SOR monomial-rigidity proof package to the paper-facing canonical `CH²`
normalization. -/
noncomputable def
    selection_from_boundary_rigidity_closedFormEuclideanBall_of_monomialRigidityProofData
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (hExact : NonProjectiveExact P)
    (hBoundary :
      BoundaryScalarObstruction.BoundaryRigidityHypotheses.{u, v} P)
    (sorData : ScalarObstructionRigidity.MonomialRigidityProofData P) :
    CanonicallyNormalizedCH2 P :=
  (selection_from_boundary_rigidity_closedFormEuclideanBall_data_of_monomialRigidityProofData
    channelSelection exteriorAbsorption globalTopology closedForm hExact
    hBoundary sorData).canonical

/-- Closed-form Euclidean-ball route from data-carrying BSO proof data and SOR
local rigidity directly to the structured final selection data. -/
noncomputable def
    selection_from_boundaryRigidityProofData_closedFormEuclideanBall_data
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (hExact : NonProjectiveExact P)
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P) :
    SelectionFromLadderData.{u, v} P :=
  selection_from_sources_data_of_hypothesesData
    (ExteriorAbsorptionSource.ofData channelSelection exteriorAbsorption)
    (GlobalPowerLawSource.ofClosedFormEuclideanBall closedForm) globalTopology
    (selection_hypotheses_data_of_boundaryRigidityProofData hExact bsoData
      hLocal)

/-- Closed-form Euclidean-ball route from data-carrying BSO and SOR proof
packages directly to the structured final selection data. -/
noncomputable def
    selection_from_boundaryRigidityProofData_closedFormEuclideanBall_data_of_monomialRigidityProofData
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (hExact : NonProjectiveExact P)
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (sorData : ScalarObstructionRigidity.MonomialRigidityProofData P) :
    SelectionFromLadderData.{u, v} P :=
  selection_from_sources_data_of_hypothesesData
    (ExteriorAbsorptionSource.ofData channelSelection exteriorAbsorption)
    (GlobalPowerLawSource.ofClosedFormEuclideanBall closedForm) globalTopology
    (selection_hypotheses_data_of_boundaryRigidityProofData_monomialRigidityProofData
      hExact bsoData sorData)

/-- Closed-form Euclidean-ball route from data-carrying BSO proof data and SOR
local rigidity to the paper-facing canonical `CH²` normalization. -/
noncomputable def
    selection_from_boundaryRigidityProofData_closedFormEuclideanBall
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (hExact : NonProjectiveExact P)
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P) :
    CanonicallyNormalizedCH2 P :=
  (selection_from_boundaryRigidityProofData_closedFormEuclideanBall_data
    channelSelection exteriorAbsorption globalTopology closedForm hExact
    bsoData hLocal).canonical

/-- Closed-form Euclidean-ball route from data-carrying BSO and SOR proof
packages to the paper-facing canonical `CH²` normalization. -/
noncomputable def
    selection_from_boundaryRigidityProofData_closedFormEuclideanBall_of_monomialRigidityProofData
    (channelSelection : ChannelSelection P)
    (exteriorAbsorption : ExteriorAbsorptionData P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (hExact : NonProjectiveExact P)
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (sorData : ScalarObstructionRigidity.MonomialRigidityProofData P) :
    CanonicallyNormalizedCH2 P :=
  (selection_from_boundaryRigidityProofData_closedFormEuclideanBall_data_of_monomialRigidityProofData
    channelSelection exteriorAbsorption globalTopology closedForm hExact
    bsoData sorData).canonical

/-- The data-carrying BSO/SOR closed-form route exposes the retained BSO
boundary-model kernel equality. -/
theorem
    selection_from_boundaryRigidityProofData_closedFormEuclideanBall_boundaryKernel_eq_powerLaw
    (_channelSelection : ChannelSelection P)
    (_exteriorAbsorption : ExteriorAbsorptionData P)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (_closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (_hExact : NonProjectiveExact P)
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (_hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P) :
    P.Kernel = bsoData.boundaryModel.powerLaw.modelKernel :=
  bsoData.boundaryModel.kernel_eq_powerLaw

/-- The data-carrying BSO/SOR closed-form route rejects holomorphic
nonconstant boundary deformations through the retained BSO proof data. -/
theorem
    selection_from_boundaryRigidityProofData_closedFormEuclideanBall_rejectsHolomorphicBoundaryDeformation
    (_channelSelection : ChannelSelection P)
    (_exteriorAbsorption : ExteriorAbsorptionData P)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (_closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (_hExact : NonProjectiveExact P)
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (_hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P)
    (H : BoundaryScalarObstruction.HolomorphicBoundaryDeformation.{u, v} P) :
    False :=
  bsoData.boundaryModel_rejectsHolomorphicBoundaryDeformation H

/-- The data-carrying BSO/SOR closed-form route keeps the supplied SOR local
rigidity rejection of constant first variations. -/
theorem
    selection_from_boundaryRigidityProofData_closedFormEuclideanBall_rejectsConstantFirstVariation_of_localRigidity
    (_channelSelection : ChannelSelection P)
    (_exteriorAbsorption : ExteriorAbsorptionData P)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (_closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (_hExact : NonProjectiveExact P)
    (_bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P)
    (perturbation :
      ScalarObstructionRigidity.NontrivialHolomorphicPerturbation P) :
    ¬ ScalarObstructionRigidity.ConstantFirstVariationAtLowestMode perturbation :=
  hLocal.rejectsConstantFirstVariation perturbation

/-- The fully packaged BSO/SOR closed-form route exposes the retained BSO
boundary-model kernel equality. -/
theorem
    selection_from_boundaryRigidityProofData_closedFormEuclideanBall_monomialRigidityProofData_boundaryKernel_eq_powerLaw
    (_channelSelection : ChannelSelection P)
    (_exteriorAbsorption : ExteriorAbsorptionData P)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (_closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (_hExact : NonProjectiveExact P)
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (_sorData : ScalarObstructionRigidity.MonomialRigidityProofData P) :
    P.Kernel = bsoData.boundaryModel.powerLaw.modelKernel :=
  bsoData.boundaryModel.kernel_eq_powerLaw

/-- The fully packaged BSO/SOR closed-form route rejects holomorphic
nonconstant boundary deformations through the retained BSO proof data. -/
theorem
    selection_from_boundaryRigidityProofData_closedFormEuclideanBall_monomialRigidityProofData_rejectsHolomorphicBoundaryDeformation
    (_channelSelection : ChannelSelection P)
    (_exteriorAbsorption : ExteriorAbsorptionData P)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (_closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (_hExact : NonProjectiveExact P)
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (_sorData : ScalarObstructionRigidity.MonomialRigidityProofData P)
    (H : BoundaryScalarObstruction.HolomorphicBoundaryDeformation.{u, v} P) :
    False :=
  bsoData.boundaryModel_rejectsHolomorphicBoundaryDeformation H

/-- The fully packaged BSO/SOR closed-form route rejects constant first
variation through the retained SOR monomial-rigidity proof data. -/
theorem
    selection_from_boundaryRigidityProofData_closedFormEuclideanBall_rejectsConstantFirstVariation
    (_channelSelection : ChannelSelection P)
    (_exteriorAbsorption : ExteriorAbsorptionData P)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (_closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (_hExact : NonProjectiveExact P)
    (_bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (sorData : ScalarObstructionRigidity.MonomialRigidityProofData P)
    (perturbation :
      ScalarObstructionRigidity.NontrivialHolomorphicPerturbation P) :
    ¬ ScalarObstructionRigidity.ConstantFirstVariationAtLowestMode perturbation :=
  ScalarObstructionRigidity.MonomialRigidityProofData.rejectsConstantFirstVariationAtLowestMode
    sorData perturbation

/-- The BSO/SOR closed-form final-selection route retains the Section 6
Hermitian-contrast kernel formula. -/
theorem
    selection_from_boundary_rigidity_closedFormEuclideanBall_kernel_eq_complexContrastProfile
    (_channelSelection : ChannelSelection P)
    (_exteriorAbsorption : ExteriorAbsorptionData P)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (_hExact : NonProjectiveExact P)
    (_hBoundary :
      BoundaryScalarObstruction.BoundaryRigidityHypotheses.{u, v} P)
    (_hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P)
    (z w : P.Point) :
    P.Kernel z w =
      ((1 : Complex) -
          BoundaryScalarObstruction.complexEuclideanBallHermitian
            closedForm.dimension (closedForm.identify z) (closedForm.identify w)) ^
        (-(closedForm.exponent : Int)) :=
  closedFormEuclideanBall_kernel_eq_complexContrastProfile closedForm z w

/-- The BSO/SOR closed-form final-selection route retains the Section 6
diagonal intrinsic-radius kernel formula. -/
theorem
    selection_from_boundary_rigidity_closedFormEuclideanBall_kernel_diag_eq_intrinsicRadiusProfile
    (_channelSelection : ChannelSelection P)
    (_exteriorAbsorption : ExteriorAbsorptionData P)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (_hExact : NonProjectiveExact P)
    (_hBoundary :
      BoundaryScalarObstruction.BoundaryRigidityHypotheses.{u, v} P)
    (_hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P)
    (z : P.Point) :
    P.Kernel z z =
      ((1 : Complex) -
          ((intrinsicRadius closedForm.dimension (closedForm.identify z) ^ 2 : ℝ) :
            Complex)) ^
        (-(closedForm.exponent : Int)) :=
  closedFormEuclideanBall_kernel_diag_eq_intrinsicRadiusProfile closedForm z

/-- Section 8 exterior-absorption plus closed-form Euclidean-ball route to the
structured final selection data. -/
noncomputable def selection_from_exterior_absorption_closedFormEuclideanBall_data
    {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (h : SelectionHypotheses.{u, v} P) :
    SelectionFromLadderData.{u, v} P :=
  selection_from_sources_data
    (ExteriorAbsorptionSource.ofExteriorAbsorptionHypotheses hAbs)
    (GlobalPowerLawSource.ofClosedFormEuclideanBall closedForm)
    globalTopology h

/-- Section 8 exterior-absorption plus closed-form Euclidean-ball route to the
paper-facing canonical `CH²` normalization. -/
noncomputable def selection_from_exterior_absorption_closedFormEuclideanBall
    {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (h : SelectionHypotheses.{u, v} P) :
    CanonicallyNormalizedCH2 P :=
  (selection_from_exterior_absorption_closedFormEuclideanBall_data hAbs
    globalTopology closedForm h).canonical

/-- The Section 8 exterior-absorption plus closed-form route keeps the GBR
global power-law package imported from the closed-form kernel. -/
theorem selection_from_exterior_absorption_closedFormEuclideanBall_data_globalPowerLaw
    {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (h : SelectionHypotheses.{u, v} P) :
    (selection_from_exterior_absorption_closedFormEuclideanBall_data hAbs
      globalTopology closedForm h).globalPowerLaw =
      GlobalBergmanRigidity.GlobalBergmanPowerLaw.ofClosedFormEuclideanBall
        closedForm :=
  rfl

/-- The Section 8 exterior-absorption plus closed-form route keeps the
closed-form power-law data selected by GBR. -/
theorem
    selection_from_exterior_absorption_closedFormEuclideanBall_data_globalPowerLaw_powerLaw
    {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (h : SelectionHypotheses.{u, v} P) :
    (selection_from_exterior_absorption_closedFormEuclideanBall_data hAbs
      globalTopology closedForm h).globalPowerLaw.powerLaw =
      GlobalBergmanRigidity.BergmanPowerLawData.ofClosedFormEuclideanBall
        closedForm := by
  rw [selection_from_exterior_absorption_closedFormEuclideanBall_data_globalPowerLaw]
  rfl

/-- The Section 8 exterior-absorption plus closed-form route exposes the
selected global power-law kernel equality. -/
theorem selection_from_exterior_absorption_closedFormEuclideanBall_data_kernel_eq_powerLaw
    {A : SectionAbsorptionForm P}
    (_hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (_h : SelectionHypotheses.{u, v} P) :
    P.Kernel =
      (GlobalBergmanRigidity.GlobalBergmanPowerLaw.ofClosedFormEuclideanBall
        closedForm).powerLaw.modelKernel :=
  (GlobalBergmanRigidity.GlobalBergmanPowerLaw.ofClosedFormEuclideanBall
    closedForm).kernel_eq_powerLaw

/-- The Section 8 exterior-absorption plus closed-form route exposes Hermitian
symmetry of the selected reproduction kernel. -/
theorem selection_from_exterior_absorption_closedFormEuclideanBall_data_kernel_hermitian
    {A : SectionAbsorptionForm P}
    (_hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (_h : SelectionHypotheses.{u, v} P) (z w : P.Point) :
    P.Kernel w z = star (P.Kernel z w) :=
  GlobalBergmanRigidity.GlobalBergmanPowerLaw.kernel_hermitian
    (GlobalBergmanRigidity.GlobalBergmanPowerLaw.ofClosedFormEuclideanBall
      closedForm) z w

/-- The Section 8 exterior-absorption plus closed-form route retains
nonvanishing of the kernel diagonal. -/
theorem selection_from_exterior_absorption_closedFormEuclideanBall_data_kernel_diag_ne_zero
    {A : SectionAbsorptionForm P}
    (_hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (_h : SelectionHypotheses.{u, v} P) (z : P.Point) :
    P.Kernel z z ≠ 0 :=
  BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData.kernel_diag_ne_zero
    closedForm z

/-- The Section 8 exterior-absorption plus closed-form route retains the
Section 6 Hermitian-contrast kernel formula. -/
theorem
    selection_from_exterior_absorption_closedFormEuclideanBall_kernel_eq_complexContrastProfile
    {A : SectionAbsorptionForm P}
    (_hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (_h : SelectionHypotheses.{u, v} P) (z w : P.Point) :
    P.Kernel z w =
      ((1 : Complex) -
          BoundaryScalarObstruction.complexEuclideanBallHermitian
            closedForm.dimension (closedForm.identify z) (closedForm.identify w)) ^
        (-(closedForm.exponent : Int)) :=
  closedFormEuclideanBall_kernel_eq_complexContrastProfile closedForm z w

/-- The Section 8 exterior-absorption plus closed-form route retains the
Section 6 diagonal intrinsic-radius kernel formula. -/
theorem
    selection_from_exterior_absorption_closedFormEuclideanBall_kernel_diag_eq_intrinsicRadiusProfile
    {A : SectionAbsorptionForm P}
    (_hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (_h : SelectionHypotheses.{u, v} P) (z : P.Point) :
    P.Kernel z z =
      ((1 : Complex) -
          ((intrinsicRadius closedForm.dimension (closedForm.identify z) ^ 2 : ℝ) :
            Complex)) ^
        (-(closedForm.exponent : Int)) :=
  closedFormEuclideanBall_kernel_diag_eq_intrinsicRadiusProfile closedForm z

/-- Fully packaged companion route: BSO boundary rigidity, SOR local rigidity,
Section 8 exterior absorption, and the closed-form Euclidean ball produce the
structured final selection data. -/
noncomputable def
    selection_from_boundary_rigidity_exterior_absorption_closedFormEuclideanBall_data
    {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (hExact : NonProjectiveExact P)
    (hBoundary :
      BoundaryScalarObstruction.BoundaryRigidityHypotheses.{u, v} P)
    (hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P) :
    SelectionFromLadderData.{u, v} P :=
  selection_from_exterior_absorption_closedFormEuclideanBall_data hAbs
    globalTopology closedForm
    (selection_hypotheses_of_boundary_rigidity hExact hBoundary hLocal)

/-- Fully packaged companion route: BSO boundary rigidity, the full SOR
monomial-rigidity proof package, Section 8 exterior absorption, and the
closed-form Euclidean ball produce the structured final selection data. -/
noncomputable def
    selection_from_boundary_rigidity_exterior_absorption_closedFormEuclideanBall_data_of_monomialRigidityProofData
    {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (hExact : NonProjectiveExact P)
    (hBoundary :
      BoundaryScalarObstruction.BoundaryRigidityHypotheses.{u, v} P)
    (sorData : ScalarObstructionRigidity.MonomialRigidityProofData P) :
    SelectionFromLadderData.{u, v} P :=
  selection_from_exterior_absorption_closedFormEuclideanBall_data hAbs
    globalTopology closedForm
    (selection_hypotheses_of_boundary_rigidity_monomialRigidityProofData
      hExact hBoundary sorData)

/-- Fully packaged companion route to the paper-facing canonical `CH²`
normalization. -/
noncomputable def
    selection_from_boundary_rigidity_exterior_absorption_closedFormEuclideanBall
    {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (hExact : NonProjectiveExact P)
    (hBoundary :
      BoundaryScalarObstruction.BoundaryRigidityHypotheses.{u, v} P)
    (hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P) :
    CanonicallyNormalizedCH2 P :=
  (selection_from_boundary_rigidity_exterior_absorption_closedFormEuclideanBall_data
    hAbs globalTopology closedForm hExact hBoundary hLocal).canonical

/-- Fully packaged companion route with the full SOR monomial-rigidity proof
package to the paper-facing canonical `CH²` normalization. -/
noncomputable def
    selection_from_boundary_rigidity_exterior_absorption_closedFormEuclideanBall_of_monomialRigidityProofData
    {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (hExact : NonProjectiveExact P)
    (hBoundary :
      BoundaryScalarObstruction.BoundaryRigidityHypotheses.{u, v} P)
    (sorData : ScalarObstructionRigidity.MonomialRigidityProofData P) :
    CanonicallyNormalizedCH2 P :=
  (selection_from_boundary_rigidity_exterior_absorption_closedFormEuclideanBall_data_of_monomialRigidityProofData
    hAbs globalTopology closedForm hExact hBoundary sorData).canonical

/-- Fully packaged companion route from data-carrying BSO proof data, SOR local
rigidity, Section 8 exterior absorption, and the closed-form Euclidean ball to
the structured final selection data. -/
noncomputable def
    selection_from_boundaryRigidityProofData_exterior_absorption_closedFormEuclideanBall_data
    {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (hExact : NonProjectiveExact P)
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P) :
    SelectionFromLadderData.{u, v} P :=
  selection_from_ladder_data_of_hypothesesData
    (paper_ladder_of_exterior_absorption_closedFormEuclideanBall hAbs
      globalTopology closedForm)
    (selection_hypotheses_data_of_boundaryRigidityProofData hExact bsoData
      hLocal)

/-- Fully packaged companion route from data-carrying BSO and SOR proof
packages, Section 8 exterior absorption, and the closed-form Euclidean ball to
the structured final selection data. -/
noncomputable def
    selection_from_boundaryRigidityProofData_exterior_absorption_closedFormEuclideanBall_data_of_monomialRigidityProofData
    {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (hExact : NonProjectiveExact P)
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (sorData : ScalarObstructionRigidity.MonomialRigidityProofData P) :
    SelectionFromLadderData.{u, v} P :=
  selection_from_ladder_data_of_hypothesesData
    (paper_ladder_of_exterior_absorption_closedFormEuclideanBall hAbs
      globalTopology closedForm)
    (selection_hypotheses_data_of_boundaryRigidityProofData_monomialRigidityProofData
      hExact bsoData sorData)

/-- Fully packaged companion route from data-carrying BSO proof data, SOR local
rigidity, Section 8 exterior absorption, and the closed-form Euclidean ball to
the paper-facing canonical `CH²` normalization. -/
noncomputable def
    selection_from_boundaryRigidityProofData_exterior_absorption_closedFormEuclideanBall
    {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (hExact : NonProjectiveExact P)
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P) :
    CanonicallyNormalizedCH2 P :=
  (selection_from_boundaryRigidityProofData_exterior_absorption_closedFormEuclideanBall_data
    hAbs globalTopology closedForm hExact bsoData hLocal).canonical

/-- Fully packaged companion route from data-carrying BSO and SOR proof
packages, Section 8 exterior absorption, and the closed-form Euclidean ball to
the paper-facing canonical `CH²` normalization. -/
noncomputable def
    selection_from_boundaryRigidityProofData_exterior_absorption_closedFormEuclideanBall_of_monomialRigidityProofData
    {A : SectionAbsorptionForm P}
    (hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (hExact : NonProjectiveExact P)
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (sorData : ScalarObstructionRigidity.MonomialRigidityProofData P) :
    CanonicallyNormalizedCH2 P :=
  (selection_from_boundaryRigidityProofData_exterior_absorption_closedFormEuclideanBall_data_of_monomialRigidityProofData
    hAbs globalTopology closedForm hExact bsoData sorData).canonical

/-- The data-carrying BSO/SOR plus Section 8 closed-form route exposes the
retained BSO boundary-model kernel equality. -/
theorem
    selection_from_boundaryRigidityProofData_exterior_absorption_closedFormEuclideanBall_boundaryKernel_eq_powerLaw
    {A : SectionAbsorptionForm P}
    (_hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (_closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (_hExact : NonProjectiveExact P)
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (_hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P) :
    P.Kernel = bsoData.boundaryModel.powerLaw.modelKernel :=
  bsoData.boundaryModel.kernel_eq_powerLaw

/-- The data-carrying BSO/SOR plus Section 8 closed-form route rejects
holomorphic nonconstant boundary deformations through the retained BSO proof
data. -/
theorem
    selection_from_boundaryRigidityProofData_exterior_absorption_closedFormEuclideanBall_rejectsHolomorphicBoundaryDeformation
    {A : SectionAbsorptionForm P}
    (_hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (_closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (_hExact : NonProjectiveExact P)
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (_hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P)
    (H : BoundaryScalarObstruction.HolomorphicBoundaryDeformation.{u, v} P) :
    False :=
  bsoData.boundaryModel_rejectsHolomorphicBoundaryDeformation H

/-- The data-carrying BSO/SOR plus Section 8 closed-form route keeps the
supplied SOR local-rigidity rejection of constant first variations. -/
theorem
    selection_from_boundaryRigidityProofData_exterior_absorption_closedFormEuclideanBall_rejectsConstantFirstVariation_of_localRigidity
    {A : SectionAbsorptionForm P}
    (_hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (_closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (_hExact : NonProjectiveExact P)
    (_bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P)
    (perturbation :
      ScalarObstructionRigidity.NontrivialHolomorphicPerturbation P) :
    ¬ ScalarObstructionRigidity.ConstantFirstVariationAtLowestMode perturbation :=
  hLocal.rejectsConstantFirstVariation perturbation

/-- The fully packaged BSO/SOR plus Section 8 closed-form route exposes the
retained BSO boundary-model kernel equality. -/
theorem
    selection_from_boundaryRigidityProofData_exterior_absorption_closedFormEuclideanBall_monomialRigidityProofData_boundaryKernel_eq_powerLaw
    {A : SectionAbsorptionForm P}
    (_hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (_closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (_hExact : NonProjectiveExact P)
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (_sorData : ScalarObstructionRigidity.MonomialRigidityProofData P) :
    P.Kernel = bsoData.boundaryModel.powerLaw.modelKernel :=
  bsoData.boundaryModel.kernel_eq_powerLaw

/-- The fully packaged BSO/SOR plus Section 8 closed-form route rejects
holomorphic nonconstant boundary deformations through the retained BSO proof
data. -/
theorem
    selection_from_boundaryRigidityProofData_exterior_absorption_closedFormEuclideanBall_monomialRigidityProofData_rejectsHolomorphicBoundaryDeformation
    {A : SectionAbsorptionForm P}
    (_hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (_closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (_hExact : NonProjectiveExact P)
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (_sorData : ScalarObstructionRigidity.MonomialRigidityProofData P)
    (H : BoundaryScalarObstruction.HolomorphicBoundaryDeformation.{u, v} P) :
    False :=
  bsoData.boundaryModel_rejectsHolomorphicBoundaryDeformation H

/-- The fully packaged BSO/SOR plus Section 8 closed-form route rejects
constant first variation through the retained SOR monomial-rigidity proof data. -/
theorem
    selection_from_boundaryRigidityProofData_exterior_absorption_closedFormEuclideanBall_rejectsConstantFirstVariation
    {A : SectionAbsorptionForm P}
    (_hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (_closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (_hExact : NonProjectiveExact P)
    (_bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (sorData : ScalarObstructionRigidity.MonomialRigidityProofData P)
    (perturbation :
      ScalarObstructionRigidity.NontrivialHolomorphicPerturbation P) :
    ¬ ScalarObstructionRigidity.ConstantFirstVariationAtLowestMode perturbation :=
  ScalarObstructionRigidity.MonomialRigidityProofData.rejectsConstantFirstVariationAtLowestMode
    sorData perturbation

/-- The fully packaged companion plus Section 8 closed-form route retains the
Section 6 Hermitian-contrast kernel formula. -/
theorem
    selection_from_boundary_rigidity_exterior_absorption_closedFormEuclideanBall_kernel_eq_complexContrastProfile
    {A : SectionAbsorptionForm P}
    (_hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (_hExact : NonProjectiveExact P)
    (_hBoundary :
      BoundaryScalarObstruction.BoundaryRigidityHypotheses.{u, v} P)
    (_hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P)
    (z w : P.Point) :
    P.Kernel z w =
      ((1 : Complex) -
          BoundaryScalarObstruction.complexEuclideanBallHermitian
            closedForm.dimension (closedForm.identify z) (closedForm.identify w)) ^
        (-(closedForm.exponent : Int)) :=
  closedFormEuclideanBall_kernel_eq_complexContrastProfile closedForm z w

/-- The fully packaged companion plus Section 8 closed-form route retains the
Section 6 diagonal intrinsic-radius kernel formula. -/
theorem
    selection_from_boundary_rigidity_exterior_absorption_closedFormEuclideanBall_kernel_diag_eq_intrinsicRadiusProfile
    {A : SectionAbsorptionForm P}
    (_hAbs : ExteriorAbsorptionHypotheses.{u, v} P A)
    (_globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (_hExact : NonProjectiveExact P)
    (_hBoundary :
      BoundaryScalarObstruction.BoundaryRigidityHypotheses.{u, v} P)
    (_hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P)
    (z : P.Point) :
    P.Kernel z z =
      ((1 : Complex) -
          ((intrinsicRadius closedForm.dimension (closedForm.identify z) ^ 2 : ℝ) :
            Complex)) ^
        (-(closedForm.exponent : Int)) :=
  closedFormEuclideanBall_kernel_diag_eq_intrinsicRadiusProfile closedForm z

end NoFreeParameters
end Drk
