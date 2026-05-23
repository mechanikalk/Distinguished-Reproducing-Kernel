import Drk.Papers.BoundaryScalarObstruction
import Drk.Papers.GlobalBergmanRigidity
import Drk.Papers.ScalarObstructionRigidity

/-!
# No Free Parameters: Basic Vocabulary

This file starts the formal vocabulary for the fixed point law paper. The first
goal is to make the dependency ladder precise, while postponing heavy analytic
geometry to named hypotheses.
-/

namespace Drk
namespace NoFreeParameters

universe u v

/-- The closure defect is scalar-only.  The ownership of this predicate is now
the boundary scalar-obstruction companion paper. -/
def ScalarOnlyObstruction (P : ReproductionProblem) : Prop :=
  BoundaryScalarObstruction.PurelyScalarBoundaryObstruction.{u, v} P

namespace ScalarOnlyObstruction

variable {P : ReproductionProblem}

/-- FPL scalar-only obstruction says every boundary/contact residue is scalar. -/
theorem boundaryResidue_scalar
    (h : ScalarOnlyObstruction.{u, v} P)
    (R : BoundaryScalarObstruction.BoundaryContactResidue.{u, v} P) :
    R.IsScalar :=
  h R

/-- FPL scalar-only obstruction rules out a non-radial boundary/contact
residue. -/
theorem noNonRadialBoundaryResidue
    (h : ScalarOnlyObstruction.{u, v} P)
    (R : BoundaryScalarObstruction.BoundaryContactResidue.{u, v} P) :
    ¬ R.HasNonRadialWitness := by
  intro hR
  exact BoundaryScalarObstruction.nonradial_factor_spoils_pure_scalarity h R hR

/-- Once boundary factorization is available, scalar-only obstruction forces
every boundary deformation factor to be constant at the obstruction level. -/
theorem deformationConstant_of_factorization
    (h : ScalarOnlyObstruction.{u, v} P)
    (F : BoundaryScalarObstruction.BoundaryFactorizationData.{u, v} P) :
    BoundaryScalarObstruction.BoundaryDeformationFactorConstant.{u, v} P := by
  intro L hL
  exact BoundaryScalarObstruction.nonradial_factor_spoils_pure_scalarity h
    (F.residueOf L) (F.residue_has_nonradial_witness L hL)

/-- Scalar-only obstruction rejects a holomorphic nonconstant boundary
deformation after boundary factorization. -/
theorem rejectsHolomorphicNonconstantDeformation
    (h : ScalarOnlyObstruction.{u, v} P)
    (F : BoundaryScalarObstruction.BoundaryFactorizationData.{u, v} P)
    (H : BoundaryScalarObstruction.HolomorphicBoundaryDeformation.{u, v} P) :
    False :=
  (h.deformationConstant_of_factorization F) H.factor H.isNonRadial

end ScalarOnlyObstruction

/-- All normalization channels collapse to one channel. -/
def SingleNormalizationChannel (P : ReproductionProblem) : Prop :=
  ReproductionChannelUnique P

/-- A concrete universal channel selection gives the FPL single-channel
normalization proposition directly. -/
theorem _root_.Drk.ChannelSelection.toSingleNormalizationChannel
    {P : ReproductionProblem}
    (S : ChannelSelection P) : SingleNormalizationChannel P :=
  S.toReproductionChannelUnique

/-- Admissibility forces the local hyperbolic Bergman class.  This now imports
the local perturbative and boundary selection content from the companion papers. -/
def HyperbolicBergmanClass (P : ReproductionProblem) : Prop :=
  BoundaryScalarObstruction.BoundaryBergmanPowerLawClass.{u, v} P ∧
    ScalarObstructionRigidity.LocalScalarObstructionRigidity P

/-- Data-carrying version of the FPL hyperbolic Bergman class.

The proposition-level `HyperbolicBergmanClass` is useful as a theorem
hypothesis, but it hides the selected boundary model behind a `Nonempty`
wrapper.  This structure keeps the concrete BSO-selected model available for
routes that need definitional access to the kernel, contact residue, or
deformation-rigidity witnesses. -/
structure HyperbolicBergmanClassData (P : ReproductionProblem) where
  boundaryPowerLawModel :
    BoundaryScalarObstruction.BoundaryBergmanPowerLawModel.{u, v} P
  localScalarRigidity : ScalarObstructionRigidity.LocalScalarObstructionRigidity P

namespace HyperbolicBergmanClassData

variable {P : ReproductionProblem}

/-- The data-carrying hyperbolic Bergman package projects to the original
proposition-level class. -/
theorem toHyperbolicBergmanClass
    (D : HyperbolicBergmanClassData.{u, v} P) :
    HyperbolicBergmanClass.{u, v} P :=
  ⟨D.boundaryPowerLawModel.toBoundaryBergmanPowerLawClassProp,
    D.localScalarRigidity⟩

end HyperbolicBergmanClassData

/-- Build the FPL hyperbolic Bergman class from the two companion-paper outputs
that own its content. -/
theorem hyperbolic_bergman_class_of_companions {P : ReproductionProblem}
    (hBoundary :
      BoundaryScalarObstruction.BoundaryBergmanPowerLawClass.{u, v} P)
    (hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P) :
    HyperbolicBergmanClass.{u, v} P :=
  ⟨hBoundary, hLocal⟩

/-- Build the data-carrying FPL hyperbolic Bergman package from a concrete
boundary-selected model and the SOR local-rigidity output. -/
def hyperbolic_bergman_class_data_of_companions {P : ReproductionProblem}
    (boundaryModel :
      BoundaryScalarObstruction.BoundaryBergmanPowerLawModel.{u, v} P)
    (hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P) :
    HyperbolicBergmanClassData.{u, v} P where
  boundaryPowerLawModel := boundaryModel
  localScalarRigidity := hLocal

/-- Source data for the global Bergman power-law side of FPL.

Closed-form, radial-weight, and Taylor-path routes all reduce to this common
object before curvature normalization or final selection is applied. -/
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

/-- The selected global power-law source supplies the kernel equality used by
FPL curvature and final-selection routes. -/
theorem kernel_eq_powerLaw (S : GlobalPowerLawSource P) :
    P.Kernel = S.globalPowerLaw.powerLaw.modelKernel :=
  S.globalPowerLaw.kernel_eq_powerLaw

/-- The selected global power-law source supplies Hermitian symmetry of the
model kernel. -/
theorem kernel_hermitian (S : GlobalPowerLawSource P) (z w : P.Point) :
    P.Kernel w z = star (P.Kernel z w) :=
  S.globalPowerLaw.kernel_hermitian z w

end GlobalPowerLawSource

/-- Data saying that the FPL curvature-forcing layer has selected the canonical
complex-hyperbolic curvature normalization.

The global Bergman power-law package is owned by the GBR companion paper; FPL
adds the dimension-two and curvature-scale conclusions used by the final
selection theorem. -/
structure CurvatureNormalizationData (P : ReproductionProblem) where
  globalPowerLaw : GlobalBergmanRigidity.GlobalBergmanPowerLaw P
  complexDimension : Nat
  complexDimension_eq_two : complexDimension = 2
  curvatureScale : ℝ
  curvatureScale_eq : curvatureScale = (2 : ℝ) / 3
  holomorphicSectionalCurvature : ℝ
  holomorphicSectionalCurvature_eq_neg_one :
    holomorphicSectionalCurvature = -1

/-- The normalization fixes the canonical curvature scale. -/
abbrev CurvatureNormalized (P : ReproductionProblem) : Type :=
  CurvatureNormalizationData P

namespace CurvatureNormalizationData

variable {P : ReproductionProblem} (C : CurvatureNormalizationData P)

/-- Curvature normalization includes the GBR-selected global Bergman power-law
kernel. -/
theorem kernel_eq_powerLaw :
    P.Kernel = C.globalPowerLaw.powerLaw.modelKernel :=
  C.globalPowerLaw.kernel_eq_powerLaw

/-- Curvature normalization inherits Hermitian symmetry of the selected global
power-law kernel. -/
theorem kernel_hermitian (C : CurvatureNormalizationData P) (z w : P.Point) :
    P.Kernel w z = star (P.Kernel z w) :=
  GlobalBergmanRigidity.GlobalBergmanPowerLaw.kernel_hermitian
    C.globalPowerLaw z w

/-- Curvature normalization records the forced complex dimension. -/
theorem complexDimension_forced : C.complexDimension = 2 :=
  C.complexDimension_eq_two

/-- Curvature normalization fixes the scale `2 / 3`. -/
theorem curvatureScale_forced : C.curvatureScale = (2 : ℝ) / 3 :=
  C.curvatureScale_eq

/-- Curvature normalization fixes holomorphic sectional curvature `-1`. -/
theorem holomorphicSectionalCurvature_forced :
    C.holomorphicSectionalCurvature = -1 :=
  C.holomorphicSectionalCurvature_eq_neg_one

end CurvatureNormalizationData

/-- Construct the canonical curvature normalization from the GBR global
power-law package and the FPL dimension-forcing output. -/
noncomputable def curvature_normalization_of_global_powerLaw {P : ReproductionProblem}
    (globalPowerLaw : GlobalBergmanRigidity.GlobalBergmanPowerLaw P)
    (complexDimension : Nat) (dimension_eq_two : complexDimension = 2) :
    CurvatureNormalized P where
  globalPowerLaw := globalPowerLaw
  complexDimension := complexDimension
  complexDimension_eq_two := dimension_eq_two
  curvatureScale := (2 : ℝ) / 3
  curvatureScale_eq := rfl
  holomorphicSectionalCurvature := -1
  holomorphicSectionalCurvature_eq_neg_one := rfl

/-- Construct the canonical curvature normalization from any global power-law
source and the FPL dimension-forcing output. -/
noncomputable def curvature_normalization_of_globalPowerLawSource
    {P : ReproductionProblem}
    (source : GlobalPowerLawSource P)
    (complexDimension : Nat) (dimension_eq_two : complexDimension = 2) :
    CurvatureNormalized P :=
  curvature_normalization_of_global_powerLaw source.globalPowerLaw
    complexDimension dimension_eq_two

/-- Data for the global complex-hyperbolic identification stage.

The global power-law kernel and the global topology/domain package are imported
from the GBR companion layer; FPL adds the local hyperbolic Bergman class, the
geometric realization carrying the logarithmic potential, and the curvature
normalization selected by the theorem ladder. -/
structure GlobalCH2IdentificationData (P : ReproductionProblem) where
  curvature : CurvatureNormalizationData P
  hyperbolicBergman : HyperbolicBergmanClass.{u, v} P
  globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P
  geometry : ReproductionGeometry P

/-- The local/global model has been identified globally as complex hyperbolic. -/
abbrev GloballyIdentifiedCH2 (P : ReproductionProblem) : Type :=
  GlobalCH2IdentificationData.{u, v} P

/-- Data saying that the global complex-hyperbolic model has the canonical FPL
normalization. -/
structure CanonicalCH2NormalizationData (P : ReproductionProblem) where
  globalIdentification : GlobalCH2IdentificationData.{u, v} P

/-- Build the global complex-hyperbolic identification from the curvature
normalization, the local hyperbolic Bergman class, the global topology/domain
inputs, and the geometric realization carrying the Kähler potential. -/
def global_ch2_identification {P : ReproductionProblem}
    (curvature : CurvatureNormalized P)
    (hyperbolicBergman : HyperbolicBergmanClass.{u, v} P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (geometry : ReproductionGeometry P) :
    GloballyIdentifiedCH2.{u, v} P where
  curvature := curvature
  hyperbolicBergman := hyperbolicBergman
  globalTopology := globalTopology
  geometry := geometry

/-- Rigidity fixes canonical complex hyperbolic geometry. -/
abbrev CanonicallyNormalizedCH2 (P : ReproductionProblem) : Type :=
  CanonicalCH2NormalizationData.{u, v} P

namespace CanonicalCH2NormalizationData

variable {P : ReproductionProblem} (C : CanonicalCH2NormalizationData.{u, v} P)

/-- The real dimension associated to the canonical complex-hyperbolic model. -/
def realDimension : Nat :=
  2 * C.globalIdentification.curvature.complexDimension

/-- FPL 13.2: the canonical complex-hyperbolic model has four real dimensions. -/
theorem realDimension_eq_four : C.realDimension = 4 := by
  unfold realDimension
  rw [C.globalIdentification.curvature.complexDimension_eq_two]

end CanonicalCH2NormalizationData

/-- The global complex-hyperbolic identification carries the canonical
normalization data. -/
def canonical_ch2_normalization {P : ReproductionProblem}
    (globalIdentification : GloballyIdentifiedCH2.{u, v} P) :
    CanonicallyNormalizedCH2.{u, v} P where
  globalIdentification := globalIdentification

/-- The package of theorem-ladder hypotheses consumed by the final selection
composition. -/
structure SelectionHypotheses (P : ReproductionProblem) : Prop where
  nonProjectiveExact : NonProjectiveExact P
  scalarOnly : ScalarOnlyObstruction.{u, v} P
  hyperbolicBergman : HyperbolicBergmanClass.{u, v} P

/-- Data-carrying version of the final FPL selection hypotheses.

The proposition-level `SelectionHypotheses` is convenient for theorem
statements, but it hides the selected hyperbolic Bergman package behind a
`HyperbolicBergmanClass`.  This structure keeps the concrete BSO/SOR
hyperbolic data available for final-ladder routes that need definitional
access to the selected boundary model. -/
structure SelectionHypothesesData (P : ReproductionProblem) where
  nonProjectiveExact : NonProjectiveExact P
  scalarOnly : ScalarOnlyObstruction.{u, v} P
  hyperbolicData : HyperbolicBergmanClassData.{u, v} P

namespace SelectionHypothesesData

variable {P : ReproductionProblem} (D : SelectionHypothesesData.{u, v} P)

/-- Forget the concrete hyperbolic data to the proposition-level final
selection hypotheses. -/
theorem toSelectionHypotheses
    (D : SelectionHypothesesData.{u, v} P) :
    SelectionHypotheses.{u, v} P where
  nonProjectiveExact := D.nonProjectiveExact
  scalarOnly := D.scalarOnly
  hyperbolicBergman := D.hyperbolicData.toHyperbolicBergmanClass

end SelectionHypothesesData

/-- Build data-carrying FPL selection hypotheses from a concrete hyperbolic
Bergman package. -/
def selection_hypotheses_data_of_hyperbolicBergmanData
    {P : ReproductionProblem}
    (hExact : NonProjectiveExact P)
    (hScalar : ScalarOnlyObstruction.{u, v} P)
    (hyperbolicData : HyperbolicBergmanClassData.{u, v} P) :
    SelectionHypothesesData.{u, v} P where
  nonProjectiveExact := hExact
  scalarOnly := hScalar
  hyperbolicData := hyperbolicData

end NoFreeParameters
end Drk
