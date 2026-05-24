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

/-- Data-carrying version of the FPL hyperbolic Bergman class.

This structure keeps the concrete BSO-selected model available for routes that
need definitional access to the kernel, contact residue, or deformation-rigidity
witnesses, while SOR supplies the local scalar-rigidity component. -/
structure HyperbolicBergmanClassData (P : ReproductionProblem) where
  boundaryPowerLawModel :
    BoundaryScalarObstruction.BoundaryBergmanPowerLawModel.{u, v} P
  localScalarRigidity : ScalarObstructionRigidity.LocalScalarObstructionRigidity P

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
  hyperbolicData : HyperbolicBergmanClassData.{u, v} P
  globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P
  geometry : ReproductionGeometry P

/-- The local/global model has been identified globally as complex hyperbolic. -/
abbrev GloballyIdentifiedCH2 (P : ReproductionProblem) : Type _ :=
  GlobalCH2IdentificationData P

/-- Data saying that the global complex-hyperbolic model has the canonical FPL
normalization. -/
structure CanonicalCH2NormalizationData (P : ReproductionProblem) where
  globalIdentification : GlobalCH2IdentificationData.{u, v} P

/-- Build the global complex-hyperbolic identification from the curvature
normalization, the local hyperbolic Bergman class, the global topology/domain
inputs, and the geometric realization carrying the Kähler potential. -/
def global_ch2_identification {P : ReproductionProblem}
    (curvature : CurvatureNormalized P)
    (hyperbolicData : HyperbolicBergmanClassData.{u, v} P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (geometry : ReproductionGeometry P) :
    GloballyIdentifiedCH2 P where
  curvature := curvature
  hyperbolicData := hyperbolicData
  globalTopology := globalTopology
  geometry := geometry

/-- Rigidity fixes canonical complex hyperbolic geometry. -/
abbrev CanonicallyNormalizedCH2 (P : ReproductionProblem) : Type _ :=
  CanonicalCH2NormalizationData P

namespace CanonicalCH2NormalizationData

variable {P : ReproductionProblem} (C : CanonicalCH2NormalizationData P)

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
    (globalIdentification : GloballyIdentifiedCH2 P) :
    CanonicallyNormalizedCH2 P where
  globalIdentification := globalIdentification

/-- Data-carrying version of the final FPL selection hypotheses.

This structure keeps the concrete BSO/SOR hyperbolic data available for
final-ladder routes that need definitional access to the selected boundary
model. -/
structure SelectionHypothesesData (P : ReproductionProblem) where
  nonProjectiveExact : NonProjectiveExact P
  scalarOnly : ScalarOnlyObstruction.{u, v} P
  hyperbolicData : HyperbolicBergmanClassData.{u, v} P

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
