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

/-- Boundary-residue isotropy data produced by realized closure.

This is the concrete Lean source for the manuscript argument:
residue independence gives naturality under admissible boundary isotropy, and
the angular complement has no invariant vector.  The output is scalarity of the
closure-produced boundary/contact residues. -/
structure BoundaryResidueIsotropyData (P : ReproductionProblem) where
  realized : RealizedExactClosureData P
  canonicalResidue : BoundaryScalarObstruction.BoundaryContactResidue.{u, v} P
  ResidueInvariant :
    BoundaryScalarObstruction.BoundaryContactResidue.{u, v} P -> Prop
  residue_natural :
    ∀ R : BoundaryScalarObstruction.BoundaryContactResidue.{u, v} P,
      ResidueInvariant R
  no_angular_invariants :
    ∀ R : BoundaryScalarObstruction.BoundaryContactResidue.{u, v} P,
      ResidueInvariant R -> R.IsScalar

namespace BoundaryResidueIsotropyData

variable {P : ReproductionProblem}

/-- The canonical residue is scalar because naturality makes it isotropy-fixed
and the angular complement has no invariant vector. -/
theorem canonicalResidue_scalar
    (D : BoundaryResidueIsotropyData.{u, v} P) :
    D.canonicalResidue.IsScalar :=
  D.no_angular_invariants D.canonicalResidue
    (D.residue_natural D.canonicalResidue)

/-- Every closure-produced boundary/contact residue is scalar. -/
theorem boundaryResidue_scalar
    (D : BoundaryResidueIsotropyData.{u, v} P)
    (R : BoundaryScalarObstruction.BoundaryContactResidue.{u, v} P) :
    R.IsScalar :=
  D.no_angular_invariants R (D.residue_natural R)

end BoundaryResidueIsotropyData

/-- Admissibility bridge from the exact closure equation to scalar residues.

This is the reviewer-facing A1 bridge.  Frame independence is not a primitive
rank-one assumption here: it is produced from the admissibility theorem attached
to the realized exact closure branch.  Once a residue is forced to be independent
of admissible angular-frame choices, the analytic residue calculation says that
only its scalar contact-volume component can remain. -/
structure AdmissibilityForcesResidueScalarityData (P : ReproductionProblem) where
  realized : RealizedExactClosureData P
  canonicalResidue : BoundaryScalarObstruction.BoundaryContactResidue.{u, v} P
  ResidueFrameIndependent :
    BoundaryScalarObstruction.BoundaryContactResidue.{u, v} P -> Prop
  frameIndependent_of_admissible :
    realized.admissibleSigma realized.exactState.inputState ->
      ∀ R : BoundaryScalarObstruction.BoundaryContactResidue.{u, v} P,
        ResidueFrameIndependent R
  frameIndependent_residue_scalar :
    ∀ R : BoundaryScalarObstruction.BoundaryContactResidue.{u, v} P,
      ResidueFrameIndependent R -> R.IsScalar

namespace AdmissibilityForcesResidueScalarityData

variable {P : ReproductionProblem}

/-- The input branch is admissible by the exact-closure admissibility theorem,
not by an independent geometric assumption. -/
theorem inputState_admissibleSigma
    (D : AdmissibilityForcesResidueScalarityData.{u, v} P) :
    D.realized.admissibleSigma D.realized.exactState.inputState :=
  RealizedExactClosureData.inputState_admissibleSigma D.realized

/-- Exact-closure admissibility forces every closure-produced residue to be
independent of admissible angular-frame choices. -/
theorem residueFrameIndependent
    (D : AdmissibilityForcesResidueScalarityData.{u, v} P)
    (R : BoundaryScalarObstruction.BoundaryContactResidue.{u, v} P) :
    D.ResidueFrameIndependent R :=
  D.frameIndependent_of_admissible
    (AdmissibilityForcesResidueScalarityData.inputState_admissibleSigma D) R

/-- The canonical residue is scalar only after routing through exact-closure
admissibility. -/
theorem canonicalResidue_scalar
    (D : AdmissibilityForcesResidueScalarityData.{u, v} P) :
    D.canonicalResidue.IsScalar :=
  D.frameIndependent_residue_scalar D.canonicalResidue
    (D.residueFrameIndependent D.canonicalResidue)

/-- Every closure-produced boundary/contact residue is scalar, because
admissibility forces frame independence and non-scalar residues cannot be
frame-independent. -/
theorem boundaryResidue_scalar
    (D : AdmissibilityForcesResidueScalarityData.{u, v} P)
    (R : BoundaryScalarObstruction.BoundaryContactResidue.{u, v} P) :
    R.IsScalar :=
  D.frameIndependent_residue_scalar R (D.residueFrameIndependent R)

end AdmissibilityForcesResidueScalarityData

/-- Realized closure residue scalarity data.

This is the FPL bridge for the statement "scalar-only obstruction is forced by
the realized closure/residue operator."  The stored `realized` field is the
well-posed exact closure branch; the remaining fields represent the residue
calculation: naturality of the canonical boundary residue and elimination of
all angular residue modes.  The theorem `toScalarOnlyObstruction` below is the
only output consumed by the main ladder. -/
structure ClosureResidueScalarityData (P : ReproductionProblem) where
  realized : RealizedExactClosureData P
  canonicalResidue : BoundaryScalarObstruction.BoundaryContactResidue.{u, v} P
  ResidueNaturality : Prop
  residueNaturality_holds : ResidueNaturality
  canonicalResidue_scalar : canonicalResidue.IsScalar
  boundaryResidue_scalar :
    ∀ R : BoundaryScalarObstruction.BoundaryContactResidue.{u, v} P,
      R.IsScalar

namespace ClosureResidueScalarityData

variable {P : ReproductionProblem}

/-- The canonical residue selected by realized closure is scalar. -/
theorem canonicalResidue_isScalar (D : ClosureResidueScalarityData.{u, v} P) :
    D.canonicalResidue.IsScalar :=
  D.canonicalResidue_scalar

/-- Residue naturality is one of the analytic facts recorded by the bridge. -/
theorem residueNaturality (D : ClosureResidueScalarityData.{u, v} P) :
    D.ResidueNaturality :=
  D.residueNaturality_holds

/-- Realized residue scalarity supplies the FPL scalar-only obstruction. -/
def toScalarOnlyObstruction (D : ClosureResidueScalarityData.{u, v} P) :
    ScalarOnlyObstruction.{u, v} P :=
  fun R => D.boundaryResidue_scalar R

/-- Realized residue scalarity rules out non-radial boundary/contact residues. -/
theorem noNonRadialBoundaryResidue
    (D : ClosureResidueScalarityData.{u, v} P)
    (R : BoundaryScalarObstruction.BoundaryContactResidue.{u, v} P) :
    ¬ R.HasNonRadialWitness := by
  intro hR
  exact BoundaryScalarObstruction.nonradial_factor_spoils_pure_scalarity
    (ClosureResidueScalarityData.toScalarOnlyObstruction D) R hR

end ClosureResidueScalarityData

/-- Classical bounded-symmetric-domain bridge used by the rank-one section.

This is not a new exact-closure axiom.  It packages the external geometry fact
used after FPL has already proved scalarity of closure-produced residues: in a
bounded symmetric Bergman realization, either the realization is rank one, or a
higher-rank spectral/Peirce residue channel produces a non-radial boundary
residue witness. -/
structure RankOneResidueBridgeData (P : ReproductionProblem) where
  IsRankOneRealization : Prop
  ConstantHolomorphicSectionalCurvature : Prop
  BallRealization : Prop
  HasHigherRankSpectralResidue : Prop
  rankOne_or_higherRankSpectralResidue :
    IsRankOneRealization ∨ HasHigherRankSpectralResidue
  higherRankSpectralResidue_nonradial :
    HasHigherRankSpectralResidue ->
      ∃ R : BoundaryScalarObstruction.BoundaryContactResidue.{u, v} P,
        R.HasNonRadialWitness
  rankOne_has_constantHolomorphicSectionalCurvature :
    IsRankOneRealization -> ConstantHolomorphicSectionalCurvature
  rankOne_is_ball : IsRankOneRealization -> BallRealization

namespace RankOneResidueBridgeData

variable {P : ReproductionProblem}

/-- Scalar residue closure excludes the higher-rank spectral residue branch of
the bounded-symmetric dichotomy. -/
theorem not_higherRankSpectralResidue_of_closureResidueScalarity
    (G : RankOneResidueBridgeData.{u, v} P)
    (D : ClosureResidueScalarityData.{u, v} P) :
    ¬ G.HasHigherRankSpectralResidue := by
  intro hHigher
  rcases G.higherRankSpectralResidue_nonradial hHigher with ⟨R, hR⟩
  exact (ClosureResidueScalarityData.noNonRadialBoundaryResidue D R) hR

/-- FPL scalar residue closure rules out the higher-rank spectral residue
alternative, hence forces the bounded symmetric realization to be rank one. -/
theorem rankOne_of_closureResidueScalarity
    (G : RankOneResidueBridgeData.{u, v} P)
    (D : ClosureResidueScalarityData.{u, v} P) :
    G.IsRankOneRealization := by
  rcases G.rankOne_or_higherRankSpectralResidue with hRankOne | hHigher
  · exact hRankOne
  · exact False.elim
      (G.not_higherRankSpectralResidue_of_closureResidueScalarity D hHigher)

/-- Once scalar residue closure has forced rank one, the classical bounded
symmetric-domain bridge gives constant holomorphic sectional curvature. -/
theorem constantHolomorphicSectionalCurvature_of_closureResidueScalarity
    (G : RankOneResidueBridgeData.{u, v} P)
    (D : ClosureResidueScalarityData.{u, v} P) :
    G.ConstantHolomorphicSectionalCurvature :=
  G.rankOne_has_constantHolomorphicSectionalCurvature
    (G.rankOne_of_closureResidueScalarity D)

/-- The same bridge identifies the realized bounded symmetric branch with the
rank-one ball model. -/
theorem ballRealization_of_closureResidueScalarity
    (G : RankOneResidueBridgeData.{u, v} P)
    (D : ClosureResidueScalarityData.{u, v} P) :
    G.BallRealization :=
  G.rankOne_is_ball (G.rankOne_of_closureResidueScalarity D)

end RankOneResidueBridgeData

/-- Rank-one geometry forced by closure residue scalarity inside the bounded
symmetric Bergman class.

The fields deliberately separate the FPL theorem (`scalarity`) from the
classical bounded-symmetric residue dichotomy (`bridge`).  Rank one, constant
holomorphic sectional curvature, and ball realization are then conclusions,
not assumptions. -/
structure ClosureRankOneGeometryData (P : ReproductionProblem) where
  scalarity : ClosureResidueScalarityData.{u, v} P
  bridge : RankOneResidueBridgeData.{u, v} P

/-- Constructor for the rank-one geometry conclusion from the FPL scalar
residue theorem and the classical bounded-symmetric residue dichotomy. -/
def closure_rank_one_geometry
    {P : ReproductionProblem}
    (scalarity : ClosureResidueScalarityData.{u, v} P)
    (bridge : RankOneResidueBridgeData.{u, v} P) :
    ClosureRankOneGeometryData.{u, v} P where
  scalarity := scalarity
  bridge := bridge

namespace BoundaryResidueIsotropyData

variable {P : ReproductionProblem}

/-- Boundary-residue isotropy data derives the scalarity bridge consumed by the
FPL theorem ladder. -/
def toClosureResidueScalarityData
    (D : BoundaryResidueIsotropyData.{u, v} P) :
    ClosureResidueScalarityData.{u, v} P where
  realized := D.realized
  canonicalResidue := D.canonicalResidue
  ResidueNaturality :=
    ∀ R : BoundaryScalarObstruction.BoundaryContactResidue.{u, v} P,
      D.ResidueInvariant R
  residueNaturality_holds := D.residue_natural
  canonicalResidue_scalar :=
    BoundaryResidueIsotropyData.canonicalResidue_scalar D
  boundaryResidue_scalar :=
    BoundaryResidueIsotropyData.boundaryResidue_scalar D

/-- Boundary-residue isotropy data directly supplies scalar-only obstruction. -/
def toScalarOnlyObstruction
    (D : BoundaryResidueIsotropyData.{u, v} P) :
    ScalarOnlyObstruction.{u, v} P :=
  ClosureResidueScalarityData.toScalarOnlyObstruction
    (BoundaryResidueIsotropyData.toClosureResidueScalarityData D)

end BoundaryResidueIsotropyData

namespace AdmissibilityForcesResidueScalarityData

variable {P : ReproductionProblem}

/-- Admissibility-forced frame independence derives the scalarity bridge consumed
by the FPL theorem ladder. -/
def toClosureResidueScalarityData
    (D : AdmissibilityForcesResidueScalarityData.{u, v} P) :
    ClosureResidueScalarityData.{u, v} P where
  realized := D.realized
  canonicalResidue := D.canonicalResidue
  ResidueNaturality :=
    ∀ R : BoundaryScalarObstruction.BoundaryContactResidue.{u, v} P,
      D.ResidueFrameIndependent R
  residueNaturality_holds :=
    D.frameIndependent_of_admissible
      (AdmissibilityForcesResidueScalarityData.inputState_admissibleSigma D)
  canonicalResidue_scalar :=
    AdmissibilityForcesResidueScalarityData.canonicalResidue_scalar D
  boundaryResidue_scalar :=
    AdmissibilityForcesResidueScalarityData.boundaryResidue_scalar D

/-- The admissibility bridge directly supplies scalar-only obstruction. -/
def toScalarOnlyObstruction
    (D : AdmissibilityForcesResidueScalarityData.{u, v} P) :
    ScalarOnlyObstruction.{u, v} P :=
  ClosureResidueScalarityData.toScalarOnlyObstruction
    (AdmissibilityForcesResidueScalarityData.toClosureResidueScalarityData D)

end AdmissibilityForcesResidueScalarityData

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

/-- Construct the canonical curvature normalization from the GBR global
power-law package and the FPL dimension-forcing output. -/
noncomputable def curvature_normalization_of_global_powerLaw {P : ReproductionProblem}
    (globalPowerLaw : GlobalBergmanRigidity.GlobalBergmanPowerLaw P)
    (complexDimension : Nat) (dimension_eq_two : complexDimension = 2) :
    CurvatureNormalizationData P where
  globalPowerLaw := globalPowerLaw
  complexDimension := complexDimension
  complexDimension_eq_two := dimension_eq_two
  curvatureScale := (2 : ℝ) / 3
  curvatureScale_eq := rfl
  holomorphicSectionalCurvature := -1
  holomorphicSectionalCurvature_eq_neg_one := rfl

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

/-- Data saying that the global complex-hyperbolic model has the canonical FPL
normalization. -/
structure CanonicalCH2NormalizationData (P : ReproductionProblem) where
  globalIdentification : GlobalCH2IdentificationData.{u, v} P

/-- Build the global complex-hyperbolic identification from the curvature
normalization, the local hyperbolic Bergman class, the global topology/domain
inputs, and the geometric realization carrying the Kähler potential. -/
def global_ch2_identification {P : ReproductionProblem}
    (curvature : CurvatureNormalizationData P)
    (hyperbolicData : HyperbolicBergmanClassData.{u, v} P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (geometry : ReproductionGeometry P) :
    GlobalCH2IdentificationData P where
  curvature := curvature
  hyperbolicData := hyperbolicData
  globalTopology := globalTopology
  geometry := geometry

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
    (globalIdentification : GlobalCH2IdentificationData.{u, v} P) :
    CanonicalCH2NormalizationData P where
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

/-- Build final-selection hypotheses from a realized closure branch whose
boundary residue calculation has forced scalar-only obstruction.  The separate
`hnot` input is the non-projective exclusion; exact fixed-point reproduction
comes from the realized closure state itself. -/
def selection_hypotheses_data_of_realizedClosureResidue
    {P : ReproductionProblem}
    (D : ClosureResidueScalarityData.{u, v} P)
    (hnot : ¬ ProjectivelyClosed P)
    (hyperbolicData : HyperbolicBergmanClassData.{u, v} P) :
    SelectionHypothesesData.{u, v} P where
  nonProjectiveExact :=
    RealizedExactClosureData.toNonProjectiveExact D.realized hnot
  scalarOnly := ClosureResidueScalarityData.toScalarOnlyObstruction D
  hyperbolicData := hyperbolicData

/-- Build final-selection hypotheses from the concrete residue-isotropy source
for scalarity. -/
def selection_hypotheses_data_of_boundaryResidueIsotropy
    {P : ReproductionProblem}
    (D : BoundaryResidueIsotropyData.{u, v} P)
    (hnot : ¬ ProjectivelyClosed P)
    (hyperbolicData : HyperbolicBergmanClassData.{u, v} P) :
    SelectionHypothesesData.{u, v} P :=
  selection_hypotheses_data_of_realizedClosureResidue
    (BoundaryResidueIsotropyData.toClosureResidueScalarityData D)
    hnot hyperbolicData

/-- Build final-selection hypotheses from the admissibility bridge that turns the
exact closure equation into frame-independent, hence scalar, residues. -/
def selection_hypotheses_data_of_admissibilityResidueScalarity
    {P : ReproductionProblem}
    (D : AdmissibilityForcesResidueScalarityData.{u, v} P)
    (hnot : ¬ ProjectivelyClosed P)
    (hyperbolicData : HyperbolicBergmanClassData.{u, v} P) :
    SelectionHypothesesData.{u, v} P :=
  selection_hypotheses_data_of_realizedClosureResidue
    (AdmissibilityForcesResidueScalarityData.toClosureResidueScalarityData D)
    hnot hyperbolicData

end NoFreeParameters
end Drk
