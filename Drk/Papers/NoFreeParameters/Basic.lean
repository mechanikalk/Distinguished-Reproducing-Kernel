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

namespace SingleNormalizationChannel

variable {P : ReproductionProblem}

/-- Extract the universal channel selection from single-channel normalization. -/
noncomputable def selection (h : SingleNormalizationChannel P) :
    ChannelSelection P :=
  ReproductionChannelUnique.selection h

/-- The selected reproduction channel. -/
noncomputable def selectedChannel (h : SingleNormalizationChannel P) :
    ReproductionChannel P :=
  (h.selection).channel

/-- Every reproduction channel agrees with the selected channel. -/
theorem allChannels_eq_selected
    (h : SingleNormalizationChannel P) (channel : ReproductionChannel P) :
    channel = h.selectedChannel :=
  ReproductionChannelUnique.allChannels_eq_selected h channel

/-- The selected channel closes exactly back to the problem kernel. -/
theorem selectedChannel_exact (h : SingleNormalizationChannel P) :
    P.Closure h.selectedChannel.normalizedKernel = P.Kernel :=
  ReproductionChannelUnique.selectedChannel_exact h

end SingleNormalizationChannel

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

namespace HyperbolicBergmanClass

variable {P : ReproductionProblem}

/-- The boundary scalar-obstruction companion supplies the Bergman power-law
class half of the FPL hyperbolic Bergman class. -/
theorem boundaryPowerLaw
    (h : HyperbolicBergmanClass.{u, v} P) :
    BoundaryScalarObstruction.BoundaryBergmanPowerLawClass.{u, v} P :=
  h.1

/-- The boundary scalar-obstruction companion supplies a selected power-law
model inside the FPL hyperbolic Bergman class. -/
noncomputable def boundaryPowerLawModel
    (h : HyperbolicBergmanClass.{u, v} P) :
    BoundaryScalarObstruction.BoundaryBergmanPowerLawModel.{u, v} P :=
  h.boundaryPowerLaw.model

/-- The FPL hyperbolic Bergman class carries the boundary-selected kernel
equality. -/
theorem boundaryKernel_eq_powerLaw
    (h : HyperbolicBergmanClass.{u, v} P) :
    P.Kernel = h.boundaryPowerLawModel.powerLaw.modelKernel :=
  h.boundaryPowerLaw.kernel_eq_powerLaw

/-- The selected boundary model has a standard contact residue. -/
theorem boundaryContactResidue_standard
    (h : HyperbolicBergmanClass.{u, v} P) :
    h.boundaryPowerLawModel.standardContactResidue.HasStandardContactVolume :=
  h.boundaryPowerLaw.contactResidue_standard

/-- The selected boundary class has constant boundary deformation factor at the
obstruction level. -/
theorem boundaryDeformationConstant
    (h : HyperbolicBergmanClass.{u, v} P) :
    BoundaryScalarObstruction.BoundaryDeformationFactorConstant.{u, v} P :=
  h.boundaryPowerLaw.deformationConstant

/-- The selected boundary class rejects nonconstant holomorphic boundary
deformations. -/
theorem rejectsHolomorphicBoundaryDeformation
    (h : HyperbolicBergmanClass.{u, v} P)
    (H : BoundaryScalarObstruction.HolomorphicBoundaryDeformation.{u, v} P) :
    False :=
  h.boundaryDeformationConstant.rejectsHolomorphicBoundaryDeformation H

/-- The scalar-obstruction companion supplies the local rigidity half of the FPL
hyperbolic Bergman class. -/
theorem localScalarRigidity
    (h : HyperbolicBergmanClass.{u, v} P) :
    ScalarObstructionRigidity.LocalScalarObstructionRigidity P :=
  h.2

/-- The selected local scalar-obstruction rigidity rejects constant first
variation at the first nonzero mode of a nontrivial perturbation. -/
theorem rejectsConstantFirstVariation
    (h : HyperbolicBergmanClass.{u, v} P)
    (perturbation :
      ScalarObstructionRigidity.NontrivialHolomorphicPerturbation P) :
    ¬ ScalarObstructionRigidity.ConstantFirstVariationAtLowestMode perturbation :=
  h.localScalarRigidity.rejectsConstantFirstVariation perturbation

end HyperbolicBergmanClass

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

/-- The data package exposes the selected boundary power-law class. -/
theorem boundaryPowerLaw
    (D : HyperbolicBergmanClassData.{u, v} P) :
    BoundaryScalarObstruction.BoundaryBergmanPowerLawClass.{u, v} P :=
  D.boundaryPowerLawModel.toBoundaryBergmanPowerLawClassProp

/-- The data package keeps the boundary-selected kernel equality without
reopening a `Nonempty` wrapper. -/
theorem boundaryKernel_eq_powerLaw
    (D : HyperbolicBergmanClassData.{u, v} P) :
    P.Kernel = D.boundaryPowerLawModel.powerLaw.modelKernel :=
  D.boundaryPowerLawModel.kernel_eq_powerLaw

/-- The data package keeps the standard contact-volume witness for the
selected boundary contact residue. -/
theorem boundaryContactResidue_standard
    (D : HyperbolicBergmanClassData.{u, v} P) :
    D.boundaryPowerLawModel.standardContactResidue.HasStandardContactVolume :=
  D.boundaryPowerLawModel.contactResidue_standard

/-- The data package keeps boundary deformation constancy from the BSO
companion output. -/
theorem boundaryDeformationConstant
    (D : HyperbolicBergmanClassData.{u, v} P) :
    BoundaryScalarObstruction.BoundaryDeformationFactorConstant.{u, v} P :=
  D.boundaryPowerLawModel.deformationConstant_holds

/-- The data package rejects holomorphic nonconstant boundary deformations. -/
theorem rejectsHolomorphicBoundaryDeformation
    (D : HyperbolicBergmanClassData.{u, v} P)
    (H : BoundaryScalarObstruction.HolomorphicBoundaryDeformation.{u, v} P) :
    False :=
  D.boundaryPowerLawModel.rejectsHolomorphicBoundaryDeformation H

/-- The data package keeps the local scalar-obstruction rigidity companion
output. -/
theorem localScalarRigidity_holds
    (D : HyperbolicBergmanClassData.{u, v} P) :
    ScalarObstructionRigidity.LocalScalarObstructionRigidity P :=
  D.localScalarRigidity

/-- The data package rejects constant first variation at the first nonzero mode
of a nontrivial perturbation. -/
theorem rejectsConstantFirstVariation
    (D : HyperbolicBergmanClassData.{u, v} P)
    (perturbation :
      ScalarObstructionRigidity.NontrivialHolomorphicPerturbation P) :
    ¬ ScalarObstructionRigidity.ConstantFirstVariationAtLowestMode perturbation :=
  D.localScalarRigidity.rejectsConstantFirstVariation perturbation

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

/-- The data-carrying companion constructor keeps the supplied boundary model
definitionally. -/
theorem hyperbolic_bergman_class_data_of_companions_boundaryPowerLawModel
    {P : ReproductionProblem}
    (boundaryModel :
      BoundaryScalarObstruction.BoundaryBergmanPowerLawModel.{u, v} P)
    (hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P) :
    (hyperbolic_bergman_class_data_of_companions boundaryModel hLocal).boundaryPowerLawModel =
      boundaryModel :=
  rfl

/-- Build the data-carrying FPL hyperbolic Bergman package from a concrete
boundary-selected model and the full SOR monomial-rigidity proof package. -/
def hyperbolic_bergman_class_data_of_monomialRigidityProofData
    {P : ReproductionProblem}
    (boundaryModel :
      BoundaryScalarObstruction.BoundaryBergmanPowerLawModel.{u, v} P)
    (sorData : ScalarObstructionRigidity.MonomialRigidityProofData P) :
    HyperbolicBergmanClassData.{u, v} P :=
  hyperbolic_bergman_class_data_of_companions boundaryModel
    (ScalarObstructionRigidity.MonomialRigidityProofData.toLocalScalarObstructionRigidity
      sorData)

/-- The SOR-proof-data constructor keeps the supplied boundary model
definitionally. -/
theorem
    hyperbolic_bergman_class_data_of_monomialRigidityProofData_boundaryPowerLawModel
    {P : ReproductionProblem}
    (boundaryModel :
      BoundaryScalarObstruction.BoundaryBergmanPowerLawModel.{u, v} P)
    (sorData : ScalarObstructionRigidity.MonomialRigidityProofData P) :
    (hyperbolic_bergman_class_data_of_monomialRigidityProofData
      boundaryModel sorData).boundaryPowerLawModel = boundaryModel :=
  rfl

/-- The SOR-proof-data constructor projects local scalar rigidity through the
retained monomial-rigidity route. -/
theorem
    hyperbolic_bergman_class_data_of_monomialRigidityProofData_localScalarRigidity
    {P : ReproductionProblem}
    (boundaryModel :
      BoundaryScalarObstruction.BoundaryBergmanPowerLawModel.{u, v} P)
    (sorData : ScalarObstructionRigidity.MonomialRigidityProofData P) :
    (hyperbolic_bergman_class_data_of_monomialRigidityProofData
      boundaryModel sorData).localScalarRigidity =
      ScalarObstructionRigidity.MonomialRigidityProofData.toLocalScalarObstructionRigidity
        sorData :=
  rfl

/-- Build the data-carrying FPL hyperbolic Bergman package directly from the
BSO boundary-rigidity theorem package. -/
def hyperbolic_bergman_class_data_of_boundary_rigidity
    {P : ReproductionProblem}
    (hBoundary :
      BoundaryScalarObstruction.BoundaryRigidityHypotheses.{u, v} P)
    (hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P) :
    HyperbolicBergmanClassData.{u, v} P :=
  hyperbolic_bergman_class_data_of_companions
    (BoundaryScalarObstruction.boundary_selection_of_bergman_model hBoundary)
    hLocal

/-- The boundary-rigidity data route keeps the concrete BSO-selected boundary
model. -/
theorem hyperbolic_bergman_class_data_of_boundary_rigidity_boundaryPowerLawModel
    {P : ReproductionProblem}
    (hBoundary :
      BoundaryScalarObstruction.BoundaryRigidityHypotheses.{u, v} P)
    (hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P) :
    (hyperbolic_bergman_class_data_of_boundary_rigidity hBoundary hLocal).boundaryPowerLawModel =
      BoundaryScalarObstruction.boundary_selection_of_bergman_model hBoundary :=
  rfl

/-- Build the data-carrying FPL hyperbolic Bergman package directly from the
BSO boundary-rigidity theorem package and the full SOR monomial-rigidity proof
package. -/
def hyperbolic_bergman_class_data_of_boundary_rigidity_monomialRigidityProofData
    {P : ReproductionProblem}
    (hBoundary :
      BoundaryScalarObstruction.BoundaryRigidityHypotheses.{u, v} P)
    (sorData : ScalarObstructionRigidity.MonomialRigidityProofData P) :
    HyperbolicBergmanClassData.{u, v} P :=
  hyperbolic_bergman_class_data_of_boundary_rigidity hBoundary
    (ScalarObstructionRigidity.MonomialRigidityProofData.toLocalScalarObstructionRigidity
      sorData)

/-- The packaged BSO/SOR route keeps the BSO-selected boundary model
definitionally. -/
theorem
    hyperbolic_bergman_class_data_of_boundary_rigidity_monomialRigidityProofData_boundaryPowerLawModel
    {P : ReproductionProblem}
    (hBoundary :
      BoundaryScalarObstruction.BoundaryRigidityHypotheses.{u, v} P)
    (sorData : ScalarObstructionRigidity.MonomialRigidityProofData P) :
    (hyperbolic_bergman_class_data_of_boundary_rigidity_monomialRigidityProofData
      hBoundary sorData).boundaryPowerLawModel =
      BoundaryScalarObstruction.boundary_selection_of_bergman_model hBoundary :=
  rfl

/-- Build the data-carrying FPL hyperbolic Bergman package directly from the
data-carrying BSO boundary-rigidity proof package and the SOR local-rigidity
output. -/
def hyperbolic_bergman_class_data_of_boundaryRigidityProofData
    {P : ReproductionProblem}
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P) :
    HyperbolicBergmanClassData.{u, v} P :=
  hyperbolic_bergman_class_data_of_companions bsoData.boundaryModel hLocal

/-- The BSO-proof-data route keeps the boundary model retained by the proof
package. -/
theorem
    hyperbolic_bergman_class_data_of_boundaryRigidityProofData_boundaryPowerLawModel
    {P : ReproductionProblem}
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P) :
    (hyperbolic_bergman_class_data_of_boundaryRigidityProofData
      bsoData hLocal).boundaryPowerLawModel = bsoData.boundaryModel :=
  rfl

/-- The BSO-proof-data hyperbolic package exposes the retained boundary-model
kernel equality. -/
theorem hyperbolic_bergman_class_data_of_boundaryRigidityProofData_boundaryKernel_eq_powerLaw
    {P : ReproductionProblem}
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P) :
    P.Kernel =
      (hyperbolic_bergman_class_data_of_boundaryRigidityProofData
        bsoData hLocal).boundaryPowerLawModel.powerLaw.modelKernel :=
  bsoData.boundaryModel.kernel_eq_powerLaw

/-- The BSO-proof-data hyperbolic package keeps the local scalar-rigidity input
definitionally. -/
theorem hyperbolic_bergman_class_data_of_boundaryRigidityProofData_localScalarRigidity
    {P : ReproductionProblem}
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P) :
    (hyperbolic_bergman_class_data_of_boundaryRigidityProofData
      bsoData hLocal).localScalarRigidity = hLocal :=
  rfl

/-- The BSO-proof-data hyperbolic package rejects holomorphic nonconstant
boundary deformations through the retained BSO proof data. -/
theorem
    hyperbolic_bergman_class_data_of_boundaryRigidityProofData_rejectsHolomorphicBoundaryDeformation
    {P : ReproductionProblem}
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P)
    (H : BoundaryScalarObstruction.HolomorphicBoundaryDeformation.{u, v} P) :
    False :=
  (hyperbolic_bergman_class_data_of_boundaryRigidityProofData
    bsoData hLocal).rejectsHolomorphicBoundaryDeformation H

/-- Build the data-carrying FPL hyperbolic Bergman package directly from the
data-carrying BSO and SOR proof packages. -/
def hyperbolic_bergman_class_data_of_boundaryRigidityProofData_monomialRigidityProofData
    {P : ReproductionProblem}
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (sorData : ScalarObstructionRigidity.MonomialRigidityProofData P) :
    HyperbolicBergmanClassData.{u, v} P :=
  hyperbolic_bergman_class_data_of_boundaryRigidityProofData bsoData
    (ScalarObstructionRigidity.MonomialRigidityProofData.toLocalScalarObstructionRigidity
      sorData)

/-- The fully packaged BSO/SOR route keeps the boundary model retained by the
BSO proof package. -/
theorem
    hyperbolic_bergman_class_data_of_boundaryRigidityProofData_monomialRigidityProofData_boundaryPowerLawModel
    {P : ReproductionProblem}
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (sorData : ScalarObstructionRigidity.MonomialRigidityProofData P) :
    (hyperbolic_bergman_class_data_of_boundaryRigidityProofData_monomialRigidityProofData
      bsoData sorData).boundaryPowerLawModel = bsoData.boundaryModel :=
  rfl

/-- The fully packaged BSO/SOR hyperbolic route exposes the retained
boundary-model kernel equality. -/
theorem
    hyperbolic_bergman_class_data_of_boundaryRigidityProofData_monomialRigidityProofData_boundaryKernel_eq_powerLaw
    {P : ReproductionProblem}
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (sorData : ScalarObstructionRigidity.MonomialRigidityProofData P) :
    P.Kernel =
      (hyperbolic_bergman_class_data_of_boundaryRigidityProofData_monomialRigidityProofData
        bsoData sorData).boundaryPowerLawModel.powerLaw.modelKernel :=
  bsoData.boundaryModel.kernel_eq_powerLaw

/-- The fully packaged BSO/SOR hyperbolic route keeps local scalar rigidity
from the retained SOR monomial-rigidity proof package. -/
theorem
    hyperbolic_bergman_class_data_of_boundaryRigidityProofData_monomialRigidityProofData_localScalarRigidity
    {P : ReproductionProblem}
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (sorData : ScalarObstructionRigidity.MonomialRigidityProofData P) :
    (hyperbolic_bergman_class_data_of_boundaryRigidityProofData_monomialRigidityProofData
      bsoData sorData).localScalarRigidity =
      ScalarObstructionRigidity.MonomialRigidityProofData.toLocalScalarObstructionRigidity
        sorData :=
  rfl

/-- The fully packaged BSO/SOR hyperbolic route rejects holomorphic
nonconstant boundary deformations through the retained BSO proof data. -/
theorem
    hyperbolic_bergman_class_data_of_boundaryRigidityProofData_monomialRigidityProofData_rejectsHolomorphicBoundaryDeformation
    {P : ReproductionProblem}
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (sorData : ScalarObstructionRigidity.MonomialRigidityProofData P)
    (H : BoundaryScalarObstruction.HolomorphicBoundaryDeformation.{u, v} P) :
    False :=
  (hyperbolic_bergman_class_data_of_boundaryRigidityProofData_monomialRigidityProofData
    bsoData sorData).rejectsHolomorphicBoundaryDeformation H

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

/-- Construct the canonical curvature normalization directly from the GBR
global radial-weight package. -/
noncomputable def curvature_normalization_of_globalRadialWeight
    {P : ReproductionProblem}
    (globalWeight : GlobalBergmanRigidity.GlobalRadialWeight P)
    (complexDimension : Nat) (dimension_eq_two : complexDimension = 2) :
    CurvatureNormalized P :=
  curvature_normalization_of_global_powerLaw
    (GlobalBergmanRigidity.global_radial_weight_rigidity globalWeight)
    complexDimension dimension_eq_two

/-- The radial-weight curvature-normalization route stores the GBR.1
power-law package. -/
theorem curvature_normalization_of_globalRadialWeight_globalPowerLaw
    {P : ReproductionProblem}
    (globalWeight : GlobalBergmanRigidity.GlobalRadialWeight P)
    (complexDimension : Nat) (dimension_eq_two : complexDimension = 2) :
    (curvature_normalization_of_globalRadialWeight globalWeight
      complexDimension dimension_eq_two).globalPowerLaw =
      GlobalBergmanRigidity.global_radial_weight_rigidity globalWeight :=
  rfl

/-- Construct the canonical curvature normalization directly from the
data-carrying GBR.1 radial-weight proof package. -/
noncomputable def curvature_normalization_of_radialWeightRigidityProofData
    {P : ReproductionProblem}
    (radialData : GlobalBergmanRigidity.RadialWeightRigidityProofData P)
    (complexDimension : Nat) (dimension_eq_two : complexDimension = 2) :
    CurvatureNormalized P :=
  curvature_normalization_of_global_powerLaw radialData.globalPowerLaw
    complexDimension dimension_eq_two

/-- The data-carrying radial-weight curvature route stores the GBR.1
power-law package retained by the proof data. -/
theorem curvature_normalization_of_radialWeightRigidityProofData_globalPowerLaw
    {P : ReproductionProblem}
    (radialData : GlobalBergmanRigidity.RadialWeightRigidityProofData P)
    (complexDimension : Nat) (dimension_eq_two : complexDimension = 2) :
    (curvature_normalization_of_radialWeightRigidityProofData radialData
      complexDimension dimension_eq_two).globalPowerLaw =
      radialData.globalPowerLaw :=
  rfl

/-- Construct the canonical curvature normalization directly from the GBR
Taylor-path induction package. -/
noncomputable def curvature_normalization_of_taylorPathGlobalBergmanRigidity
    {P : ReproductionProblem}
    (taylorPath :
      GlobalBergmanRigidity.TaylorPathInductionHypotheses.{u, v} P)
    (complexDimension : Nat) (dimension_eq_two : complexDimension = 2) :
    CurvatureNormalized P :=
  curvature_normalization_of_global_powerLaw
    (GlobalBergmanRigidity.taylor_path_global_bergman_rigidity taylorPath)
    complexDimension dimension_eq_two

/-- The Taylor-path curvature-normalization route stores the GBR.6 power-law
package. -/
theorem curvature_normalization_of_taylorPathGlobalBergmanRigidity_globalPowerLaw
    {P : ReproductionProblem}
    (taylorPath :
      GlobalBergmanRigidity.TaylorPathInductionHypotheses.{u, v} P)
    (complexDimension : Nat) (dimension_eq_two : complexDimension = 2) :
    (curvature_normalization_of_taylorPathGlobalBergmanRigidity taylorPath
      complexDimension dimension_eq_two).globalPowerLaw =
      GlobalBergmanRigidity.taylor_path_global_bergman_rigidity taylorPath :=
  rfl

/-- Construct the canonical curvature normalization directly from the
data-carrying GBR Taylor-path proof package. -/
noncomputable def curvature_normalization_of_taylorPathRigidityProofData
    {P : ReproductionProblem}
    (taylorData : GlobalBergmanRigidity.TaylorPathRigidityProofData.{u, v} P)
    (complexDimension : Nat) (dimension_eq_two : complexDimension = 2) :
    CurvatureNormalized P :=
  curvature_normalization_of_global_powerLaw taylorData.globalPowerLaw
    complexDimension dimension_eq_two

/-- The data-carrying Taylor-path curvature route stores the GBR.6 power-law
package retained by the proof data. -/
theorem curvature_normalization_of_taylorPathRigidityProofData_globalPowerLaw
    {P : ReproductionProblem}
    (taylorData : GlobalBergmanRigidity.TaylorPathRigidityProofData.{u, v} P)
    (complexDimension : Nat) (dimension_eq_two : complexDimension = 2) :
    (curvature_normalization_of_taylorPathRigidityProofData taylorData
      complexDimension dimension_eq_two).globalPowerLaw =
      taylorData.globalPowerLaw :=
  rfl

/-- Construct the canonical curvature normalization directly from the
Euclidean closed-form complex-ball package.  This is the norm-compatible route
for later diagonal and potential arguments. -/
noncomputable def curvature_normalization_of_closedFormEuclideanBall
    {P : ReproductionProblem}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (complexDimension : Nat) (dimension_eq_two : complexDimension = 2) :
    CurvatureNormalized P :=
  curvature_normalization_of_global_powerLaw
    (GlobalBergmanRigidity.GlobalBergmanPowerLaw.ofClosedFormEuclideanBall D)
    complexDimension dimension_eq_two

/-- The Euclidean closed-form curvature-normalization route stores the GBR
closed-form global power-law package. -/
theorem curvature_normalization_of_closedFormEuclideanBall_globalPowerLaw
    {P : ReproductionProblem}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (complexDimension : Nat) (dimension_eq_two : complexDimension = 2) :
    (curvature_normalization_of_closedFormEuclideanBall D
      complexDimension dimension_eq_two).globalPowerLaw =
      GlobalBergmanRigidity.GlobalBergmanPowerLaw.ofClosedFormEuclideanBall D :=
  rfl

/-- The Euclidean closed-form curvature-normalization route stores the
closed-form power-law data selected by GBR. -/
theorem curvature_normalization_of_closedFormEuclideanBall_globalPowerLaw_powerLaw
    {P : ReproductionProblem}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (complexDimension : Nat) (dimension_eq_two : complexDimension = 2) :
    (curvature_normalization_of_closedFormEuclideanBall D
      complexDimension dimension_eq_two).globalPowerLaw.powerLaw =
      GlobalBergmanRigidity.BergmanPowerLawData.ofClosedFormEuclideanBall D := by
  rw [curvature_normalization_of_closedFormEuclideanBall_globalPowerLaw]
  rfl

/-- The Euclidean closed-form curvature-normalization route exposes the
selected global power-law kernel equality. -/
theorem curvature_normalization_of_closedFormEuclideanBall_kernel_eq_powerLaw
    {P : ReproductionProblem}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (complexDimension : Nat) (dimension_eq_two : complexDimension = 2) :
    P.Kernel =
      (curvature_normalization_of_closedFormEuclideanBall D
        complexDimension dimension_eq_two).globalPowerLaw.powerLaw.modelKernel :=
  (curvature_normalization_of_closedFormEuclideanBall D
    complexDimension dimension_eq_two).kernel_eq_powerLaw

/-- The Euclidean closed-form curvature-normalization route exposes Hermitian
symmetry of the selected reproduction kernel. -/
theorem curvature_normalization_of_closedFormEuclideanBall_kernel_hermitian
    {P : ReproductionProblem}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (complexDimension : Nat) (_dimension_eq_two : complexDimension = 2)
    (z w : P.Point) :
    P.Kernel w z = star (P.Kernel z w) :=
  GlobalBergmanRigidity.GlobalBergmanPowerLaw.kernel_hermitian
    (GlobalBergmanRigidity.GlobalBergmanPowerLaw.ofClosedFormEuclideanBall D)
    z w

/-- The Euclidean closed-form curvature-normalization route retains nonzero
diagonal values of the reproduction kernel. -/
theorem curvature_normalization_of_closedFormEuclideanBall_kernel_diag_ne_zero
    {P : ReproductionProblem}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z : P.Point) :
    P.Kernel z z ≠ 0 :=
  GlobalBergmanRigidity.GlobalBergmanPowerLaw.ofClosedFormEuclideanBall_kernel_diag_ne_zero
    D z

/-- The Euclidean closed-form curvature-normalization route retains the raw
power-law diagonal formula for the reproduction kernel. -/
theorem curvature_normalization_of_closedFormEuclideanBall_kernel_diag_eq
    {P : ReproductionProblem}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z : P.Point) :
    P.Kernel z z =
      ((1 : Complex) -
          BoundaryScalarObstruction.complexEuclideanBallHermitian
            D.dimension (D.identify z) (D.identify z)) ^
        (-(D.exponent : Int)) :=
  BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData.kernel_diag_eq_closedForm
    D z

/-- The Euclidean closed-form curvature-normalization route retains the raw
intrinsic-radius diagonal formula for the reproduction kernel. -/
theorem curvature_normalization_of_closedFormEuclideanBall_kernel_diag_eq_intrinsicRadius
    {P : ReproductionProblem}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z : P.Point) :
    P.Kernel z z =
      ((1 : Complex) -
          ((‖(D.identify z : Upstream.ComplexEuclideanSpace D.dimension)‖ ^ 2 : ℝ) :
            Complex)) ^
        (-(D.exponent : Int)) :=
  BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData.kernel_diag_eq_intrinsicRadius
    D z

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

namespace GlobalCH2IdentificationData

variable {P : ReproductionProblem} (G : GlobalCH2IdentificationData.{u, v} P)

/-- Global identification retains the GBR-selected global Bergman power-law
kernel. -/
def globalPowerLaw :
    GlobalBergmanRigidity.GlobalBergmanPowerLaw P :=
  CurvatureNormalizationData.globalPowerLaw G.curvature

/-- Global identification retains the kernel equality to the global power-law
model. -/
theorem kernel_eq_powerLaw :
    P.Kernel = G.curvature.globalPowerLaw.powerLaw.modelKernel :=
  G.curvature.kernel_eq_powerLaw

/-- Global `CH²` identification retains Hermitian symmetry of the selected
kernel. -/
theorem kernel_hermitian (G : GlobalCH2IdentificationData.{u, v} P)
    (z w : P.Point) :
    P.Kernel w z = star (P.Kernel z w) :=
  CurvatureNormalizationData.kernel_hermitian G.curvature z w

/-- Global `CH²` identification retains the boundary power-law companion
output. -/
theorem boundaryPowerLaw (G : GlobalCH2IdentificationData.{u, v} P) :
    BoundaryScalarObstruction.BoundaryBergmanPowerLawClass.{u, v} P :=
  HyperbolicBergmanClass.boundaryPowerLaw G.hyperbolicBergman

/-- Global `CH²` identification exposes the selected boundary power-law
model. -/
noncomputable def boundaryPowerLawModel :
    BoundaryScalarObstruction.BoundaryBergmanPowerLawModel.{u, v} P :=
  G.hyperbolicBergman.boundaryPowerLawModel

/-- Global `CH²` identification exposes the boundary-selected kernel
equality. -/
theorem boundaryKernel_eq_powerLaw :
    P.Kernel = G.boundaryPowerLawModel.powerLaw.modelKernel :=
  HyperbolicBergmanClass.boundaryKernel_eq_powerLaw G.hyperbolicBergman

/-- Global `CH²` identification retains standard contact-volume normalization
of the selected boundary contact residue. -/
theorem boundaryContactResidue_standard :
    G.boundaryPowerLawModel.standardContactResidue.HasStandardContactVolume :=
  HyperbolicBergmanClass.boundaryContactResidue_standard G.hyperbolicBergman

/-- Global `CH²` identification retains boundary deformation constancy from
the BSO companion output. -/
theorem boundaryDeformationConstant (G : GlobalCH2IdentificationData.{u, v} P) :
    BoundaryScalarObstruction.BoundaryDeformationFactorConstant.{u, v} P :=
  HyperbolicBergmanClass.boundaryDeformationConstant G.hyperbolicBergman

/-- Global `CH²` identification rejects holomorphic nonconstant boundary
deformations. -/
theorem rejectsHolomorphicBoundaryDeformation
    (G : GlobalCH2IdentificationData.{u, v} P)
    (H : BoundaryScalarObstruction.HolomorphicBoundaryDeformation.{u, v} P) :
    False :=
  HyperbolicBergmanClass.rejectsHolomorphicBoundaryDeformation
    G.hyperbolicBergman H

/-- Global `CH²` identification retains the local scalar-obstruction rigidity
companion output. -/
theorem localScalarRigidity (G : GlobalCH2IdentificationData.{u, v} P) :
    ScalarObstructionRigidity.LocalScalarObstructionRigidity P :=
  HyperbolicBergmanClass.localScalarRigidity G.hyperbolicBergman

/-- Global `CH²` identification rejects constant first variation at the first
nonzero mode of a nontrivial perturbation. -/
theorem rejectsConstantFirstVariation
    (G : GlobalCH2IdentificationData.{u, v} P)
    (perturbation :
      ScalarObstructionRigidity.NontrivialHolomorphicPerturbation P) :
    ¬ ScalarObstructionRigidity.ConstantFirstVariationAtLowestMode perturbation :=
  HyperbolicBergmanClass.rejectsConstantFirstVariation
    G.hyperbolicBergman perturbation

/-- Global `CH²` identification retains the forced complex dimension. -/
theorem complexDimension_forced :
    G.curvature.complexDimension = 2 :=
  G.curvature.complexDimension_forced

/-- Global `CH²` identification retains the forced curvature scale. -/
theorem curvatureScale_forced :
    G.curvature.curvatureScale = (2 : ℝ) / 3 :=
  G.curvature.curvatureScale_forced

/-- Global `CH²` identification retains the forced holomorphic sectional
curvature. -/
theorem holomorphicSectionalCurvature_forced :
    G.curvature.holomorphicSectionalCurvature = -1 :=
  G.curvature.holomorphicSectionalCurvature_forced

/-- The Kähler potential retained by the global `CH²` identification. -/
noncomputable def potential : Upstream.KahlerPotential P.Point :=
  G.geometry.potential

/-- The global `CH²` potential agrees with the Bergman-kernel logarithmic
potential supplied by the geometric realization. -/
theorem potential_eq_bergman (z : P.Point) :
    G.potential z =
      (Upstream.KahlerPotential.fromBergmanKernel G.geometry.bergmanKernel) z :=
  G.geometry.potential_eq_bergman_apply z

/-- The global `CH²` potential is the logarithmic potential of the reproduction
kernel diagonal. -/
theorem potential_eq_log_kernel_diagonal (z : P.Point) :
    G.potential z = Real.log (Complex.re (P.Kernel z z)) :=
  G.geometry.potential_eq_log_kernel_diagonal z

/-- FPL 12.1: the globally identified model is complete. -/
theorem complete : G.globalTopology.complete :=
  G.globalTopology.toGlobalComplete

/-- FPL 12.1, concrete-data form: the complete global model supplied by GBR. -/
def completeModel :
    GlobalBergmanRigidity.CompleteGlobalModel P :=
  G.globalTopology.completeModel

/-- FPL 12.1, mathlib-class form: the globally identified model is complete in
the uniform structure supplied by GBR. -/
theorem completeSpace :
    @CompleteSpace P.Point G.globalTopology.completeModel.pointUniformity :=
  G.globalTopology.completeSpace

/-- The concrete complete model retained by the global identification carries
the mathlib completeness witness. -/
theorem completeModel_completeSpace :
    @CompleteSpace P.Point G.completeModel.pointUniformity :=
  G.completeSpace

/-- FPL 12.3: the globally identified model is simply connected. -/
theorem simplyConnected : G.globalTopology.simplyConnected :=
  G.globalTopology.toGlobalSimplyConnected

/-- FPL 12.3, concrete-data form: the simply connected global model supplied by
GBR. -/
def simplyConnectedModel :
    GlobalBergmanRigidity.SimplyConnectedGlobalModel P :=
  G.globalTopology.simplyConnectedModel

/-- FPL 12.3, mathlib-class form: the globally identified model is simply
connected in the topology supplied by GBR. -/
theorem simplyConnectedSpace :
    @SimplyConnectedSpace P.Point
      G.globalTopology.simplyConnectedModel.pointTopology :=
  G.globalTopology.simplyConnectedSpace

/-- The concrete simply connected model retained by the global identification
carries the mathlib simple-connectedness witness. -/
theorem simplyConnectedModel_simplyConnectedSpace :
    @SimplyConnectedSpace P.Point G.simplyConnectedModel.pointTopology :=
  G.simplyConnectedSpace

/-- FPL 12.2: the normalized global domain is the unit ball. -/
theorem normalizedDomainIsBall : G.globalTopology.normalizedDomainIsBall :=
  G.globalTopology.toNormalizedDomainIsBall

/-- FPL 12.2, concrete-data form: the normalized Euclidean-ball model supplied
by GBR. -/
def normalizedBallModel :
    GlobalBergmanRigidity.NormalizedBallModel P :=
  G.globalTopology.normalizedBallModel

/-- FPL 12.2, concrete-map form: the normalized global Euclidean-ball
coordinate map. -/
noncomputable def normalizedBallMap :
    P.Point -> Upstream.ComplexEuclideanOpenUnitBall 2 :=
  G.globalTopology.normalizedBallMap

/-- FPL 12.2, concrete-homeomorphism form: the normalized global domain is
identified with the Euclidean unit ball by the GBR homeomorphism. -/
noncomputable def normalizedBallHomeomorph :
    @Homeomorph P.Point (Upstream.ComplexEuclideanOpenUnitBall 2)
      G.globalTopology.normalizedBallModel.pointTopology inferInstance :=
  G.globalTopology.normalizedBallHomeomorph

/-- The retained normalized-ball homeomorphism has the ladder's normalized
coordinate map as its forward function. -/
theorem normalizedBallHomeomorph_toFun :
    (G.normalizedBallHomeomorph :
      P.Point -> Upstream.ComplexEuclideanOpenUnitBall 2) =
      G.normalizedBallMap :=
  rfl

/-- FPL 12.2, concrete-map form: the inverse normalized global Euclidean-ball
coordinate map. -/
noncomputable def normalizedBallInverse
    (G : GlobalCH2IdentificationData.{u, v} P) :
    Upstream.ComplexEuclideanOpenUnitBall 2 -> P.Point :=
  GlobalBergmanRigidity.GlobalCH2TopologyData.normalizedBallInverse
    G.globalTopology

/-- FPL 12.2, concrete-map form: the normalized ball coordinate map has the
recorded inverse on the left. -/
theorem normalizedBall_left_inv :
    Function.LeftInverse (GlobalCH2IdentificationData.normalizedBallInverse G)
      (GlobalCH2IdentificationData.normalizedBallMap G) :=
  G.globalTopology.normalizedBall_left_inv

/-- FPL 12.2, concrete-map form: the normalized ball coordinate map has the
recorded inverse on the right. -/
theorem normalizedBall_right_inv :
    Function.RightInverse (GlobalCH2IdentificationData.normalizedBallInverse G)
      (GlobalCH2IdentificationData.normalizedBallMap G) :=
  G.globalTopology.normalizedBall_right_inv

/-- FPL 12.2, concrete-map form: the normalized ball coordinate map is bijective. -/
theorem normalizedBallMap_bijective :
    Function.Bijective G.normalizedBallMap :=
  G.globalTopology.normalizedBallMap_bijective

/-- FPL 12.2, concrete-map form: the normalized ball coordinate map is
continuous. -/
theorem normalizedBallMap_continuous :
    @Continuous P.Point (Upstream.ComplexEuclideanOpenUnitBall 2)
      G.globalTopology.normalizedBallModel.pointTopology inferInstance
      G.normalizedBallMap :=
  G.globalTopology.normalizedBallMap_continuous

/-- FPL 12.2, concrete-map form: the inverse normalized ball coordinate map is
continuous. -/
theorem normalizedBallInverse_continuous :
    @Continuous (Upstream.ComplexEuclideanOpenUnitBall 2) P.Point
      inferInstance G.globalTopology.normalizedBallModel.pointTopology
      (GlobalCH2IdentificationData.normalizedBallInverse G) :=
  G.globalTopology.normalizedBallInverse_continuous

end GlobalCH2IdentificationData

/-- Data saying that the global complex-hyperbolic model has the canonical FPL
normalization. -/
structure CanonicalCH2NormalizationData (P : ReproductionProblem) where
  globalIdentification : GlobalCH2IdentificationData.{u, v} P
  canonicalKernel_eq_powerLaw :
    P.Kernel = globalIdentification.curvature.globalPowerLaw.powerLaw.modelKernel
  curvatureScale_eq :
    globalIdentification.curvature.curvatureScale = (2 : ℝ) / 3
  holomorphicSectionalCurvature_eq_neg_one :
    globalIdentification.curvature.holomorphicSectionalCurvature = -1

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

/-- Build the global complex-hyperbolic identification directly from a
Bergman kernel identified with the reproduction kernel.

This is the potential-ready route: the geometry component is constructed from
the Bergman kernel, so the logarithmic potential is no longer a separate input
object for this constructor. -/
noncomputable def global_ch2_identification_ofBergmanKernel
    {P : ReproductionProblem}
    (curvature : CurvatureNormalized P)
    (hyperbolicBergman : HyperbolicBergmanClass.{u, v} P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (K : Upstream.BergmanKernel P.Point) (hK : P.Kernel = K) :
    GloballyIdentifiedCH2.{u, v} P :=
  global_ch2_identification curvature hyperbolicBergman globalTopology
    (ReproductionGeometry.ofBergmanKernel K hK)

@[simp]
theorem global_ch2_identification_ofBergmanKernel_geometry
    {P : ReproductionProblem}
    (curvature : CurvatureNormalized P)
    (hyperbolicBergman : HyperbolicBergmanClass.{u, v} P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (K : Upstream.BergmanKernel P.Point) (hK : P.Kernel = K) :
    (global_ch2_identification_ofBergmanKernel curvature hyperbolicBergman
      globalTopology K hK).geometry =
      ReproductionGeometry.ofBergmanKernel K hK :=
  rfl

/-- The Bergman-kernel global-identification constructor immediately exposes
the log-diagonal potential formula. -/
theorem global_ch2_identification_ofBergmanKernel_potential_eq_log_kernel_diagonal
    {P : ReproductionProblem}
    (curvature : CurvatureNormalized P)
    (hyperbolicBergman : HyperbolicBergmanClass.{u, v} P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (K : Upstream.BergmanKernel P.Point) (hK : P.Kernel = K)
    (z : P.Point) :
    (global_ch2_identification_ofBergmanKernel curvature hyperbolicBergman
      globalTopology K hK).potential z =
      Real.log (Complex.re (P.Kernel z z)) :=
  (global_ch2_identification_ofBergmanKernel curvature hyperbolicBergman
    globalTopology K hK).potential_eq_log_kernel_diagonal z

/-- Build the global complex-hyperbolic identification directly from a
Hermitian positive kernel with strictly positive diagonal. -/
noncomputable def global_ch2_identification_ofHermitianKernel
    {P : ReproductionProblem}
    (curvature : CurvatureNormalized P)
    (hyperbolicBergman : HyperbolicBergmanClass.{u, v} P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (K : Upstream.HermitianKernel P.Point)
    (hdiag : K.HasStrictlyPositiveDiagonal)
    (hK : P.Kernel = K) :
    GloballyIdentifiedCH2.{u, v} P :=
  global_ch2_identification curvature hyperbolicBergman globalTopology
    (ReproductionGeometry.ofHermitianKernel K hdiag hK)

@[simp]
theorem global_ch2_identification_ofHermitianKernel_geometry
    {P : ReproductionProblem}
    (curvature : CurvatureNormalized P)
    (hyperbolicBergman : HyperbolicBergmanClass.{u, v} P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (K : Upstream.HermitianKernel P.Point)
    (hdiag : K.HasStrictlyPositiveDiagonal)
    (hK : P.Kernel = K) :
    (global_ch2_identification_ofHermitianKernel curvature hyperbolicBergman
      globalTopology K hdiag hK).geometry =
      ReproductionGeometry.ofHermitianKernel K hdiag hK :=
  rfl

/-- The Hermitian-kernel global-identification constructor exposes the
log-diagonal potential formula. -/
theorem global_ch2_identification_ofHermitianKernel_potential_eq_log_kernel_diagonal
    {P : ReproductionProblem}
    (curvature : CurvatureNormalized P)
    (hyperbolicBergman : HyperbolicBergmanClass.{u, v} P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (K : Upstream.HermitianKernel P.Point)
    (hdiag : K.HasStrictlyPositiveDiagonal)
    (hK : P.Kernel = K)
    (z : P.Point) :
    (global_ch2_identification_ofHermitianKernel curvature hyperbolicBergman
      globalTopology K hdiag hK).potential z =
      Real.log (Complex.re (P.Kernel z z)) :=
  (global_ch2_identification_ofHermitianKernel curvature hyperbolicBergman
    globalTopology K hdiag hK).potential_eq_log_kernel_diagonal z

/-- Rigidity fixes canonical complex hyperbolic geometry. -/
abbrev CanonicallyNormalizedCH2 (P : ReproductionProblem) : Type :=
  CanonicalCH2NormalizationData.{u, v} P

namespace CanonicalCH2NormalizationData

variable {P : ReproductionProblem} (C : CanonicalCH2NormalizationData.{u, v} P)

/-- The real dimension associated to the canonical complex-hyperbolic model. -/
def realDimension : Nat :=
  2 * C.globalIdentification.curvature.complexDimension

/-- The canonical model keeps the global power-law kernel equality. -/
theorem kernel_eq_powerLaw :
    P.Kernel =
      C.globalIdentification.curvature.globalPowerLaw.powerLaw.modelKernel :=
  C.canonicalKernel_eq_powerLaw

/-- The canonical model keeps Hermitian symmetry of the selected kernel. -/
theorem kernel_hermitian (C : CanonicalCH2NormalizationData.{u, v} P)
    (z w : P.Point) :
    P.Kernel w z = star (P.Kernel z w) :=
  GlobalCH2IdentificationData.kernel_hermitian C.globalIdentification z w

/-- The canonical model keeps the global power-law package selected by GBR. -/
def globalPowerLaw :
    GlobalBergmanRigidity.GlobalBergmanPowerLaw P :=
  C.globalIdentification.globalPowerLaw

/-- The canonical model keeps the global topology/domain package selected by
GBR. -/
def globalTopology :
    GlobalBergmanRigidity.GlobalCH2TopologyData P :=
  C.globalIdentification.globalTopology

/-- The canonical model retains the boundary power-law companion output. -/
theorem boundaryPowerLaw (C : CanonicalCH2NormalizationData.{u, v} P) :
    BoundaryScalarObstruction.BoundaryBergmanPowerLawClass.{u, v} P :=
  GlobalCH2IdentificationData.boundaryPowerLaw C.globalIdentification

/-- The canonical model exposes the selected boundary power-law model. -/
noncomputable def boundaryPowerLawModel :
    BoundaryScalarObstruction.BoundaryBergmanPowerLawModel.{u, v} P :=
  C.globalIdentification.boundaryPowerLawModel

/-- The canonical model exposes the boundary-selected kernel equality. -/
theorem boundaryKernel_eq_powerLaw :
    P.Kernel = C.boundaryPowerLawModel.powerLaw.modelKernel :=
  GlobalCH2IdentificationData.boundaryKernel_eq_powerLaw C.globalIdentification

/-- The canonical model retains standard contact-volume normalization of the
selected boundary contact residue. -/
theorem boundaryContactResidue_standard :
    C.boundaryPowerLawModel.standardContactResidue.HasStandardContactVolume :=
  GlobalCH2IdentificationData.boundaryContactResidue_standard C.globalIdentification

/-- The canonical model retains boundary deformation constancy from the BSO
companion output. -/
theorem boundaryDeformationConstant (C : CanonicalCH2NormalizationData.{u, v} P) :
    BoundaryScalarObstruction.BoundaryDeformationFactorConstant.{u, v} P :=
  GlobalCH2IdentificationData.boundaryDeformationConstant C.globalIdentification

/-- The canonical model rejects holomorphic nonconstant boundary
deformations. -/
theorem rejectsHolomorphicBoundaryDeformation
    (C : CanonicalCH2NormalizationData.{u, v} P)
    (H : BoundaryScalarObstruction.HolomorphicBoundaryDeformation.{u, v} P) :
    False :=
  GlobalCH2IdentificationData.rejectsHolomorphicBoundaryDeformation
    C.globalIdentification H

/-- The canonical model retains the local scalar-obstruction rigidity
companion output. -/
theorem localScalarRigidity (C : CanonicalCH2NormalizationData.{u, v} P) :
    ScalarObstructionRigidity.LocalScalarObstructionRigidity P :=
  GlobalCH2IdentificationData.localScalarRigidity C.globalIdentification

/-- The canonical model rejects constant first variation at the first nonzero
mode of a nontrivial perturbation. -/
theorem rejectsConstantFirstVariation
    (C : CanonicalCH2NormalizationData.{u, v} P)
    (perturbation :
      ScalarObstructionRigidity.NontrivialHolomorphicPerturbation P) :
    ¬ ScalarObstructionRigidity.ConstantFirstVariationAtLowestMode perturbation :=
  GlobalCH2IdentificationData.rejectsConstantFirstVariation
    C.globalIdentification perturbation

/-- The canonical model has the forced complex dimension. -/
theorem complexDimension_forced :
    C.globalIdentification.curvature.complexDimension = 2 :=
  C.globalIdentification.complexDimension_forced

/-- The canonical model has the forced curvature scale. -/
theorem curvatureScale_forced :
    C.globalIdentification.curvature.curvatureScale = (2 : ℝ) / 3 :=
  C.curvatureScale_eq

/-- The canonical model has holomorphic sectional curvature `-1`. -/
theorem holomorphicSectionalCurvature_forced :
    C.globalIdentification.curvature.holomorphicSectionalCurvature = -1 :=
  C.holomorphicSectionalCurvature_eq_neg_one

/-- The Kähler potential retained by the canonical `CH²` model. -/
noncomputable def potential : Upstream.KahlerPotential P.Point :=
  C.globalIdentification.potential

/-- The canonical potential agrees with the Bergman-kernel logarithmic
potential supplied by the geometric realization. -/
theorem potential_eq_bergman (z : P.Point) :
    C.potential z =
      (Upstream.KahlerPotential.fromBergmanKernel
        C.globalIdentification.geometry.bergmanKernel) z :=
  C.globalIdentification.potential_eq_bergman z

/-- The canonical potential is the logarithmic potential of the reproduction
kernel diagonal. -/
theorem potential_eq_log_kernel_diagonal (z : P.Point) :
    C.potential z = Real.log (Complex.re (P.Kernel z z)) :=
  C.globalIdentification.potential_eq_log_kernel_diagonal z

/-- The canonical model is complete as a proposition-level global topology
statement. -/
theorem complete : C.globalTopology.complete :=
  C.globalIdentification.complete

/-- The canonical model retains the concrete complete global model supplied by
GBR. -/
def completeModel :
    GlobalBergmanRigidity.CompleteGlobalModel P :=
  C.globalIdentification.completeModel

/-- The canonical model is complete in the global topology package supplied by
GBR. -/
theorem completeSpace :
    @CompleteSpace P.Point C.globalTopology.completeModel.pointUniformity :=
  C.globalIdentification.completeSpace

/-- The concrete complete model retained by the canonical model carries the
mathlib completeness witness. -/
theorem completeModel_completeSpace :
    @CompleteSpace P.Point C.completeModel.pointUniformity :=
  C.completeSpace

/-- The canonical model is simply connected as a proposition-level global
topology statement. -/
theorem simplyConnected : C.globalTopology.simplyConnected :=
  C.globalIdentification.simplyConnected

/-- The canonical model retains the concrete simply connected global model
supplied by GBR. -/
def simplyConnectedModel :
    GlobalBergmanRigidity.SimplyConnectedGlobalModel P :=
  C.globalIdentification.simplyConnectedModel

/-- The canonical model is simply connected in the global topology package
supplied by GBR. -/
theorem simplyConnectedSpace :
    @SimplyConnectedSpace P.Point C.globalTopology.simplyConnectedModel.pointTopology :=
  C.globalIdentification.simplyConnectedSpace

/-- The concrete simply connected model retained by the canonical model carries
the mathlib simple-connectedness witness. -/
theorem simplyConnectedModel_simplyConnectedSpace :
    @SimplyConnectedSpace P.Point C.simplyConnectedModel.pointTopology :=
  C.simplyConnectedSpace

/-- The canonical model has normalized global domain identified with the
Euclidean unit ball. -/
theorem normalizedDomainIsBall : C.globalTopology.normalizedDomainIsBall :=
  C.globalIdentification.normalizedDomainIsBall

/-- The canonical model retains the concrete normalized Euclidean-ball model
supplied by GBR. -/
def normalizedBallModel :
    GlobalBergmanRigidity.NormalizedBallModel P :=
  C.globalIdentification.normalizedBallModel

/-- The canonical normalized Euclidean-ball coordinate map. -/
noncomputable def normalizedBallMap
    (C : CanonicalCH2NormalizationData.{u, v} P) :
    P.Point -> Upstream.ComplexEuclideanOpenUnitBall 2 :=
  C.globalIdentification.normalizedBallMap

/-- The canonical normalized Euclidean-ball homeomorphism. -/
noncomputable def normalizedBallHomeomorph
    (C : CanonicalCH2NormalizationData.{u, v} P) :
    @Homeomorph P.Point (Upstream.ComplexEuclideanOpenUnitBall 2)
      C.globalTopology.normalizedBallModel.pointTopology inferInstance :=
  C.globalIdentification.normalizedBallHomeomorph

/-- The canonical normalized-ball homeomorphism has the canonical normalized
coordinate map as its forward function. -/
theorem normalizedBallHomeomorph_toFun :
    (CanonicalCH2NormalizationData.normalizedBallHomeomorph C :
      P.Point -> Upstream.ComplexEuclideanOpenUnitBall 2) =
      CanonicalCH2NormalizationData.normalizedBallMap C :=
  rfl

/-- The inverse canonical normalized Euclidean-ball coordinate map. -/
noncomputable def normalizedBallInverse
    (C : CanonicalCH2NormalizationData.{u, v} P) :
    Upstream.ComplexEuclideanOpenUnitBall 2 -> P.Point :=
  GlobalCH2IdentificationData.normalizedBallInverse C.globalIdentification

/-- The canonical normalized ball coordinate map has the recorded inverse on the
left. -/
theorem normalizedBall_left_inv :
    Function.LeftInverse
      (CanonicalCH2NormalizationData.normalizedBallInverse C)
      (CanonicalCH2NormalizationData.normalizedBallMap C) :=
  C.globalIdentification.normalizedBall_left_inv

/-- The canonical normalized ball coordinate map has the recorded inverse on the
right. -/
theorem normalizedBall_right_inv :
    Function.RightInverse
      (CanonicalCH2NormalizationData.normalizedBallInverse C)
      (CanonicalCH2NormalizationData.normalizedBallMap C) :=
  C.globalIdentification.normalizedBall_right_inv

/-- The canonical normalized ball coordinate map is bijective. -/
theorem normalizedBallMap_bijective :
    Function.Bijective (CanonicalCH2NormalizationData.normalizedBallMap C) :=
  C.globalIdentification.normalizedBallMap_bijective

/-- The canonical normalized ball coordinate map is continuous. -/
theorem normalizedBallMap_continuous :
    @Continuous P.Point (Upstream.ComplexEuclideanOpenUnitBall 2)
      C.globalTopology.normalizedBallModel.pointTopology inferInstance
      (CanonicalCH2NormalizationData.normalizedBallMap C) :=
  C.globalIdentification.normalizedBallMap_continuous

/-- The inverse canonical normalized ball coordinate map is continuous. -/
theorem normalizedBallInverse_continuous :
    @Continuous (Upstream.ComplexEuclideanOpenUnitBall 2) P.Point
      inferInstance C.globalTopology.normalizedBallModel.pointTopology
      (CanonicalCH2NormalizationData.normalizedBallInverse C) :=
  C.globalIdentification.normalizedBallInverse_continuous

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
  canonicalKernel_eq_powerLaw := globalIdentification.kernel_eq_powerLaw
  curvatureScale_eq := globalIdentification.curvature.curvatureScale_eq
  holomorphicSectionalCurvature_eq_neg_one :=
    globalIdentification.curvature.holomorphicSectionalCurvature_eq_neg_one

/-- Direct canonical normalization route from a Bergman kernel identified with
the reproduction kernel. -/
noncomputable def canonical_ch2_normalization_ofBergmanKernel
    {P : ReproductionProblem}
    (curvature : CurvatureNormalized P)
    (hyperbolicBergman : HyperbolicBergmanClass.{u, v} P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (K : Upstream.BergmanKernel P.Point) (hK : P.Kernel = K) :
    CanonicallyNormalizedCH2.{u, v} P :=
  canonical_ch2_normalization
    (global_ch2_identification_ofBergmanKernel curvature hyperbolicBergman
      globalTopology K hK)

@[simp]
theorem canonical_ch2_normalization_ofBergmanKernel_globalIdentification
    {P : ReproductionProblem}
    (curvature : CurvatureNormalized P)
    (hyperbolicBergman : HyperbolicBergmanClass.{u, v} P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (K : Upstream.BergmanKernel P.Point) (hK : P.Kernel = K) :
    (canonical_ch2_normalization_ofBergmanKernel curvature hyperbolicBergman
      globalTopology K hK).globalIdentification =
      global_ch2_identification_ofBergmanKernel curvature hyperbolicBergman
        globalTopology K hK :=
  rfl

/-- The Bergman-kernel canonical route retains the log-diagonal potential
formula. -/
theorem canonical_ch2_normalization_ofBergmanKernel_potential_eq_log_kernel_diagonal
    {P : ReproductionProblem}
    (curvature : CurvatureNormalized P)
    (hyperbolicBergman : HyperbolicBergmanClass.{u, v} P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (K : Upstream.BergmanKernel P.Point) (hK : P.Kernel = K)
    (z : P.Point) :
    (canonical_ch2_normalization_ofBergmanKernel curvature hyperbolicBergman
      globalTopology K hK).potential z =
      Real.log (Complex.re (P.Kernel z z)) :=
  (canonical_ch2_normalization_ofBergmanKernel curvature hyperbolicBergman
    globalTopology K hK).potential_eq_log_kernel_diagonal z

/-- Direct canonical normalization route from a Hermitian positive kernel with
strictly positive diagonal. -/
noncomputable def canonical_ch2_normalization_ofHermitianKernel
    {P : ReproductionProblem}
    (curvature : CurvatureNormalized P)
    (hyperbolicBergman : HyperbolicBergmanClass.{u, v} P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (K : Upstream.HermitianKernel P.Point)
    (hdiag : K.HasStrictlyPositiveDiagonal)
    (hK : P.Kernel = K) :
    CanonicallyNormalizedCH2.{u, v} P :=
  canonical_ch2_normalization
    (global_ch2_identification_ofHermitianKernel curvature hyperbolicBergman
      globalTopology K hdiag hK)

@[simp]
theorem canonical_ch2_normalization_ofHermitianKernel_globalIdentification
    {P : ReproductionProblem}
    (curvature : CurvatureNormalized P)
    (hyperbolicBergman : HyperbolicBergmanClass.{u, v} P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (K : Upstream.HermitianKernel P.Point)
    (hdiag : K.HasStrictlyPositiveDiagonal)
    (hK : P.Kernel = K) :
    (canonical_ch2_normalization_ofHermitianKernel curvature hyperbolicBergman
      globalTopology K hdiag hK).globalIdentification =
      global_ch2_identification_ofHermitianKernel curvature hyperbolicBergman
        globalTopology K hdiag hK :=
  rfl

/-- The Hermitian-kernel canonical route retains the log-diagonal potential
formula. -/
theorem canonical_ch2_normalization_ofHermitianKernel_potential_eq_log_kernel_diagonal
    {P : ReproductionProblem}
    (curvature : CurvatureNormalized P)
    (hyperbolicBergman : HyperbolicBergmanClass.{u, v} P)
    (globalTopology : GlobalBergmanRigidity.GlobalCH2TopologyData P)
    (K : Upstream.HermitianKernel P.Point)
    (hdiag : K.HasStrictlyPositiveDiagonal)
    (hK : P.Kernel = K)
    (z : P.Point) :
    (canonical_ch2_normalization_ofHermitianKernel curvature hyperbolicBergman
      globalTopology K hdiag hK).potential z =
      Real.log (Complex.re (P.Kernel z z)) :=
  (canonical_ch2_normalization_ofHermitianKernel curvature hyperbolicBergman
    globalTopology K hdiag hK).potential_eq_log_kernel_diagonal z

/-- The package of theorem-ladder hypotheses consumed by the final selection
composition. -/
structure SelectionHypotheses (P : ReproductionProblem) : Prop where
  nonProjectiveExact : NonProjectiveExact P
  scalarOnly : ScalarOnlyObstruction.{u, v} P
  hyperbolicBergman : HyperbolicBergmanClass.{u, v} P

namespace SelectionHypotheses

variable {P : ReproductionProblem}

/-- Selection hypotheses include the primitive exact fixed-point law. -/
theorem exactFixedPoint
    (h : SelectionHypotheses.{u, v} P) : ExactFixedPoint P :=
  h.nonProjectiveExact.exactFixedPoint

/-- Selection hypotheses retain the selected exact closed-state witness from
their non-projective exactness input. -/
noncomputable def exactClosedState
    (h : SelectionHypotheses.{u, v} P) : ExactClosedState P :=
  h.nonProjectiveExact.data

/-- Selection hypotheses preserve the maintained kernel component. -/
theorem closure_kernel_component_eq
    (h : SelectionHypotheses.{u, v} P) :
    P.Closure P.Kernel = P.Kernel :=
  h.nonProjectiveExact.closure_kernel_component_eq

/-- The selected exact closed-state witness has the primitive state-transform
form `T_K(Σ) = (K, Σ')`. -/
theorem exactClosedState_stateClosure_inputState_eq_kernel_closedState
    (h : SelectionHypotheses.{u, v} P) :
    h.exactClosedState.stateClosure h.exactClosedState.inputState =
      (P.Kernel, h.exactClosedState.closedState) :=
  h.nonProjectiveExact.data_stateClosure_inputState_eq_kernel_closedState

/-- The selected exact closed-state witness has primitive state-transform
output `(K, Σ')` and strict maintained-kernel containment. -/
theorem exactClosedState_stateClosure_inputState_eq_kernel_closedState_and_kernelProperSubstate
    (h : SelectionHypotheses.{u, v} P) :
    h.exactClosedState.stateClosure h.exactClosedState.inputState =
        (P.Kernel, h.exactClosedState.closedState) ∧
      h.exactClosedState.kernelSubstate ⊂ h.exactClosedState.closedState :=
  h.nonProjectiveExact.data_stateClosure_inputState_eq_kernel_closedState_and_kernelProperSubstate

/-- The selected exact closed-state witness has pair output `(K, Σ')`. -/
theorem exactClosedState_closureOutput_eq_kernel_closedState
    (h : SelectionHypotheses.{u, v} P) :
    h.exactClosedState.closureOutput =
      (P.Kernel, h.exactClosedState.closedState) :=
  h.nonProjectiveExact.data_closureOutput_eq_kernel_closedState

/-- The selected exact closed-state witness keeps the maintained kernel as a
proper substate of the closed state. -/
theorem exactClosedState_kernelSubstate_ssubset_closedState
    (h : SelectionHypotheses.{u, v} P) :
    h.exactClosedState.kernelSubstate ⊂ h.exactClosedState.closedState :=
  h.nonProjectiveExact.data_kernelSubstate_ssubset_closedState

/-- The selected exact closed-state witness does not identify the maintained
kernel with the whole closed state. -/
theorem exactClosedState_kernelSubstate_ne_closedState
    (h : SelectionHypotheses.{u, v} P) :
    h.exactClosedState.kernelSubstate ≠ h.exactClosedState.closedState :=
  h.nonProjectiveExact.data_kernelSubstate_ne_closedState

/-- The selected exact closed-state witness contains content outside the
maintained-kernel substate. -/
theorem exactClosedState_has_extra_state
    (h : SelectionHypotheses.{u, v} P) :
    ∃ x : h.exactClosedState.State,
      x ∈ h.exactClosedState.closedState ∧
        x ∉ h.exactClosedState.kernelSubstate :=
  h.nonProjectiveExact.data_has_extra_state

/-- The selected exact closed-state witness has primitive state-transform
output `(K, Σ')` and a concrete extra closed-state element. -/
theorem exactClosedState_stateClosure_inputState_eq_kernel_closedState_and_has_extra_state
    (h : SelectionHypotheses.{u, v} P) :
    h.exactClosedState.stateClosure h.exactClosedState.inputState =
        (P.Kernel, h.exactClosedState.closedState) ∧
      ∃ x : h.exactClosedState.State,
        x ∈ h.exactClosedState.closedState ∧
          x ∉ h.exactClosedState.kernelSubstate :=
  h.nonProjectiveExact.data_stateClosure_inputState_eq_kernel_closedState_and_has_extra_state

/-- The selected exact closed-state witness simultaneously has pair output
`(K, Σ')` and strict maintained-kernel containment. -/
theorem exactClosedState_closureOutput_eq_kernel_closedState_and_kernelProperSubstate
    (h : SelectionHypotheses.{u, v} P) :
    h.exactClosedState.closureOutput =
        (P.Kernel, h.exactClosedState.closedState) ∧
      h.exactClosedState.kernelSubstate ⊂ h.exactClosedState.closedState :=
  h.nonProjectiveExact.data_closureOutput_eq_kernel_closedState_and_kernelProperSubstate

/-- The selected exact closed-state witness simultaneously has pair output
`(K, Σ')` and a concrete extra closed-state element. -/
theorem exactClosedState_closureOutput_eq_kernel_closedState_and_has_extra_state
    (h : SelectionHypotheses.{u, v} P) :
    h.exactClosedState.closureOutput =
        (P.Kernel, h.exactClosedState.closedState) ∧
      ∃ x : h.exactClosedState.State,
        x ∈ h.exactClosedState.closedState ∧
          x ∉ h.exactClosedState.kernelSubstate :=
  h.nonProjectiveExact.data_closureOutput_eq_kernel_closedState_and_has_extra_state

/-- Selection hypotheses retain the primitive state-transform form
`T_K(Σ) = (K, Σ')`. -/
theorem stateClosure_inputState_eq_kernel_closedState
    (h : SelectionHypotheses.{u, v} P) :
    ∃ S : ExactClosedState P,
      S.stateClosure S.inputState = (P.Kernel, S.closedState) :=
  h.nonProjectiveExact.stateClosure_inputState_eq_kernel_closedState

/-- Selection hypotheses keep the primitive state-transform output and strict
state containment on the same closed-state witness. -/
theorem stateClosure_inputState_eq_kernel_closedState_and_kernelProperSubstate
    (h : SelectionHypotheses.{u, v} P) :
    ∃ S : ExactClosedState P,
      S.stateClosure S.inputState = (P.Kernel, S.closedState) ∧
        S.kernelSubstate ⊂ S.closedState :=
  h.nonProjectiveExact.stateClosure_inputState_eq_kernel_closedState_and_kernel_properSubstate

/-- Selection hypotheses retain the full exact-closure pair output `(K, Σ')`. -/
theorem closureOutput_eq_kernel_closedState
    (h : SelectionHypotheses.{u, v} P) :
    ∃ S : ExactClosedState P, S.closureOutput = (P.Kernel, S.closedState) :=
  h.nonProjectiveExact.closure_output_eq_kernel_closedState

/-- Selection hypotheses start from an input state containing the
maintained-kernel part. -/
theorem kernelMemInputState
    (h : SelectionHypotheses.{u, v} P) :
    ∃ S : ExactClosedState P, S.kernelPart ∈ S.inputState :=
  h.nonProjectiveExact.kernel_mem_inputState

/-- Selection hypotheses keep the maintained kernel as a proper substate of the
closed state. -/
theorem kernelProperSubstate
    (h : SelectionHypotheses.{u, v} P) :
    ∃ S : ExactClosedState P, S.kernelSubstate ⊂ S.closedState :=
  h.nonProjectiveExact.kernel_properSubstate

/-- Selection hypotheses keep the exact pair output and strict state containment
on the same closed-state witness. -/
theorem closureOutput_eq_kernel_closedState_and_kernelProperSubstate
    (h : SelectionHypotheses.{u, v} P) :
    ∃ S : ExactClosedState P,
      S.closureOutput = (P.Kernel, S.closedState) ∧
        S.kernelSubstate ⊂ S.closedState :=
  h.nonProjectiveExact.closure_output_eq_kernel_closedState_and_kernel_properSubstate

/-- Selection hypotheses do not identify the maintained kernel with the whole
closed state. -/
theorem kernelDoesNotExhaustClosedState
    (h : SelectionHypotheses.{u, v} P) :
    ∃ S : ExactClosedState P, S.kernelSubstate ≠ S.closedState :=
  h.nonProjectiveExact.kernel_does_not_exhaust_closedState

/-- Selection hypotheses contain a concrete closed-state witness outside the
maintained-kernel substate. -/
theorem closedStateHasExtraState
    (h : SelectionHypotheses.{u, v} P) :
    ∃ S : ExactClosedState P,
      ∃ x : S.State, x ∈ S.closedState ∧ x ∉ S.kernelSubstate :=
  h.nonProjectiveExact.closedState_has_extra_state

/-- Selection hypotheses keep the primitive state-transform output and a
concrete extra closed-state witness on the same closed state. -/
theorem stateClosure_inputState_eq_kernel_closedState_and_closedStateHasExtraState
    (h : SelectionHypotheses.{u, v} P) :
    ∃ S : ExactClosedState P,
      S.stateClosure S.inputState = (P.Kernel, S.closedState) ∧
        ∃ x : S.State, x ∈ S.closedState ∧ x ∉ S.kernelSubstate :=
  h.nonProjectiveExact.stateClosure_inputState_eq_kernel_closedState_and_closedState_has_extra_state

/-- Selection hypotheses keep the exact pair output and a concrete extra
closed-state witness on the same closed state. -/
theorem closureOutput_eq_kernel_closedState_and_closedStateHasExtraState
    (h : SelectionHypotheses.{u, v} P) :
    ∃ S : ExactClosedState P,
      S.closureOutput = (P.Kernel, S.closedState) ∧
        ∃ x : S.State, x ∈ S.closedState ∧ x ∉ S.kernelSubstate :=
  h.nonProjectiveExact.closure_output_eq_kernel_closedState_and_closedState_has_extra_state

/-- Selection hypotheses exclude nontrivial projective scalar closure. -/
theorem not_projectivelyClosed
    (h : SelectionHypotheses.{u, v} P) : ¬ ProjectivelyClosed P :=
  h.nonProjectiveExact.not_projectivelyClosed

/-- Selection hypotheses include the scalar-only boundary obstruction. -/
theorem scalarOnlyObstruction
    (h : SelectionHypotheses.{u, v} P) :
    ScalarOnlyObstruction.{u, v} P :=
  h.scalarOnly

/-- Selection hypotheses say every boundary/contact residue is scalar. -/
theorem boundaryResidue_scalar
    (h : SelectionHypotheses.{u, v} P)
    (R : BoundaryScalarObstruction.BoundaryContactResidue.{u, v} P) :
    R.IsScalar :=
  h.scalarOnly.boundaryResidue_scalar R

/-- Selection hypotheses rule out non-radial boundary/contact residue
witnesses. -/
theorem noNonRadialBoundaryResidue
    (h : SelectionHypotheses.{u, v} P)
    (R : BoundaryScalarObstruction.BoundaryContactResidue.{u, v} P) :
    ¬ R.HasNonRadialWitness :=
  h.scalarOnly.noNonRadialBoundaryResidue R

/-- Selection hypotheses force boundary deformation factors to be constant once
the boundary factorization data is available. -/
theorem deformationConstant_of_factorization
    (h : SelectionHypotheses.{u, v} P)
    (F : BoundaryScalarObstruction.BoundaryFactorizationData.{u, v} P) :
    BoundaryScalarObstruction.BoundaryDeformationFactorConstant.{u, v} P :=
  h.scalarOnly.deformationConstant_of_factorization F

/-- Selection hypotheses reject a holomorphic nonconstant boundary deformation
once boundary factorization is available. -/
theorem rejectsHolomorphicNonconstantDeformation
    (h : SelectionHypotheses.{u, v} P)
    (F : BoundaryScalarObstruction.BoundaryFactorizationData.{u, v} P)
    (H : BoundaryScalarObstruction.HolomorphicBoundaryDeformation.{u, v} P) :
    False :=
  h.scalarOnly.rejectsHolomorphicNonconstantDeformation F H

/-- Selection hypotheses include the boundary power-law companion output. -/
theorem boundaryPowerLaw
    (h : SelectionHypotheses.{u, v} P) :
    BoundaryScalarObstruction.BoundaryBergmanPowerLawClass.{u, v} P :=
  h.hyperbolicBergman.boundaryPowerLaw

/-- Selection hypotheses expose the selected boundary power-law model. -/
noncomputable def boundaryPowerLawModel
    (h : SelectionHypotheses.{u, v} P) :
    BoundaryScalarObstruction.BoundaryBergmanPowerLawModel.{u, v} P :=
  h.hyperbolicBergman.boundaryPowerLawModel

/-- Selection hypotheses expose the boundary-selected kernel equality. -/
theorem boundaryKernel_eq_powerLaw
    (h : SelectionHypotheses.{u, v} P) :
    P.Kernel = h.boundaryPowerLawModel.powerLaw.modelKernel :=
  h.hyperbolicBergman.boundaryKernel_eq_powerLaw

/-- Selection hypotheses include boundary deformation constancy from the BSO
companion output. -/
theorem boundaryDeformationConstant
    (h : SelectionHypotheses.{u, v} P) :
    BoundaryScalarObstruction.BoundaryDeformationFactorConstant.{u, v} P :=
  h.hyperbolicBergman.boundaryDeformationConstant

/-- Selection hypotheses reject holomorphic nonconstant boundary deformations. -/
theorem rejectsHolomorphicBoundaryDeformation
    (h : SelectionHypotheses.{u, v} P)
    (H : BoundaryScalarObstruction.HolomorphicBoundaryDeformation.{u, v} P) :
    False :=
  h.hyperbolicBergman.rejectsHolomorphicBoundaryDeformation H

/-- Selection hypotheses include the scalar-obstruction local rigidity output. -/
theorem localScalarRigidity
    (h : SelectionHypotheses.{u, v} P) :
    ScalarObstructionRigidity.LocalScalarObstructionRigidity P :=
  h.hyperbolicBergman.localScalarRigidity

/-- Selection hypotheses reject constant first variation at the first nonzero
mode of a nontrivial perturbation. -/
theorem rejectsConstantFirstVariation
    (h : SelectionHypotheses.{u, v} P)
    (perturbation :
      ScalarObstructionRigidity.NontrivialHolomorphicPerturbation P) :
    ¬ ScalarObstructionRigidity.ConstantFirstVariationAtLowestMode perturbation :=
  h.hyperbolicBergman.rejectsConstantFirstVariation perturbation

end SelectionHypotheses

/-- Build the FPL selection-hypothesis package from the companion-owned scalar,
boundary Bergman, and local rigidity outputs. -/
theorem selection_hypotheses_of_companions {P : ReproductionProblem}
    (hExact : NonProjectiveExact P)
    (hScalar : ScalarOnlyObstruction.{u, v} P)
    (hBoundary :
      BoundaryScalarObstruction.BoundaryBergmanPowerLawClass.{u, v} P)
    (hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P) :
    SelectionHypotheses.{u, v} P where
  nonProjectiveExact := hExact
  scalarOnly := hScalar
  hyperbolicBergman :=
    hyperbolic_bergman_class_of_companions hBoundary hLocal

/-- Build the FPL selection-hypothesis package from the data-carrying
hyperbolic Bergman package. -/
theorem selection_hypotheses_of_hyperbolicBergmanData
    {P : ReproductionProblem}
    (hExact : NonProjectiveExact P)
    (hScalar : ScalarOnlyObstruction.{u, v} P)
    (hyperbolicData : HyperbolicBergmanClassData.{u, v} P) :
    SelectionHypotheses.{u, v} P where
  nonProjectiveExact := hExact
  scalarOnly := hScalar
  hyperbolicBergman := hyperbolicData.toHyperbolicBergmanClass

/-- The data-carrying selection-hypothesis constructor uses the class projected
from the supplied hyperbolic Bergman data. -/
theorem selection_hypotheses_of_hyperbolicBergmanData_hyperbolicBergman
    {P : ReproductionProblem}
    (hExact : NonProjectiveExact P)
    (hScalar : ScalarOnlyObstruction.{u, v} P)
    (hyperbolicData : HyperbolicBergmanClassData.{u, v} P) :
    (selection_hypotheses_of_hyperbolicBergmanData hExact hScalar
      hyperbolicData).hyperbolicBergman =
      hyperbolicData.toHyperbolicBergmanClass :=
  rfl

/-- Build the FPL selection-hypothesis package directly from the BSO
boundary-rigidity theorem package and the SOR local-rigidity output. -/
theorem selection_hypotheses_of_boundary_rigidity {P : ReproductionProblem}
    (hExact : NonProjectiveExact P)
    (hBoundary :
      BoundaryScalarObstruction.BoundaryRigidityHypotheses.{u, v} P)
    (hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P) :
    SelectionHypotheses.{u, v} P :=
  selection_hypotheses_of_hyperbolicBergmanData hExact hBoundary.scalarBoundary
    (hyperbolic_bergman_class_data_of_boundary_rigidity hBoundary hLocal)

/-- Build the proposition-level FPL selection hypotheses directly from BSO
boundary rigidity and the full SOR monomial-rigidity proof package. -/
theorem selection_hypotheses_of_boundary_rigidity_monomialRigidityProofData
    {P : ReproductionProblem}
    (hExact : NonProjectiveExact P)
    (hBoundary :
      BoundaryScalarObstruction.BoundaryRigidityHypotheses.{u, v} P)
    (sorData : ScalarObstructionRigidity.MonomialRigidityProofData P) :
    SelectionHypotheses.{u, v} P :=
  selection_hypotheses_of_hyperbolicBergmanData hExact hBoundary.scalarBoundary
    (hyperbolic_bergman_class_data_of_boundary_rigidity_monomialRigidityProofData
      hBoundary sorData)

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
    SelectionHypotheses.{u, v} P :=
  selection_hypotheses_of_hyperbolicBergmanData D.nonProjectiveExact
    D.scalarOnly D.hyperbolicData

/-- The data package contains the primitive exact fixed-point law. -/
theorem exactFixedPoint
    (D : SelectionHypothesesData.{u, v} P) : ExactFixedPoint P :=
  D.toSelectionHypotheses.exactFixedPoint

/-- The data package retains the selected exact closed-state witness from its
non-projective exactness input. -/
noncomputable def exactClosedState
    (D : SelectionHypothesesData.{u, v} P) : ExactClosedState P :=
  D.toSelectionHypotheses.exactClosedState

/-- The data package preserves the maintained kernel component. -/
theorem closure_kernel_component_eq
    (D : SelectionHypothesesData.{u, v} P) :
    P.Closure P.Kernel = P.Kernel :=
  D.toSelectionHypotheses.closure_kernel_component_eq

/-- The selected exact closed-state witness has the primitive state-transform
form `T_K(Σ) = (K, Σ')`. -/
theorem exactClosedState_stateClosure_inputState_eq_kernel_closedState
    (D : SelectionHypothesesData.{u, v} P) :
    D.exactClosedState.stateClosure D.exactClosedState.inputState =
      (P.Kernel, D.exactClosedState.closedState) :=
  D.toSelectionHypotheses.exactClosedState_stateClosure_inputState_eq_kernel_closedState

/-- The selected exact closed-state witness has primitive state-transform
output `(K, Σ')` and strict maintained-kernel containment. -/
theorem exactClosedState_stateClosure_inputState_eq_kernel_closedState_and_kernelProperSubstate
    (D : SelectionHypothesesData.{u, v} P) :
    D.exactClosedState.stateClosure D.exactClosedState.inputState =
        (P.Kernel, D.exactClosedState.closedState) ∧
      D.exactClosedState.kernelSubstate ⊂ D.exactClosedState.closedState :=
  D.toSelectionHypotheses
    |>.exactClosedState_stateClosure_inputState_eq_kernel_closedState_and_kernelProperSubstate

/-- The selected exact closed-state witness has pair output `(K, Σ')`. -/
theorem exactClosedState_closureOutput_eq_kernel_closedState
    (D : SelectionHypothesesData.{u, v} P) :
    D.exactClosedState.closureOutput =
      (P.Kernel, D.exactClosedState.closedState) :=
  D.toSelectionHypotheses.exactClosedState_closureOutput_eq_kernel_closedState

/-- The selected exact closed-state witness keeps the maintained kernel as a
proper substate of the closed state. -/
theorem exactClosedState_kernelSubstate_ssubset_closedState
    (D : SelectionHypothesesData.{u, v} P) :
    D.exactClosedState.kernelSubstate ⊂ D.exactClosedState.closedState :=
  D.toSelectionHypotheses.exactClosedState_kernelSubstate_ssubset_closedState

/-- The selected exact closed-state witness does not identify the maintained
kernel with the whole closed state. -/
theorem exactClosedState_kernelSubstate_ne_closedState
    (D : SelectionHypothesesData.{u, v} P) :
    D.exactClosedState.kernelSubstate ≠ D.exactClosedState.closedState :=
  D.toSelectionHypotheses.exactClosedState_kernelSubstate_ne_closedState

/-- The selected exact closed-state witness contains content outside the
maintained-kernel substate. -/
theorem exactClosedState_has_extra_state
    (D : SelectionHypothesesData.{u, v} P) :
    ∃ x : D.exactClosedState.State,
      x ∈ D.exactClosedState.closedState ∧
        x ∉ D.exactClosedState.kernelSubstate :=
  D.toSelectionHypotheses.exactClosedState_has_extra_state

/-- The selected exact closed-state witness has primitive state-transform
output `(K, Σ')` and a concrete extra closed-state element. -/
theorem exactClosedState_stateClosure_inputState_eq_kernel_closedState_and_has_extra_state
    (D : SelectionHypothesesData.{u, v} P) :
    D.exactClosedState.stateClosure D.exactClosedState.inputState =
        (P.Kernel, D.exactClosedState.closedState) ∧
      ∃ x : D.exactClosedState.State,
        x ∈ D.exactClosedState.closedState ∧
          x ∉ D.exactClosedState.kernelSubstate :=
  D.toSelectionHypotheses
    |>.exactClosedState_stateClosure_inputState_eq_kernel_closedState_and_has_extra_state

/-- The selected exact closed-state witness simultaneously has pair output
`(K, Σ')` and strict maintained-kernel containment. -/
theorem exactClosedState_closureOutput_eq_kernel_closedState_and_kernelProperSubstate
    (D : SelectionHypothesesData.{u, v} P) :
    D.exactClosedState.closureOutput =
        (P.Kernel, D.exactClosedState.closedState) ∧
      D.exactClosedState.kernelSubstate ⊂ D.exactClosedState.closedState :=
  D.toSelectionHypotheses
    |>.exactClosedState_closureOutput_eq_kernel_closedState_and_kernelProperSubstate

/-- The selected exact closed-state witness simultaneously has pair output
`(K, Σ')` and a concrete extra closed-state element. -/
theorem exactClosedState_closureOutput_eq_kernel_closedState_and_has_extra_state
    (D : SelectionHypothesesData.{u, v} P) :
    D.exactClosedState.closureOutput =
        (P.Kernel, D.exactClosedState.closedState) ∧
      ∃ x : D.exactClosedState.State,
        x ∈ D.exactClosedState.closedState ∧
          x ∉ D.exactClosedState.kernelSubstate :=
  D.toSelectionHypotheses.exactClosedState_closureOutput_eq_kernel_closedState_and_has_extra_state

/-- The data package retains the primitive state-transform form
`T_K(Σ) = (K, Σ')`. -/
theorem stateClosure_inputState_eq_kernel_closedState
    (D : SelectionHypothesesData.{u, v} P) :
    ∃ S : ExactClosedState P,
      S.stateClosure S.inputState = (P.Kernel, S.closedState) :=
  D.toSelectionHypotheses.stateClosure_inputState_eq_kernel_closedState

/-- The data package keeps the primitive state-transform output and strict
state containment on the same closed-state witness. -/
theorem stateClosure_inputState_eq_kernel_closedState_and_kernelProperSubstate
    (D : SelectionHypothesesData.{u, v} P) :
    ∃ S : ExactClosedState P,
      S.stateClosure S.inputState = (P.Kernel, S.closedState) ∧
        S.kernelSubstate ⊂ S.closedState :=
  D.toSelectionHypotheses
    |>.stateClosure_inputState_eq_kernel_closedState_and_kernelProperSubstate

/-- The data package retains the full exact-closure pair output `(K, Σ')`. -/
theorem closureOutput_eq_kernel_closedState
    (D : SelectionHypothesesData.{u, v} P) :
    ∃ S : ExactClosedState P, S.closureOutput = (P.Kernel, S.closedState) :=
  D.toSelectionHypotheses.closureOutput_eq_kernel_closedState

/-- The data package starts from an input state containing the
maintained-kernel part. -/
theorem kernelMemInputState
    (D : SelectionHypothesesData.{u, v} P) :
    ∃ S : ExactClosedState P, S.kernelPart ∈ S.inputState :=
  D.toSelectionHypotheses.kernelMemInputState

/-- The data package keeps the maintained kernel as a proper substate of the
closed state. -/
theorem kernelProperSubstate
    (D : SelectionHypothesesData.{u, v} P) :
    ∃ S : ExactClosedState P, S.kernelSubstate ⊂ S.closedState :=
  D.toSelectionHypotheses.kernelProperSubstate

/-- The data package keeps the exact pair output and strict state containment
on the same closed-state witness. -/
theorem closureOutput_eq_kernel_closedState_and_kernelProperSubstate
    (D : SelectionHypothesesData.{u, v} P) :
    ∃ S : ExactClosedState P,
      S.closureOutput = (P.Kernel, S.closedState) ∧
        S.kernelSubstate ⊂ S.closedState :=
  D.toSelectionHypotheses.closureOutput_eq_kernel_closedState_and_kernelProperSubstate

/-- The data package does not identify the maintained kernel with the whole
closed state. -/
theorem kernelDoesNotExhaustClosedState
    (D : SelectionHypothesesData.{u, v} P) :
    ∃ S : ExactClosedState P, S.kernelSubstate ≠ S.closedState :=
  D.toSelectionHypotheses.kernelDoesNotExhaustClosedState

/-- The data package contains a concrete closed-state witness outside the
maintained-kernel substate. -/
theorem closedStateHasExtraState
    (D : SelectionHypothesesData.{u, v} P) :
    ∃ S : ExactClosedState P,
      ∃ x : S.State, x ∈ S.closedState ∧ x ∉ S.kernelSubstate :=
  D.toSelectionHypotheses.closedStateHasExtraState

/-- The data package keeps the primitive state-transform output and a concrete
extra closed-state witness on the same closed state. -/
theorem stateClosure_inputState_eq_kernel_closedState_and_closedStateHasExtraState
    (D : SelectionHypothesesData.{u, v} P) :
    ∃ S : ExactClosedState P,
      S.stateClosure S.inputState = (P.Kernel, S.closedState) ∧
        ∃ x : S.State, x ∈ S.closedState ∧ x ∉ S.kernelSubstate :=
  D.toSelectionHypotheses
    |>.stateClosure_inputState_eq_kernel_closedState_and_closedStateHasExtraState

/-- The data package keeps the exact pair output and a concrete extra
closed-state witness on the same closed state. -/
theorem closureOutput_eq_kernel_closedState_and_closedStateHasExtraState
    (D : SelectionHypothesesData.{u, v} P) :
    ∃ S : ExactClosedState P,
      S.closureOutput = (P.Kernel, S.closedState) ∧
        ∃ x : S.State, x ∈ S.closedState ∧ x ∉ S.kernelSubstate :=
  D.toSelectionHypotheses.closureOutput_eq_kernel_closedState_and_closedStateHasExtraState

/-- The data package excludes projective scalar closure. -/
theorem not_projectivelyClosed
    (D : SelectionHypothesesData.{u, v} P) : ¬ ProjectivelyClosed P :=
  D.toSelectionHypotheses.not_projectivelyClosed

/-- The data package keeps the scalar-only boundary obstruction. -/
theorem scalarOnlyObstruction
    (D : SelectionHypothesesData.{u, v} P) :
    ScalarOnlyObstruction.{u, v} P :=
  D.scalarOnly

/-- The data package projects to the proposition-level hyperbolic Bergman
class. -/
theorem hyperbolicBergman
    (D : SelectionHypothesesData.{u, v} P) :
    HyperbolicBergmanClass.{u, v} P :=
  D.hyperbolicData.toHyperbolicBergmanClass

/-- The data package retains the concrete boundary-selected power-law model. -/
def boundaryPowerLawModel :
    BoundaryScalarObstruction.BoundaryBergmanPowerLawModel.{u, v} P :=
  D.hyperbolicData.boundaryPowerLawModel

/-- The retained boundary-selected model is exactly the model stored in the
hyperbolic Bergman data. -/
@[simp]
theorem boundaryPowerLawModel_eq :
    D.boundaryPowerLawModel = D.hyperbolicData.boundaryPowerLawModel :=
  rfl

/-- The data package keeps the selected boundary power-law kernel equality. -/
theorem boundaryKernel_eq_powerLaw :
    P.Kernel = D.boundaryPowerLawModel.powerLaw.modelKernel :=
  D.hyperbolicData.boundaryKernel_eq_powerLaw

/-- The data package keeps boundary deformation constancy. -/
theorem boundaryDeformationConstant
    (D : SelectionHypothesesData.{u, v} P) :
    BoundaryScalarObstruction.BoundaryDeformationFactorConstant.{u, v} P :=
  D.hyperbolicData.boundaryDeformationConstant

/-- The data package rejects holomorphic nonconstant boundary deformations. -/
theorem rejectsHolomorphicBoundaryDeformation
    (D : SelectionHypothesesData.{u, v} P)
    (H : BoundaryScalarObstruction.HolomorphicBoundaryDeformation.{u, v} P) :
    False :=
  D.hyperbolicData.rejectsHolomorphicBoundaryDeformation H

/-- The data package keeps the local scalar-obstruction rigidity output. -/
theorem localScalarRigidity
    (D : SelectionHypothesesData.{u, v} P) :
    ScalarObstructionRigidity.LocalScalarObstructionRigidity P :=
  D.hyperbolicData.localScalarRigidity_holds

/-- The data package rejects constant first variation for nontrivial
holomorphic perturbations. -/
theorem rejectsConstantFirstVariation
    (D : SelectionHypothesesData.{u, v} P)
    (perturbation :
      ScalarObstructionRigidity.NontrivialHolomorphicPerturbation P) :
    ¬ ScalarObstructionRigidity.ConstantFirstVariationAtLowestMode perturbation :=
  D.hyperbolicData.rejectsConstantFirstVariation perturbation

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

/-- The data-carrying selection-hypothesis constructor stores the supplied
hyperbolic Bergman data definitionally. -/
@[simp]
theorem selection_hypotheses_data_of_hyperbolicBergmanData_hyperbolicData
    {P : ReproductionProblem}
    (hExact : NonProjectiveExact P)
    (hScalar : ScalarOnlyObstruction.{u, v} P)
    (hyperbolicData : HyperbolicBergmanClassData.{u, v} P) :
    (selection_hypotheses_data_of_hyperbolicBergmanData hExact hScalar
      hyperbolicData).hyperbolicData = hyperbolicData :=
  rfl

/-- Build data-carrying FPL selection hypotheses directly from the BSO
boundary-rigidity theorem package and the SOR local-rigidity output. -/
def selection_hypotheses_data_of_boundary_rigidity
    {P : ReproductionProblem}
    (hExact : NonProjectiveExact P)
    (hBoundary :
      BoundaryScalarObstruction.BoundaryRigidityHypotheses.{u, v} P)
    (hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P) :
    SelectionHypothesesData.{u, v} P :=
  selection_hypotheses_data_of_hyperbolicBergmanData hExact
    hBoundary.scalarBoundary
    (hyperbolic_bergman_class_data_of_boundary_rigidity hBoundary hLocal)

/-- The boundary-rigidity data constructor stores the hyperbolic Bergman data
assembled from the BSO/SOR companion outputs. -/
@[simp]
theorem selection_hypotheses_data_of_boundary_rigidity_hyperbolicData
    {P : ReproductionProblem}
    (hExact : NonProjectiveExact P)
    (hBoundary :
      BoundaryScalarObstruction.BoundaryRigidityHypotheses.{u, v} P)
    (hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P) :
    (selection_hypotheses_data_of_boundary_rigidity hExact hBoundary
      hLocal).hyperbolicData =
      hyperbolic_bergman_class_data_of_boundary_rigidity hBoundary hLocal :=
  rfl

/-- Build data-carrying FPL selection hypotheses directly from BSO boundary
rigidity and the full SOR monomial-rigidity proof package. -/
def selection_hypotheses_data_of_boundary_rigidity_monomialRigidityProofData
    {P : ReproductionProblem}
    (hExact : NonProjectiveExact P)
    (hBoundary :
      BoundaryScalarObstruction.BoundaryRigidityHypotheses.{u, v} P)
    (sorData : ScalarObstructionRigidity.MonomialRigidityProofData P) :
    SelectionHypothesesData.{u, v} P :=
  selection_hypotheses_data_of_boundary_rigidity hExact hBoundary
    (ScalarObstructionRigidity.MonomialRigidityProofData.toLocalScalarObstructionRigidity
      sorData)

/-- The packaged BSO/SOR selection-hypothesis route stores hyperbolic Bergman
data assembled from the same boundary-rigidity and monomial-rigidity proof
packages. -/
@[simp]
theorem
    selection_hypotheses_data_of_boundary_rigidity_monomialRigidityProofData_hyperbolicData
    {P : ReproductionProblem}
    (hExact : NonProjectiveExact P)
    (hBoundary :
      BoundaryScalarObstruction.BoundaryRigidityHypotheses.{u, v} P)
    (sorData : ScalarObstructionRigidity.MonomialRigidityProofData P) :
    (selection_hypotheses_data_of_boundary_rigidity_monomialRigidityProofData
      hExact hBoundary sorData).hyperbolicData =
      hyperbolic_bergman_class_data_of_boundary_rigidity_monomialRigidityProofData
        hBoundary sorData :=
  rfl

/-- Build data-carrying FPL selection hypotheses directly from the
data-carrying BSO boundary-rigidity proof package and the SOR local-rigidity
output. -/
def selection_hypotheses_data_of_boundaryRigidityProofData
    {P : ReproductionProblem}
    (hExact : NonProjectiveExact P)
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P) :
    SelectionHypothesesData.{u, v} P :=
  selection_hypotheses_data_of_hyperbolicBergmanData hExact
    bsoData.inputs.scalarBoundary
    (hyperbolic_bergman_class_data_of_boundaryRigidityProofData bsoData hLocal)

/-- The BSO-proof-data selection-hypothesis route stores hyperbolic Bergman
data assembled from the retained boundary model. -/
@[simp]
theorem selection_hypotheses_data_of_boundaryRigidityProofData_hyperbolicData
    {P : ReproductionProblem}
    (hExact : NonProjectiveExact P)
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P) :
    (selection_hypotheses_data_of_boundaryRigidityProofData hExact bsoData
      hLocal).hyperbolicData =
      hyperbolic_bergman_class_data_of_boundaryRigidityProofData bsoData hLocal :=
  rfl

/-- The BSO-proof-data selection-hypothesis route exposes the retained
boundary model directly. -/
@[simp]
theorem selection_hypotheses_data_of_boundaryRigidityProofData_boundaryPowerLawModel
    {P : ReproductionProblem}
    (hExact : NonProjectiveExact P)
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P) :
    (selection_hypotheses_data_of_boundaryRigidityProofData hExact bsoData
      hLocal).boundaryPowerLawModel = bsoData.boundaryModel :=
  rfl

/-- The BSO-proof-data selection-hypothesis route exposes the retained
boundary-model kernel equality. -/
theorem selection_hypotheses_data_of_boundaryRigidityProofData_boundaryKernel_eq_powerLaw
    {P : ReproductionProblem}
    (_hExact : NonProjectiveExact P)
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (_hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P) :
    P.Kernel = bsoData.boundaryModel.powerLaw.modelKernel :=
  bsoData.boundaryModel.kernel_eq_powerLaw

/-- The BSO-proof-data selection-hypothesis route rejects holomorphic
nonconstant boundary deformations through the retained BSO proof data. -/
theorem
    selection_hypotheses_data_of_boundaryRigidityProofData_rejectsHolomorphicBoundaryDeformation
    {P : ReproductionProblem}
    (_hExact : NonProjectiveExact P)
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (_hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P)
    (H : BoundaryScalarObstruction.HolomorphicBoundaryDeformation.{u, v} P) :
    False :=
  bsoData.boundaryModel_rejectsHolomorphicBoundaryDeformation H

/-- The BSO-proof-data selection-hypothesis route keeps the supplied local
scalar-rigidity rejection of constant first variations. -/
theorem
    selection_hypotheses_data_of_boundaryRigidityProofData_rejectsConstantFirstVariation
    {P : ReproductionProblem}
    (_hExact : NonProjectiveExact P)
    (_bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (hLocal : ScalarObstructionRigidity.LocalScalarObstructionRigidity P)
    (perturbation :
      ScalarObstructionRigidity.NontrivialHolomorphicPerturbation P) :
    ¬ ScalarObstructionRigidity.ConstantFirstVariationAtLowestMode perturbation :=
  hLocal.rejectsConstantFirstVariation perturbation

/-- Build data-carrying FPL selection hypotheses directly from the
data-carrying BSO and SOR proof packages. -/
def selection_hypotheses_data_of_boundaryRigidityProofData_monomialRigidityProofData
    {P : ReproductionProblem}
    (hExact : NonProjectiveExact P)
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (sorData : ScalarObstructionRigidity.MonomialRigidityProofData P) :
    SelectionHypothesesData.{u, v} P :=
  selection_hypotheses_data_of_hyperbolicBergmanData hExact
    bsoData.inputs.scalarBoundary
    (hyperbolic_bergman_class_data_of_boundaryRigidityProofData_monomialRigidityProofData
      bsoData sorData)

/-- The fully packaged BSO/SOR selection-hypothesis route stores hyperbolic
Bergman data assembled from both proof packages. -/
@[simp]
theorem
    selection_hypotheses_data_of_boundaryRigidityProofData_monomialRigidityProofData_hyperbolicData
    {P : ReproductionProblem}
    (hExact : NonProjectiveExact P)
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (sorData : ScalarObstructionRigidity.MonomialRigidityProofData P) :
    (selection_hypotheses_data_of_boundaryRigidityProofData_monomialRigidityProofData
      hExact bsoData sorData).hyperbolicData =
      hyperbolic_bergman_class_data_of_boundaryRigidityProofData_monomialRigidityProofData
        bsoData sorData :=
  rfl

/-- The fully packaged BSO/SOR selection-hypothesis route exposes the retained
boundary model directly. -/
@[simp]
theorem
    selection_hypotheses_data_of_boundaryRigidityProofData_monomialRigidityProofData_boundaryPowerLawModel
    {P : ReproductionProblem}
    (hExact : NonProjectiveExact P)
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (sorData : ScalarObstructionRigidity.MonomialRigidityProofData P) :
    (selection_hypotheses_data_of_boundaryRigidityProofData_monomialRigidityProofData
      hExact bsoData sorData).boundaryPowerLawModel = bsoData.boundaryModel :=
  rfl

/-- The fully packaged BSO/SOR selection-hypothesis route exposes the retained
boundary-model kernel equality. -/
theorem
    selection_hypotheses_data_of_boundaryRigidityProofData_monomialRigidityProofData_boundaryKernel_eq_powerLaw
    {P : ReproductionProblem}
    (_hExact : NonProjectiveExact P)
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (_sorData : ScalarObstructionRigidity.MonomialRigidityProofData P) :
    P.Kernel = bsoData.boundaryModel.powerLaw.modelKernel :=
  bsoData.boundaryModel.kernel_eq_powerLaw

/-- The fully packaged BSO/SOR selection-hypothesis route rejects holomorphic
nonconstant boundary deformations through the retained BSO proof data. -/
theorem
    selection_hypotheses_data_of_boundaryRigidityProofData_monomialRigidityProofData_rejectsHolomorphicBoundaryDeformation
    {P : ReproductionProblem}
    (_hExact : NonProjectiveExact P)
    (bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (_sorData : ScalarObstructionRigidity.MonomialRigidityProofData P)
    (H : BoundaryScalarObstruction.HolomorphicBoundaryDeformation.{u, v} P) :
    False :=
  bsoData.boundaryModel_rejectsHolomorphicBoundaryDeformation H

/-- The fully packaged BSO/SOR selection-hypothesis route keeps local scalar
rigidity from the retained SOR monomial-rigidity proof package. -/
theorem
    selection_hypotheses_data_of_boundaryRigidityProofData_monomialRigidityProofData_rejectsConstantFirstVariation
    {P : ReproductionProblem}
    (_hExact : NonProjectiveExact P)
    (_bsoData : BoundaryScalarObstruction.BoundaryRigidityProofData.{u, v} P)
    (sorData : ScalarObstructionRigidity.MonomialRigidityProofData P)
    (perturbation :
      ScalarObstructionRigidity.NontrivialHolomorphicPerturbation P) :
    ¬ ScalarObstructionRigidity.ConstantFirstVariationAtLowestMode perturbation :=
  ScalarObstructionRigidity.MonomialRigidityProofData.rejectsConstantFirstVariationAtLowestMode
    sorData perturbation

end NoFreeParameters
end Drk
