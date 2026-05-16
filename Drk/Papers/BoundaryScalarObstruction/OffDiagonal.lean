import Drk.Papers.BoundaryScalarObstruction.AxisModel
import Drk.Papers.BoundaryScalarObstruction.Factorization

/-!
# Boundary Scalar-Obstruction Rigidity: Off-Diagonal Formula

This file records the paper-facing off-diagonal boundary factor formula.  The
analytic factor is represented as a product of two boundary profiles,

`L_{z,w}(x) = leftProfile x * rightProfile x`.

The module converts this formula into the existing deformation-factor,
two-axis, contact-residue, and holomorphic-deformation APIs.
-/

namespace Drk
namespace BoundaryScalarObstruction

universe u v

/-- A concrete off-diagonal boundary factor formula of product form. -/
structure OffDiagonalBoundaryFactorFormula (P : ReproductionProblem) where
  point : Type u
  radiusType : Type v
  radius : point -> radiusType
  leftProfile : point -> Complex
  rightProfile : point -> Complex
  holomorphicData : BoundaryHolomorphicData point
  holomorphic_value_eq :
    holomorphicData.value = fun x => leftProfile x * rightProfile x

namespace OffDiagonalBoundaryFactorFormula

variable {P : ReproductionProblem} (F : OffDiagonalBoundaryFactorFormula.{u, v} P)

/-- The paper's off-diagonal product value. -/
def value (x : F.point) : Complex :=
  F.leftProfile x * F.rightProfile x

/-- The product formula as a boundary deformation factor. -/
def toBoundaryDeformationFactor : BoundaryDeformationFactor.{u, v} P where
  point := F.point
  radiusType := F.radiusType
  radius := F.radius
  value := F.value

@[simp]
theorem toBoundaryDeformationFactor_value (x : F.point) :
    F.toBoundaryDeformationFactor.value x = F.leftProfile x * F.rightProfile x :=
  rfl

/-- A two-axis frame for an off-diagonal product formula. -/
structure TwoAxisFrame where
  axisOne : F.point
  axisTwo : F.point
  same_radius : F.radius axisOne = F.radius axisTwo

namespace TwoAxisFrame

variable {F} (A : F.TwoAxisFrame)

/-- The product factor separates the two axes. -/
def ValuesSeparate : Prop :=
  F.value A.axisOne ≠ F.value A.axisTwo

/-- Forget a product-formula two-axis frame to the generic deformation frame. -/
def toBoundaryDeformationFrame :
    F.toBoundaryDeformationFactor.TwoAxisBoundaryFrame where
  axisOne := A.axisOne
  axisTwo := A.axisTwo
  same_radius := A.same_radius

/-- Separation of the product formula is separation of the resulting deformation
factor. -/
theorem valuesSeparate_toBoundaryDeformationFrame (h : A.ValuesSeparate) :
    A.toBoundaryDeformationFrame.ValuesSeparate :=
  h

/-- A separating product-formula frame gives the generic non-radial witness for
the resulting deformation factor. -/
def toNonRadialWitness (h : A.ValuesSeparate) :
    NonRadialWitness
      F.toBoundaryDeformationFactor.radius F.toBoundaryDeformationFactor.value :=
  A.toBoundaryDeformationFrame.toNonRadialWitness
    (A.valuesSeparate_toBoundaryDeformationFrame h)

/-- A separating product formula is fiberwise nonconstant. -/
theorem isFiberwiseNonconstant_of_valuesSeparate (h : A.ValuesSeparate) :
    F.toBoundaryDeformationFactor.IsFiberwiseNonconstant :=
  A.toBoundaryDeformationFrame.isFiberwiseNonconstant_of_valuesSeparate
    (A.valuesSeparate_toBoundaryDeformationFrame h)

/-- A separating product formula is non-radial. -/
theorem isNonRadial_of_valuesSeparate (h : A.ValuesSeparate) :
    F.toBoundaryDeformationFactor.IsNonRadial :=
  A.toBoundaryDeformationFrame.isNonRadial_of_valuesSeparate
    (A.valuesSeparate_toBoundaryDeformationFrame h)

/-- A separating product formula directly rules out radiality of the resulting
deformation factor. -/
theorem not_radial_of_valuesSeparate (h : A.ValuesSeparate) :
    ¬ F.toBoundaryDeformationFactor.IsRadial :=
  A.toBoundaryDeformationFrame.not_radial_of_valuesSeparate
    (A.valuesSeparate_toBoundaryDeformationFrame h)

end TwoAxisFrame

/-- Package a product formula plus a separating two-axis frame as a holomorphic
boundary deformation. -/
def toHolomorphicBoundaryDeformation (A : F.TwoAxisFrame) (h : A.ValuesSeparate) :
    HolomorphicBoundaryDeformation.{u, v} P where
  factor := F.toBoundaryDeformationFactor
  holomorphicData := F.holomorphicData
  holomorphic_value_eq := F.holomorphic_value_eq
  twoAxisFrame := A.toBoundaryDeformationFrame
  valuesSeparate := A.valuesSeparate_toBoundaryDeformationFrame h

/-- The holomorphic deformation obtained from a separating product formula is
non-radial. -/
theorem toHolomorphicBoundaryDeformation_isNonRadial
    (A : F.TwoAxisFrame) (h : A.ValuesSeparate) :
    (F.toHolomorphicBoundaryDeformation A h).factor.IsNonRadial :=
  (F.toHolomorphicBoundaryDeformation A h).isNonRadial

/-- A contact residue produced by the off-diagonal factor formula. -/
def toContactResidue (contactVolume : BoundaryContactVolumeNormalization P) :
    BoundaryContactResidue.{u, v} P :=
  F.toBoundaryDeformationFactor.toContactResidue contactVolume

@[simp]
theorem toContactResidue_angularData
    (contactVolume : BoundaryContactVolumeNormalization P) :
    (F.toContactResidue contactVolume).angularData =
      F.toBoundaryDeformationFactor.toBoundaryAngularData :=
  rfl

/-- The residue produced by this off-diagonal formula and contact normalization. -/
def contactFactorizationResidue
    (contactVolume : BoundaryContactVolumeNormalization P) :
    BoundaryContactResidue.{u, v} P :=
  F.toContactResidue contactVolume

/-- The residue angular datum is exactly the deformation angular datum from the
off-diagonal product formula. -/
theorem contactFactorizationResidue_angularData
    (contactVolume : BoundaryContactVolumeNormalization P) :
    (F.contactFactorizationResidue contactVolume).angularData =
      F.toBoundaryDeformationFactor.toBoundaryAngularData :=
  rfl

end OffDiagonalBoundaryFactorFormula

/-- Closed-form boundary regularity certificate for the first-coordinate
off-diagonal product model: the left profile is the first coordinate and the
right profile is constantly one. -/
structure FirstCoordinateProductHolomorphicOnSphere
    (leftProfile rightProfile : Upstream.ComplexUnitSphere 2 -> Complex) : Type where
  leftProfile_eq :
    leftProfile =
      (fun z : Upstream.ComplexUnitSphere 2 =>
        (z : Upstream.ComplexCoordinateSpace 2) (0 : Fin 2))
  rightProfile_eq :
    rightProfile = (fun _ : Upstream.ComplexUnitSphere 2 => 1)

/-- The concrete first-coordinate product profiles satisfy the closed-form
boundary regularity certificate. -/
def firstCoordinateProductHolomorphicOnSphere_proof :
    FirstCoordinateProductHolomorphicOnSphere
      (fun z : Upstream.ComplexUnitSphere 2 =>
        (z : Upstream.ComplexCoordinateSpace 2) (0 : Fin 2))
      (fun _ : Upstream.ComplexUnitSphere 2 => 1) :=
  ⟨rfl, rfl⟩

/-- The unit-sphere first-coordinate deformation as the paper's product formula:
the left profile is the first coordinate and the right profile is the constant
one profile. -/
def sphereFirstCoordinateOffDiagonalFormula (P : ReproductionProblem) :
    OffDiagonalBoundaryFactorFormula.{0, 0} P where
  point := Upstream.ComplexUnitSphere 2
  radiusType := PUnit
  radius := twoAxisSphereBoundaryRadius
  leftProfile := fun z => (z : Upstream.ComplexCoordinateSpace 2) (0 : Fin 2)
  rightProfile := fun _ => 1
  holomorphicData :=
    { value := fun z =>
        (z : Upstream.ComplexCoordinateSpace 2) (0 : Fin 2) * 1
      holomorphicCertificate :=
        FirstCoordinateProductHolomorphicOnSphere
          (fun z : Upstream.ComplexUnitSphere 2 =>
            (z : Upstream.ComplexCoordinateSpace 2) (0 : Fin 2))
          (fun _ : Upstream.ComplexUnitSphere 2 => 1)
      certificate := firstCoordinateProductHolomorphicOnSphere_proof }
  holomorphic_value_eq := rfl

namespace sphereFirstCoordinateOffDiagonalFormula

variable (P : ReproductionProblem)

/-- The concrete two-axis frame for the product-formula model. -/
def twoAxisFrame :
    (sphereFirstCoordinateOffDiagonalFormula P).TwoAxisFrame where
  axisOne := complexUnitSphereAxis (0 : Fin 2)
  axisTwo := complexUnitSphereAxis (1 : Fin 2)
  same_radius := rfl

/-- The first-coordinate product formula separates the two unit-sphere axes. -/
theorem valuesSeparate :
    (twoAxisFrame P).ValuesSeparate := by
  simp [OffDiagonalBoundaryFactorFormula.TwoAxisFrame.ValuesSeparate,
    OffDiagonalBoundaryFactorFormula.value, twoAxisFrame,
    sphereFirstCoordinateOffDiagonalFormula, complexUnitSphereAxis]

/-- The product-formula model is fiberwise nonconstant. -/
theorem isFiberwiseNonconstant :
    BoundaryDeformationFactor.IsFiberwiseNonconstant
      ((sphereFirstCoordinateOffDiagonalFormula P).toBoundaryDeformationFactor) :=
  (twoAxisFrame P).isFiberwiseNonconstant_of_valuesSeparate (valuesSeparate P)

/-- The product-formula model is non-radial. -/
theorem isNonRadial :
    (sphereFirstCoordinateOffDiagonalFormula P).toBoundaryDeformationFactor.IsNonRadial :=
  (twoAxisFrame P).isNonRadial_of_valuesSeparate (valuesSeparate P)

/-- The product-formula model is not radial. -/
theorem not_radial :
    ¬ (sphereFirstCoordinateOffDiagonalFormula P).toBoundaryDeformationFactor.IsRadial :=
  (twoAxisFrame P).not_radial_of_valuesSeparate (valuesSeparate P)

/-- The product formula packages as a holomorphic boundary deformation. -/
def holomorphicDeformation :
    HolomorphicBoundaryDeformation P :=
  (sphereFirstCoordinateOffDiagonalFormula P).toHolomorphicBoundaryDeformation
    (twoAxisFrame P) (valuesSeparate P)

/-- The product-formula holomorphic deformation is non-radial. -/
theorem holomorphicDeformation_isNonRadial :
    (holomorphicDeformation P).factor.IsNonRadial :=
  (holomorphicDeformation P).isNonRadial

/-- The product-formula holomorphic deformation is not radial. -/
theorem holomorphicDeformation_not_radial :
    ¬ (holomorphicDeformation P).factor.IsRadial :=
  (holomorphicDeformation P).not_radial

end sphereFirstCoordinateOffDiagonalFormula

end BoundaryScalarObstruction
end Drk
