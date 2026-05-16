import Drk.Papers.BoundaryScalarObstruction.Basic
import Drk.Upstream.Analysis.Complex.UnitBall

/-!
# Boundary Scalar-Obstruction Rigidity: Two-Axis Model

This file instantiates the BSO.3 two-axis witness on the concrete coordinate
axes in `ℂ²`.

The coordinate axes are proved to lie on `ComplexUnitSphere 2`.  The sphere
model uses the boundary-radius equivalence relation as the radius map: both
axes are points on the same boundary contact layer.  The deformation factor is
the first coordinate.  It separates the two axes, therefore the general
two-axis frame constructor gives fiberwise nonconstancy and non-radiality.
-/

namespace Drk
namespace BoundaryScalarObstruction

open Upstream

/-- The coordinate axis vector `eᵢ` in `ℂ²`. -/
def complexCoordinateAxis (i : Fin 2) : ComplexCoordinateSpace 2 :=
  Pi.single (M := fun _ : Fin 2 => Complex) i 1

@[simp]
theorem complexCoordinateAxis_same (i : Fin 2) :
    complexCoordinateAxis i i = 1 := by
  simp [complexCoordinateAxis]

@[simp]
theorem complexCoordinateAxis_zero_ne_one :
    complexCoordinateAxis (0 : Fin 2) (1 : Fin 2) = 0 := by
  simp [complexCoordinateAxis]

@[simp]
theorem complexCoordinateAxis_one_ne_zero :
    complexCoordinateAxis (1 : Fin 2) (0 : Fin 2) = 0 := by
  simp [complexCoordinateAxis]

/-- Each coordinate axis has norm one in `ℂ²`. -/
theorem complexCoordinateAxis_norm_eq_one (i : Fin 2) :
    ‖complexCoordinateAxis i‖ = 1 := by
  fin_cases i
  · rw [Pi.norm_def]
    rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} from rfl]
    simp [complexCoordinateAxis]
  · rw [Pi.norm_def]
    rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} from rfl]
    simp [complexCoordinateAxis]

/-- The coordinate axis `eᵢ` as an actual point of the unit sphere in `ℂ²`. -/
def complexUnitSphereAxis (i : Fin 2) : ComplexUnitSphere 2 :=
  ⟨complexCoordinateAxis i, complexCoordinateAxis_norm_eq_one i⟩

/-- Boundary-radius equivalence for the two-axis model.  All points in this
model lie in the same boundary contact layer. -/
def twoAxisBoundaryRadius (_z : ComplexCoordinateSpace 2) : PUnit :=
  PUnit.unit

/-- The first-coordinate boundary deformation on the concrete two-axis model. -/
def firstCoordinateBoundaryDeformation (P : ReproductionProblem) :
    BoundaryDeformationFactor.{0, 0} P where
  point := ComplexCoordinateSpace 2
  radiusType := PUnit
  radius := twoAxisBoundaryRadius
  value := fun z => z (0 : Fin 2)

namespace firstCoordinateBoundaryDeformation

variable (P : ReproductionProblem)

/-- The concrete `e₁/e₂` two-axis frame for the first-coordinate deformation. -/
def twoAxisFrame :
    (firstCoordinateBoundaryDeformation P).TwoAxisBoundaryFrame where
  axisOne := complexCoordinateAxis (0 : Fin 2)
  axisTwo := complexCoordinateAxis (1 : Fin 2)
  same_radius := rfl

/-- The first-coordinate deformation separates the two coordinate axes. -/
theorem valuesSeparate :
    (twoAxisFrame P).ValuesSeparate := by
  simp [BoundaryDeformationFactor.TwoAxisBoundaryFrame.ValuesSeparate,
    twoAxisFrame, firstCoordinateBoundaryDeformation]

/-- The concrete two-axis model is fiberwise nonconstant. -/
theorem isFiberwiseNonconstant :
    (firstCoordinateBoundaryDeformation P).IsFiberwiseNonconstant :=
  (twoAxisFrame P).isFiberwiseNonconstant_of_valuesSeparate (valuesSeparate P)

/-- The concrete two-axis model is non-radial. -/
theorem isNonRadial :
    (firstCoordinateBoundaryDeformation P).IsNonRadial :=
  (twoAxisFrame P).isNonRadial_of_valuesSeparate (valuesSeparate P)

/-- The first-coordinate deformation is not radial with respect to the boundary
radius equivalence. -/
theorem not_radial :
    ¬ (firstCoordinateBoundaryDeformation P).IsRadial :=
  (firstCoordinateBoundaryDeformation P).offDiagonal_nonradial_of_witness
    (isNonRadial P)

end firstCoordinateBoundaryDeformation

/-- Boundary-radius equivalence for actual unit-sphere points in the two-axis
model. -/
def twoAxisSphereBoundaryRadius (_z : ComplexUnitSphere 2) : PUnit :=
  PUnit.unit

/-- Closed-form boundary regularity certificate for a unit-sphere profile that
is exactly the first coordinate projection. -/
structure FirstCoordinateBoundaryHolomorphicOnSphere
    (value : ComplexUnitSphere 2 -> Complex) : Type where
  value_eq_firstCoordinate :
    value = fun z : ComplexUnitSphere 2 => (z : ComplexCoordinateSpace 2) (0 : Fin 2)

/-- The coordinate projection satisfies the closed-form boundary regularity
certificate used by the two-axis model. -/
def firstCoordinateBoundaryHolomorphicOnSphere_proof :
    FirstCoordinateBoundaryHolomorphicOnSphere
      (fun z : ComplexUnitSphere 2 => (z : ComplexCoordinateSpace 2) (0 : Fin 2)) :=
  ⟨rfl⟩

/-- The first-coordinate boundary deformation on the actual unit sphere
`ComplexUnitSphere 2`. -/
def sphereFirstCoordinateBoundaryDeformation (P : ReproductionProblem) :
    BoundaryDeformationFactor.{0, 0} P where
  point := ComplexUnitSphere 2
  radiusType := PUnit
  radius := twoAxisSphereBoundaryRadius
  value := fun z => (z : ComplexCoordinateSpace 2) (0 : Fin 2)

namespace sphereFirstCoordinateBoundaryDeformation

variable (P : ReproductionProblem)

/-- The concrete `e₁/e₂` two-axis frame inside `ComplexUnitSphere 2`. -/
def twoAxisFrame :
    (sphereFirstCoordinateBoundaryDeformation P).TwoAxisBoundaryFrame where
  axisOne := complexUnitSphereAxis (0 : Fin 2)
  axisTwo := complexUnitSphereAxis (1 : Fin 2)
  same_radius := rfl

/-- The first-coordinate deformation separates the two unit-sphere coordinate
axes. -/
theorem valuesSeparate :
    (twoAxisFrame P).ValuesSeparate := by
  simp [BoundaryDeformationFactor.TwoAxisBoundaryFrame.ValuesSeparate,
    twoAxisFrame, sphereFirstCoordinateBoundaryDeformation, complexUnitSphereAxis]

/-- The unit-sphere two-axis model is fiberwise nonconstant. -/
theorem isFiberwiseNonconstant :
    (sphereFirstCoordinateBoundaryDeformation P).IsFiberwiseNonconstant :=
  (twoAxisFrame P).isFiberwiseNonconstant_of_valuesSeparate (valuesSeparate P)

/-- The unit-sphere two-axis model is non-radial. -/
theorem isNonRadial :
    (sphereFirstCoordinateBoundaryDeformation P).IsNonRadial :=
  (twoAxisFrame P).isNonRadial_of_valuesSeparate (valuesSeparate P)

/-- The unit-sphere first-coordinate deformation is not radial with respect to
the boundary radius equivalence. -/
theorem not_radial :
    ¬ (sphereFirstCoordinateBoundaryDeformation P).IsRadial :=
  (sphereFirstCoordinateBoundaryDeformation P).offDiagonal_nonradial_of_witness
    (isNonRadial P)

/-- The unit-sphere first-coordinate deformation carries the closed-form
boundary regularity certificate. -/
def holomorphicOnBoundary :
    FirstCoordinateBoundaryHolomorphicOnSphere
      (fun z : ComplexUnitSphere 2 =>
        (sphereFirstCoordinateBoundaryDeformation P).value z) :=
  firstCoordinateBoundaryHolomorphicOnSphere_proof

/-- The first-coordinate deformation on the unit sphere, packaged as a
holomorphic boundary deformation using the closed-form coordinate-profile
regularity certificate. -/
def holomorphicDeformation :
    HolomorphicBoundaryDeformation P where
  factor := sphereFirstCoordinateBoundaryDeformation P
  holomorphicData :=
    { value := fun z : ComplexUnitSphere 2 =>
        (sphereFirstCoordinateBoundaryDeformation P).value z
      holomorphicCertificate :=
        FirstCoordinateBoundaryHolomorphicOnSphere
          (fun z : ComplexUnitSphere 2 =>
            (sphereFirstCoordinateBoundaryDeformation P).value z)
      certificate := holomorphicOnBoundary P }
  holomorphic_value_eq := rfl
  twoAxisFrame := twoAxisFrame P
  valuesSeparate := valuesSeparate P

/-- The packaged holomorphic first-coordinate deformation is fiberwise
nonconstant. -/
theorem holomorphicDeformation_isFiberwiseNonconstant :
    (holomorphicDeformation P).factor.IsFiberwiseNonconstant :=
  (holomorphicDeformation P).isFiberwiseNonconstant

/-- The packaged holomorphic first-coordinate deformation is non-radial. -/
theorem holomorphicDeformation_isNonRadial :
    (holomorphicDeformation P).factor.IsNonRadial :=
  (holomorphicDeformation P).isNonRadial

/-- The packaged holomorphic first-coordinate deformation is not radial. -/
theorem holomorphicDeformation_not_radial :
    ¬ (holomorphicDeformation P).factor.IsRadial :=
  (holomorphicDeformation P).not_radial

end sphereFirstCoordinateBoundaryDeformation

end BoundaryScalarObstruction
end Drk
