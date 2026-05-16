import Drk.Papers.BoundaryScalarObstruction.Basic
import Drk.Upstream.Analysis.Complex.UnitBall
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Boundary Scalar-Obstruction Rigidity: Closed-Form Power-Law Kernel

This file gives the boundary-selected Bergman power-law class a concrete
closed-form kernel on the complex ball:

`K_γ(z,w) = (1 - ⟪z,w⟫)^(-γ)`.

The positivity and analytic continuation theory for this kernel belongs in
upstream/global Bergman files.  Here we only record the closed formula and the
bridge into the BSO `BoundaryBergmanPowerLawModel` package.
-/

namespace Drk
namespace BoundaryScalarObstruction

open Upstream
open scoped BigOperators ComplexConjugate

universe u v

/-- The standard Hermitian pairing on the finite coordinate ball model. -/
noncomputable def complexBallHermitian (n : Nat)
    (z w : ComplexOpenUnitBall n) : Complex :=
  Upstream.complexBallHermitian n z w

/-- The boundary-paper Hermitian pairing is the upstream complex-ball pairing. -/
theorem complexBallHermitian_eq_upstream (n : Nat)
    (z w : ComplexOpenUnitBall n) :
    complexBallHermitian n z w = Upstream.complexBallHermitian n z w :=
  rfl

/-- The closed-form ball pairing is conjugate symmetric. -/
theorem complexBallHermitian_conj_symm (n : Nat)
    (z w : ComplexOpenUnitBall n) :
    complexBallHermitian n w z = star (complexBallHermitian n z w) := by
  simpa [complexBallHermitian] using
    Upstream.complexBallHermitian_conj_symm n z w

/-- The closed-form Bergman power-law kernel on the complex unit ball:
`(1 - ⟪z,w⟫)^(-exponent)`. -/
noncomputable def complexBallBergmanPowerLawKernel (n exponent : Nat)
    (z w : ComplexOpenUnitBall n) : Complex :=
  ((1 : Complex) - complexBallHermitian n z w) ^ (-(exponent : Int))

/-- The closed-form Bergman power-law kernel is Hermitian. -/
theorem complexBallBergmanPowerLawKernel_hermitian (n exponent : Nat)
    (z w : ComplexOpenUnitBall n) :
    complexBallBergmanPowerLawKernel n exponent w z =
      star (complexBallBergmanPowerLawKernel n exponent z w) := by
  unfold complexBallBergmanPowerLawKernel
  rw [star_zpow₀, star_sub, complexBallHermitian_conj_symm n z w]
  simp

/-- Pull the closed-form ball power-law kernel back to an abstract reproduction
problem through a chosen identification with `ComplexOpenUnitBall n`. -/
noncomputable def pulledBackComplexBallPowerLawKernel {P : ReproductionProblem}
    (n exponent : Nat) (identify : P.Point ≃ ComplexOpenUnitBall n) :
    P.Point -> P.Point -> Complex :=
  fun z w => complexBallBergmanPowerLawKernel n exponent (identify z) (identify w)

/-- Pulling back the closed-form ball power-law kernel preserves its Hermitian
symmetry. -/
theorem pulledBackComplexBallPowerLawKernel_hermitian {P : ReproductionProblem}
    (n exponent : Nat) (identify : P.Point ≃ ComplexOpenUnitBall n)
    (z w : P.Point) :
    pulledBackComplexBallPowerLawKernel n exponent identify w z =
      star (pulledBackComplexBallPowerLawKernel n exponent identify z w) :=
  complexBallBergmanPowerLawKernel_hermitian n exponent (identify z) (identify w)

/-- Data saying that a reproduction problem has the closed-form complex-ball
Bergman power-law kernel. -/
structure ClosedFormBergmanPowerLawData (P : ReproductionProblem) where
  dimension : Nat
  exponent : Nat
  exponent_ne_zero : exponent ≠ 0
  identify : P.Point ≃ ComplexOpenUnitBall dimension
  kernel_eq_closedForm :
    P.Kernel = pulledBackComplexBallPowerLawKernel dimension exponent identify

namespace ClosedFormBergmanPowerLawData

variable {P : ReproductionProblem} (D : ClosedFormBergmanPowerLawData P)

/-- The closed-form model kernel determined by the data. -/
noncomputable def modelKernel : P.Point -> P.Point -> Complex :=
  pulledBackComplexBallPowerLawKernel D.dimension D.exponent D.identify

/-- The reproduction kernel agrees with the closed-form model kernel. -/
theorem kernel_eq_model : P.Kernel = D.modelKernel :=
  D.kernel_eq_closedForm

/-- The closed-form model kernel determined by the data is Hermitian. -/
theorem modelKernel_hermitian (z w : P.Point) :
    D.modelKernel w z = star (D.modelKernel z w) :=
  pulledBackComplexBallPowerLawKernel_hermitian D.dimension D.exponent D.identify z w

/-- The reproduction kernel is Hermitian when it is identified with the
closed-form complex-ball power-law model. -/
theorem kernel_hermitian (D : ClosedFormBergmanPowerLawData P) (z w : P.Point) :
    P.Kernel w z = star (P.Kernel z w) := by
  calc
    P.Kernel w z = D.modelKernel w z := by
      rw [kernel_eq_model D]
    _ = star (D.modelKernel z w) :=
      modelKernel_hermitian D z w
    _ = star (P.Kernel z w) := by
      rw [kernel_eq_model D]

/-- Package closed-form power-law data as boundary power-law kernel data. -/
noncomputable def toBoundaryPowerLawKernelData :
    BoundaryPowerLawKernelData P where
  exponent := D.exponent
  exponent_ne_zero := D.exponent_ne_zero
  modelKernel := D.modelKernel
  kernel_eq_model := D.kernel_eq_model

/-- Package closed-form power-law data as the BSO boundary-selected model. -/
noncomputable def toBoundaryBergmanPowerLawModel
    (standardContactResidue : BoundaryContactResidue.{u, v} P)
    (standardContactResidue_standard :
      standardContactResidue.HasStandardContactVolume)
    (deformationConstant : BoundaryDeformationFactorConstant.{u, v} P) :
    BoundaryBergmanPowerLawModel.{u, v} P where
  powerLaw := D.toBoundaryPowerLawKernelData
  standardContactResidue := standardContactResidue
  standardContactResidue_standard := standardContactResidue_standard
  deformationConstant := deformationConstant

/-- Closed-form power-law data, together with the BSO contact/deformation
outputs, selects the BSO power-law class. -/
theorem toBoundaryBergmanPowerLawClass
    (D : ClosedFormBergmanPowerLawData P)
    (standardContactResidue : BoundaryContactResidue.{u, v} P)
    (standardContactResidue_standard :
      standardContactResidue.HasStandardContactVolume)
    (deformationConstant : BoundaryDeformationFactorConstant.{u, v} P) :
    BoundaryBergmanPowerLawClass.{u, v} P :=
  ⟨ClosedFormBergmanPowerLawData.toBoundaryBergmanPowerLawModel D
    standardContactResidue standardContactResidue_standard deformationConstant⟩

end ClosedFormBergmanPowerLawData

end BoundaryScalarObstruction
end Drk
