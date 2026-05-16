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

/-- The closed-form ball pairing vanishes on the left at the ball center. -/
@[simp]
theorem complexBallHermitian_zero_left (n : Nat)
    (w : ComplexOpenUnitBall n) :
    complexBallHermitian n 0 w = 0 := by
  simp [complexBallHermitian]

/-- The closed-form ball pairing vanishes on the right at the ball center. -/
@[simp]
theorem complexBallHermitian_zero_right (n : Nat)
    (z : ComplexOpenUnitBall n) :
    complexBallHermitian n z 0 = 0 := by
  simp [complexBallHermitian]

/-- The closed-form Bergman power-law kernel on the complex unit ball:
`(1 - ⟪z,w⟫)^(-exponent)`. -/
noncomputable def complexBallBergmanPowerLawKernel (n exponent : Nat)
    (z w : ComplexOpenUnitBall n) : Complex :=
  ((1 : Complex) - complexBallHermitian n z w) ^ (-(exponent : Int))

/-- The closed-form power-law kernel is normalized on the left at the ball
center. -/
@[simp]
theorem complexBallBergmanPowerLawKernel_zero_left (n exponent : Nat)
    (w : ComplexOpenUnitBall n) :
    complexBallBergmanPowerLawKernel n exponent 0 w = 1 := by
  simp [complexBallBergmanPowerLawKernel]

/-- The closed-form power-law kernel is normalized on the right at the ball
center. -/
@[simp]
theorem complexBallBergmanPowerLawKernel_zero_right (n exponent : Nat)
    (z : ComplexOpenUnitBall n) :
    complexBallBergmanPowerLawKernel n exponent z 0 = 1 := by
  simp [complexBallBergmanPowerLawKernel]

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

/-- The distinguished center point induced by the closed-form ball
identification. -/
noncomputable def center : P.Point :=
  D.identify.symm 0

/-- The center point maps to the center of the complex ball. -/
@[simp]
theorem identify_center :
    D.identify D.center = 0 := by
  simp [center]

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

/-- The closed-form model kernel is normalized on the left at its center. -/
@[simp]
theorem modelKernel_center_left (w : P.Point) :
    D.modelKernel D.center w = 1 := by
  simp [modelKernel, center, pulledBackComplexBallPowerLawKernel]

/-- The closed-form model kernel is normalized on the right at its center. -/
@[simp]
theorem modelKernel_center_right (z : P.Point) :
    D.modelKernel z D.center = 1 := by
  simp [modelKernel, center, pulledBackComplexBallPowerLawKernel]

/-- The reproduction kernel is normalized on the left at the closed-form center. -/
@[simp]
theorem kernel_center_left (w : P.Point) :
    P.Kernel D.center w = 1 := by
  rw [kernel_eq_model D]
  simp

/-- The reproduction kernel is normalized on the right at the closed-form center. -/
@[simp]
theorem kernel_center_right (z : P.Point) :
    P.Kernel z D.center = 1 := by
  rw [kernel_eq_model D]
  simp

/-- The reproduction kernel has unit diagonal at the closed-form center. -/
@[simp]
theorem kernel_center_center :
    P.Kernel D.center D.center = 1 :=
  D.kernel_center_left D.center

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

/-- The standard Hermitian pairing on the finite Euclidean ball model. -/
noncomputable def complexEuclideanBallHermitian (n : Nat)
    (z w : ComplexEuclideanOpenUnitBall n) : Complex :=
  Upstream.complexEuclideanBallHermitian n z w

/-- The Euclidean boundary-paper Hermitian pairing is the upstream Euclidean
complex-ball pairing. -/
theorem complexEuclideanBallHermitian_eq_upstream (n : Nat)
    (z w : ComplexEuclideanOpenUnitBall n) :
    complexEuclideanBallHermitian n z w =
      Upstream.complexEuclideanBallHermitian n z w :=
  rfl

/-- The Euclidean closed-form ball pairing is conjugate symmetric. -/
theorem complexEuclideanBallHermitian_conj_symm (n : Nat)
    (z w : ComplexEuclideanOpenUnitBall n) :
    complexEuclideanBallHermitian n w z =
      star (complexEuclideanBallHermitian n z w) := by
  simpa [complexEuclideanBallHermitian] using
    Upstream.complexEuclideanBallHermitian_conj_symm n z w

/-- The Euclidean closed-form ball pairing vanishes on the left at the ball
center. -/
@[simp]
theorem complexEuclideanBallHermitian_zero_left (n : Nat)
    (w : ComplexEuclideanOpenUnitBall n) :
    complexEuclideanBallHermitian n 0 w = 0 := by
  simp [complexEuclideanBallHermitian]

/-- The Euclidean closed-form ball pairing vanishes on the right at the ball
center. -/
@[simp]
theorem complexEuclideanBallHermitian_zero_right (n : Nat)
    (z : ComplexEuclideanOpenUnitBall n) :
    complexEuclideanBallHermitian n z 0 = 0 := by
  simp [complexEuclideanBallHermitian]

/-- On the diagonal, the Euclidean closed-form ball pairing is the squared
intrinsic norm. -/
theorem complexEuclideanBallHermitian_diag_eq_norm_sq (n : Nat)
    (z : ComplexEuclideanOpenUnitBall n) :
    complexEuclideanBallHermitian n z z =
      ((‖(z : ComplexEuclideanSpace n)‖ ^ 2 : ℝ) : Complex) := by
  simpa [complexEuclideanBallHermitian] using
    Upstream.complexEuclideanBallHermitian_diag_eq_norm_sq n z

/-- The Euclidean closed-form diagonal denominator is nonzero on the open ball. -/
theorem complexEuclideanBall_one_sub_diag_ne_zero (n : Nat)
    (z : ComplexEuclideanOpenUnitBall n) :
    (1 : Complex) - complexEuclideanBallHermitian n z z ≠ 0 := by
  simpa [complexEuclideanBallHermitian] using
    Upstream.complexEuclideanBall_one_sub_diag_ne_zero n z

/-- The closed-form Bergman power-law kernel on the Euclidean complex unit
ball: `(1 - ⟪z,w⟫)^(-exponent)`. -/
noncomputable def complexEuclideanBallBergmanPowerLawKernel (n exponent : Nat)
    (z w : ComplexEuclideanOpenUnitBall n) : Complex :=
  ((1 : Complex) - complexEuclideanBallHermitian n z w) ^ (-(exponent : Int))

/-- Diagonal closed form for the Euclidean Bergman power-law kernel. -/
theorem complexEuclideanBallBergmanPowerLawKernel_diag_eq
    (n exponent : Nat) (z : ComplexEuclideanOpenUnitBall n) :
    complexEuclideanBallBergmanPowerLawKernel n exponent z z =
      ((1 : Complex) - complexEuclideanBallHermitian n z z) ^
        (-(exponent : Int)) :=
  rfl

/-- Diagonal closed form in the intrinsic Euclidean radius. -/
theorem complexEuclideanBallBergmanPowerLawKernel_diag_eq_intrinsicRadius
    (n exponent : Nat) (z : ComplexEuclideanOpenUnitBall n) :
    complexEuclideanBallBergmanPowerLawKernel n exponent z z =
      ((1 : Complex) -
          ((‖(z : ComplexEuclideanSpace n)‖ ^ 2 : ℝ) : Complex)) ^
        (-(exponent : Int)) := by
  unfold complexEuclideanBallBergmanPowerLawKernel
  rw [complexEuclideanBallHermitian_diag_eq_norm_sq]

/-- The Euclidean closed-form power-law kernel is normalized on the left at the
ball center. -/
@[simp]
theorem complexEuclideanBallBergmanPowerLawKernel_zero_left (n exponent : Nat)
    (w : ComplexEuclideanOpenUnitBall n) :
    complexEuclideanBallBergmanPowerLawKernel n exponent 0 w = 1 := by
  simp [complexEuclideanBallBergmanPowerLawKernel]

/-- The Euclidean closed-form power-law kernel is normalized on the right at the
ball center. -/
@[simp]
theorem complexEuclideanBallBergmanPowerLawKernel_zero_right (n exponent : Nat)
    (z : ComplexEuclideanOpenUnitBall n) :
    complexEuclideanBallBergmanPowerLawKernel n exponent z 0 = 1 := by
  simp [complexEuclideanBallBergmanPowerLawKernel]

/-- The Euclidean closed-form Bergman power-law kernel is Hermitian. -/
theorem complexEuclideanBallBergmanPowerLawKernel_hermitian (n exponent : Nat)
    (z w : ComplexEuclideanOpenUnitBall n) :
    complexEuclideanBallBergmanPowerLawKernel n exponent w z =
      star (complexEuclideanBallBergmanPowerLawKernel n exponent z w) := by
  unfold complexEuclideanBallBergmanPowerLawKernel
  rw [star_zpow₀, star_sub, complexEuclideanBallHermitian_conj_symm n z w]
  simp

/-- The Euclidean closed-form power-law diagonal denominator is nonzero. -/
theorem complexEuclideanBallBergmanPowerLawKernel_diag_denominator_ne_zero
    (n : Nat) (z : ComplexEuclideanOpenUnitBall n) :
    (1 : Complex) - complexEuclideanBallHermitian n z z ≠ 0 :=
  complexEuclideanBall_one_sub_diag_ne_zero n z

/-- The Euclidean closed-form power-law kernel has nonzero diagonal values. -/
theorem complexEuclideanBallBergmanPowerLawKernel_diag_ne_zero
    (n exponent : Nat) (z : ComplexEuclideanOpenUnitBall n) :
    complexEuclideanBallBergmanPowerLawKernel n exponent z z ≠ 0 := by
  unfold complexEuclideanBallBergmanPowerLawKernel
  exact zpow_ne_zero (-(exponent : Int))
    (complexEuclideanBallBergmanPowerLawKernel_diag_denominator_ne_zero n z)

/-- Pull the Euclidean closed-form ball power-law kernel back to an abstract
reproduction problem through a chosen identification with the Euclidean complex
ball. -/
noncomputable def pulledBackComplexEuclideanBallPowerLawKernel
    {P : ReproductionProblem} (n exponent : Nat)
    (identify : P.Point ≃ ComplexEuclideanOpenUnitBall n) :
    P.Point -> P.Point -> Complex :=
  fun z w =>
    complexEuclideanBallBergmanPowerLawKernel n exponent (identify z) (identify w)

/-- Pulling back the Euclidean closed-form ball power-law kernel preserves its
Hermitian symmetry. -/
theorem pulledBackComplexEuclideanBallPowerLawKernel_hermitian
    {P : ReproductionProblem} (n exponent : Nat)
    (identify : P.Point ≃ ComplexEuclideanOpenUnitBall n) (z w : P.Point) :
    pulledBackComplexEuclideanBallPowerLawKernel n exponent identify w z =
      star (pulledBackComplexEuclideanBallPowerLawKernel n exponent identify z w) :=
  complexEuclideanBallBergmanPowerLawKernel_hermitian n exponent
    (identify z) (identify w)

/-- Pulling back the Euclidean closed-form ball power-law kernel preserves
nonzero diagonal values. -/
theorem pulledBackComplexEuclideanBallPowerLawKernel_diag_ne_zero
    {P : ReproductionProblem} (n exponent : Nat)
    (identify : P.Point ≃ ComplexEuclideanOpenUnitBall n) (z : P.Point) :
    pulledBackComplexEuclideanBallPowerLawKernel n exponent identify z z ≠ 0 :=
  complexEuclideanBallBergmanPowerLawKernel_diag_ne_zero
    n exponent (identify z)

/-- Diagonal closed form after pulling back the Euclidean ball power-law
kernel. -/
theorem pulledBackComplexEuclideanBallPowerLawKernel_diag_eq
    {P : ReproductionProblem} (n exponent : Nat)
    (identify : P.Point ≃ ComplexEuclideanOpenUnitBall n) (z : P.Point) :
    pulledBackComplexEuclideanBallPowerLawKernel n exponent identify z z =
      ((1 : Complex) - complexEuclideanBallHermitian n (identify z) (identify z)) ^
        (-(exponent : Int)) :=
  rfl

/-- Data saying that a reproduction problem has the closed-form Euclidean
complex-ball Bergman power-law kernel. -/
structure ClosedFormEuclideanBergmanPowerLawData (P : ReproductionProblem) where
  dimension : Nat
  exponent : Nat
  exponent_ne_zero : exponent ≠ 0
  identify : P.Point ≃ ComplexEuclideanOpenUnitBall dimension
  kernel_eq_closedForm :
    P.Kernel =
      pulledBackComplexEuclideanBallPowerLawKernel dimension exponent identify

namespace ClosedFormEuclideanBergmanPowerLawData

variable {P : ReproductionProblem}
    (D : ClosedFormEuclideanBergmanPowerLawData P)

/-- The Euclidean closed-form model kernel determined by the data. -/
noncomputable def modelKernel : P.Point -> P.Point -> Complex :=
  pulledBackComplexEuclideanBallPowerLawKernel
    D.dimension D.exponent D.identify

/-- The distinguished center point induced by the Euclidean closed-form ball
identification. -/
noncomputable def center : P.Point :=
  D.identify.symm 0

/-- The Euclidean center point maps to the center of the complex ball. -/
@[simp]
theorem identify_center :
    D.identify D.center = 0 := by
  simp [center]

/-- The reproduction kernel agrees with the Euclidean closed-form model kernel. -/
theorem kernel_eq_model : P.Kernel = D.modelKernel :=
  D.kernel_eq_closedForm

/-- The Euclidean closed-form model kernel determined by the data is Hermitian. -/
theorem modelKernel_hermitian (z w : P.Point) :
    D.modelKernel w z = star (D.modelKernel z w) :=
  pulledBackComplexEuclideanBallPowerLawKernel_hermitian
    D.dimension D.exponent D.identify z w

/-- The reproduction kernel is Hermitian when it is identified with the
Euclidean closed-form complex-ball power-law model. -/
theorem kernel_hermitian (D : ClosedFormEuclideanBergmanPowerLawData P)
    (z w : P.Point) :
    P.Kernel w z = star (P.Kernel z w) := by
  calc
    P.Kernel w z = D.modelKernel w z := by
      rw [kernel_eq_model D]
    _ = star (D.modelKernel z w) :=
      modelKernel_hermitian D z w
    _ = star (P.Kernel z w) := by
      rw [kernel_eq_model D]

/-- The Euclidean closed-form model kernel has nonzero diagonal values. -/
theorem modelKernel_diag_ne_zero (z : P.Point) :
    D.modelKernel z z ≠ 0 :=
  pulledBackComplexEuclideanBallPowerLawKernel_diag_ne_zero
    D.dimension D.exponent D.identify z

/-- The Euclidean closed-form model kernel has the explicit power-law diagonal
formula. -/
theorem modelKernel_diag_eq (z : P.Point) :
    D.modelKernel z z =
      ((1 : Complex) -
          complexEuclideanBallHermitian D.dimension (D.identify z) (D.identify z)) ^
        (-(D.exponent : Int)) :=
  pulledBackComplexEuclideanBallPowerLawKernel_diag_eq
    D.dimension D.exponent D.identify z

/-- The Euclidean closed-form model kernel has the intrinsic-radius diagonal
formula. -/
theorem modelKernel_diag_eq_intrinsicRadius (z : P.Point) :
    D.modelKernel z z =
      ((1 : Complex) -
          ((‖(D.identify z : ComplexEuclideanSpace D.dimension)‖ ^ 2 : ℝ) :
            Complex)) ^
        (-(D.exponent : Int)) :=
  complexEuclideanBallBergmanPowerLawKernel_diag_eq_intrinsicRadius
    D.dimension D.exponent (D.identify z)

/-- The reproduction kernel has nonzero diagonal values when it is identified
with the Euclidean closed-form complex-ball power-law model. -/
theorem kernel_diag_ne_zero (D : ClosedFormEuclideanBergmanPowerLawData P)
    (z : P.Point) :
    P.Kernel z z ≠ 0 := by
  rw [kernel_eq_model D]
  exact D.modelKernel_diag_ne_zero z

/-- The reproduction kernel has the explicit Euclidean closed-form power-law
diagonal formula. -/
theorem kernel_diag_eq_closedForm (D : ClosedFormEuclideanBergmanPowerLawData P)
    (z : P.Point) :
    P.Kernel z z =
      ((1 : Complex) -
          complexEuclideanBallHermitian D.dimension (D.identify z) (D.identify z)) ^
        (-(D.exponent : Int)) := by
  rw [kernel_eq_model D]
  exact D.modelKernel_diag_eq z

/-- The reproduction kernel has the intrinsic-radius Euclidean closed-form
diagonal formula. -/
theorem kernel_diag_eq_intrinsicRadius
    (D : ClosedFormEuclideanBergmanPowerLawData P) (z : P.Point) :
    P.Kernel z z =
      ((1 : Complex) -
          ((‖(D.identify z : ComplexEuclideanSpace D.dimension)‖ ^ 2 : ℝ) :
            Complex)) ^
        (-(D.exponent : Int)) := by
  rw [kernel_eq_model D]
  exact D.modelKernel_diag_eq_intrinsicRadius z

/-- The Euclidean closed-form model kernel is normalized on the left at its
center. -/
@[simp]
theorem modelKernel_center_left (w : P.Point) :
    D.modelKernel D.center w = 1 := by
  simp [modelKernel, center, pulledBackComplexEuclideanBallPowerLawKernel]

/-- The Euclidean closed-form model kernel is normalized on the right at its
center. -/
@[simp]
theorem modelKernel_center_right (z : P.Point) :
    D.modelKernel z D.center = 1 := by
  simp [modelKernel, center, pulledBackComplexEuclideanBallPowerLawKernel]

/-- The reproduction kernel is normalized on the left at the Euclidean
closed-form center. -/
@[simp]
theorem kernel_center_left (w : P.Point) :
    P.Kernel D.center w = 1 := by
  rw [kernel_eq_model D]
  simp

/-- The reproduction kernel is normalized on the right at the Euclidean
closed-form center. -/
@[simp]
theorem kernel_center_right (z : P.Point) :
    P.Kernel z D.center = 1 := by
  rw [kernel_eq_model D]
  simp

/-- The reproduction kernel has unit diagonal at the Euclidean closed-form
center. -/
@[simp]
theorem kernel_center_center :
    P.Kernel D.center D.center = 1 :=
  D.kernel_center_left D.center

/-- Package Euclidean closed-form power-law data as boundary power-law kernel
data. -/
noncomputable def toBoundaryPowerLawKernelData :
    BoundaryPowerLawKernelData P where
  exponent := D.exponent
  exponent_ne_zero := D.exponent_ne_zero
  modelKernel := D.modelKernel
  kernel_eq_model := D.kernel_eq_model

/-- Package Euclidean closed-form power-law data as the BSO boundary-selected
model. -/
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

/-- Euclidean closed-form power-law data, together with the BSO
contact/deformation outputs, selects the BSO power-law class. -/
theorem toBoundaryBergmanPowerLawClass
    (D : ClosedFormEuclideanBergmanPowerLawData P)
    (standardContactResidue : BoundaryContactResidue.{u, v} P)
    (standardContactResidue_standard :
      standardContactResidue.HasStandardContactVolume)
    (deformationConstant : BoundaryDeformationFactorConstant.{u, v} P) :
    BoundaryBergmanPowerLawClass.{u, v} P :=
  ⟨ClosedFormEuclideanBergmanPowerLawData.toBoundaryBergmanPowerLawModel D
    standardContactResidue standardContactResidue_standard deformationConstant⟩

end ClosedFormEuclideanBergmanPowerLawData

end BoundaryScalarObstruction
end Drk
