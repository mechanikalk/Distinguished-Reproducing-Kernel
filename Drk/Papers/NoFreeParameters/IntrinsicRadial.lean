import Drk.Papers.NoFreeParameters.Normalization
import Drk.Papers.NoFreeParameters.ScalarObstruction
import Drk.Papers.BoundaryScalarObstruction.PowerLaw
import Drk.Upstream.Analysis.Complex.UnitBall

/-!
# No Free Parameters: Intrinsic Radial Form

This file records the first formal version of the paper's Section 6 layer.  The
analytic work is still abstract, but the statements now expose the intended
dependency: rewriting the ball kernel in intrinsic radial/contrast coordinates
is the input that produces a residual scalar obstruction.
-/

namespace Drk
namespace NoFreeParameters

open Filter
open scoped Topology
open Upstream

universe u v

variable {ι : Type v}

/-- The intrinsic radius of a point in the Euclidean complex open unit ball. -/
noncomputable def intrinsicRadius
    (n : Nat) (z : ComplexEuclideanOpenUnitBall n) : ℝ :=
  ‖(z : ComplexEuclideanSpace n)‖

theorem intrinsicRadius_nonneg
    (n : Nat) (z : ComplexEuclideanOpenUnitBall n) :
    0 ≤ intrinsicRadius n z :=
  norm_nonneg _

theorem intrinsicRadius_lt_one
    (n : Nat) (z : ComplexEuclideanOpenUnitBall n) :
    intrinsicRadius n z < 1 :=
  z.property

/-- A kernel on the ball is in contrast-ball form when it factors through a
single intrinsic contrast coordinate. -/
structure ContrastBallKernelForm (n : Nat) where
  kernel :
    ComplexEuclideanOpenUnitBall n -> ComplexEuclideanOpenUnitBall n -> Complex
  contrast :
    ComplexEuclideanOpenUnitBall n -> ComplexEuclideanOpenUnitBall n -> ℝ
  profile : ℝ -> Complex
  kernel_eq_profile :
    ∀ z w, kernel z w = profile (contrast z w)

namespace ContrastBallKernelForm

variable {n : Nat} (F : ContrastBallKernelForm n)

@[simp]
theorem apply_eq_profile (z w : ComplexEuclideanOpenUnitBall n) :
    F.kernel z w = F.profile (F.contrast z w) :=
  F.kernel_eq_profile z w

end ContrastBallKernelForm

/-- A complex-valued contrast-ball form.

The paper's closed-form Bergman kernel is naturally a function of the Hermitian
contrast `⟪z,w⟫`, not only of a real radial coordinate.  This structure records
that off-diagonal form while leaving the older real-valued `ContrastBallKernelForm`
available for purely radial/diagonal arguments. -/
structure ComplexContrastBallKernelForm (n : Nat) where
  kernel :
    ComplexEuclideanOpenUnitBall n -> ComplexEuclideanOpenUnitBall n -> Complex
  contrast :
    ComplexEuclideanOpenUnitBall n -> ComplexEuclideanOpenUnitBall n -> Complex
  profile : Complex -> Complex
  kernel_eq_profile :
    ∀ z w, kernel z w = profile (contrast z w)

namespace ComplexContrastBallKernelForm

variable {n : Nat} (F : ComplexContrastBallKernelForm n)

@[simp]
theorem apply_eq_profile (z w : ComplexEuclideanOpenUnitBall n) :
    F.kernel z w = F.profile (F.contrast z w) :=
  F.kernel_eq_profile z w

end ComplexContrastBallKernelForm

/-- The closed-form Euclidean Bergman power-law kernel as a complex
Hermitian-contrast ball form. -/
noncomputable def euclideanBergmanPowerLawComplexContrastBallForm
    (n exponent : Nat) : ComplexContrastBallKernelForm n where
  kernel :=
    BoundaryScalarObstruction.complexEuclideanBallBergmanPowerLawKernel
      n exponent
  contrast := BoundaryScalarObstruction.complexEuclideanBallHermitian n
  profile := fun ζ => ((1 : Complex) - ζ) ^ (-(exponent : Int))
  kernel_eq_profile := by
    intro z w
    rfl

namespace euclideanBergmanPowerLawComplexContrastBallForm

@[simp]
theorem kernel_eq
    (n exponent : Nat) (z w : ComplexEuclideanOpenUnitBall n) :
    (euclideanBergmanPowerLawComplexContrastBallForm n exponent).kernel z w =
      BoundaryScalarObstruction.complexEuclideanBallBergmanPowerLawKernel
        n exponent z w :=
  rfl

@[simp]
theorem contrast_eq
    (n exponent : Nat) (z w : ComplexEuclideanOpenUnitBall n) :
    (euclideanBergmanPowerLawComplexContrastBallForm n exponent).contrast z w =
      BoundaryScalarObstruction.complexEuclideanBallHermitian n z w :=
  rfl

theorem kernel_eq_profile
    (n exponent : Nat) (z w : ComplexEuclideanOpenUnitBall n) :
    BoundaryScalarObstruction.complexEuclideanBallBergmanPowerLawKernel
        n exponent z w =
      ((1 : Complex) -
          BoundaryScalarObstruction.complexEuclideanBallHermitian n z w) ^
        (-(exponent : Int)) :=
  rfl

end euclideanBergmanPowerLawComplexContrastBallForm

/-- A diagonal intrinsic-radial form for a ball kernel.

This is the real-radius part of the contrast story: on the diagonal the
closed-form Bergman kernel depends only on the intrinsic radius `‖z‖`. -/
structure DiagonalRadialBallKernelForm (n : Nat) where
  kernel :
    ComplexEuclideanOpenUnitBall n -> ComplexEuclideanOpenUnitBall n -> Complex
  radius : ComplexEuclideanOpenUnitBall n -> ℝ
  profile : ℝ -> Complex
  diagonal_eq_profile :
    ∀ z, kernel z z = profile (radius z)

namespace DiagonalRadialBallKernelForm

variable {n : Nat} (F : DiagonalRadialBallKernelForm n)

@[simp]
theorem apply_diag_eq_profile (z : ComplexEuclideanOpenUnitBall n) :
    F.kernel z z = F.profile (F.radius z) :=
  F.diagonal_eq_profile z

end DiagonalRadialBallKernelForm

/-- The closed-form Euclidean Bergman power-law kernel as a diagonal
intrinsic-radius form. -/
noncomputable def euclideanBergmanPowerLawDiagonalRadialBallForm
    (n exponent : Nat) : DiagonalRadialBallKernelForm n where
  kernel :=
    BoundaryScalarObstruction.complexEuclideanBallBergmanPowerLawKernel
      n exponent
  radius := intrinsicRadius n
  profile := fun r => ((1 : Complex) - ((r ^ 2 : ℝ) : Complex)) ^ (-(exponent : Int))
  diagonal_eq_profile := by
    intro z
    simpa [intrinsicRadius] using
      BoundaryScalarObstruction.complexEuclideanBallBergmanPowerLawKernel_diag_eq_intrinsicRadius
        n exponent z

namespace euclideanBergmanPowerLawDiagonalRadialBallForm

@[simp]
theorem kernel_eq
    (n exponent : Nat) (z w : ComplexEuclideanOpenUnitBall n) :
    (euclideanBergmanPowerLawDiagonalRadialBallForm n exponent).kernel z w =
      BoundaryScalarObstruction.complexEuclideanBallBergmanPowerLawKernel
        n exponent z w :=
  rfl

@[simp]
theorem radius_eq
    (n exponent : Nat) (z : ComplexEuclideanOpenUnitBall n) :
    (euclideanBergmanPowerLawDiagonalRadialBallForm n exponent).radius z =
      intrinsicRadius n z :=
  rfl

theorem diagonal_eq_profile
    (n exponent : Nat) (z : ComplexEuclideanOpenUnitBall n) :
    BoundaryScalarObstruction.complexEuclideanBallBergmanPowerLawKernel
        n exponent z z =
      ((1 : Complex) - ((intrinsicRadius n z ^ 2 : ℝ) : Complex)) ^
        (-(exponent : Int)) :=
  (euclideanBergmanPowerLawDiagonalRadialBallForm n exponent).diagonal_eq_profile z

end euclideanBergmanPowerLawDiagonalRadialBallForm

/-- The intrinsic radial realization of an abstract reproduction problem on a
Euclidean complex ball. -/
structure IntrinsicRadialForm (P : ReproductionProblem) where
  dimension : Nat
  identify : P.Point ≃ ComplexEuclideanOpenUnitBall dimension
  ballForm : ContrastBallKernelForm dimension
  kernel_eq_ball :
    ∀ z w, P.Kernel z w = ballForm.kernel (identify z) (identify w)

namespace IntrinsicRadialForm

variable {P : ReproductionProblem} (F : IntrinsicRadialForm P)

/-- The abstract kernel agrees with the selected ball-kernel model. -/
theorem kernel_eq_ball_model (z w : P.Point) :
    P.Kernel z w = F.ballForm.kernel (F.identify z) (F.identify w) :=
  F.kernel_eq_ball z w

/-- Evaluate the abstract kernel through the contrast-ball profile. -/
theorem kernel_eq_profile (z w : P.Point) :
    P.Kernel z w =
      F.ballForm.profile (F.ballForm.contrast (F.identify z) (F.identify w)) := by
  rw [F.kernel_eq_ball]
  exact F.ballForm.kernel_eq_profile (F.identify z) (F.identify w)

end IntrinsicRadialForm

/-- The complex Hermitian-contrast realization of an abstract reproduction
problem on a Euclidean complex ball. -/
structure ComplexIntrinsicRadialForm (P : ReproductionProblem) where
  dimension : Nat
  identify : P.Point ≃ ComplexEuclideanOpenUnitBall dimension
  ballForm : ComplexContrastBallKernelForm dimension
  kernel_eq_ball :
    ∀ z w, P.Kernel z w = ballForm.kernel (identify z) (identify w)

namespace ComplexIntrinsicRadialForm

variable {P : ReproductionProblem} (F : ComplexIntrinsicRadialForm P)

/-- The abstract kernel agrees with the selected complex-contrast ball-kernel
model. -/
theorem kernel_eq_ball_model (z w : P.Point) :
    P.Kernel z w = F.ballForm.kernel (F.identify z) (F.identify w) :=
  F.kernel_eq_ball z w

/-- Evaluate the abstract kernel through the selected complex contrast
profile. -/
theorem kernel_eq_profile (z w : P.Point) :
    P.Kernel z w =
      F.ballForm.profile (F.ballForm.contrast (F.identify z) (F.identify w)) := by
  rw [F.kernel_eq_ball]
  exact F.ballForm.kernel_eq_profile (F.identify z) (F.identify w)

end ComplexIntrinsicRadialForm

/-- A diagonal intrinsic-radius realization of an abstract reproduction problem
on a Euclidean complex ball. -/
structure DiagonalIntrinsicRadialForm (P : ReproductionProblem) where
  dimension : Nat
  identify : P.Point ≃ ComplexEuclideanOpenUnitBall dimension
  ballForm : DiagonalRadialBallKernelForm dimension
  kernel_eq_ball :
    ∀ z w, P.Kernel z w = ballForm.kernel (identify z) (identify w)

namespace DiagonalIntrinsicRadialForm

variable {P : ReproductionProblem} (F : DiagonalIntrinsicRadialForm P)

/-- The abstract kernel agrees with the selected diagonal radial ball-kernel
model. -/
theorem kernel_eq_ball_model (z w : P.Point) :
    P.Kernel z w = F.ballForm.kernel (F.identify z) (F.identify w) :=
  F.kernel_eq_ball z w

/-- On the diagonal, the abstract kernel is the selected intrinsic-radius
profile. -/
theorem kernel_diag_eq_profile (z : P.Point) :
    P.Kernel z z =
      F.ballForm.profile (F.ballForm.radius (F.identify z)) := by
  rw [F.kernel_eq_ball]
  exact F.ballForm.diagonal_eq_profile (F.identify z)

end DiagonalIntrinsicRadialForm

/-- Proposition 6.1: the problem kernel admits an intrinsic contrast-ball
form. -/
def ContrastBallForm (P : ReproductionProblem) : Prop :=
  Nonempty (IntrinsicRadialForm P)

/-- Proposition 6.1 in the off-diagonal closed-form setting: the problem kernel
admits a complex Hermitian-contrast ball form. -/
def ComplexContrastBallForm (P : ReproductionProblem) : Prop :=
  Nonempty (ComplexIntrinsicRadialForm P)

/-- Proposition 6.1 on the diagonal: the problem kernel admits an intrinsic
real-radius diagonal form. -/
def DiagonalRadialForm (P : ReproductionProblem) : Prop :=
  Nonempty (DiagonalIntrinsicRadialForm P)

namespace IntrinsicRadialForm

variable {P : ReproductionProblem}

/-- Concrete intrinsic radial data supplies the paper-facing contrast-ball
package. -/
theorem toContrastBallForm (F : IntrinsicRadialForm P) : ContrastBallForm P :=
  ⟨F⟩

end IntrinsicRadialForm

namespace ComplexIntrinsicRadialForm

variable {P : ReproductionProblem}

/-- Concrete complex intrinsic radial data supplies the paper-facing
complex-contrast package. -/
theorem toComplexContrastBallForm
    (F : ComplexIntrinsicRadialForm P) : ComplexContrastBallForm P :=
  ⟨F⟩

end ComplexIntrinsicRadialForm

namespace DiagonalIntrinsicRadialForm

variable {P : ReproductionProblem}

/-- Concrete diagonal intrinsic-radius data supplies the paper-facing diagonal
radial package. -/
theorem toDiagonalRadialForm
    (F : DiagonalIntrinsicRadialForm P) : DiagonalRadialForm P :=
  ⟨F⟩

end DiagonalIntrinsicRadialForm

namespace ContrastBallForm

variable {P : ReproductionProblem} (h : ContrastBallForm P)

/-- Extract intrinsic radial data from the contrast-ball form package. -/
noncomputable def form : IntrinsicRadialForm P :=
  Classical.choice h

/-- The dimension of the selected intrinsic ball model. -/
noncomputable def dimension : Nat :=
  h.form.dimension

/-- The selected identification of the abstract point space with the intrinsic
ball model. -/
noncomputable def identify :
    P.Point ≃ ComplexEuclideanOpenUnitBall h.dimension :=
  h.form.identify

/-- The selected contrast-ball kernel form. -/
noncomputable def ballForm : ContrastBallKernelForm h.dimension :=
  h.form.ballForm

/-- The contrast-ball package rewrites the abstract kernel through the selected
ball-kernel model. -/
theorem kernel_eq_ball_model (z w : P.Point) :
    P.Kernel z w = h.ballForm.kernel (h.identify z) (h.identify w) :=
  h.form.kernel_eq_ball_model z w

/-- The contrast-ball form package rewrites the kernel through the selected
intrinsic contrast profile. -/
theorem kernel_eq_profile (z w : P.Point) :
    P.Kernel z w =
      h.ballForm.profile (h.ballForm.contrast (h.identify z) (h.identify w)) :=
  (h.form).kernel_eq_profile z w

end ContrastBallForm

/-- Proposition 6.1, at the current abstraction level: explicit intrinsic
radial data packages the contrast-ball form. -/
theorem contrast_ball_form {P : ReproductionProblem}
    (F : IntrinsicRadialForm P) : ContrastBallForm P :=
  F.toContrastBallForm

namespace ComplexContrastBallForm

variable {P : ReproductionProblem} (h : ComplexContrastBallForm P)

/-- Extract complex intrinsic radial data from the contrast-ball form package. -/
noncomputable def form : ComplexIntrinsicRadialForm P :=
  Classical.choice h

/-- The dimension of the selected complex-contrast ball model. -/
noncomputable def dimension : Nat :=
  h.form.dimension

/-- The selected identification of the abstract point space with the Euclidean
ball model. -/
noncomputable def identify :
    P.Point ≃ ComplexEuclideanOpenUnitBall h.dimension :=
  h.form.identify

/-- The selected complex-contrast ball kernel form. -/
noncomputable def ballForm : ComplexContrastBallKernelForm h.dimension :=
  h.form.ballForm

/-- The complex-contrast package rewrites the abstract kernel through the
selected ball-kernel model. -/
theorem kernel_eq_ball_model (z w : P.Point) :
    P.Kernel z w = h.ballForm.kernel (h.identify z) (h.identify w) :=
  h.form.kernel_eq_ball_model z w

/-- The complex-contrast package rewrites the kernel through its selected
profile. -/
theorem kernel_eq_profile (z w : P.Point) :
    P.Kernel z w =
      h.ballForm.profile (h.ballForm.contrast (h.identify z) (h.identify w)) :=
  h.form.kernel_eq_profile z w

end ComplexContrastBallForm

/-- Proposition 6.1, complex Hermitian-contrast version: explicit complex
intrinsic radial data packages the contrast-ball form. -/
theorem complex_contrast_ball_form {P : ReproductionProblem}
    (F : ComplexIntrinsicRadialForm P) : ComplexContrastBallForm P :=
  F.toComplexContrastBallForm

namespace DiagonalRadialForm

variable {P : ReproductionProblem} (h : DiagonalRadialForm P)

/-- Extract diagonal intrinsic radial data from the radial form package. -/
noncomputable def form : DiagonalIntrinsicRadialForm P :=
  Classical.choice h

/-- The dimension of the selected diagonal radial ball model. -/
noncomputable def dimension : Nat :=
  h.form.dimension

/-- The selected identification of the abstract point space with the Euclidean
ball model. -/
noncomputable def identify :
    P.Point ≃ ComplexEuclideanOpenUnitBall h.dimension :=
  h.form.identify

/-- The selected diagonal radial ball kernel form. -/
noncomputable def ballForm : DiagonalRadialBallKernelForm h.dimension :=
  h.form.ballForm

/-- The diagonal radial package rewrites the abstract kernel through the
selected ball-kernel model. -/
theorem kernel_eq_ball_model (z w : P.Point) :
    P.Kernel z w = h.ballForm.kernel (h.identify z) (h.identify w) :=
  h.form.kernel_eq_ball_model z w

/-- The diagonal radial package rewrites diagonal kernel values through its
selected intrinsic-radius profile. -/
theorem kernel_diag_eq_profile (z : P.Point) :
    P.Kernel z z =
      h.ballForm.profile (h.ballForm.radius (h.identify z)) :=
  h.form.kernel_diag_eq_profile z

end DiagonalRadialForm

/-- Proposition 6.1, diagonal intrinsic-radius version: explicit diagonal
radial data packages the radial form. -/
theorem diagonal_radial_form {P : ReproductionProblem}
    (F : DiagonalIntrinsicRadialForm P) : DiagonalRadialForm P :=
  F.toDiagonalRadialForm

/-- Closed-form Euclidean Bergman power-law data supplies the off-diagonal
complex Hermitian-contrast form used by Section 6. -/
noncomputable def complexIntrinsicRadialForm_of_closedFormEuclideanBall
    {P : ReproductionProblem}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    ComplexIntrinsicRadialForm P where
  dimension := D.dimension
  identify := D.identify
  ballForm :=
    euclideanBergmanPowerLawComplexContrastBallForm D.dimension D.exponent
  kernel_eq_ball := by
    intro z w
    rw [BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData.kernel_eq_model D]
    rfl

/-- Closed-form Euclidean Bergman power-law data gives the Section 6
complex-contrast ball form directly. -/
theorem complex_contrast_ball_form_of_closedFormEuclideanBall
    {P : ReproductionProblem}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    ComplexContrastBallForm P :=
  complex_contrast_ball_form
    (complexIntrinsicRadialForm_of_closedFormEuclideanBall D)

/-- Closed-form Euclidean Bergman power-law data supplies the diagonal
intrinsic-radius form used by Section 6. -/
noncomputable def diagonalIntrinsicRadialForm_of_closedFormEuclideanBall
    {P : ReproductionProblem}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    DiagonalIntrinsicRadialForm P where
  dimension := D.dimension
  identify := D.identify
  ballForm :=
    euclideanBergmanPowerLawDiagonalRadialBallForm D.dimension D.exponent
  kernel_eq_ball := by
    intro z w
    rw [BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData.kernel_eq_model D]
    rfl

/-- Closed-form Euclidean Bergman power-law data gives the Section 6 diagonal
intrinsic-radius form directly. -/
theorem diagonal_radial_form_of_closedFormEuclideanBall
    {P : ReproductionProblem}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    DiagonalRadialForm P :=
  diagonal_radial_form
    (diagonalIntrinsicRadialForm_of_closedFormEuclideanBall D)

/-- The closed-form Euclidean route rewrites the reproduction kernel through
the Hermitian contrast profile. -/
theorem closedFormEuclideanBall_kernel_eq_complexContrastProfile
    {P : ReproductionProblem}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z w : P.Point) :
    P.Kernel z w =
      ((1 : Complex) -
          BoundaryScalarObstruction.complexEuclideanBallHermitian
            D.dimension (D.identify z) (D.identify w)) ^
        (-(D.exponent : Int)) := by
  rw [BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData.kernel_eq_model D]
  rfl

/-- The closed-form Euclidean route rewrites diagonal reproduction-kernel values
through the intrinsic-radius profile. -/
theorem closedFormEuclideanBall_kernel_diag_eq_intrinsicRadiusProfile
    {P : ReproductionProblem}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z : P.Point) :
    P.Kernel z z =
      ((1 : Complex) -
          ((intrinsicRadius D.dimension (D.identify z) ^ 2 : ℝ) : Complex)) ^
        (-(D.exponent : Int)) := by
  rw [BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData.kernel_eq_model D]
  simpa [intrinsicRadius] using
    BoundaryScalarObstruction.complexEuclideanBallBergmanPowerLawKernel_diag_eq_intrinsicRadius
      D.dimension D.exponent (D.identify z)

/-- A data-carrying Section 6 package for the closed-form Euclidean route.

The off-diagonal Hermitian-contrast form and diagonal intrinsic-radius form
are retained as explicit witnesses, so downstream FPL arguments do not need to
recover them through `Nonempty` elimination. -/
structure ClosedFormEuclideanIntrinsicRadialData (P : ReproductionProblem) where
  closedForm :
    BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P
  complexForm : ComplexIntrinsicRadialForm P
  complexForm_eq_closedForm :
    complexForm = complexIntrinsicRadialForm_of_closedFormEuclideanBall closedForm
  diagonalForm : DiagonalIntrinsicRadialForm P
  diagonalForm_eq_closedForm :
    diagonalForm = diagonalIntrinsicRadialForm_of_closedFormEuclideanBall closedForm

namespace ClosedFormEuclideanIntrinsicRadialData

variable {P : ReproductionProblem}

/-- The retained off-diagonal witness gives the paper-facing complex
contrast-ball proposition. -/
theorem complexContrastBallForm
    (D : ClosedFormEuclideanIntrinsicRadialData P) :
    ComplexContrastBallForm P :=
  complex_contrast_ball_form D.complexForm

/-- The retained diagonal witness gives the paper-facing intrinsic-radius
proposition. -/
theorem diagonalRadialForm
    (D : ClosedFormEuclideanIntrinsicRadialData P) :
    DiagonalRadialForm P :=
  diagonal_radial_form D.diagonalForm

variable (D : ClosedFormEuclideanIntrinsicRadialData P)

/-- The retained off-diagonal witness uses the closed-form Euclidean
dimension. -/
theorem complexForm_dimension :
    D.complexForm.dimension = D.closedForm.dimension := by
  rw [D.complexForm_eq_closedForm]
  rfl

/-- The retained diagonal witness uses the closed-form Euclidean dimension. -/
theorem diagonalForm_dimension :
    D.diagonalForm.dimension = D.closedForm.dimension := by
  rw [D.diagonalForm_eq_closedForm]
  rfl

/-- The retained off-diagonal witness uses the closed-form Hermitian contrast
coordinate. -/
theorem complexForm_contrast_eq (z w : P.Point) :
    D.complexForm.ballForm.contrast
        (D.complexForm.identify z) (D.complexForm.identify w) =
      BoundaryScalarObstruction.complexEuclideanBallHermitian
        D.closedForm.dimension (D.closedForm.identify z)
        (D.closedForm.identify w) := by
  rw [D.complexForm_eq_closedForm]
  rfl

/-- The retained off-diagonal witness uses the closed-form power-law profile. -/
theorem complexForm_profile_eq (ζ : Complex) :
    D.complexForm.ballForm.profile ζ =
      ((1 : Complex) - ζ) ^ (-(D.closedForm.exponent : Int)) := by
  rw [D.complexForm_eq_closedForm]
  rfl

/-- The retained diagonal witness uses the intrinsic radius of the closed-form
Euclidean ball model. -/
theorem diagonalForm_radius_eq (z : P.Point) :
    D.diagonalForm.ballForm.radius (D.diagonalForm.identify z) =
      intrinsicRadius D.closedForm.dimension (D.closedForm.identify z) := by
  rw [D.diagonalForm_eq_closedForm]
  rfl

/-- The retained diagonal witness uses the closed-form intrinsic-radius
power-law profile. -/
theorem diagonalForm_profile_eq (r : ℝ) :
    D.diagonalForm.ballForm.profile r =
      ((1 : Complex) - ((r ^ 2 : ℝ) : Complex)) ^
        (-(D.closedForm.exponent : Int)) := by
  rw [D.diagonalForm_eq_closedForm]
  rfl

/-- The retained off-diagonal witness rewrites the abstract kernel through its
selected complex contrast profile. -/
theorem complexForm_kernel_eq_profile (z w : P.Point) :
    P.Kernel z w =
      D.complexForm.ballForm.profile
        (D.complexForm.ballForm.contrast
          (D.complexForm.identify z) (D.complexForm.identify w)) :=
  D.complexForm.kernel_eq_profile z w

/-- The retained diagonal witness rewrites diagonal kernel values through its
selected intrinsic-radius profile. -/
theorem diagonalForm_kernel_diag_eq_profile (z : P.Point) :
    P.Kernel z z =
      D.diagonalForm.ballForm.profile
        (D.diagonalForm.ballForm.radius (D.diagonalForm.identify z)) :=
  D.diagonalForm.kernel_diag_eq_profile z

/-- The closed-form Euclidean route rewrites the reproduction kernel through
the concrete Hermitian contrast profile. -/
theorem kernel_eq_complexContrastProfile (z w : P.Point) :
    P.Kernel z w =
      ((1 : Complex) -
          BoundaryScalarObstruction.complexEuclideanBallHermitian
            D.closedForm.dimension (D.closedForm.identify z)
            (D.closedForm.identify w)) ^
        (-(D.closedForm.exponent : Int)) :=
  closedFormEuclideanBall_kernel_eq_complexContrastProfile D.closedForm z w

/-- The closed-form Euclidean route rewrites diagonal reproduction-kernel
values through the concrete intrinsic-radius profile. -/
theorem kernel_diag_eq_intrinsicRadiusProfile (z : P.Point) :
    P.Kernel z z =
      ((1 : Complex) -
          ((intrinsicRadius D.closedForm.dimension
              (D.closedForm.identify z) ^ 2 : ℝ) : Complex)) ^
        (-(D.closedForm.exponent : Int)) :=
  closedFormEuclideanBall_kernel_diag_eq_intrinsicRadiusProfile D.closedForm z

end ClosedFormEuclideanIntrinsicRadialData

/-- Build the Section 6 closed-form Euclidean intrinsic-radial package from the
companion closed-form Bergman power-law data. -/
noncomputable def closedFormEuclideanIntrinsicRadialData
    {P : ReproductionProblem}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    ClosedFormEuclideanIntrinsicRadialData P where
  closedForm := D
  complexForm := complexIntrinsicRadialForm_of_closedFormEuclideanBall D
  complexForm_eq_closedForm := rfl
  diagonalForm := diagonalIntrinsicRadialForm_of_closedFormEuclideanBall D
  diagonalForm_eq_closedForm := rfl

/-- The constructed Section 6 package retains the closed-form Euclidean input. -/
@[simp]
theorem closedFormEuclideanIntrinsicRadialData_closedForm
    {P : ReproductionProblem}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    (closedFormEuclideanIntrinsicRadialData D).closedForm = D :=
  rfl

/-- The constructed Section 6 package retains the complex-contrast witness
definitionally. -/
@[simp]
theorem closedFormEuclideanIntrinsicRadialData_complexForm
    {P : ReproductionProblem}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    (closedFormEuclideanIntrinsicRadialData D).complexForm =
      complexIntrinsicRadialForm_of_closedFormEuclideanBall D :=
  rfl

/-- The constructed Section 6 package retains the diagonal intrinsic-radius
witness definitionally. -/
@[simp]
theorem closedFormEuclideanIntrinsicRadialData_diagonalForm
    {P : ReproductionProblem}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    (closedFormEuclideanIntrinsicRadialData D).diagonalForm =
      diagonalIntrinsicRadialForm_of_closedFormEuclideanBall D :=
  rfl

/-- The constructed Section 6 package gives the complex Hermitian-contrast
form without reopening a proposition wrapper. -/
theorem closedFormEuclideanIntrinsicRadialData_complexContrastBallForm
    {P : ReproductionProblem}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    (closedFormEuclideanIntrinsicRadialData D).complexContrastBallForm =
      complex_contrast_ball_form_of_closedFormEuclideanBall D :=
  rfl

/-- The constructed Section 6 package gives the diagonal intrinsic-radius form
without reopening a proposition wrapper. -/
theorem closedFormEuclideanIntrinsicRadialData_diagonalRadialForm
    {P : ReproductionProblem}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    (closedFormEuclideanIntrinsicRadialData D).diagonalRadialForm =
      diagonal_radial_form_of_closedFormEuclideanBall D :=
  rfl

/-- The constructed Section 6 package keeps the closed-form Euclidean dimension
on its off-diagonal witness. -/
theorem closedFormEuclideanIntrinsicRadialData_complexForm_dimension
    {P : ReproductionProblem}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    (closedFormEuclideanIntrinsicRadialData D).complexForm.dimension =
      D.dimension :=
  (closedFormEuclideanIntrinsicRadialData D).complexForm_dimension

/-- The constructed Section 6 package keeps the closed-form Euclidean dimension
on its diagonal witness. -/
theorem closedFormEuclideanIntrinsicRadialData_diagonalForm_dimension
    {P : ReproductionProblem}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    (closedFormEuclideanIntrinsicRadialData D).diagonalForm.dimension =
      D.dimension :=
  (closedFormEuclideanIntrinsicRadialData D).diagonalForm_dimension

/-- The constructed Section 6 package keeps the closed-form Hermitian contrast
coordinate on its off-diagonal witness. -/
theorem closedFormEuclideanIntrinsicRadialData_complexForm_contrast_eq
    {P : ReproductionProblem}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z w : P.Point) :
    (closedFormEuclideanIntrinsicRadialData D).complexForm.ballForm.contrast
        ((closedFormEuclideanIntrinsicRadialData D).complexForm.identify z)
        ((closedFormEuclideanIntrinsicRadialData D).complexForm.identify w) =
      BoundaryScalarObstruction.complexEuclideanBallHermitian
        D.dimension (D.identify z) (D.identify w) :=
  (closedFormEuclideanIntrinsicRadialData D).complexForm_contrast_eq z w

/-- The constructed Section 6 package keeps the closed-form power-law profile
on its off-diagonal witness. -/
theorem closedFormEuclideanIntrinsicRadialData_complexForm_profile_eq
    {P : ReproductionProblem}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (ζ : Complex) :
    (closedFormEuclideanIntrinsicRadialData D).complexForm.ballForm.profile ζ =
      ((1 : Complex) - ζ) ^ (-(D.exponent : Int)) :=
  (closedFormEuclideanIntrinsicRadialData D).complexForm_profile_eq ζ

/-- The constructed Section 6 package keeps the intrinsic radius of the
closed-form Euclidean ball model on its diagonal witness. -/
theorem closedFormEuclideanIntrinsicRadialData_diagonalForm_radius_eq
    {P : ReproductionProblem}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z : P.Point) :
    (closedFormEuclideanIntrinsicRadialData D).diagonalForm.ballForm.radius
        ((closedFormEuclideanIntrinsicRadialData D).diagonalForm.identify z) =
      intrinsicRadius D.dimension (D.identify z) :=
  (closedFormEuclideanIntrinsicRadialData D).diagonalForm_radius_eq z

/-- The constructed Section 6 package keeps the intrinsic-radius power-law
profile on its diagonal witness. -/
theorem closedFormEuclideanIntrinsicRadialData_diagonalForm_profile_eq
    {P : ReproductionProblem}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (r : ℝ) :
    (closedFormEuclideanIntrinsicRadialData D).diagonalForm.ballForm.profile r =
      ((1 : Complex) - ((r ^ 2 : ℝ) : Complex)) ^
        (-(D.exponent : Int)) :=
  (closedFormEuclideanIntrinsicRadialData D).diagonalForm_profile_eq r

/-- The constructed Section 6 package rewrites the reproduction kernel through
the concrete Hermitian contrast profile. -/
theorem closedFormEuclideanIntrinsicRadialData_kernel_eq_complexContrastProfile
    {P : ReproductionProblem}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z w : P.Point) :
    P.Kernel z w =
      ((1 : Complex) -
          BoundaryScalarObstruction.complexEuclideanBallHermitian
            D.dimension (D.identify z) (D.identify w)) ^
        (-(D.exponent : Int)) :=
  (closedFormEuclideanIntrinsicRadialData D).kernel_eq_complexContrastProfile z w

/-- The constructed Section 6 package rewrites diagonal reproduction-kernel
values through the concrete intrinsic-radius profile. -/
theorem closedFormEuclideanIntrinsicRadialData_kernel_diag_eq_intrinsicRadiusProfile
    {P : ReproductionProblem}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z : P.Point) :
    P.Kernel z z =
      ((1 : Complex) -
          ((intrinsicRadius D.dimension (D.identify z) ^ 2 : ℝ) : Complex)) ^
        (-(D.exponent : Int)) :=
  (closedFormEuclideanIntrinsicRadialData D).kernel_diag_eq_intrinsicRadiusProfile z

/-- Intrinsic radial divergence data.

The scalar asymptotic is supplied by the Section 4 scalar-obstruction layer.
The intrinsic-radius interpretation records the concrete residual closure
equality with scalar `1 + boundaryResidue`; since the residue is nonzero, this
scalar is nontrivial.
-/
structure IntrinsicRadialDivergence (P : ReproductionProblem) (l : Filter ι) where
  form : IntrinsicRadialForm P
  scalarObstruction : ScalarObstructionIntegralData P l
  residualClosure_eq :
    P.Closure P.Kernel =
      fun z w => (1 + scalarObstruction.boundaryResidue) * P.Kernel z w

namespace IntrinsicRadialDivergence

variable {P : ReproductionProblem} {l : Filter ι}
    (h : IntrinsicRadialDivergence P l)

include h

/-- Intrinsic radial divergence contains the contrast-ball form from Section 6.1. -/
theorem contrastBallForm : ContrastBallForm P :=
  contrast_ball_form h.form

/-- The residual scalar produced by the intrinsic-radius boundary residue. -/
def residualScalar : Complex :=
  1 + h.scalarObstruction.boundaryResidue

/-- The residual scalar is nontrivial because the boundary residue is nonzero. -/
theorem residualScalar_ne_one : h.residualScalar ≠ 1 :=
  one_add_ne_one_of_ne_zero h.scalarObstruction.scalar_residue_ne_zero

/-- The boundary residue driving intrinsic radial divergence is nonzero. -/
theorem boundaryResidue_ne_zero :
    h.scalarObstruction.boundaryResidue ≠ 0 :=
  h.scalarObstruction.scalar_residue_ne_zero

/-- Intrinsic radial divergence rewrites closure as multiplication by the named
residual scalar. -/
theorem residualClosure_eq_residualScalar :
    P.Closure P.Kernel =
      fun z w => h.residualScalar * P.Kernel z w :=
  h.residualClosure_eq

/-- The residual scalar closure data produced by the intrinsic-radius
interpretation of the nonzero boundary residue. -/
def residualScalarClosureData : ResidualScalarClosureData P where
  scalar := h.residualScalar
  scalar_ne_one := h.residualScalar_ne_one
  closure_eq := h.residualClosure_eq_residualScalar

/-- The residual scalar closure data stores the named residual scalar. -/
theorem residualScalarClosureData_scalar :
    h.residualScalarClosureData.scalar = h.residualScalar :=
  rfl

/-- The residual scalar closure data stores the intrinsic-radius closure
equation. -/
theorem residualScalarClosureData_closure_eq :
    h.residualScalarClosureData.closure_eq = h.residualClosure_eq_residualScalar :=
  rfl

/-- Intrinsic radial divergence produces residual scalar closure. -/
theorem residualScalarClosure : ResidualScalarClosure P :=
  h.residualScalarClosureData.toResidualScalarClosure

/-- Intrinsic radial divergence therefore produces the forbidden projective
closure obstruction. -/
theorem projectivelyClosed : ProjectivelyClosed P :=
  residual_scalar_obstruction h.residualScalarClosure

/-- Intrinsic radial divergence contradicts non-projective exactness. -/
theorem contradictsNonProjectiveExact
    (hExact : NonProjectiveExact P) : False :=
  exactness_exclusion hExact h.residualScalarClosure

/-- Intrinsic radial divergence contradicts unified exact normalization. -/
theorem contradictsUnifiedExactNormalization
    (hUnified : UnifiedExactNormalization.{u, v} P) : False :=
  hUnified.rejectsResidualScalarClosure h.residualScalarClosure

/-- Intrinsic radial divergence contradicts data-carrying unified exact
normalization. -/
theorem contradictsUnifiedExactNormalizationData
    (D : UnifiedExactNormalizationData.{u, v} P) : False :=
  D.rejectsResidualScalarClosureData h.residualScalarClosureData

/-- Intrinsic radial divergence contradicts the top-level selection hypotheses. -/
theorem contradictsSelectionHypotheses
    (hSelection : SelectionHypotheses.{u, v} P) : False :=
  hSelection.rejectsResidualScalarClosure h.residualScalarClosure

/-- Intrinsic radial divergence contradicts data-carrying top-level selection
hypotheses without first forgetting the concrete hyperbolic data. -/
theorem contradictsSelectionHypothesesData
    (D : SelectionHypothesesData.{u, v} P) : False :=
  D.rejectsResidualScalarClosureData h.residualScalarClosureData

end IntrinsicRadialDivergence

/-- Corollary 6.2: scalar divergence in intrinsic radius produces residual
scalar closure. -/
theorem scalar_divergence_in_intrinsic_radius {P : ReproductionProblem}
    {l : Filter ι} (h : IntrinsicRadialDivergence P l) :
    ResidualScalarClosure P :=
  h.residualScalarClosure

/-- The intrinsic-radius scalar divergence keeps the normalized asymptotic from
the Section 4 scalar-obstruction layer. -/
theorem intrinsic_radial_asymptotic_scalar_divergence {P : ReproductionProblem}
    {l : Filter ι} (h : IntrinsicRadialDivergence P l) :
    Tendsto h.scalarObstruction.normalizedCoefficient l
      (𝓝 h.scalarObstruction.boundaryResidue) :=
  h.scalarObstruction.asymptotic_scalar_divergence

/-- Combining Corollary 6.2 with Theorem 7.1 gives the projective obstruction
produced by intrinsic radial divergence. -/
theorem projective_obstruction_of_intrinsic_radius_divergence
    {P : ReproductionProblem} {l : Filter ι} (h : IntrinsicRadialDivergence P l) :
    ProjectivelyClosed P :=
  h.projectivelyClosed

end NoFreeParameters
end Drk
