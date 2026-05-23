import Drk.Papers.NoFreeParameters.IntrinsicRadial

/-!
# Thermodynamics: FPL Exact CH2 Profile References

Direct references to the exact `CH^2` profile results already proved in the
FPL paper.  This module intentionally avoids re-creating a thermodynamics-local
profile data interface.
-/

namespace Drk
namespace Thermodynamics

namespace FPL

universe u v

/-- Direct alias for the FPL closed-form Euclidean intrinsic-radial package. -/
abbrev ClosedFormEuclideanIntrinsicRadialData
    (P : ReproductionProblem) : Type _ :=
  NoFreeParameters.ClosedFormEuclideanIntrinsicRadialData P

variable {P : ReproductionProblem}

/-- The retained FPL off-diagonal witness rewrites the kernel through the
selected complex contrast profile. -/
theorem closedForm_complexForm_kernel_eq_profile
    (D : NoFreeParameters.ClosedFormEuclideanIntrinsicRadialData P)
    (z w : P.Point) :
    P.Kernel z w =
      D.complexForm.ballForm.profile
        (D.complexForm.ballForm.contrast
          (D.complexForm.identify z) (D.complexForm.identify w)) :=
  NoFreeParameters.ClosedFormEuclideanIntrinsicRadialData.complexForm_kernel_eq_profile
    D z w

/-- The retained FPL diagonal witness rewrites diagonal kernel values through
the selected intrinsic-radius profile. -/
theorem closedForm_diagonalForm_kernel_diag_eq_profile
    (D : NoFreeParameters.ClosedFormEuclideanIntrinsicRadialData P)
    (z : P.Point) :
    P.Kernel z z =
      D.diagonalForm.ballForm.profile
        (D.diagonalForm.ballForm.radius (D.diagonalForm.identify z)) :=
  NoFreeParameters.ClosedFormEuclideanIntrinsicRadialData.diagonalForm_kernel_diag_eq_profile
    D z

/-- The retained FPL diagonal witness uses the intrinsic radius of the
closed-form Euclidean ball model. -/
theorem closedForm_diagonalForm_radius_eq
    (D : NoFreeParameters.ClosedFormEuclideanIntrinsicRadialData P)
    (z : P.Point) :
    D.diagonalForm.ballForm.radius (D.diagonalForm.identify z) =
      NoFreeParameters.intrinsicRadius
        D.closedForm.dimension (D.closedForm.identify z) :=
  NoFreeParameters.ClosedFormEuclideanIntrinsicRadialData.diagonalForm_radius_eq
    D z

/-- The retained FPL diagonal witness uses the closed-form intrinsic-radius
power-law profile. -/
theorem closedForm_diagonalForm_profile_eq
    (D : NoFreeParameters.ClosedFormEuclideanIntrinsicRadialData P)
    (r : ℝ) :
    D.diagonalForm.ballForm.profile r =
      ((1 : Complex) - ((r ^ 2 : ℝ) : Complex)) ^
        (-(D.closedForm.exponent : Int)) :=
  NoFreeParameters.ClosedFormEuclideanIntrinsicRadialData.diagonalForm_profile_eq
    D r

/-- The FPL closed-form Euclidean route rewrites the reproduction kernel
through the concrete Hermitian contrast profile. -/
theorem closedForm_kernel_eq_complexContrastProfile
    (D : NoFreeParameters.ClosedFormEuclideanIntrinsicRadialData P)
    (z w : P.Point) :
    P.Kernel z w =
      ((1 : Complex) -
          BoundaryScalarObstruction.complexEuclideanBallHermitian
            D.closedForm.dimension (D.closedForm.identify z)
            (D.closedForm.identify w)) ^
        (-(D.closedForm.exponent : Int)) :=
  NoFreeParameters.ClosedFormEuclideanIntrinsicRadialData.kernel_eq_complexContrastProfile
    D z w

/-- The FPL closed-form Euclidean route rewrites diagonal reproduction-kernel
values through the concrete intrinsic-radius profile. -/
theorem closedForm_kernel_diag_eq_intrinsicRadiusProfile
    (D : NoFreeParameters.ClosedFormEuclideanIntrinsicRadialData P)
    (z : P.Point) :
    P.Kernel z z =
      ((1 : Complex) -
          ((NoFreeParameters.intrinsicRadius D.closedForm.dimension
              (D.closedForm.identify z) ^ 2 : ℝ) : Complex)) ^
        (-(D.closedForm.exponent : Int)) :=
  NoFreeParameters.ClosedFormEuclideanIntrinsicRadialData.kernel_diag_eq_intrinsicRadiusProfile
    D z

/-- Constructor-level FPL theorem: closed-form Euclidean data gives the
concrete intrinsic-radius diagonal profile. -/
theorem closedFormEuclideanIntrinsicRadialData_kernel_diag_eq_intrinsicRadiusProfile
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z : P.Point) :
    P.Kernel z z =
      ((1 : Complex) -
          ((NoFreeParameters.intrinsicRadius D.dimension
              (D.identify z) ^ 2 : ℝ) : Complex)) ^
        (-(D.exponent : Int)) :=
  NoFreeParameters.closedFormEuclideanIntrinsicRadialData_kernel_diag_eq_intrinsicRadiusProfile
    D z

end FPL

end Thermodynamics
end Drk
