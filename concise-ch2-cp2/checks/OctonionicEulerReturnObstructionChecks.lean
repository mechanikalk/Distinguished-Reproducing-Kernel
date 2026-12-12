import Drk.Papers.NoFreeParameters.OctonionicEulerReturnObstruction

noncomputable section
open Drk.FPL OctonionicBoundaryObstruction
open OctonionicEulerReturnObstruction

-- A stationary flow preserves the kernel: nonzero frequency is substantive.
example (t : ℝ) (x y : Horizontal) :
    OctonionicCubicEndpoint.kernel
      ((NormedSpace.exp (t • (0 : Horizontal →L[ℝ] Horizontal))) x)
      ((NormedSpace.exp (t • (0 : Horizontal →L[ℝ] Horizontal))) y) =
      OctonionicCubicEndpoint.kernel x y := by
  simp

-- The scalar square is on the same real label carrier, not the RKHS.
example (Q : Horizontal →L[ℝ] Horizontal) {w : ℝ} (hw : 0 < w)
    (hquad : Q * Q = (-(w ^ 2)) • (1 : Horizontal →L[ℝ] Horizontal)) :
    ¬ (∀ t : ℝ, ∀ x y, OctonionicCubicEndpoint.normSq x < 1 →
      OctonionicCubicEndpoint.normSq y < 1 →
      OctonionicCubicEndpoint.kernel ((NormedSpace.exp (t • Q)) x)
        ((NormedSpace.exp (t • Q)) y) = OctonionicCubicEndpoint.kernel x y) :=
  no_exact_euler_flow Q hw hquad

#print axioms euler_quarter
#print axioms no_quarter_kernel_return
#print axioms no_exact_euler_flow
#print axioms no_quarter_transition
