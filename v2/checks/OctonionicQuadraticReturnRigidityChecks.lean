import Drk.Papers.NoFreeParameters.OctonionicQuadraticReturnRigidity

open Drk.FPL
open OctonionicBoundaryObstruction
open OctonionicQuadraticReturnRigidity

-- Kernel return alone remains consistent: identity is an exact return.
example (x y : Horizontal) :
    OctonionicCubicEndpoint.kernel (id x) (id y) =
      OctonionicCubicEndpoint.kernel x y := rfl

-- The negative square is a distinct constraint, not hidden in exactness.
example : id (id OctonionicCubicEndpoint.one) ≠ -OctonionicCubicEndpoint.one := by
  intro h
  have hr := congrArg Prod.fst h
  norm_num [OctonionicCubicEndpoint.one] at hr

-- No linearity or finite-matrix hypothesis occurs in the quantified endpoint.
example : ¬ ∃ Q : Horizontal → Horizontal,
    (∀ x y, OctonionicCubicEndpoint.kernel (Q x) (Q y) =
      OctonionicCubicEndpoint.kernel x y) ∧
    (∀ x, Q (Q x) = -x) := by
  rintro ⟨Q, hK, hQ⟩
  exact no_exact_quadratic_return Q hK hQ

#print axioms unit_image_pure
#print axioms return_eq_left_of_square_at_one
#print axioms no_exact_return_square_at_one
#print axioms no_exact_quadratic_return
#print axioms no_local_kernel_return_square_at_one
#print axioms transition_excludes_quarter_at_one
#print axioms no_branch_of_quarter_at_one
