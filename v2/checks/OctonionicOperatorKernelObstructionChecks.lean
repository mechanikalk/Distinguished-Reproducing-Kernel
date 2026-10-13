-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.OctonionicOperatorKernelObstruction

/-! The canonical positive-kernel constructor supplies the same full operator
kernel and its actual sections. No evaluation formula is an extra premise. -/
noncomputable section
open Drk.FPL
open OctonionicBoundaryObstruction OctonionicCubicEndpoint
open OctonionicCubicEndpointFiniteObstruction OctonionicEvaluationReproduction
open OctonionicOperatorKernelObstruction

example (p q : Ball) (v : Horizontal) :
    operatorKernel p q (euclidean v) =
      euclidean (octMul (OctonionicCubicEndpoint.kernel p.val q.val) v) :=
  operatorKernel_apply p q v

-- Testing the unit extracts the literal endpoint without collapsing the
-- operator or its eight-dimensional value fiber to a scalar kernel.
example (p q : Ball) :
    operatorKernel p q (euclidean OctonionicCubicEndpoint.one) =
      euclidean (OctonionicCubicEndpoint.kernel p.val q.val) := by
  rw [operatorKernel_apply, mul_one]

-- A local positive control: left multiplication by the real unit is exactly
-- the identity on all eight value coordinates.
example : leftOperator OctonionicCubicEndpoint.one =
    ContinuousLinearMap.id ℝ Value := by
  ext v
  obtain ⟨q, rfl⟩ := euclidean_surjective v
  rw [leftOperator_apply, one_mul]
  rfl

-- A nonreal output confirms that the unit column is not an invariant line.
example : leftOperator (axis 1) (euclidean OctonionicCubicEndpoint.one) =
    euclidean (axis 1) := by
  rw [leftOperator_apply, mul_one]

example : ¬ operatorKernel.PosSemidef := operatorKernel_not_posSemidef

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H Ball Value] : RKHS.kernel H ≠ operatorKernel :=
  no_rkhs_kernel

-- Operator composition keeps the actual parentheses on every value; the
-- coefficient-product substitution loses this nonzero native response.
example : leftOperator (axis 1) ∘L leftOperator (axis 2) ≠
    leftOperator (octMul (axis 1) (axis 2)) :=
  leftOperator_composition_ne_product

#print axioms leftOperator_composition_defect
#print axioms leftOperator_composition_ne_product
#print axioms leftOperator_apply
#print axioms operatorKernel_apply
#print axioms operatorKernel_not_posSemidef
#print axioms no_rkhs_kernel
