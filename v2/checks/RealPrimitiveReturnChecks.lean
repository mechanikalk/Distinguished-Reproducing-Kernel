import Drk.Papers.NoFreeParameters.RealPrimitiveReturn

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL RealPrimitiveReturn PrimitiveGeneratorContraction
open Matrix

-- The same positive-dimensional kernel supplies its own nonconstant probe.
example :
    coordinateKernel true (halfProbe (0 : Fin 3)) (halfProbe 0) = 125 / 64 ∧
      coordinateKernel false (halfProbe (0 : Fin 3)) (halfProbe 0) = 64 / 27 :=
  kernel_probe_values 0

-- The primitive failure remains in dimension one, where the coordinate
-- probe is available even though every alternating real bracket is zero.
example (compact : Bool) (q : Fin 1 → ℝ) (ell : (Fin 1 → ℝ) →ₗ[ℝ] ℝ) :
    ¬ ∀ x y, coordinateKernel compact
      ((bracketOperator (coordinateBracket q) ell).mulVec x)
      ((bracketOperator (coordinateBracket q) ell).mulVec y) =
      coordinateKernel compact x y :=
  no_native_kernel_return compact (by decide) q ell

-- No choice of scalar normalization repairs the fixed interior defect.
example (compact : Bool) (q : Fin 7 → ℝ)
    (ell : (Fin 7 → ℝ) →ₗ[ℝ] ℝ) (a : ℝ) :
    coordinateKernel compact
      ((a • bracketOperator (coordinateBracket q) ell).mulVec (halfProbe (4 : Fin 7)))
      ((a • bracketOperator (coordinateBracket q) ell).mulVec (halfProbe (4 : Fin 7))) ≠
      coordinateKernel compact (halfProbe (4 : Fin 7)) (halfProbe (4 : Fin 7)) :=
  normalized_return_probe_defect compact 4 q ell a

-- Scope control: a separately chosen nonzero real rotation DOES return both
-- kernels. It is not the zero native primitive bracket operator tested above.
private def J : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

example : J * J = -1 ∧ J.transpose * J = 1 ∧ J.det = 1 ∧ J.trace = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [J, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  · norm_num [J, Matrix.det_fin_two]
  · norm_num [J, Matrix.trace, Fin.sum_univ_two]

example (compact : Bool) (x y : Fin 2 → ℝ) :
    coordinateKernel compact (J.mulVec x) (J.mulVec y) = coordinateKernel compact x y := by
  have hdot : J.mulVec x ⬝ᵥ J.mulVec y = x ⬝ᵥ y := by
    simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  simp only [coordinateKernel_formula, hdot]

#print axioms nativeBracket_zero
#print axioms native_primitiveLayer_zero
#print axioms coordinateBracket_zero
#print axioms normalized_operator_zero
#print axioms coordinateKernel_formula
#print axioms halfProbe_radius
#print axioms kernel_probe_values
#print axioms kernel_nonconstant
#print axioms no_return_of_zero_bracket
#print axioms no_native_return_of_kernel_metric
#print axioms no_native_kernel_return
#print axioms normalized_return_probe_defect
