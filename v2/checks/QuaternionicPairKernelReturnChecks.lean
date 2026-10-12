-- Review setup: SUPPORT | unnamed examples and local setup; roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.QuaternionicPairKernelReturn

/-! The same explicit H² pair returns both existing full quaternion-valued kernels.
The dimension endpoint consumes that return without an additional quadratic,
metric, trace-balance or primitive-response hypothesis. -/
noncomputable section
open Drk.FPL QuaternionicPairReturn QuaternionicPairKernelReturn
open QuaternionicCoordinateRestriction Quaternion

private lemma real_pair_action (x : Fin 2 → ℍ) :
    generator ![1, 0] ![0, 1] x = ![x 1, -x 0] := by
  funext i
  fin_cases i <;> apply Quaternion.ext <;>
    norm_num [generator, tangentAction, pairOperator_apply, pairBlock, pairCorrection,
      rightScalar, Fin.sum_univ_two]

private lemma compact_pair_return (x y : Fin 2 → ℍ) :
    compactKernel (generator ![1, 0] ![0, 1] x) (generator ![1, 0] ![0, 1] y) =
      compactKernel x y := by
  rw [real_pair_action, real_pair_action]
  simp only [compactKernel, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    star_neg, neg_mul, mul_neg, neg_neg]
  rw [add_comm (x 1 * star (y 1)) (x 0 * star (y 0))]

private lemma inverse_pair_return (x y : Fin 2 → ℍ) :
    inverseKernel (generator ![1, 0] ![0, 1] x) (generator ![1, 0] ![0, 1] y) =
      inverseKernel x y := by
  rw [real_pair_action, real_pair_action]
  simp only [inverseKernel, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    star_neg, neg_mul, mul_neg, neg_neg]
  rw [add_comm (star (y 1) * x 1) (star (y 0) * x 0)]

example (x : Fin 2 → ℍ) : generator ![1, 0] ![0, 1]
    (generator ![1, 0] ![0, 1] x) = (-1 : ℝ) • x :=
  quadratic_of_compact_kernel_return _ _ compact_pair_return x

example (x : Fin 2 → ℍ) : generator ![1, 0] ![0, 1]
    (generator ![1, 0] ![0, 1] x) = (-1 : ℝ) • x :=
  quadratic_of_inverse_kernel_return _ _ inverse_pair_return x

example {m : ℕ} (u v : Fin m → ℍ)
    (hreturn : ∀ x y, compactKernel (generator u v x) (generator u v y) = compactKernel x y) :
    m ≤ 2 := by
  simpa only [Fintype.card_fin] using dimension_le_two_of_compact_kernel_return u v hreturn

example {m : ℕ} (u v : Fin m → ℍ)
    (hreturn : ∀ x y, inverseKernel (generator u v x) (generator u v y) = inverseKernel x y) :
    m ≤ 2 := by
  simpa only [Fintype.card_fin] using dimension_le_two_of_inverse_kernel_return u v hreturn

#print axioms generator_skew
#print axioms quadratic_of_radius_return
#print axioms compact_diagonal
#print axioms inverse_diagonal
#print axioms quadratic_of_compact_kernel_return
#print axioms quadratic_of_inverse_kernel_return
#print axioms dimension_le_two_of_compact_kernel_return
#print axioms dimension_le_two_of_inverse_kernel_return
