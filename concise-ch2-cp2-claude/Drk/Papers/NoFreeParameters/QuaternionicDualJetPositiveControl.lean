import Drk.Papers.NoFreeParameters.QuaternionicHardyMixedJet
import Drk.Papers.NoFreeParameters.QuaternionicEvaluationPair

/-!
A finite real evaluation/adjoint model realizes the reversed imaginary sign of
the literal Hardy mixed jet, while retaining its real metric coefficient three.
The same standard Hilbert metric on nine quaternionic slots supplies adjointness
and positivity; no independent pairing is inserted.

This is a local positive control. It is not a compact homogeneous bundle, a
cubic-diagonal kernel, a point-evaluation reproducing measure, or a realization
of the full reproductive datum. Those global identifications are not proved by
matching these local metric and phase tensors.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicDualJetPositiveControl

open Quaternion
open scoped RealInnerProductSpace BigOperators

-- Review role: SUPPORT | QuaternionicDualJetPositiveControl.Carrier
abbrev Carrier := PiLp 2 (fun _ : Fin 9 => ℍ)

-- Review role: SUPPORT | QuaternionicDualJetPositiveControl.coefficient
def coefficient (u v : ℍ) : ℍ :=
  ((2 * (star u * v).re : ℝ) : ℍ) + star u * v

private def insertionLinear (u : ℍ) : ℍ →ₗ[ℝ] Carrier where
  toFun v := WithLp.toLp 2
    ![u.re • v, u.imI • v, u.imJ • v, u.imK • v,
      u.re • v, u.imI • v, u.imJ • v, u.imK • v, u * v]
  map_add' v w := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [smul_add, mul_add]
  map_smul' a v := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [smul_smul, mul_comm]

/-- Two copies of each real coordinate and one quaternionic multiplication slot. -/
-- Review role: SUPPORT | QuaternionicDualJetPositiveControl.insertion
def insertion (u : ℍ) : ℍ →L[ℝ] Carrier :=
  ⟨insertionLinear u, (insertionLinear u).continuous_of_finiteDimensional⟩

/-- Evaluation is the actual real Hilbert adjoint of the explicit insertion. -/
-- Review role: SUPPORT | QuaternionicDualJetPositiveControl.evaluation
def evaluation (u : ℍ) : Carrier →L[ℝ] ℍ := (insertion u).adjoint

-- Review role: BRIDGE | QuaternionicDualJetPositiveControl.evaluation_adjoint
theorem evaluation_adjoint (u : ℍ) : (evaluation u).adjoint = insertion u := by
  simp [evaluation]

/-- The complete quaternion-valued contraction is calculated from this same
adjoint pair. All four value directions are retained. -/
-- Review role: MAIN | QuaternionicDualJetPositiveControl.evaluation_contraction
theorem evaluation_contraction (u v w : ℍ) :
    evaluation u ((evaluation v).adjoint w) = coefficient u v * w := by
  rw [evaluation_adjoint]
  change (insertion u).adjoint (insertion v w) = _
  apply ext_inner_right ℝ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply]
  simp [insertion, insertionLinear, coefficient, Quaternion.inner_def,
    Fin.sum_univ_succ]
  ring

-- Review role: MAIN | QuaternionicDualJetPositiveControl.coefficient_diagonal
theorem coefficient_diagonal (u : ℍ) :
    coefficient u u = ((3 * normSq u : ℝ) : ℍ) := by
  simp only [coefficient, star_mul_self, Quaternion.re_coe]
  norm_cast
  ring

/-- Exact dual sign relative to the previously differentiated literal kernel. -/
-- Review role: MAIN | QuaternionicDualJetPositiveControl.coefficient_dual
theorem coefficient_dual (u v : ℍ) :
    coefficient u v = star (QuaternionicHardyMixedJet.mixedForm u v) := by
  ext <;> simp [coefficient, QuaternionicHardyMixedJet.mixedForm] <;> ring

-- Review role: BRIDGE | QuaternionicDualJetPositiveControl.real_coefficient
theorem real_coefficient (u v : ℍ) :
    (coefficient u v).re = 3 * (star u * v).re := by
  simp only [coefficient, Quaternion.re_add, Quaternion.re_coe]
  ring

/-- The two full quaternionic tensors have the same real metric contraction. -/
-- Review role: MAIN | QuaternionicDualJetPositiveControl.same_real_metric
theorem same_real_metric (u v : ℍ) :
    (coefficient u v).re = (QuaternionicHardyMixedJet.mixedForm u v).re := by
  rw [coefficient_dual, Quaternion.re_star]

/-- Finite Gram energy is one norm square in the actual nine-slot carrier;
the coefficients themselves may be arbitrary quaternions. -/
-- Review role: MAIN | QuaternionicDualJetPositiveControl.finite_gram_identity
theorem finite_gram_identity {ι : Type*} [Fintype ι] (u w : ι → ℍ) :
    (∑ i, ∑ j, inner ℝ (w i) (coefficient (u i) (u j) * w j)) =
      ‖∑ i, insertion (u i) (w i)‖ ^ 2 := by
  simp_rw [← evaluation_contraction, ← evaluation_adjoint]
  rw [← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum, ContinuousLinearMap.adjoint_inner_left]
  exact Finset.sum_comm

-- Review role: MAIN | QuaternionicDualJetPositiveControl.finite_gram_nonnegative
theorem finite_gram_nonnegative {ι : Type*} [Fintype ι] (u w : ι → ℍ) :
    0 ≤ ∑ i, ∑ j, inner ℝ (w i) (coefficient (u i) (u j) * w j) := by
  rw [finite_gram_identity]
  positivity

end Drk.FPL.QuaternionicDualJetPositiveControl
