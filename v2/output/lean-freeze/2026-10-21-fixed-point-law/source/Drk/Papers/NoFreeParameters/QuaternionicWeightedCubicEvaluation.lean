import Drk.Papers.NoFreeParameters.QuaternionicWeightedCubicAudit
import Drk.Papers.NoFreeParameters.QuaternionicEvaluationPair

/-!
An explicit positive evaluation model for the FULL quaternion-valued kernel
K(q,r)=normSq(1+q*star r) • (1+q*star r). Six real features for the norm-squared
factor are tensored with the degree-one quaternionic features (1,q). The
resulting twelve quaternionic coefficient slots have the standard real sum
Hilbert metric, and their actual real adjoint recovers this same K exactly.

Thus the already-proved positive-measure reproduction obstruction for K is
not a failure of finite Gram positivity. No minimality of this feature
carrier, parameter-free construction, or full DRK realization is asserted.
The value fiber remains the full quaternion algebra, not a complex slice.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicWeightedCubicEvaluation

open Quaternion
open scoped RealInnerProductSpace
open QuaternionicWeightedCubicAudit (kernel)

/-- The same real sum metric is used for evaluation and adjoint. -/
-- Review role: SUPPORT | QuaternionicWeightedCubicEvaluation.Carrier
abbrev Carrier := PiLp 2 (fun _ : Fin 6 × Fin 2 => ℍ)

private def scalarFeature (q : ℍ) : Fin 6 → ℝ :=
  ![1, Real.sqrt 2 * q.re, Real.sqrt 2 * q.imI,
    Real.sqrt 2 * q.imJ, Real.sqrt 2 * q.imK, normSq q]

private theorem scalar_feature_gram (q r : ℍ) :
    (∑ i, scalarFeature q i * scalarFeature r i) = normSq (1 + q * star r) := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp [scalarFeature, Fin.sum_univ_succ, Quaternion.normSq_def']
  linear_combination
    (q.re * r.re + q.imI * r.imI + q.imJ * r.imJ + q.imK * r.imK) * hs

/-- Real scalar features multiply both degree-one quaternionic features. -/
-- Review role: SUPPORT | QuaternionicWeightedCubicEvaluation.feature
def feature (q : ℍ) (i : Fin 6 × Fin 2) : ℍ :=
  scalarFeature q i.1 • (![1, q] i.2)

/-- The explicit features calculate the full quaternionic kernel, in its
specified multiplication order. -/
-- Review role: MAIN | QuaternionicWeightedCubicEvaluation.feature_contraction
theorem feature_contraction (q r : ℍ) :
    (∑ i, feature q i * star (feature r i)) = kernel q r := by
  rw [Fintype.sum_prod_type]
  simp only [feature, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Quaternion.star_smul, star_one, smul_mul_assoc, mul_smul_comm, smul_smul,
    mul_one, ← smul_add, ← Finset.sum_smul]
  rw [scalar_feature_gram]
  have hs : star (1 + q * star r) = 1 + r * star q := by simp
  rw [← hs, normSq_star]
  rfl

private def evaluationLinear (q : ℍ) : Carrier →ₗ[ℝ] ℍ where
  toFun v := ∑ i, feature q i * v i
  map_add' v w := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a v := by simp [Finset.smul_sum]

-- Review role: SUPPORT | QuaternionicWeightedCubicEvaluation.evaluation
def evaluation (q : ℍ) : Carrier →L[ℝ] ℍ :=
  ⟨evaluationLinear q, (evaluationLinear q).continuous_of_finiteDimensional⟩

private def insertionLinear (q : ℍ) : ℍ →ₗ[ℝ] Carrier where
  toFun v := WithLp.toLp 2 (fun i => star (feature q i) * v)
  map_add' v w := by apply PiLp.ext; intro i; simp [mul_add]
  map_smul' a v := by apply PiLp.ext; intro i; simp

-- Review role: SUPPORT | QuaternionicWeightedCubicEvaluation.insertion
def insertion (q : ℍ) : ℍ →L[ℝ] Carrier :=
  ⟨insertionLinear q, (insertionLinear q).continuous_of_finiteDimensional⟩

private theorem evaluation_apply (q : ℍ) (v : Carrier) :
    evaluation q v = ∑ i, feature q i * v i := rfl

private theorem insertion_apply (q v : ℍ) (i : Fin 6 × Fin 2) :
    insertion q v i = star (feature q i) * v := rfl

private theorem inner_mul_left (q v w : ℍ) :
    inner ℝ (star q * v) w = inner ℝ v (q * w) := by
  simp [Quaternion.inner_def]
  ring

/-- The insertion is the actual real adjoint in this same feature metric. -/
-- Review role: MAIN | QuaternionicWeightedCubicEvaluation.evaluation_adjoint
theorem evaluation_adjoint (q : ℍ) : (evaluation q).adjoint = insertion q := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro v w
  change inner ℝ (insertion q v) w = inner ℝ v (evaluation q w)
  rw [PiLp.inner_apply, evaluation_apply, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact inner_mul_left (feature q i) v (w i)

/-- Every quaternionic coefficient survives the evaluated contraction. -/
-- Review role: MAIN | QuaternionicWeightedCubicEvaluation.evaluation_contraction
theorem evaluation_contraction (q r v : ℍ) :
    evaluation q ((evaluation r).adjoint v) = kernel q r * v := by
  rw [evaluation_adjoint, evaluation_apply]
  simp only [insertion_apply, ← mul_assoc, ← Finset.sum_mul]
  rw [feature_contraction]

/-- The finite Gram energy is one norm square in the calculated carrier. -/
-- Review role: MAIN | QuaternionicWeightedCubicEvaluation.finite_gram_identity
theorem finite_gram_identity {ι : Type*} [Fintype ι] (q v : ι → ℍ) :
    (∑ i, ∑ j, inner ℝ (v i) (kernel (q i) (q j) * v j)) =
      ‖∑ i, (evaluation (q i)).adjoint (v i)‖ ^ 2 := by
  simp_rw [← evaluation_contraction]
  rw [← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum, ContinuousLinearMap.adjoint_inner_left]
  exact Finset.sum_comm

/-- No finite quaternionic Gram test can invalidate this kernel. This does
not supply its separately required positive-measure reproducing identity. -/
-- Review role: MAIN | QuaternionicWeightedCubicEvaluation.finite_gram_nonnegative
theorem finite_gram_nonnegative {ι : Type*} [Fintype ι] (q v : ι → ℍ) :
    0 ≤ ∑ i, ∑ j, inner ℝ (v i) (kernel (q i) (q j) * v j) := by
  rw [finite_gram_identity]
  positivity

/-- The compact cubic diagonal is a calculated coisometry coefficient. -/
-- Review role: MAIN | QuaternionicWeightedCubicEvaluation.evaluation_diagonal
theorem evaluation_diagonal (q v : ℍ) :
    evaluation q ((evaluation q).adjoint v) = (1 + normSq q) ^ 3 • v := by
  rw [evaluation_contraction, QuaternionicWeightedCubicAudit.diagonal]
  exact Quaternion.coe_mul_eq_smul _ _

/-- The constant coefficient slot evaluates onto all four value directions. -/
-- Review role: BRIDGE | QuaternionicWeightedCubicEvaluation.evaluation_surjective
theorem evaluation_surjective (q : ℍ) : Function.Surjective (evaluation q) := by
  intro v
  refine ⟨WithLp.toLp 2 (Pi.single ((0 : Fin 6), (0 : Fin 2)) v), ?_⟩
  rw [evaluation_apply]
  simp [feature, scalarFeature, Pi.single_apply]

/-- The actual quotient value rank is four, without selecting a phase plane. -/
-- Review role: MAIN | QuaternionicWeightedCubicEvaluation.evaluation_fiber_finrank
theorem evaluation_fiber_finrank (q : ℍ) :
    Module.finrank ℝ (Carrier ⧸ (evaluation q).ker) = 4 := by
  rw [((evaluation q).toLinearMap.quotKerEquivOfSurjective
    (evaluation_surjective q)).finrank_eq]
  exact Quaternion.finrank_eq_four

end Drk.FPL.QuaternionicWeightedCubicEvaluation
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
