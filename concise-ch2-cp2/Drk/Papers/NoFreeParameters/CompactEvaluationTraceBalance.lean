import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
Trace balance for the SAME finite evaluation matrix, its adjoint, and its
sampling measure. Exact coefficient-carrier reproduction forces the integral
of the value-kernel trace to equal the carrier dimension. This uses all
coefficient slots, not an invariant scalar line or a selected phase quotient.

For the twenty-dimensional compact cubic feature carrier, a cubic diagonal
with integral five therefore forces value dimension four. A six-dimensional
mixed value sector would require a different normalization. The integral
five and identification with that carrier are explicit construction inputs;
this theorem does not infer them for every H/O candidate.
-/

noncomputable section
namespace Drk.FPL.CompactEvaluationTraceBalance

open MeasureTheory
open scoped BigOperators ComplexConjugate

variable {X : Type*} [MeasurableSpace X] {𝕜 : Type*} [RCLike 𝕜]
    {d N : ℕ}

-- Review role: SUPPORT | CompactEvaluationTraceBalance.columnEnergy
def columnEnergy (E : Matrix (Fin d) (Fin N) 𝕜) (j : Fin N) : ℝ :=
  ∑ i, ‖E i j‖ ^ 2

-- Review role: SUPPORT | CompactEvaluationTraceBalance.rowEnergy
def rowEnergy (E : Matrix (Fin d) (Fin N) 𝕜) (i : Fin d) : ℝ :=
  ∑ j, ‖E i j‖ ^ 2

/-- The column energy is the diagonal of the actual adjoint product. -/
-- Review role: BRIDGE | CompactEvaluationTraceBalance.columnEnergy_eq_gram
theorem columnEnergy_eq_gram (E : Matrix (Fin d) (Fin N) 𝕜) (j : Fin N) :
    columnEnergy E j = RCLike.re ((E.conjTranspose * E) j j) := by
  simp [columnEnergy, Matrix.mul_apply, Matrix.conjTranspose_apply,
    RCLike.conj_mul]

/-- The row energy is the diagonal of the same value-kernel contraction. -/
-- Review role: BRIDGE | CompactEvaluationTraceBalance.rowEnergy_eq_kernel
theorem rowEnergy_eq_kernel (E : Matrix (Fin d) (Fin N) 𝕜) (i : Fin d) :
    rowEnergy E i = RCLike.re ((E * E.conjTranspose) i i) := by
  simp [rowEnergy, Matrix.mul_apply, Matrix.conjTranspose_apply,
    RCLike.mul_conj]

-- Review role: BRIDGE | CompactEvaluationTraceBalance.energy_sum_eq
theorem energy_sum_eq (E : Matrix (Fin d) (Fin N) 𝕜) :
    (∑ j, columnEnergy E j) = ∑ i, rowEnergy E i := by
  exact Finset.sum_comm

/-- No change of measure, coefficient metric, or pointwise normalization is
made in passing from reproduction to the finite trace balance. -/
-- Review role: MAIN | CompactEvaluationTraceBalance.dimension_eq_integrated_diagonal
theorem dimension_eq_integrated_diagonal
    (μ : Measure X) (E : X → Matrix (Fin d) (Fin N) 𝕜) (D : X → ℝ)
    (hint : ∀ j, Integrable (fun x => columnEnergy (E x) j) μ)
    (hreturn : ∀ j, ∫ x, columnEnergy (E x) j ∂μ = 1)
    (hdiagonal : ∀ x i, rowEnergy (E x) i = D x) :
    (N : ℝ) = (d : ℝ) * ∫ x, D x ∂μ := by
  calc
    (N : ℝ) = ∑ j : Fin N, ∫ x, columnEnergy (E x) j ∂μ := by simp [hreturn]
    _ = ∫ x, ∑ j : Fin N, columnEnergy (E x) j ∂μ := by
      symm
      exact integral_finset_sum _ (fun j _ => hint j)
    _ = ∫ x, ∑ i : Fin d, rowEnergy (E x) i ∂μ := by
      congr 1
      funext x
      exact energy_sum_eq (E x)
    _ = (d : ℝ) * ∫ x, D x ∂μ := by
      simp_rw [hdiagonal]
      simp [integral_const_mul]

/-- Direct use with exact adjoint reproduction and scalar value-kernel
diagonal, rather than separately postulated column norms. -/
-- Review role: MAIN | CompactEvaluationTraceBalance.dimension_eq_of_adjoint_return
theorem dimension_eq_of_adjoint_return
    (μ : Measure X) (E : X → Matrix (Fin d) (Fin N) 𝕜) (D : X → ℝ)
    (hint : ∀ j, Integrable (fun x => RCLike.re
      (((E x).conjTranspose * E x) j j)) μ)
    (hreturn : ∀ j, ∫ x, RCLike.re (((E x).conjTranspose * E x) j j) ∂μ = 1)
    (hdiagonal : ∀ x, E x * (E x).conjTranspose = (D x : 𝕜) • 1) :
    (N : ℝ) = (d : ℝ) * ∫ x, D x ∂μ := by
  apply dimension_eq_integrated_diagonal μ E D
  · simpa only [columnEnergy_eq_gram] using hint
  · simpa only [columnEnergy_eq_gram] using hreturn
  · intro x i
    rw [rowEnergy_eq_kernel, hdiagonal]
    simp

/-- The rank is determined from the fixed compact carrier and the integral
of its SAME cubic diagonal. This is not a universal carrier identification. -/
-- Review role: MAIN | CompactEvaluationTraceBalance.value_dimension_four
theorem value_dimension_four
    (μ : Measure X) (E : X → Matrix (Fin d) (Fin 20) 𝕜) (D : X → ℝ)
    (hint : ∀ j, Integrable (fun x => columnEnergy (E x) j) μ)
    (hreturn : ∀ j, ∫ x, columnEnergy (E x) j ∂μ = 1)
    (hdiagonal : ∀ x i, rowEnergy (E x) i = D x)
    (hmoment : ∫ x, D x ∂μ = 5) : d = 4 := by
  have h := dimension_eq_integrated_diagonal μ E D hint hreturn hdiagonal
  rw [hmoment] at h
  have hd : (d : ℝ) = 4 := by norm_num at h ⊢; linarith
  exact_mod_cast hd

/-- A mixed rank-six projection cannot reproduce with this carrier and
this measure normalization, even though its diagonal is positive. -/
-- Review role: MAIN | CompactEvaluationTraceBalance.no_mixed_six_return
theorem no_mixed_six_return
    (μ : Measure X) (E : X → Matrix (Fin 6) (Fin 20) 𝕜) (D : X → ℝ)
    (hint : ∀ j, Integrable (fun x => columnEnergy (E x) j) μ)
    (hreturn : ∀ j, ∫ x, columnEnergy (E x) j ∂μ = 1)
    (hdiagonal : ∀ x i, rowEnergy (E x) i = D x)
    (hmoment : ∫ x, D x ∂μ = 5) : False := by
  have h := value_dimension_four μ E D hint hreturn hdiagonal hmoment
  norm_num at h

/-- If exact reproduction is replaced by a common frame bound, the bound
is itself fixed by the same finite trace calculation. -/
-- Review role: MAIN | CompactEvaluationTraceBalance.frame_bound_balance
theorem frame_bound_balance
    (μ : Measure X) (E : X → Matrix (Fin d) (Fin N) 𝕜) (D : X → ℝ) (c : ℝ)
    (hint : ∀ j, Integrable (fun x => columnEnergy (E x) j) μ)
    (hbound : ∀ j, ∫ x, columnEnergy (E x) j ∂μ = c)
    (hdiagonal : ∀ x i, rowEnergy (E x) i = D x) :
    (N : ℝ) * c = (d : ℝ) * ∫ x, D x ∂μ := by
  calc
    (N : ℝ) * c = ∑ j : Fin N, ∫ x, columnEnergy (E x) j ∂μ := by simp [hbound]
    _ = ∫ x, ∑ j : Fin N, columnEnergy (E x) j ∂μ := by
      symm
      exact integral_finset_sum _ (fun j _ => hint j)
    _ = ∫ x, ∑ i : Fin d, rowEnergy (E x) i ∂μ := by
      congr 1
      funext x
      exact energy_sum_eq (E x)
    _ = (d : ℝ) * ∫ x, D x ∂μ := by
      simp_rw [hdiagonal]
      simp [integral_const_mul]

/-- The mixed sector's frame bound is forced to be three halves under the
same diagonal mass, not an adjustable return coefficient. -/
-- Review role: MAIN | CompactEvaluationTraceBalance.mixed_frame_bound
theorem mixed_frame_bound
    (μ : Measure X) (E : X → Matrix (Fin 6) (Fin 20) 𝕜) (D : X → ℝ) (c : ℝ)
    (hint : ∀ j, Integrable (fun x => columnEnergy (E x) j) μ)
    (hbound : ∀ j, ∫ x, columnEnergy (E x) j ∂μ = c)
    (hdiagonal : ∀ x i, rowEnergy (E x) i = D x)
    (hmoment : ∫ x, D x ∂μ = 5) : c = 3 / 2 := by
  have h := frame_bound_balance μ E D c hint hbound hdiagonal
  rw [hmoment] at h
  norm_num at h ⊢
  linarith

/-- Conversely, exact mixed-sector reproduction would require diagonal
mass ten thirds. This is a different normalization from the pure sector. -/
-- Review role: MAIN | CompactEvaluationTraceBalance.mixed_required_diagonal_mass
theorem mixed_required_diagonal_mass
    (μ : Measure X) (E : X → Matrix (Fin 6) (Fin 20) 𝕜) (D : X → ℝ)
    (hint : ∀ j, Integrable (fun x => columnEnergy (E x) j) μ)
    (hreturn : ∀ j, ∫ x, columnEnergy (E x) j ∂μ = 1)
    (hdiagonal : ∀ x i, rowEnergy (E x) i = D x) :
    (∫ x, D x ∂μ) = 10 / 3 := by
  have h := dimension_eq_integrated_diagonal μ E D hint hreturn hdiagonal
  norm_num at h ⊢
  linarith

end Drk.FPL.CompactEvaluationTraceBalance
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
