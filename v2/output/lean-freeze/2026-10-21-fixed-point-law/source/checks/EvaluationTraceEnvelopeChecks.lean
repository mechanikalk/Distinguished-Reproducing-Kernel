import Drk.Papers.NoFreeParameters.EvaluationTraceEnvelope

noncomputable section
open MeasureTheory
open scoped ENNReal
open Drk.FPL.EvaluationTraceEnvelope

private abbrev R2 := EuclideanSpace ℝ (Fin 2)
private def b : OrthonormalBasis (Fin 2) ℝ R2 := EuclideanSpace.basisFun (Fin 2) ℝ
private def twice : R2 →L[ℝ] R2 := (2 : ℝ) • ContinuousLinearMap.id ℝ R2

private theorem twice_diagonal (v : R2) : twice (twice.adjoint v) = (4 : ℝ) • v := by
  norm_num [twice, smul_smul]

-- Two actual value coordinates contribute, although the operator norm is only one.
example : diagonalTrace b (ContinuousLinearMap.id ℝ R2) = 2 := by
  have h := diagonalTrace_of_scalar_diagonal b (ContinuousLinearMap.id ℝ R2) 1
    (fun v => by simp)
  simpa using h

-- Scaling evaluation also scales its adjoint; the trace increases by four.
example : diagonalTrace b twice = 8 := by
  convert diagonalTrace_of_scalar_diagonal b twice 4 twice_diagonal using 1
  norm_num

-- Using a norm bound in place of the full trace loses an actual coordinate.
example : ‖ContinuousLinearMap.id ℝ R2‖ = 1 ∧
    ¬ (∑ j, ‖(ContinuousLinearMap.id ℝ R2) (b j)‖^2 ≤ (1 : ℝ)) := by
  constructor
  · exact ContinuousLinearMap.norm_id
  · simp [b.orthonormal.norm_eq_one]

-- Keeping E=2I and μ=Dirac/4 together recovers the full rank two.
example : (∫ _ : Unit, diagonalTrace b twice
    ∂((1/4 : ℝ≥0∞) • Measure.dirac ())) = 2 := by
  have h : diagonalTrace b twice = 8 := by
    convert diagonalTrace_of_scalar_diagonal b twice 4 twice_diagonal using 1
    norm_num
  norm_num [h, integral_smul_measure]

-- The zero operator supplies a zero envelope, not a spurious positive rank.
example : diagonalTrace b (0 : R2 →L[ℝ] R2) = 0 := by
  simp [diagonalTrace]

-- Bessel applies to any source family: no coordinate frame on H is assumed.
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (E : H →L[ℝ] R2) (h : ∀ v, E (E.adjoint v) = (3 : ℝ) • v)
    {n : ℕ} (e : Fin n → H) (he : Orthonormal ℝ e) :
    ∑ j, ‖E (e j)‖^2 ≤ 6 := by
  convert scalar_diagonal_family_bound b E 3 h e he using 1
  norm_num

#print axioms Drk.FPL.EvaluationTraceEnvelope.finite_family_bound
#print axioms Drk.FPL.EvaluationTraceEnvelope.diagonalTrace_eq_kernel
#print axioms Drk.FPL.EvaluationTraceEnvelope.diagonalTrace_nonneg
#print axioms Drk.FPL.EvaluationTraceEnvelope.diagonalTrace_le_card_mul_sq
#print axioms Drk.FPL.EvaluationTraceEnvelope.diagonalTrace_of_scalar_diagonal
#print axioms Drk.FPL.EvaluationTraceEnvelope.diagonalTrace_eq_basis_energy
#print axioms Drk.FPL.EvaluationTraceEnvelope.scalar_diagonal_family_bound
#print axioms Drk.FPL.EvaluationTraceEnvelope.integrable_diagonalTrace
#print axioms Drk.FPL.EvaluationTraceEnvelope.integrated_diagonalTrace
#print axioms Drk.FPL.EvaluationTraceEnvelope.dimension_balance_of_bases
