-- Review setup: SUPPORT | balanced branch of the existing CH2 commutator calculation
import Drk.Papers.NoFreeParameters.CH2LieCommutators
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
The balanced difference of the EXISTING tangent commutators supplies the
opposite-phase action diag(i,-i). The central sum in CH2LieCommutators remains
valid; it is a different element of the same generated stabilizer.

The matrix below is connected to the tangent action of H1-H2 by a proved
identity. Its quadratic, exponential, determinant and half/full returns are
computed, not supplied as fields. This establishes the balanced CH2 branch;
it does not assume that every DRK realization is already this CH2 model.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.CH2BalancedReturn

open Matrix CH2LieCommutators
open scoped Norms.Operator

/-- Use the difference of the previously proved brackets, rather than the
central sum that defines Z. No new Lie generator is assumed. -/
-- Review role: BRIDGE | CH2BalancedReturn.balanced_from_tangent_commutators
theorem balanced_from_tangent_commutators :
    H1 - H2 = (-1 / 2 : ℝ) • (⁅X1, Y1⁆ - ⁅X2, Y2⁆) := by
  rw [bracket_X1_Y1, bracket_X2_Y2, ← smul_sub, smul_smul]
  norm_num

-- Review role: SUPPORT | CH2BalancedReturn.balanced_mem_tangentLieSpan
theorem balanced_mem_tangentLieSpan : H1 - H2 ∈ tangentLieSpan :=
  tangentLieSpan.sub_mem stabilizer_generators_mem.1 stabilizer_generators_mem.2.1

/-- Coordinates of the balanced tangent action, identified in the next
theorem with the existing commutator difference. -/
-- Review role: SUPPORT | CH2BalancedReturn.balancedGenerator
def balancedGenerator : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I, 0; 0, -Complex.I]

/-- The same commutator difference acts by the balanced matrix on the same
C2 tangent carrier. The matrix/action identification is a conclusion. -/
-- Review role: BRIDGE | CH2BalancedReturn.balanced_tangent_action
theorem balanced_tangent_action (u : Tangent) :
    ⁅H1 - H2, X u⁆ = X (balancedGenerator.mulVec u) := by
  have h : balancedGenerator.mulVec u = ![Complex.I * u 0, -(Complex.I * u 1)] := by
    ext i
    fin_cases i <;> simp [balancedGenerator, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  rw [h]
  ch2_matrix_calc

-- Review role: SUPPORT | CH2BalancedReturn.balanced_square
theorem balanced_square : balancedGenerator * balancedGenerator = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [balancedGenerator, Matrix.mul_apply, Fin.sum_univ_succ]

-- Review role: SUPPORT | CH2BalancedReturn.balanced_trace
theorem balanced_trace : balancedGenerator.trace = 0 := by
  simp [balancedGenerator, Matrix.trace, Fin.sum_univ_succ]

-- Review role: SUPPORT | CH2BalancedReturn.balanced_skew
theorem balanced_skew : balancedGenerator.conjTranspose = -balancedGenerator := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [balancedGenerator]

/-- Reuse the existing quadratic Euler theorem for the actual matrix
exponential. Only the generator/time parametrization is used; K is unchanged. -/
-- Review role: BRIDGE | CH2BalancedReturn.balanced_exp_formula
theorem balanced_exp_formula (t : ℝ) :
    NormedSpace.exp (t • balancedGenerator) =
      (Real.cos t : ℂ) • 1 + (Real.sin t : ℂ) • balancedGenerator := by
  have h := ConjunctiveReturn.exponential_formula balancedGenerator (w := 1)
    (by norm_num) (by simpa using balanced_square) t
  simp only [ConjunctiveReturn.normalized, inv_one, one_smul, mul_one] at h
  rw [h]
  ext i j
  simp [Complex.real_smul]

/-- The complex determinant is one at EVERY time, not only at an endpoint. -/
-- Review role: BRIDGE | CH2BalancedReturn.balanced_exp_det
theorem balanced_exp_det (t : ℝ) :
    (NormedSpace.exp (t • balancedGenerator)).det = 1 := by
  rw [balanced_exp_formula, Matrix.det_fin_two]
  have ht : (Real.cos t : ℂ)^2 + (Real.sin t : ℂ)^2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq t
  simp [balancedGenerator]
  calc
    _ = (Real.cos t : ℂ)^2 - (Real.sin t : ℂ)^2 * Complex.I^2 := by
      simp only [Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    _ = (Real.cos t : ℂ)^2 + (Real.sin t : ℂ)^2 := by simp
    _ = 1 := ht

-- Review role: SUPPORT | CH2BalancedReturn.balanced_half_return
theorem balanced_half_return :
    NormedSpace.exp (Real.pi • balancedGenerator) = -1 := by
  rw [balanced_exp_formula]
  simp

-- Review role: SUPPORT | CH2BalancedReturn.balanced_full_return
theorem balanced_full_return :
    NormedSpace.exp ((2 * Real.pi) • balancedGenerator) = 1 := by
  rw [balanced_exp_formula]
  simp

/-- Horizontal sign changes used by the matrix selection test are diagonal,
so their covariance follows from this computed commutation identity. -/
-- Review role: SUPPORT | CH2BalancedReturn.balanced_commutes_diagonal
theorem balanced_commutes_diagonal (d : Fin 2 → ℂ) :
    Matrix.diagonal d * balancedGenerator = balancedGenerator * Matrix.diagonal d := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [balancedGenerator, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

end Drk.FPL.CH2BalancedReturn
