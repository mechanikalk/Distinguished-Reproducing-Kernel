import Drk.Papers.NoFreeParameters.TraceReturn
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Drk.Audit.DenseFour
open Matrix

/-- Dense coupled 4-dimensional algebra diagnostic. This is not a full DRK datum. -/
def Q : Matrix (Fin 4) (Fin 4) ℂ := (Complex.I / 45) •
  !![35,-20,-12,-16; -20,5,-24,-32; -12,-24,-27,24; -16,-32,24,-13]

theorem square : Q * Q = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [Q, Matrix.mul_apply, Fin.sum_univ_succ]

theorem skew : Q.conjTranspose = -Q := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> norm_num [Q]

theorem trace_zero : Q.trace = 0 := by
  apply Complex.ext <;> norm_num [Q, Matrix.trace, Fin.sum_univ_succ]

theorem every_off_diagonal_nonzero (i j : Fin 4) (hij : i ≠ j) : Q i j ≠ 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [Q] at *

theorem twoTerm_determinant (a b : ℂ) :
    (a • (1 : Matrix (Fin 4) (Fin 4) ℂ) + b • Q).det = (a ^ 2 + b ^ 2) ^ 2 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Q, Matrix.submatrix, Fin.succAbove, Matrix.one_apply]
  ring_nf
  norm_num

theorem euler_determinant (t : ℝ) :
    ((Real.cos t : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + (Real.sin t : ℂ) • Q).det = 1 := by
  rw [twoTerm_determinant]
  have h : (Real.cos t : ℂ)^2 + (Real.sin t : ℂ)^2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq t
  rw [h]
  norm_num

#print axioms square
#print axioms skew
#print axioms trace_zero
#print axioms every_off_diagonal_nonzero
#print axioms twoTerm_determinant
#print axioms euler_determinant
end Drk.Audit.DenseFour

