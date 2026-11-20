import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! PDF 12.1-12.12: distinguish representation action, complex determinant
line and real orientation character. Threshold selection is conditional on
a nonzero scalar coefficient; that coefficient is not constructed here. -/
namespace Particles.ParityAudit
open Matrix

/-- The spinor sign is not the determinant of its rank-two action. -/
theorem spinor_minus_identity_det :
    (-(1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 1 := by norm_num [det_neg]

/-- Complex conjugation on a complex determinant line has a nonzero fixed
real vector; it is not the scalar action -1 on that line. -/
theorem conjugation_not_negative_identity :
    star (1 : ℂ) ≠ -(1 : ℂ) := by norm_num

theorem exactly_one_threshold_below (base a : ℝ) (ha : a ≠ 0) :
    ((base+a < base) ∧ ¬ (base-a < base)) ∨
      (¬ (base+a < base) ∧ (base-a < base)) := by
  rcases lt_or_gt_of_ne ha with h | h
  · left; constructor <;> linarith
  · right; constructor <;> linarith

end Particles.ParityAudit
