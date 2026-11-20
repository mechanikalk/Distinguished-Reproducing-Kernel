import HilbertPolya.ReturnMatchingCharacteristic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
Exact homogeneous matrices for the quarter return and an axial boost on
the common complex-hyperbolic carrier.  The coupled step means applying
the same laboratory-axis boost before every quarter return.  It is an
explicit composition of existing symmetries, not an assertion that the
reproductive specification requires this extra boost at each event.
-/
noncomputable section
namespace HilbertPolya.CoupledBoostMatrix

open Matrix

def quarter : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; -1, 0, 0; 0, 0, 1]

def boostOne (c s : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![c, 0, s; 0, 1, 0; s, 0, c]

def boostTwo (c s : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, c, s; 0, s, c]

def coupled (c s : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  quarter * boostOne c s

theorem coupled_entries (c s : ℂ) :
    coupled c s = !![0, 1, 0; -c, 0, -s; s, 0, c] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coupled, quarter, boostOne, Matrix.mul_apply, Fin.sum_univ_three]

theorem quarter_fourth : quarter ^ 4 = 1 := by
  norm_num [quarter, pow_succ]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

theorem quarter_rotates_boost (c s : ℂ) :
    quarter * boostOne c s = boostTwo c (-s) * quarter := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quarter, boostOne, boostTwo, Matrix.mul_apply, Fin.sum_univ_three]

/-- After four fixed-axis coupled steps the rotations close, leaving the
four successively conjugated boosts.  Under c^2-s^2=1 this is a group
commutator, since changing the sign of s inverts either boost. -/
theorem coupled_fourth (c s : ℂ) :
    coupled c s ^ 4 =
      boostTwo c (-s) * boostOne c (-s) * boostTwo c s * boostOne c s := by
  rw [coupled_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [boostOne, boostTwo, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

theorem boostOne_inverse (c s : ℂ) (h : c^2-s^2 = 1) :
    boostOne c s * boostOne c (-s) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [boostOne, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring_nf at * <;> assumption

theorem boostTwo_inverse (c s : ℂ) (h : c^2-s^2 = 1) :
    boostTwo c s * boostTwo c (-s) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [boostTwo, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring_nf at * <;> assumption

/-- The coupled homogeneous characteristic has one fixed eigenvalue and
a reciprocal pair.  For real c=cosh(t), the pair changes from elliptic
to hyperbolic precisely at c=3. -/
theorem coupled_characteristic (c s x : ℂ) (h : c^2-s^2 = 1) :
    (x • (1 : Matrix (Fin 3) (Fin 3) ℂ) - coupled c s).det =
      (x-1) * (x^2+(1-c)*x+1) := by
  rw [coupled_entries]
  simp [Matrix.det_fin_three]
  linear_combination -h

theorem coupled_det_one (c s : ℂ) (h : c^2-s^2 = 1) :
    (coupled c s).det = 1 := by
  rw [coupled_entries]
  simp [Matrix.det_fin_three]
  linear_combination h

theorem coupled_fourth_trace (c s : ℂ) (h : c^2-s^2 = 1) :
    (coupled c s ^ 4).trace = (c-1)^4-4*(c-1)^2+3 := by
  rw [coupled_entries]
  simp [Matrix.trace_fin_three, pow_succ]
  linear_combination 4*c*h

/-- Real signed exchange, radial heat contraction, and an axial boost in
the homogeneous coordinates used by the signed full-carrier trace. -/
def signedHeatBoost (c s q : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, c*q, -s; q, 0, 0; 0, -s*q, c]

theorem signedHeatBoost_characteristic (c s q x : ℂ) (h : c^2-s^2 = 1) :
    (x • (1 : Matrix (Fin 3) (Fin 3) ℂ) - signedHeatBoost c s q).det =
      x^3-c*x^2-c*q^2*x+q^2 := by
  simp [signedHeatBoost, Matrix.det_fin_three]
  linear_combination q^2*h

theorem signedHeatBoost_det (c s q : ℂ) (h : c^2-s^2 = 1) :
    (signedHeatBoost c s q).det = -q^2 := by
  simp [signedHeatBoost, Matrix.det_fin_three]
  linear_combination -q^2*h

end HilbertPolya.CoupledBoostMatrix
