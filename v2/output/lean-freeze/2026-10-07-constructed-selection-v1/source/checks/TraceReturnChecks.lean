import Drk.Papers.NoFreeParameters.TraceReturn
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Matrix.Normed

/-!
Checks of the full-matrix trace calculation. These are derivative and
representation checks; they do not claim a new intrinsic DRK construction.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL.TraceReturn Filter Topology
open scoped Matrix.Norms.Elementwise

local instance : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ
local instance : IsScalarTower ℝ ℂ ℂ where
  smul_assoc r c v := by
    change ((r : ℂ) * c) * v = (r : ℂ) * (c * v)
    exact mul_assoc (r : ℂ) c v

-- A nonlinear matrix curve verifies that only the derivative at identity,
-- not an assumed linear path or common horizontal action, is consumed.
example (Q R : Matrix (Fin 3) (Fin 3) ℂ) :
    HasDerivAt (fun t : ℝ =>
      (1 + (t : ℂ) • Q + (t : ℂ)^2 • R).det) Q.trace 0 := by
  apply determinant_hasDerivAt _ Q (by simp)
  have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 :=
    Complex.ofRealCLM.hasDerivAt
  simpa using ((ht.smul_const Q).const_add 1).add ((ht.pow 2).smul_const R)

-- Nonzero cross-couplings affect the second-order determinant even when
-- the first-order trace is zero. Trace zero is not claimed sufficient.
example (t : ℝ) :
    (Matrix.det !![(1 : ℂ), (t : ℂ); -(t : ℂ), 1]) = 1 + (t : ℂ)^2 := by
  rw [Matrix.det_fin_two]
  simp
  ring

-- Complex trace and its Hermitian pairing are different quantities.
-- This is an algebra check, not certification of a DRK branch.
example :
    (Complex.I : ℂ) ≠ 0 ∧ Complex.I + star Complex.I = 0 := by
  simp

-- Unrestricted cross-block entries remain in the same matrix.
example (a d : ℂ) (b c : ℂ) :
    (Matrix.det !![(1 : ℂ) + a, b; c, 1 + d]) =
      1 + (a + d) + (a*d - b*c) := by
  rw [Matrix.det_fin_two]
  simp
  ring

#print axioms determinant_derivative_apply
#print axioms determinant_hasDerivAt
#print axioms trace_zero_of_determinant_one
#print axioms trace_zero_of_euler_determinant
#print axioms hermitian_determinant_hasDerivAt
#print axioms coupled_block_trace
#print axioms actual_return_hasDerivAt_zero
#print axioms actual_determinant_return_derivative
#print axioms trace_zero_of_actual_determinant_return
#print axioms coupled_trace_balance_of_actual_return
#print axioms kernel_drift_of_trace_ne_zero
#print axioms real_trace_zero_of_actual_hermitian_return
