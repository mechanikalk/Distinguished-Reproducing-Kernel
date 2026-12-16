import Drk.Papers.NoFreeParameters.SymmetricGeneratorSelection
import Drk.Papers.NoFreeParameters.TraceReturn

/-!
Audit every public theorem and connect the new algebraic endpoint to the
existing determinant-flow trace supplier on the same matrix generator.
The actual flow and its covariance/return calculations remain explicit.
-/

noncomputable section
open Drk.FPL.SymmetricGeneratorSelection Filter Topology
open scoped Matrix.Norms.Elementwise

local instance : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ
local instance : IsScalarTower ℝ ℂ ℂ where
  smul_assoc r c v := by
    change ((r : ℂ) * c) * v = (r : ℂ) * (c * v)
    exact mul_assoc (r : ℂ) c v

-- This application keeps the existing nonzero frequency; it neither
-- normalizes Q nor supplies its trace as a separate assumption.
example {n : ℕ} (a : Fin n) (Q : Matrix (Fin n) (Fin n) ℂ)
    (hcov : StabilizerCommutes a Q)
    (U : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (hzero : U 0 = 1) (hderiv : HasDerivAt U Q 0)
    (hdet : ∀ᶠ t in 𝓝 (0 : ℝ), (U t).det = 1)
    (ω : ℝ) (hω : 0 < ω)
    (hquad : Q * Q = ((-(ω ^ 2) : ℝ) : ℂ) • 1) : n = 2 := by
  have hκ : ((-(ω ^ 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast neg_ne_zero.mpr (pow_ne_zero 2 hω.ne')
  exact dimension_eq_two a Q hcov _ hκ hquad
    (Drk.FPL.TraceReturn.trace_zero_of_determinant_one U Q hzero hderiv hdet)

#print axioms phaseMatrix_unitary
#print axioms phaseMatrix_det
#print axioms phaseMatrix_fix
#print axioms entry_zero_of_phases
#print axioms offdiagonal_zero
#print axioms signMatrix_unitary
#print axioms signedSwap_unitary
#print axioms signedSwap_det
#print axioms signedSwap_fix
#print axioms complement_diagonal_equal
#print axioms diagonal_form
#print axioms dimension_le_two
#print axioms dimension_eq_two
#print axioms dimension_eq_two_of_covariance
