-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.CompactMixedIsotropyAudit

/-! These checks use the same normalized cubic substitution on pure and
mixed monomials. They make no claim about a complete bundle or measure. -/

noncomputable section
open Drk.FPL Drk.FPL.CompactMixedIsotropyAudit
open QuaternionicSymmetricCubeDualAudit
open scoped BigOperators

-- The mixed vector starts at its own normalized basis coordinate.
example : mixedColumn 0 = ![0, 0, 1, 0] := by
  funext i
  fin_cases i <;> norm_num [mixedColumn, rawColumn, scale]

example (t : ℝ) : (recentring t).conjTranspose * recentring t = 1 :=
  recentring_unitary t

-- This is a direct substitution test: the second substituted mode vanishes.
example : cubicPolynomial (mixedColumn 1) ![1, 1] = 0 := by
  rw [← mixed_substitution]
  simp [cubicAction, cubicPolynomial, recentring, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

example (t : ℝ) : (∑ i, Complex.normSq (mixedColumn t i)) = 1 :=
  mixedColumn_norm t

-- The same recentering and same gauge distinguish pure and mixed sectors.
example :
    (Real.sqrt (1 + (1 : ℝ) ^ 2) ^ 3 : ℝ) * cubicCoefficient (recentring 1) = 1 ∧
    (Real.sqrt (1 + (1 : ℝ) ^ 2) ^ 3 : ℝ) * mixedColumn 1 2 = (-1 : ℂ) := by
  constructor
  · exact gauged_pure_coefficient 1
  · rw [gauged_mixed_coefficient]
    norm_num

-- A nonzero finite interior coordinate already changes the origin reading.
example : (Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) ^ 3 : ℝ) *
    mixedColumn (1 / 2) 2 = (1 / 2 : ℂ) := by
  rw [gauged_mixed_coefficient]
  norm_num

-- At the origin both coefficients agree; the nonconstant theorem excludes t=0.
example : (Real.sqrt (1 + (0 : ℝ) ^ 2) ^ 3 : ℝ) * mixedColumn 0 2 = (1 : ℂ) := by
  rw [gauged_mixed_coefficient]
  norm_num

#print axioms recentring_unitary
#print axioms mixed_substitution
#print axioms mixedColumn_norm
#print axioms mixed_coefficient
#print axioms gauged_mixed_coefficient
#print axioms gauged_pure_coefficient
#print axioms gauged_origin_nonconstant
