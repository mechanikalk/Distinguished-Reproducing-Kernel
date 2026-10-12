-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.CompactMixedCoefficientJets

/-! These checks distinguish first-order coefficient detection from the
combined first/second-order readout of the actual six cubic products.
They do not identify raw function constancy or an arbitrary admitted section
with a formal coefficient condition. -/

noncomputable section
open Drk.FPL.CompactMixedCoefficientJets
open scoped BigOperators

private theorem jet_single (k i : Fin 20) :
    jet (Pi.single k 1) i = (coefficientMatrix i k : ℂ) := by
  simp [jet, Pi.single_apply]

-- Every source monomial is cubic, while every selected output coefficient
-- has positive label degree at most two.
example :
    (∀ j, (∑ k, sourceExponent j k) = 3) ∧
    (∀ i, (∑ k, labelExponent i k) = 1 ∨ (∑ k, labelExponent i k) = 2) := by
  constructor
  · intro j
    fin_cases j <;> norm_num [sourceExponent, Fin.sum_univ_succ]
  · exact selected_orders

-- An actual first-order row detects the source monomial X3^3.
example : jet (Pi.single 0 1) 0 = 1 := by
  rw [jet_single, coefficient_matrix_calculated]
  change ((1 : ℤ) : ℂ) = 1
  norm_num

-- First-order coefficients alone miss the source monomial X1^3.
example : ∀ i, (∑ k, labelExponent i k) = 1 → jet (Pi.single 9 1) i = 0 := by
  intro i hi
  fin_cases i <;> norm_num [labelExponent, Fin.sum_univ_succ] at hi
  all_goals
    rw [jet_single, coefficient_matrix_calculated]
    change ((0 : ℤ) : ℂ) = 0
    norm_num

-- The same source is detected by the selected quadratic z^2 coefficient.
example : jet (Pi.single 9 1) 8 = 1 ∧ jet (Pi.single 9 1) ≠ 0 := by
  have he : jet (Pi.single 9 1) 8 = 1 := by
    rw [jet_single, coefficient_matrix_calculated]
    change ((1 : ℤ) : ℂ) = 1
    norm_num
  refine ⟨he, ?_⟩
  intro h
  have hz := congrFun h 8
  rw [he] at hz
  norm_num at hz

-- The complete calculated readout separates arbitrary source coefficients.
example (c d : Fin 20 → ℂ) (h : ∀ i, jet c i = jet d i) : c = d :=
  jet_injective (funext h)

-- Zero source content remains a consistent zero-response control.
example : jet 0 = 0 := by
  funext i
  simp [jet]

#print axioms coefficient_matrix_calculated
#print axioms selected_orders
#print axioms eq_zero_of_jet_zero
#print axioms jet_injective
