import Drk.Papers.NoFreeParameters.BoundaryLeviLayer
import Mathlib.Tactic.FinCases

open Drk.FPL.KernelJetCarrier Drk.FPL.BoundaryLeviLayer

private def pole : Fin 2 → ℂ := ![1, 0]
private def horizontal : Fin 2 → ℂ := ![0, 1]

private theorem horizontal_at_pole : overlap horizontal pole = 0 := by
  norm_num [pole, horizontal, overlap, Fin.sum_univ_two]

private theorem horizontal_unit : ∑ i, Complex.normSq (horizontal i) = 1 := by
  norm_num [horizontal, Fin.sum_univ_two, Complex.normSq_apply]

-- The real derivative is taken from the actual projected field.
example : HasDerivAt
    (fun t : ℝ => horizontalField (Complex.I • horizontal) (pole + t • horizontal))
    (-(Complex.I • pole)) 0 := by
  have hy : overlap (Complex.I • horizontal) pole = 0 := by
    norm_num [pole, horizontal, overlap, Fin.sum_univ_two]
  simpa [horizontal, overlap, Fin.sum_univ_two] using
    horizontalField_directional_derivative pole horizontal (Complex.I • horizontal) hy

-- The unit horizontal pair gives coefficient -2, not +2.
example : leviBracket pole horizontal (Complex.I • horizontal) =
    (-2 : ℝ) • (Complex.I • pole) :=
  leviBracket_unit_horizontal pole horizontal horizontal_at_pole horizontal_unit

-- Reversing the horizontal pair reverses the sign.
example : leviBracket pole (Complex.I • horizontal) horizontal =
    (2 : ℝ) • (Complex.I • pole) := by
  have hy : overlap (Complex.I • horizontal) pole = 0 := by
    norm_num [pole, horizontal, overlap, Fin.sum_univ_two]
  rw [leviBracket_formula pole (Complex.I • horizontal) horizontal hy horizontal_at_pole]
  norm_num [horizontal, overlap, Fin.sum_univ_two]

-- The layer has rank one because the explicit horizontal witness exists.
example : Module.finrank ℝ (generatedLayer pole) = 1 := by
  apply generatedLayer_rank_one pole horizontal ?_ horizontal_at_pole horizontal_unit
  intro hzero
  have h := congrFun hzero 0
  norm_num [pole] at h

-- In complex dimension one the horizontal space, and hence the second layer, vanish.
example : generatedLayer (fun _ : Fin 1 => (1 : ℂ)) = ⊥ := by
  apply generatedLayer_eq_bot_of_horizontal_zero
  intro x hx
  funext i
  fin_cases i
  simpa [overlap] using hx

-- Nevertheless the vertical line at that same one-dimensional pole is nonzero.
example : verticalLine (fun _ : Fin 1 => (1 : ℂ)) ≠ ⊥ := by
  have hm : Complex.I • (fun _ : Fin 1 => (1 : ℂ)) ∈
      verticalLine (fun _ : Fin 1 => (1 : ℂ)) :=
    Submodule.mem_span_singleton_self _
  intro hbot
  rw [hbot] at hm
  have hzero := (Submodule.mem_bot ℝ).mp hm
  have h := congrFun hzero 0
  simp at h

#print axioms horizontalField
#print axioms horizontalField_horizontal
#print axioms horizontalField_at_horizontal
#print axioms horizontalField_directional_derivative
#print axioms leviBracket
#print axioms verticalLine
#print axioms leviBracket_formula
#print axioms generatedLayer
#print axioms generatedLayer_le_verticalLine
#print axioms generatedLayer_eq_bot_of_horizontal_zero
#print axioms leviBracket_unit_horizontal
#print axioms generatedLayer_eq_verticalLine
#print axioms generatedLayer_rank_one
