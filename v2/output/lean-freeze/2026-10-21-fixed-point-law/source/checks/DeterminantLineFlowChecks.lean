import Drk.Papers.NoFreeParameters.DeterminantLineFlow

noncomputable section
open Drk.FPL.DeterminantLineFlow

-- The determinant character has weights 2, 3, 4 and 5 in dimensions 1--4.
example (b : Fin 1 → ℝ) (t : ℝ) :
    (tangentFlow b t).det = phase (2 * b 0) t := by
  rw [tangent_determinant]
  norm_num [Fin.sum_univ_succ]

example (b : Fin 2 → ℝ) (t : ℝ) :
    (tangentFlow b t).det = phase (3 * (b 0 + b 1)) t := by
  rw [tangent_determinant]
  norm_num [Fin.sum_univ_two]

example (b : Fin 3 → ℝ) (t : ℝ) :
    (tangentFlow b t).det = phase (4 * (b 0 + (b 1 + b 2))) t := by
  rw [tangent_determinant]
  norm_num [Fin.sum_univ_three, add_assoc]

example (b : Fin 4 → ℝ) (t : ℝ) :
    (tangentFlow b t).det = phase (5 * (b 0 + (b 1 + (b 2 + b 3)))) t := by
  rw [tangent_determinant]
  norm_num [Fin.sum_univ_four, add_assoc]

-- In dimension one determinant fixation removes all motion of this family.
example (b : Fin 1 → ℝ) (h : ∀ t, (tangentFlow b t).det = 1) : b 0 = 0 := by
  simpa [Fin.sum_univ_succ] using (determinant_one_iff_sum_zero b).mp h

-- A central tangent rate r instead has determinant rates 1*r through 4*r.
example (r t : ℝ) :
    (phase r t • (1 : Matrix (Fin 1) (Fin 1) ℂ)).det = phase r t := by
  simp

example (r t : ℝ) :
    (phase r t • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = phase (2 * r) t := by
  simpa using central_rotation_determinant (n := Fin 2) r t

example (r t : ℝ) :
    (phase r t • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det = phase (3 * r) t := by
  simpa using central_rotation_determinant (n := Fin 3) r t

example (r t : ℝ) :
    (phase r t • (1 : Matrix (Fin 4) (Fin 4) ℂ)).det = phase (4 * r) t := by
  simpa using central_rotation_determinant (n := Fin 4) r t

-- In every dimension >=2 the two-coordinate balanced curve is nontrivial.
example (m : ℕ) :
    (∀ t, (tangentFlow (balancedRates m) t).det = 1) ∧
      tangentFlow (balancedRates m) Real.pi ≠ 1 :=
  ⟨balanced_determinant m, balanced_nontrivial m⟩

#print axioms coordinate_determinant
#print axioms ambient_determinant_balance
#print axioms tangent_diagonal
#print axioms tangent_determinant
#print axioms intrinsic_carrier_determinant
#print axioms intrinsic_character
#print axioms central_rotation_determinant
#print axioms tangent_hasDerivAt
#print axioms generator_trace
#print axioms determinant_one_iff_sum_zero
#print axioms exact_signed_return_iff_sum_zero
#print axioms dual_character_cancel
#print axioms hermitian_character_cancel
#print axioms tangent_pairing
#print axioms tangent_kernel_readout
#print axioms balancedRates_sum
#print axioms balanced_determinant
#print axioms balanced_diagonal
#print axioms balanced_nontrivial
