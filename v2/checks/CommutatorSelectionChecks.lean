import Drk.Papers.NoFreeParameters.CommutatorSelection

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL.CommutatorSelection

-- A higher-dimensional balanced single commutator cannot satisfy the full
-- nonzero quadratic. No horizontal symmetry or exhaustion input is used.
example {m : ℕ} (hm : 0 < m) (u v : Fin (m + 2) → ℂ) (c : ℂ) (hc : c ≠ 0)
    (htrace : (tangentGenerator u v).trace = 0) :
    tangentGenerator u v * tangentGenerator u v ≠ c • 1 := by
  intro hquad
  have := dimension_two u v c hc htrace hquad
  omega

-- The same pair construction in dimension three leaves the third vector
-- unreturned at the pure-generator step. This is a candidate calculation,
-- not an assertion that its return is the intrinsic DRK action.
example :
    let Q := tangentGenerator ![(1 : ℂ), 1, 0] ![-Complex.I, Complex.I, 0]
    Q.trace = 0 ∧ (Q.conjTranspose * Q - 1)
      (Fin.succ (Fin.succ (0 : Fin 1))) (Fin.succ (Fin.succ (0 : Fin 1))) = -1 := by
  dsimp only
  constructor
  · apply Complex.ext <;>
      norm_num [tangentGenerator, pairBlock, Matrix.trace, Matrix.diag,
        Fin.sum_univ_succ, Matrix.cons_val_two]
  · apply Complex.ext <;>
      norm_num [tangentGenerator, pairBlock, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Fin.sum_univ_succ, Matrix.cons_val_two]

#print axioms displacement_commutator
#print axioms stabilizer_tangent_action
#print axioms double_commutator_tangent
#print axioms pairBlock_mulVec
#print axioms tangent_trace
#print axioms balanced_generator_eq_pairBlock
#print axioms pairBlock_image_mem
#print axioms pair_span_eq_top
#print axioms dimension_le_two
#print axioms dimension_two
#print axioms dimension_two_of_euler_determinant
#print axioms balanced_ch2_is_single_commutator
#print axioms dimension_two_of_actual_return
#print axioms dimension_two_of_existing_scalar_return
