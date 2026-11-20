import Drk.Papers.NoFreeParameters.QuaternionicScalarCentralizer

open Drk.FPL QuaternionicGeneratorContraction QuaternionicScalarCentralizer

example (a : Quaternion ℝ) :
    a ∈ Algebra.adjoin ℝ {iUnit} ↔ a.imJ = 0 ∧ a.imK = 0 := by
  rw [mem_adjoin_i_iff, commute_i_iff]

example : jUnit ∉ Algebra.adjoin ℝ {iUnit} := j_not_mem_adjoin_i

example : ¬ ∃ T ∈ Algebra.adjoin ℝ {right iUnit}, T (1 : Quaternion ℝ) = jUnit :=
  generated_orbit_misses_j

-- All quaternionic left scalars commute with this endomorphism; its primitive
-- contraction is nonzero. Neither fact puts it in the scalar action algebra.
example (a : Quaternion ℝ) :
    Commute (left a) (right iUnit) ∧ right iUnit ≠ left a ∧
    contraction (right iUnit) ≠ 0 :=
  ⟨left_right_commute a iUnit, right_i_ne_left a, right_i_primitive_nonzero⟩

#print axioms commute_i_iff
#print axioms scalar_decomposition
#print axioms mem_adjoin_i_iff
#print axioms centralizer_i_eq_adjoin
#print axioms j_not_mem_adjoin_i
#print axioms left_right_commute
#print axioms right_i_ne_left
#print axioms right_i_primitive_nonzero
#print axioms generated_orbit_misses_j
#print axioms commuting_operator_conditions
