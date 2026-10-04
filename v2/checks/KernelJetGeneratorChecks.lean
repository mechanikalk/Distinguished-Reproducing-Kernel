import Drk.Papers.NoFreeParameters.KernelJetGenerator

set_option backward.isDefEq.respectTransparency false

open Drk.FPL Drk.FPL.KernelJetCarrier Drk.FPL.KernelJetGenerator

-- The existing balanced CH2 generator really does obey the quadratic on
-- the calculated first responses; this is a positive realization of the test.
example (v : Fin 2 → ℂ) :
    generator CH2BalancedReturn.balancedGenerator
      (generator CH2BalancedReturn.balancedGenerator (jet 3 v)) =
      (-1 : ℝ) • jet 3 v := by
  rw [generator_intertwines_jet, generator_intertwines_jet,
    Matrix.mulVec_mulVec, CH2BalancedReturn.balanced_square,
    Matrix.neg_mulVec, Matrix.one_mulVec]
  change jetMap 3 (-v) = (-1 : ℝ) • jetMap 3 v
  simp only [map_neg, neg_one_smul]

-- Both canonical kernels have the same calculated infinitesimal carrier.
example (q : Matrix (Fin 3) (Fin 3) ℂ) (v z : Fin 3 → ℂ) :
    HasDerivAt (fun t : ℝ => sectionFlow q t (jet 4 v) z)
      (jet 4 (q.mulVec v) z) 0 := jet_flow_derivative 4 q v z

-- The off-diagonal bracket needs no supplied skewness hypothesis.
example (u v z w : Fin 3 → ℂ) (t : ℝ) :
    kernel false 4 ((flow (CommutatorSelection.tangentGenerator u v) t).mulVec z)
      ((flow (CommutatorSelection.tangentGenerator u v) t).mulVec w) =
      kernel false 4 z w := commutator_flow_preserves_kernel false 4 u v z w t

-- Higher dimension is excluded only when the SAME commutator return has
-- the full scalar quadratic on all first jets; unitary transport alone survives.
example (u v : Fin 3 → ℂ) :
    ¬ (∀ x, generator (CommutatorSelection.tangentGenerator u v)
      (generator (CommutatorSelection.tangentGenerator u v) (jet 4 x)) =
        (-1 : ℝ) • jet 4 x) := by
  intro h
  have hd := dimension_two_of_jet_quadratic (m := 1) u v (-1) (by norm_num) h
  omega

example (u v : Fin 4 → ℂ) (c : ℝ) (hc : c ≠ 0) :
    ¬ (∀ x, generator (CommutatorSelection.tangentGenerator u v)
      (generator (CommutatorSelection.tangentGenerator u v) (jet 5 x)) =
        c • jet 5 x) := by
  intro h
  have hd := dimension_two_of_jet_quadratic (m := 2) u v c hc h
  omega

-- The actual origin section witnesses the full-section scope distinction.
example (q : Matrix (Fin 2) (Fin 2) ℂ) :
    generator q (generator q (kernelSection false 3 0)) ≠
      (-1 : ℝ) • kernelSection false 3 0 :=
  origin_section_not_nonzero_quadratic false 3 q (-1) (by norm_num)

#print axioms flow_derivative
#print axioms flow_unitary
#print axioms flow_preserves_kernel
#print axioms tangentGenerator_skew
#print axioms commutator_flow_preserves_kernel
#print axioms jet_flow_derivative
#print axioms generator_intertwines_jet
#print axioms weighted_jet_flow_derivative
#print axioms determinant_character_derivative
#print axioms determinant_character_ne_zero
#print axioms determinant_weighted_jet_derivative
#print axioms relative_determinant_jet_derivative
#print axioms matrix_quadratic_of_jet_quadratic
#print axioms dimension_two_of_jet_quadratic
#print axioms generator_constant
#print axioms origin_section_not_nonzero_quadratic
