-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.QuaternionicCompactIsotropy

/-! Real quaternionic calculations preserve both compact isotropy factors
and the order of the actual evaluation-label action. -/

noncomputable section
open Drk.FPL Drk.FPL.QuaternionicCompactIsotropy
open Quaternion QuaternionicGeneratorContraction QuaternionicEvaluationPair

example : horizontal 0 = 0 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [horizontal]

example (x : ℍ) : blockBracket x x = 0 := by simp [blockBracket]

-- A sum of the two explicitly calculated brackets is the second factor.
example : blockBracket jUnit kUnit + blockBracket 1 iUnit =
    !![0, 0; 0, (4 : ℝ) • iUnit] := separate_factors.2

-- Noncommuting units distinguish evaluation labels from point coordinates:
-- i*k*star(j)=-1, whereas j*k*star(i)=+1.
example (v : Carrier) : evaluation (-1) (isotropy iUnit jUnit v) =
    iUnit * evaluation kUnit v := by
  have hj : normSq jUnit = 1 := by norm_num [jUnit, Quaternion.normSq_def']
  have hlabel : iUnit * kUnit * star jUnit = -1 := by
    apply Quaternion.ext <;> norm_num [iUnit, jUnit, kUnit]
  simpa only [hlabel] using evaluation_transport iUnit jUnit kUnit hj v

-- The carrier metric is unchanged for both independently chosen unit factors.
example (v : Carrier) : ‖isotropy iUnit jUnit v‖ = ‖v‖ := by
  apply isotropy_norm
  · norm_num [iUnit, Quaternion.normSq_def']
  · norm_num [jUnit, Quaternion.normSq_def']

-- The quotient readout comes from the actual evaluation and ignores b at0.
example (b : ℍ) (v : Carrier) :
    originReadout (Submodule.Quotient.mk (isotropy 1 b v)) =
      originReadout (Submodule.Quotient.mk v) := by
  rw [origin_quotient_action, one_mul]

-- The same value operator is recovered by literal E₀ T E₀*, with no
-- separately supplied quotient representation or value action.
example (b v : ℍ) :
    evaluation 0 (isotropy iUnit b ((evaluation 0).adjoint v)) = iUnit * v :=
  origin_adjoint_compression iUnit b v

example : isotropy 1 iUnit (WithLp.toLp 2 (![0, 1] : Fin 2 → ℍ)) ≠
    WithLp.toLp 2 (![0, 1] : Fin 2 → ℍ) := second_factor_visible.1

-- Nonzero a is necessary for equivalence of origin zero fibers.
example :
    evaluation 0 (isotropy 0 1 (WithLp.toLp 2 (![1, 0] : Fin 2 → ℍ))) = 0 ∧
    evaluation 0 (WithLp.toLp 2 (![1, 0] : Fin 2 → ℍ)) ≠ 0 := by
  constructor
  · rw [origin_evaluation, zero_mul]
  · change (1 : ℍ) + 0 * 0 ≠ 0
    simp

#print axioms horizontal_skew
#print axioms bracket_formula
#print axioms bracket_one_i
#print axioms bracket_j_k
#print axioms separate_factors
#print axioms isotropy_matrix
#print axioms isotropy_norm
#print axioms evaluation_transport
#print axioms origin_evaluation
#print axioms origin_adjoint_compression
#print axioms origin_zero_fiber
#print axioms origin_quotient_action
#print axioms second_factor_visible
