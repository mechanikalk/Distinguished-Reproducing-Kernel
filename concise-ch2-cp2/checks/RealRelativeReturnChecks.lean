import Drk.Papers.NoFreeParameters.RealRelativeReturn
import Drk.Papers.NoFreeParameters.SpecifiedPrimitiveResponse

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL RealRelativeReturn GlobalReturnSuccessor SpecifiedPrimitiveResponse
open Filter Topology
open scoped Matrix.Norms.Elementwise

private theorem realAxis_coe :
    (fun j : Fin 2 => ((![1, 0] : Fin 2 → ℝ) j : ℂ)) = ![1, 0] := by
  ext j
  fin_cases j <;> rfl

-- Both allowed real phase signs retain a nonzero finite quarter turn.
example : sharedReturn (1 : ℂ) ![1, 0] = quarter := by
  simpa only [realAxis_coe, Complex.ofReal_one, one_smul] using
    sharedReturn_real_formula 1 ![1, 0] (by norm_num [Fin.sum_univ_two])

example : sharedReturn (-1 : ℂ) ![1, 0] = -quarter := by
  simpa only [realAxis_coe, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] using
    sharedReturn_real_formula (-1) ![1, 0] (by norm_num [Fin.sum_univ_two])

example : quarter ≠ 0 := by
  intro h
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  norm_num [quarter] at he

-- The existing moving real input genuinely changes its anchor, but not its generator.
example (compact : Bool) (t : ℝ) :
    stateGenerator (rotatingState compact t) = quarter := by
  have h := stateGenerator_real_formula (rotatingState_admitted compact t).2
    (by simp [rotatingState]) (by intro j; fin_cases j <;> simp [rotatingState])
  simpa [rotatingState] using h

-- The comparison reads actual successor generators, at any base time.
example (compact : Bool) (t₀ : ℝ) :
    HasDerivAt (comparison (rotatingState compact) t₀) 0 t₀ := by
  apply comparison_hasDerivAt_zero
  · exact Filter.Eventually.of_forall (rotatingState_admitted compact)
  · exact Filter.Eventually.of_forall (by
      intro t
      constructor
      · simp [rotatingState]
      · intro j
        fin_cases j <;> simp [rotatingState])
  · simpa [rotatingState] using (continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℝ)) t₀)

#print axioms sharedReturn_real_formula
#print axioms stateGenerator_real_formula
#print axioms real_unit_eventually_constant
#print axioms generator_eventually_constant
#print axioms comparison_eventually_one
#print axioms comparison_hasDerivAt_zero
