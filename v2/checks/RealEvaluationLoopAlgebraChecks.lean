import Drk.Papers.NoFreeParameters.RealEvaluationLoopAlgebra

/-! Tests of real evaluation-based kernel recovery. The quaternionic
degree-one calculation is a component diagnostic, not a DRK realization
or a claim about the canonical cubic kernel. -/

noncomputable section
open Drk.FPL RealEvaluationLoopAlgebra QuaternionicEvaluationPair Quaternion
open QuaternionicGeneratorContraction

-- Normalization is compatible with a one-dimensional REAL value space;
-- the general recovery theorem has not selected a complex value field.
example : basedLoop (fun _ : Unit => (1 : ℝ →L[ℝ] ℝ)) () () () = 1 := by
  rw [based_loop_eq_kernel _ () (fun _ => by simp [ContinuousLinearMap.one_def])]
  simp [kernel, ContinuousLinearMap.one_def]

-- Origin normalization of the quaternionic evaluator is derived on ALL
-- four real coefficient directions, not stipulated on a scalar slice.
example (q v : ℍ) : evaluation q ((evaluation 0).adjoint v) = v := by
  simpa using evaluation_contraction q 0 v

-- The i coefficient survives recovery as an operator on arbitrary v.
example (v : ℍ) :
    basedLoop evaluation 0 ((1 / 2 : ℝ) • iUnit) (⟨1 / 2, 0, 0, 0⟩ : ℍ) v =
      (1 + (1 / 4 : ℝ) • iUnit) * v := by
  rw [quaternionic_based_loop]
  congr 1
  apply Quaternion.ext <;> norm_num [iUnit]

-- These distinct loops have equal real part and norm at 1; neither scalar
-- readout records their already-calculated noncommutativity.
example :
    let a := basedLoop evaluation 0 ((1 / 2 : ℝ) • iUnit) (⟨1 / 2, 0, 0, 0⟩ : ℍ) 1
    let b := basedLoop evaluation 0 ((1 / 2 : ℝ) • jUnit) (⟨1 / 2, 0, 0, 0⟩ : ℍ) 1
    a.re = b.re ∧ Quaternion.normSq a = Quaternion.normSq b ∧
      Quaternion.normSq a = 17 / 16 := by
  dsimp only
  simp only [quaternionic_based_loop]
  norm_num [iUnit, jUnit, Quaternion.normSq_def']

-- Every right quaternionic multiplication commutes with every recovered
-- kernel loop. A single imaginary square -1 does not reduce this to ℂ.
example (q r a v : ℍ) :
    basedLoop evaluation 0 q r (v * a) = (basedLoop evaluation 0 q r v) * a := by
  simp only [quaternionic_based_loop, mul_assoc]

-- In this actual coefficient carrier, just evaluation at 0 and 1 already
-- establishes joint faithfulness; the abstract uniqueness premise is real.
example (v w : Carrier) (h0 : evaluation 0 v = evaluation 0 w)
    (h1 : evaluation 1 v = evaluation 1 w) : v = w := by
  change v 0 + 0 * v 1 = w 0 + 0 * w 1 at h0
  simp only [zero_mul, add_zero] at h0
  change v 0 + 1 * v 1 = w 0 + 1 * w 1 at h1
  simp only [one_mul, h0, add_right_inj] at h1
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1

#print axioms origin_reverse
#print axioms based_loop_eq_kernel
#print axioms commutant_insertion
#print axioms commutant_evaluation
#print axioms commutant_kernel
#print axioms commutant_determined
#print axioms quaternionic_based_loop
#print axioms quaternionic_loop_commutator
#print axioms quaternionic_loops_not_commuting
