import Drk.Papers.NoFreeParameters.EvaluationJetCommutator

noncomputable section
open Quaternion
open Drk.FPL Drk.FPL.EvaluationJetCommutator
open QuaternionicEvaluationPair QuaternionicCompactIsotropy QuaternionicGeneratorContraction

-- The jet comes from the same full quaternion-valued evaluation curve.
example (x : ℍ) : HasDerivAt (fun t : ℝ => evaluation (t • x))
    (quaternionicJet x) 0 := quaternionic_evaluation_derivative x

-- Unit horizontal response has the original full value metric.
example (v : ℍ) : quaternionicJet iUnit ((quaternionicJet iUnit).adjoint v) = v := by
  rw [quaternionic_mixed_jet]
  have hi : iUnit * star iUnit = 1 := by
    apply Quaternion.ext <;> norm_num [iUnit]
  rw [hi, one_mul]

-- A different mixed pair has a nonzero antisymmetric response on that SAME fiber.
example (v : ℍ) : quaternionicJet iUnit ((quaternionicJet 1).adjoint v) -
    quaternionicJet 1 ((quaternionicJet iUnit).adjoint v) = (2 : ℝ) • (iUnit * v) := by
  rw [quaternionic_mixed_jet, quaternionic_mixed_jet]
  have hi : star iUnit = -iUnit := by
    apply Quaternion.ext <;> norm_num [iUnit]
  simp [hi, two_smul]

-- Literal horizontal matrix convention matches the evaluated derivative.
example (x : ℍ) (c : Carrier) :
    evaluation 0 (WithLp.toLp 2 ((horizontal x).mulVec (WithLp.ofLp c))) =
      quaternionicJet (-star x) c := by
  change ((horizontal x).mulVec (WithLp.ofLp c)) 0 +
      0 * ((horizontal x).mulVec (WithLp.ofLp c)) 1 =
    (c 0 + (-star x) * c 1) - (c 0 + 0 * c 1)
  simp [horizontal, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

-- Same-evaluator compression, not a separate chosen value representation.
example (x y v : ℍ) :
    quaternionicJet (-star x) ((quaternionicJet (-star y)).adjoint v) -
      quaternionicJet (-star y) ((quaternionicJet (-star x)).adjoint v) =
    -evaluation 0 (WithLp.toLp 2 ((blockBracket x y).mulVec
      (WithLp.ofLp ((evaluation 0).adjoint v)))) :=
  quaternionic_bracket_compression x y v

-- There is no discarded connection term in this particular origin frame.
example (x : ℍ) : EvaluationHorizontalJet.horizontalJet (evaluation 0)
    (quaternionicJet x) = quaternionicJet x :=
  EvaluationIsotropyParity.horizontal_eq_of_vertical_zero _ _
    (quaternionic_vertical_zero x)

#print axioms Drk.FPL.EvaluationJetCommutator.mixed_commutator
#print axioms Drk.FPL.EvaluationJetCommutator.of_evaluated_derivatives
#print axioms Drk.FPL.EvaluationJetCommutator.horizontal_commutator
#print axioms Drk.FPL.EvaluationJetCommutator.quaternionic_evaluation_derivative
#print axioms Drk.FPL.EvaluationJetCommutator.quaternionic_mixed_jet
#print axioms Drk.FPL.EvaluationJetCommutator.quaternionic_bracket_compression
#print axioms Drk.FPL.EvaluationJetCommutator.quaternionic_vertical_zero
