import Drk.Papers.NoFreeParameters.EvaluationHorizontalJet
import Drk.Papers.NoFreeParameters.QuaternionicEvaluationPair
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The moving evaluation below has all four real quaternionic value
coordinates and the original two-coefficient real Hilbert metric. It is
only a normalized evaluation diagnostic, not a full DRK candidate. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL EvaluationHorizontalJet QuaternionicEvaluationPair Quaternion
open Filter Topology

private instance : Module ℝ (Carrier →L[ℝ] ℍ) := ContinuousLinearMap.module
private instance : IsBoundedSMul ℝ (Carrier →L[ℝ] ℍ) :=
  IsBoundedSMul.of_norm_smul_le (fun (a : ℝ) (T : Carrier →L[ℝ] ℍ) =>
    ContinuousLinearMap.opNorm_smul_le a T)

private def second : Carrier →L[ℝ] ℍ := evaluation 1 - evaluation 0

private theorem origin_apply (v : Carrier) : evaluation 0 v = v 0 := by
  change v 0 + 0 * v 1 = v 0
  simp

private theorem second_apply (v : Carrier) : second v = v 1 := by
  change (v 0 + 1 * v 1) - (v 0 + 0 * v 1) = v 1
  simp

private theorem origin_adjoint (c : ℍ) :
    (evaluation 0).adjoint c = WithLp.toLp 2 ![c, 0] := by
  rw [evaluation_adjoint]
  change WithLp.toLp 2 ![c, star (0 : ℍ) * c] = _
  simp

private theorem second_adjoint (c : ℍ) : second.adjoint c = WithLp.toLp 2 ![0, c] := by
  simp only [second, map_sub, ContinuousLinearMap.sub_apply, evaluation_adjoint]
  change WithLp.toLp 2 ![c, star (1 : ℍ) * c] - WithLp.toLp 2 ![c, star (0 : ℍ) * c] = _
  apply PiLp.ext
  intro i
  fin_cases i <;> simp

private def movingEvaluation (t : ℝ) : Carrier →L[ℝ] ℍ :=
  Real.cos t • evaluation 0 + Real.sin t • second

private theorem moving_apply (t : ℝ) (v : Carrier) :
    movingEvaluation t v = Real.cos t • v 0 + Real.sin t • v 1 := by
  simp [movingEvaluation, origin_apply, second_apply]

private theorem moving_adjoint (t : ℝ) (c : ℍ) :
    (movingEvaluation t).adjoint c =
      WithLp.toLp 2 ![Real.cos t • c, Real.sin t • c] := by
  simp only [movingEvaluation, map_add, map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, origin_adjoint, second_adjoint]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp

private theorem moving_normalized (t : ℝ) :
    (movingEvaluation t).comp (movingEvaluation t).adjoint = 1 := by
  apply ContinuousLinearMap.ext
  intro c
  rw [ContinuousLinearMap.comp_apply, moving_adjoint, moving_apply]
  change Real.cos t • (Real.cos t • c) + Real.sin t • (Real.sin t • c) = c
  rw [smul_smul, smul_smul, ← add_smul]
  have h : Real.cos t * Real.cos t + Real.sin t * Real.sin t = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq t]
  rw [h, one_smul]

private theorem moving_zero : movingEvaluation 0 = evaluation 0 := by
  apply ContinuousLinearMap.ext
  intro v
  simp [moving_apply, origin_apply]

private theorem moving_derivative : HasDerivAt movingEvaluation second 0 := by
  simpa [movingEvaluation] using
    ((Real.hasDerivAt_cos 0).smul_const (evaluation 0)).add
      ((Real.hasDerivAt_sin 0).smul_const second)

private theorem origin_normalized : (evaluation 0).comp (evaluation 0).adjoint = 1 := by
  simpa only [moving_zero] using moving_normalized 0

private theorem horizontal_second : horizontalJet (evaluation 0) second = second := by
  apply ContinuousLinearMap.ext
  intro v
  simp [horizontalJet, complement, origin_adjoint, origin_apply, second_apply]

private theorem metric_second : metric (evaluation 0) second = 1 := by
  unfold metric
  rw [horizontal_second]
  apply ContinuousLinearMap.ext
  intro c
  simp [second_adjoint, second_apply]

-- A genuinely moving, differentiable normalized evaluation, calculated
-- on the same quaternionic coefficient carrier rather than prescribed as
-- a scalar Gram model.
example : HasDerivAt movingEvaluation second 0 ∧
    ∀ t, (movingEvaluation t).comp (movingEvaluation t).adjoint = 1 :=
  ⟨moving_derivative, moving_normalized⟩

-- Every value direction survives the horizontal response. In particular
-- no complex line was selected inside the quaternionic value fiber.
example (c : ℍ) : inner ℝ c (metric (evaluation 0) second c) = ‖c‖ ^ 2 := by
  rw [metric_second]
  exact real_inner_self_eq_norm_sq c

-- The actual differentiated projector has precisely the calculated first
-- response energy on each adjoint-inserted value.
example (c : ℍ) :
    ‖(second.adjoint.comp (evaluation 0) + (evaluation 0).adjoint.comp second)
      ((evaluation 0).adjoint c)‖ ^ 2 = ‖c‖ ^ 2 := by
  have h := projector_response_energy movingEvaluation second moving_derivative
    (Filter.Eventually.of_forall moving_normalized) c
  simpa only [moving_zero, metric_second, ContinuousLinearMap.one_apply,
    real_inner_self_eq_norm_sq] using h

-- An arbitrary real-linear vertical jet C E disappears; C is not confined
-- to quaternion multiplication or to a selected scalar category.
example (C : ℍ →L[ℝ] ℍ) :
    metric (evaluation 0) (second + C.comp (evaluation 0)) = 1 := by
  have h := metric_moving_frame (evaluation 0) second origin_normalized
    (LinearIsometryEquiv.refl ℝ ℍ) C
  simpa [metric_second, ContinuousLinearMap.one_def] using h

-- A nontrivial orthogonal value frame acts on all four real coordinates;
-- it changes the operator by conjugation while retaining this response.
example (C : ℍ →L[ℝ] ℍ) :
    metric ((rootValue : ℍ →L[ℝ] ℍ).comp (evaluation 0))
      ((rootValue : ℍ →L[ℝ] ℍ).comp second + C.comp (evaluation 0)) = 1 := by
  rw [metric_moving_frame _ _ origin_normalized, metric_second]
  apply ContinuousLinearMap.ext
  intro c
  simp [ContinuousLinearMap.one_def]

-- Full value-space rotation with E=I has no horizontal component at all;
-- a nonzero ambient derivative is not automatically base-metric motion.
example {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (J : V →L[ℝ] V) : metric 1 J = 0 := by
  simp [metric, horizontalJet, complement, ContinuousLinearMap.one_def]

#print axioms horizontal_insertion_zero
#print axioms metric_formula
#print axioms metric_energy
#print axioms normalized_derivative
#print axioms projector_derivative
#print axioms projector_response_energy
#print axioms complement_value_frame
#print axioms horizontal_moving_frame
#print axioms metric_moving_frame
