import Drk.Papers.NoFreeParameters.EvaluationIsotropyParity

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL EvaluationIsotropyParity QuaternionicEvaluationPair
open Filter Topology
open scoped RealInnerProductSpace

private instance : Module ℝ (Carrier →L[ℝ] Quaternion ℝ) := ContinuousLinearMap.module
private instance : Module ℝ (Quaternion ℝ →L[ℝ] Carrier) := ContinuousLinearMap.module
private instance : IsBoundedSMul ℝ (Carrier →L[ℝ] Quaternion ℝ) :=
  IsBoundedSMul.of_norm_smul_le (fun (a : ℝ) (T : Carrier →L[ℝ] Quaternion ℝ) =>
    ContinuousLinearMap.opNorm_smul_le a T)

private def reflectLinear : Carrier →ₗ[ℝ] Carrier :=
  QuaternionicCompactIsotropy.isotropy (-1) 1
private def reflect : Carrier →L[ℝ] Carrier :=
  ⟨reflectLinear, reflectLinear.continuous_of_finiteDimensional⟩
private theorem reflect_apply (v : Carrier) :
    reflect v = WithLp.toLp 2 ![-v 0, v 1] := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [reflect, reflectLinear, QuaternionicCompactIsotropy.isotropy]
private theorem reflect_adjoint : reflect.adjoint = reflect := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro v w
  simp [reflect_apply, PiLp.inner_apply, Fin.sum_univ_two]
private theorem reflect_unitary : reflect.comp reflect.adjoint = 1 := by
  rw [reflect_adjoint]
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [ContinuousLinearMap.comp_apply, reflect_apply]
private def firstJet (q : Quaternion ℝ) : Carrier →L[ℝ] Quaternion ℝ :=
  evaluation q - evaluation 0
private theorem jet_apply (q : Quaternion ℝ) (v : Carrier) :
    firstJet q v = q * v 1 := by
  change (v 0 + q * v 1) - (v 0 + 0 * v 1) = _
  simp
private def curve (q : Quaternion ℝ) (t : ℝ) := evaluation 0 + t • firstJet q
private theorem curve_eq (q : Quaternion ℝ) (t : ℝ) :
    curve q t = evaluation (t • q) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [curve, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    jet_apply]
  change (v 0 + 0 * v 1) + t • (q * v 1) = v 0 + (t • q) * v 1
  simp
private theorem curve_derivative (q : Quaternion ℝ) :
    HasDerivAt (curve q) (firstJet q) 0 := by
  change HasDerivAt (fun t : ℝ => evaluation 0 + t • firstJet q) (firstJet q) 0
  simpa only [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (firstJet q)).const_add
    (evaluation 0)
private theorem curve_covariance (q : Quaternion ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (curve q (-t)).comp reflect = (-1 : ℝ) • curve q t := by
  apply Filter.Eventually.of_forall
  intro t
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.comp_apply, curve_eq, ContinuousLinearMap.smul_apply,
    curve_eq]
  change evaluation ((-t) • q) (QuaternionicCompactIsotropy.isotropy (-1) 1 v) =
    (-1 : ℝ) • evaluation (t • q) v
  simpa using quaternionic_evaluation_parity (t • q) v

-- All four real quaternion value directions are kept in the actual curve.
example (q : Quaternion ℝ) : (firstJet q).comp (evaluation 0).adjoint = 0 := by
  have h := vertical_zero_of_evaluation_curve (curve q) (firstJet q) reflect
    reflect_unitary (-1) (by norm_num) (curve_derivative q) (curve_covariance q)
  simpa [curve] using h

-- Horizontal metric is the same raw derivative contraction, not a new metric.
example (q : Quaternion ℝ) :
    EvaluationHorizontalJet.metric (evaluation 0) (firstJet q) =
      (firstJet q).comp (firstJet q).adjoint := by
  apply metric_eq_of_vertical_zero
  have h := vertical_zero_of_evaluation_curve (curve q) (firstJet q) reflect
    reflect_unitary (-1) (by norm_num) (curve_derivative q) (curve_covariance q)
  simpa [curve] using h

-- Taking the adjoint removes the reverse contraction as well.
example (q : Quaternion ℝ) :
    (evaluation 0).comp (firstJet q).adjoint = 0 := by
  have h := vertical_zero_of_evaluation_curve (curve q) (firstJet q) reflect
    reflect_unitary (-1) (by norm_num) (curve_derivative q) (curve_covariance q)
  simpa [curve] using congrArg ContinuousLinearMap.adjoint h

-- Static normalization alone does not force a zero vertical contraction.
example :
    (1 : ℝ →L[ℝ] ℝ).comp (1 : ℝ →L[ℝ] ℝ).adjoint = 1 ∧
      (1 : ℝ →L[ℝ] ℝ).comp (1 : ℝ →L[ℝ] ℝ).adjoint ≠ 0 := by
  constructor
  · simp [ContinuousLinearMap.one_def]
  · intro h
    have hv := congrArg (fun A : ℝ →L[ℝ] ℝ => A 1) h
    simp [ContinuousLinearMap.one_def] at hv

-- A moving frame can add a vertical term even to a zero horizontal response.
example (E : Quaternion ℝ →L[ℝ] Quaternion ℝ) (hE : E.comp E.adjoint = 1)
    (C : Quaternion ℝ →L[ℝ] Quaternion ℝ) :
    EvaluationHorizontalJet.horizontalJet E (C.comp E) = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  have h := congrArg (fun T : Quaternion ℝ →L[ℝ] Quaternion ℝ => T (E v)) hE
  simpa [EvaluationHorizontalJet.horizontalJet, EvaluationHorizontalJet.complement,
    ContinuousLinearMap.comp_apply, map_sub] using congrArg C (sub_eq_zero.mpr h.symm)

#print axioms vertical_zero_of_parity
#print axioms derivative_parity
#print axioms vertical_zero_of_evaluation_curve
#print axioms horizontal_eq_of_vertical_zero
#print axioms metric_eq_of_vertical_zero
#print axioms quaternionic_evaluation_parity
