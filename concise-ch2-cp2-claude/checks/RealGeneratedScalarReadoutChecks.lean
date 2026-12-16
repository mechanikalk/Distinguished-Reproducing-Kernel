import Drk.Papers.NoFreeParameters.RealGeneratedScalarReadout

noncomputable section
open Drk.FPL RealGeneratedScalarReadout

-- A real actual-curve response gives its scalar derivative without any Q.
example : HasDerivAt
    (fun t : ℝ => responseReadout (3 : ℝ) ((5 + 3 * t) - 5)) 9 0 := by
  have hc : HasDerivAt (fun t : ℝ => 5 + 3 * t) 3 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 3).const_add 5
  have h := response_curve_derivative hc
  norm_num at h ⊢
  exact h

-- Both transported vectors may reverse while the scalar pairing is unchanged.
example : responseReadout (-3 : ℝ) (-4) = responseReadout (3 : ℝ) 4 :=
  response_readout_transport (LinearIsometryEquiv.neg ℝ) 3 4

-- Metric symmetry alone does not fix the scalar attached to the old response.
example : ¬ ∀ w : ℝ, responseReadout (3 : ℝ) (-w) = responseReadout (3 : ℝ) w := by
  intro h
  have hv := (response_readout_invariant_iff
    (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ) (3 : ℝ)).mp h
  norm_num at hv

private def twice : ℝ →L[ℝ] ℝ := 2 • ContinuousLinearMap.id ℝ ℝ

private theorem twice_square : twice * twice = (4 : ℝ) • 1 := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [twice, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.one_apply, smul_eq_mul]
  ring

-- The real quadratic itself supplies nonvanishing at the nonzero anchor.
example : twice (1 : ℝ) ≠ 0 :=
  generator_response_nonzero twice twice_square (by norm_num) (by norm_num)

-- No negative quadratic, complex action, or metric-flow premise is hidden here.
example : HasDerivAt (fun t : ℝ => readout twice 1 (1 + t • twice 1)) 4 0 := by
  convert readout_affine_derivative twice (1 : ℝ) using 1
  norm_num [twice]

-- The same real exponential, not a separately selected curve, is differentiated.
example : HasDerivAt
    (fun t : ℝ => readout twice 1 ((NormedSpace.exp (t • twice)) 1 - 1)) 4 0 := by
  have h := (readout_flow_witness twice twice_square (by norm_num)
    (u := (1 : ℝ)) (by norm_num)).2.1
  convert h using 1
  norm_num [twice]

-- Generator covariance still transports the anchor as part of the same input.
example : readout twice (-1) (-4) = readout twice 1 4 := by
  apply readout_transport (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ) twice twice
  intro w
  simp [twice]

-- A zero quadratic coefficient cannot supply the missing nonzero response.
example : (0 : ℝ →L[ℝ] ℝ) * 0 = (0 : ℝ) • 1 ∧
    readout (0 : ℝ →L[ℝ] ℝ) 1 = 0 := by
  simp [readout, responseReadout]

#print axioms response_readout_apply
#print axioms response_readout_self
#print axioms response_readout_nonzero
#print axioms response_curve_derivative
#print axioms response_curve_witness
#print axioms response_readout_at_anchor_zero
#print axioms response_readout_transport
#print axioms response_readout_invariant_iff
#print axioms response_normal
#print axioms response_absorber
#print axioms generator_response_nonzero
#print axioms readout_nonzero
#print axioms readout_affine_derivative
#print axioms readout_affine_witness
#print axioms readout_transport
#print axioms readout_invariant_of_fixed_generated_input
#print axioms readout_invariant_iff
#print axioms generator_flow_derivative
#print axioms readout_flow_witness
