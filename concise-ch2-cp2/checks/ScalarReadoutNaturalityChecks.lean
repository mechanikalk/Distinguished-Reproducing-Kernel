import Drk.Papers.NoFreeParameters.ScalarReadoutNaturality

open Drk.FPL ScalarReadoutNaturality BoundaryInvariantLine

-- Orientation reversal preserves the real line, without fixing its generator.
example : HasInvariantLine
    (fun _ : Unit => (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).toLinearEquiv) := by
  have h := line_of_specified_scalar_curve
    (fun s y : ℝ => y = s)
    (by intro s x y hx hy; exact hx.trans hy.symm)
    (fun _ : Unit => (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ))
    (fun _ x => -x) (fun _ y => -y)
    (by intro g s y hy; exact congrArg Neg.neg hy)
    (fun z => z) (fun z => z) (fun _ => rfl) (by intro g z; rfl)
    (fun y => y) (fun _ => -1) (fun _ => 0) (by intro g; norm_num)
    (by intro g y; simp)
    (ContinuousLinearMap.id ℝ ℝ) (hasFDerivAt_id (0 : ℝ))
    (fun t => t) 1 rfl (hasDerivAt_id (0 : ℝ)) 1 (by norm_num)
    (hasDerivAt_id (0 : ℝ))
  exact ⟨ScalarResponse.absorber (ContinuousLinearMap.id ℝ ℝ), h.1, h.2⟩

example {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V → ℝ) (r : V →L[ℝ] ℝ) (hr : HasFDerivAt f r 0)
    (γ : ℝ → V) (v : V) (hγ0 : γ 0 = 0) (hγ : HasDerivAt γ v 0)
    (c : ℝ) (hc : c ≠ 0) (hresponse : HasDerivAt (fun t => f (γ t)) c 0) :
    r ≠ 0 := derivative_nonzero_of_curve f r hr γ v hγ0 hγ c hc hresponse

-- The produced carrier differs from the chart carrier; it needs no inner product.
example : HasInvariantLine
    (fun _ : Unit => (ContinuousLinearEquiv.neg ℝ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)).toLinearEquiv) := by
  have h := output_line_of_specified_scalar_curve
    (fun s y : ℝ => y = s)
    (by intro s x y hx hy; exact hx.trans hy.symm)
    (fun _ : Unit => (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ))
    (fun _ : Unit => (ContinuousLinearEquiv.neg ℝ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)))
    (fun _ x => -x) (fun _ y => -y)
    (by intro g s y hy; exact congrArg Neg.neg hy)
    (fun z => z) (fun z => z) (fun _ => rfl) (by intro g z; rfl)
    (fun y => (y, (0 : ℝ))) (by intro g y; simp)
    (ContinuousLinearMap.fst ℝ ℝ ℝ) (fun _ => -1) (fun _ => 0)
    (by intro g; norm_num) (by intro g y; simp)
    (ContinuousLinearMap.inl ℝ ℝ ℝ)
    ((ContinuousLinearMap.inl ℝ ℝ ℝ).hasFDerivAt)
    (fun t => t) 1 rfl (hasDerivAt_id (0 : ℝ)) 1 (by norm_num)
    (hasDerivAt_id (0 : ℝ))
  exact ⟨outputLine (ContinuousLinearMap.inl ℝ ℝ ℝ)
    (ContinuousLinearMap.fst ℝ ℝ ℝ), h.1, h.2⟩

#print axioms output_derivative_transport
#print axioms output_normal_nonzero
#print axioms output_normal_is_derivative
#print axioms output_line_of_differential
#print axioms output_line_of_specified_scalar_curve
#print axioms specified_scalar_covariant
#print axioms chart_origin_fixed
#print axioms derivative_affine_transport
#print axioms derivative_nonzero_of_curve
#print axioms normal_affine_transport
#print axioms line_of_affine_scalar_differential
#print axioms line_of_specified_scalar_curve
