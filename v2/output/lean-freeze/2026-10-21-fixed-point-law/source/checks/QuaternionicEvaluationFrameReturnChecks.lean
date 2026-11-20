import Drk.Papers.NoFreeParameters.QuaternionicEvaluationFrameReturn
import Drk.Papers.NoFreeParameters.RealOperatorKernelTransport
import Drk.Papers.NoFreeParameters.QuaternionicRelativePrimitive

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
open Quaternion MeasureTheory Drk.DRK Drk.FPL
open QuaternionicEvaluationFrameReturn

#print axioms operatorKernel_apply
#print axioms evaluation_zero_iff
#print axioms operatorKernel_diagonal
#print axioms operatorKernel_nonzero
#print axioms no_operator_reproduction
#print axioms no_transition
#print axioms no_branch
#print axioms EvaluationNullspaceTransport.unique_value_frame
#print axioms no_branch_of_nullspaces

-- Every real value frame retains the same full evaluation radicals and
-- cubic diagonal, including frames that are not quaternion left multipliers.
example (A : ℍ → ℍ ≃ₗᵢ[ℝ] ℍ) (q : ℍ)
    (v : QuaternionicWeightedCubicEvaluation.Carrier) :
    evaluation A q v = 0 ↔ QuaternionicWeightedCubicEvaluation.evaluation q v = 0 :=
  evaluation_zero_iff A q v

example (A : ℍ → ℍ ≃ₗᵢ[ℝ] ℍ) (q v : ℍ) :
    operatorKernel A q q v = (1 + normSq q)^3 • v := operatorKernel_diagonal A q v

-- Reproduction is forbidden in those same frames; arbitrary extra whole
-- state content and its successor are retained.
example {Ω S : Type*} [MeasurableSpace Ω] (A : ℍ → ℍ ≃ₗᵢ[ℝ] ℍ)
    (μ : Measure Ω) (label : Ω → ℍ)
    (inputK : S → ℍ → ℍ → (ℍ →L[ℝ] ℍ)) (extra : S → Prop) (next : S → S)
    (D : (CarriedKernelConvolution.proposal (operatorKernel A) (operatorKernel_nonzero A)
      μ label (fun U V => U ∘L V) inputK extra next).AdmittedDomain) :
    ¬ D.ReproductiveBranch := no_branch A μ label inputK extra next D

-- Reflection is real orthogonal but not quaternion-linear. Its transformed
-- operators act on the RIGHT, which a quaternion-valued left gauge misses.
private def reflection : ℍ ≃ₗᵢ[ℝ] ℍ where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_add' := star_add
  map_smul' a v := by simp
  norm_map' v := Quaternion.norm_star v

private theorem reflection_apply (v : ℍ) : reflection v = star v := rfl
private theorem reflection_symm_apply (v : ℍ) : reflection.symm v = star v := rfl

example : operatorKernel (fun _ => reflection)
    (⟨0,1,0,0⟩ : ℍ) 1 (⟨0,0,1,0⟩ : ℍ) = (⟨0,0,2,2⟩ : ℍ) := by
  rw [operatorKernel_apply]
  ext <;> norm_num [reflection_apply, reflection_symm_apply, QuaternionicWeightedCubicAudit.kernel, normSq_def']

example : let k : ℍ := operatorKernel (fun _ => reflection) (⟨0,1,0,0⟩ : ℍ) 1 1
    @HMul.hMul ℍ ℍ ℍ inferInstance k (⟨0,0,1,0⟩ : ℍ) = (⟨0,0,2,-2⟩ : ℍ) := by
  dsimp only
  rw [operatorKernel_apply]
  ext <;> norm_num [reflection_apply, reflection_symm_apply, QuaternionicWeightedCubicAudit.kernel, normSq_def']

-- A continuous, norm-dependent quaternionic value frame changes the literal
-- origin row while leaving every evaluation nullspace and diagonal intact.
private def movingFrame (q : ℍ) : ℍ ≃ₗᵢ[ℝ] ℍ :=
  RealOperatorKernelTransport.leftValue
    (QuaternionicRelativePrimitive.circle (⟨0,1,0,0⟩ : ℍ) (Real.pi/2 * normSq q))
    (QuaternionicRelativePrimitive.circle_unit _ rfl (by norm_num [normSq_def']) _)

private theorem movingFrame_apply (q v : ℍ) : movingFrame q v =
    QuaternionicRelativePrimitive.circle (⟨0,1,0,0⟩ : ℍ) (Real.pi/2 * normSq q) * v := rfl
private theorem movingFrame_symm_apply (q v : ℍ) : (movingFrame q).symm v =
    star (QuaternionicRelativePrimitive.circle (⟨0,1,0,0⟩ : ℍ) (Real.pi/2 * normSq q)) * v := rfl

example (v : ℍ) : Continuous (fun q : ℍ => movingFrame q v) := by
  change Continuous (fun q : ℍ =>
    QuaternionicRelativePrimitive.circle (⟨0,1,0,0⟩ : ℍ) (Real.pi/2 * normSq q) * v)
  unfold QuaternionicRelativePrimitive.circle
  have ht : Continuous (fun q : ℍ => Real.pi/2 * normSq q) :=
    continuous_const.mul Quaternion.continuous_normSq
  exact (((Real.continuous_cos.comp ht).smul continuous_const).add
    ((Real.continuous_sin.comp ht).smul continuous_const)).mul
    continuous_const

example : operatorKernel movingFrame 0 1 1 = (⟨0,-1,0,0⟩ : ℍ) := by
  rw [operatorKernel_apply, QuaternionicWeightedCubicAudit.kernel_zero_left, one_mul]
  ext <;> norm_num [movingFrame_apply, movingFrame_symm_apply,
    QuaternionicRelativePrimitive.circle, normSq_def']

example : operatorKernel movingFrame 0 0 1 = 1 := by
  simp [operatorKernel_diagonal]

-- These SAME continuous value frames also change the literal rho3 law.
-- This is freedom in presenting evaluations, not a full-datum counterexample.
open QuaternionicCompactRecentring in
example : ¬ (∀ a p q : ℍ, denominator a p ≠ 0 → denominator a q ≠ 0 →
    rho3 (denominator a p) * (operatorKernel movingFrame (recentre a p) (recentre a q) 1) *
      star (rho3 (denominator a q)) = radial a ^ 3 • operatorKernel movingFrame p q 1) := by
  intro h
  have hh := h 1 1 0 (by
    norm_num [denominator, Quaternion.ext_iff, QuaternionAlgebra.re_ofNat])
    (by norm_num [denominator])
  have hi := congrArg (fun q : ℍ => q.imI) hh
  norm_num [operatorKernel_apply, movingFrame_apply, movingFrame_symm_apply,
    QuaternionicRelativePrimitive.circle, QuaternionicWeightedCubicAudit.kernel,
    recentre, denominator, rho3, radial, normSq_def', QuaternionAlgebra.re_ofNat,
    QuaternionAlgebra.imI_ofNat, QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat] at hi

-- The identity value frame recovers the original actual operator kernel.
example (p q v : ℍ) :
    operatorKernel (fun _ => LinearIsometryEquiv.refl ℝ ℍ) p q v =
      QuaternionicEvaluationConvolution.operatorKernel p q v := by
  rw [operatorKernel_apply, QuaternionicEvaluationConvolution.operatorKernel_apply]
  rfl

-- The equal-nullspace supplier derives a unique value frame even for
-- quaternionic conjugation, a real isometry that is not a left multiplier.
example : ∃! A : ℍ ≃ₗᵢ[ℝ] ℍ, ∀ v : ℍ, reflection v = A v := by
  simpa only [ContinuousLinearMap.id_apply, LinearIsometryEquiv.coe_coe] using
    EvaluationNullspaceTransport.unique_value_frame
      (ContinuousLinearMap.id ℝ ℍ) (reflection : ℍ →L[ℝ] ℍ) 1 (by norm_num)
      (by simp) (by
        rw [LinearIsometryEquiv.adjoint_eq_symm]
        apply ContinuousLinearMap.ext
        intro v
        change reflection (reflection.symm v) = (1 : ℝ) • v
        rw [LinearIsometryEquiv.apply_symm_apply, one_smul])
      (by intro v; simp)

-- No frame or coefficient-kernel formula is supplied for this evaluation.
-- The actual guarded proposal still carries its calculated E E* kernel.
example {Ω S : Type*} [MeasurableSpace Ω]
    (F : ℍ → QuaternionicWeightedCubicEvaluation.Carrier →L[ℝ] ℍ)
    (hdiag : ∀ q, (F q).comp (F q).adjoint =
      (1 + normSq q)^3 • ContinuousLinearMap.id ℝ ℍ)
    (hnull : ∀ q v, QuaternionicWeightedCubicEvaluation.evaluation q v = 0 ↔ F q v = 0)
    (hK : EvaluationKernelReproduction.kernel F ≠ 0)
    (μ : Measure Ω) (label : Ω → ℍ)
    (inputK : S → ℍ → ℍ → (ℍ →L[ℝ] ℍ)) (extra : S → Prop) (next : S → S)
    (D : (CarriedKernelConvolution.proposal (EvaluationKernelReproduction.kernel F) hK
      μ label (fun U V => U ∘L V) inputK extra next).AdmittedDomain) :
    ¬ D.ReproductiveBranch :=
  no_branch_of_nullspaces μ label inputK extra next F hdiag hnull D
