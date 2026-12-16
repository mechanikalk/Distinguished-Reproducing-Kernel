import Drk.Papers.NoFreeParameters.QuaternionicEvaluationConvolution

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
open Quaternion MeasureTheory Drk.DRK
open Drk.FPL.QuaternionicEvaluationConvolution

#print axioms operatorKernel_apply
#print axioms operatorKernel_nonzero
#print axioms coefficient_reproduction
#print axioms no_operator_reproduction
#print axioms no_transition
#print axioms no_branch
#print axioms no_transition_of_recentring
#print axioms no_branch_of_recentring

-- The full actual evaluation contraction, not a scalar norm or real part.
example (p q v : ℍ) : operatorKernel p q v =
    Drk.FPL.QuaternionicWeightedCubicAudit.kernel p q * v :=
  operatorKernel_apply p q v

-- The same kernel remains a positive finite Gram kernel: the failure is
-- specifically its positive point-evaluation reproducing measure.
example {ι : Type*} [Fintype ι] (p v : ι → ℍ) :
    0 ≤ ∑ i, ∑ j, inner ℝ (v i) (operatorKernel (p i) (p j) (v j)) := by
  simp only [operatorKernel_apply]
  exact Drk.FPL.QuaternionicWeightedCubicEvaluation.finite_gram_nonnegative p v

-- Arbitrary evolving whole-state data, actual internal operator kernel and
-- actual transition: no separate kernel formula or analytic hypothesis.
example {Ω S : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (label : Ω → ℍ)
    (kernelIn : S → ℍ → ℍ → (ℍ →L[ℝ] ℍ)) (extra : S → Prop) (next : S → S)
    (D : (CarriedKernelConvolution.proposal operatorKernel operatorKernel_nonzero
      μ label (fun A B => A ∘L B) kernelIn extra next).AdmittedDomain) :
    ¬ D.ReproductiveBranch := no_branch μ label kernelIn extra next D

-- The ordered operator product retains the noncommutative k component.
example : (operatorKernel (⟨0,1,0,0⟩ : ℍ) 1 ∘L
    operatorKernel 1 (⟨0,0,1,0⟩ : ℍ)) 1 = (⟨4,4,-4,-4⟩ : ℍ) := by
  simp only [ContinuousLinearMap.comp_apply, operatorKernel_apply]
  ext <;> norm_num [Drk.FPL.QuaternionicWeightedCubicAudit.kernel, normSq_def']

-- Point sampling at zero is integrable but does not reproduce even a unit
-- imaginary diagonal: the actual integral gives 1 whereas K(i,i) gives 8.
example : CarriedKernelConvolution.convolution (Measure.dirac ())
    (fun _ : Unit => (0 : ℍ)) (fun A B : ℍ →L[ℝ] ℍ => A ∘L B)
    operatorKernel (⟨0,1,0,0⟩ : ℍ) (⟨0,1,0,0⟩ : ℍ) 1 = 1 := by
  simp [CarriedKernelConvolution.convolution, operatorKernel_apply,
    Drk.FPL.QuaternionicWeightedCubicAudit.kernel_zero_left,
    Drk.FPL.QuaternionicWeightedCubicAudit.kernel_zero_right]

example : operatorKernel (⟨0,1,0,0⟩ : ℍ) (⟨0,1,0,0⟩ : ℍ) 1 = ((8 : ℝ) : ℍ) := by
  rw [operatorKernel_apply, mul_one, Drk.FPL.QuaternionicWeightedCubicAudit.diagonal]
  norm_num [normSq_def']

-- A zero sampling measure returns the zero operator, not the origin identity.
example : CarriedKernelConvolution.convolution (0 : Measure Unit)
    (fun _ : Unit => (0 : ℍ)) (fun A B : ℍ →L[ℝ] ℍ => A ∘L B)
    operatorKernel 0 0 1 = 0 := by
  simp [CarriedKernelConvolution.convolution]

example : operatorKernel 0 0 1 = 1 := by
  simp [operatorKernel_apply, Drk.FPL.QuaternionicWeightedCubicAudit.kernel_zero_left]

-- The maintained K below is NOT fixed to the displayed norm-cubic formula.
-- The existing classifier consumes exactly its three geometric laws, and
-- the guarded transition supplies the same-kernel analytic hypotheses.
open Drk.FPL.QuaternionicCompactRecentring in
example {Ω S : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (label : Ω → ℍ)
    (K : ℍ → ℍ → ℍ) (hK : K ≠ 0)
    (hcontinuous : ∀ q, Continuous (K q)) (hzero : ∀ r, K 0 r = 1)
    (htransport : ∀ a q r, denominator a q ≠ 0 → denominator a r ≠ 0 →
      rho3 (denominator a q) * K (recentre a q) (recentre a r) *
        star (rho3 (denominator a r)) = radial a ^ 3 • K q r)
    (inputK : S → ℍ → ℍ → ℍ) (extra : S → Prop) (next : S → S)
    (D : (CarriedKernelConvolution.proposal K hK μ label (fun a b => a*b)
      inputK extra next).AdmittedDomain) : ¬ D.ReproductiveBranch :=
  no_branch_of_recentring μ label extra next K hcontinuous hzero htransport inputK D
