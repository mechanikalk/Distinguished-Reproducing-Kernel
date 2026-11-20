import Drk.Papers.DistinguishedReproducingKernel.ProductConvolutionRestriction

noncomputable section
open MeasureTheory Drk.DRK.CarriedKernelConvolution
open Drk.DRK.ProductKernelRestriction Drk.DRK.ProductConvolutionRestriction

#print axioms integrable_restricts
#print axioms convolution_on_slice
#print axioms reproduction_restricts
#print axioms no_reproduction_of_factor_failure
#print axioms factor_reproduction_of_transition
#print axioms no_branch_of_factor_failure

-- The spectator can vary across the full sampling space. Only its external
-- vacuum is fixed; this check imposes no support or product-measure condition.
example {X Ω : Type*} [MeasurableSpace Ω] (K : X → X → ℂ)
    (μ : Measure Ω) (label : Ω → X × ℂ)
    (hi : IntegrableKernel μ label (fun a c => a * c)
      (productKernel K (fun z w => (1 + z * star w) ^ 2))) :
    IntegrableKernel μ (fun a => (label a).1) (fun a c => a * c) K := by
  exact integrable_restricts K (fun z w => (1 + z * star w) ^ 2) 0
    (by intro y; simp) (by intro y; simp) μ label hi

-- A literal polynomial spectator contributes no unwanted mass factor:
-- the identical original measure appears on both sides of the identity.
example {X Ω : Type*} [MeasurableSpace Ω] (K : X → X → ℂ)
    (μ : Measure Ω) (label : Ω → X × ℂ) (x y : X) :
    convolution μ label (fun a c => a * c)
      (productKernel K (fun z w => (1 + z * star w) ^ 2)) (x, 0) (y, 0) =
      convolution μ (fun a => (label a).1) (fun a c => a * c) K x y := by
  exact convolution_on_slice K (fun z w => (1 + z * star w) ^ 2) 0
    (by intro y; simp) (by intro y; simp) μ label x y

-- One actual transition supplies the full factor conjunction without
-- independently postulating either integrability or reproduction.
example {X Y Ω State : Type*} [MeasurableSpace Ω]
    (K : X → X → ℂ) (L : Y → Y → ℂ) (b : Y)
    (hl : ∀ y, L b y = 1) (hr : ∀ y, L y b = 1)
    (μ : Measure Ω) (label : Ω → X × Y) (hK : productKernel K L ≠ 0)
    (kernelIn : State → (X × Y) → (X × Y) → ℂ)
    (extra : State → Prop) (next : State → State)
    (D : (proposal (productKernel K L) hK μ label (fun a c => a * c)
      kernelIn extra next).AdmittedDomain)
    {s t : State} (ht : D.Transition s t) :
    IntegrableKernel μ (fun a => (label a).1) (fun a c => a * c) K ∧
      convolution μ (fun a => (label a).1) (fun a c => a * c) K = K :=
  factor_reproduction_of_transition K L b hl hr μ label hK kernelIn extra next D ht
