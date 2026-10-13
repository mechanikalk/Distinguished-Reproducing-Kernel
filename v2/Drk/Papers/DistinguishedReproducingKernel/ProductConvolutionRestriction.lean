import Drk.Papers.DistinguishedReproducingKernel.CarriedKernelConvolution
import Drk.Papers.DistinguishedReproducingKernel.ProductKernelRestriction
import Mathlib.Analysis.Complex.Basic

/-!
Convolution reproduction restricts to a factor when the spectator kernel has
constant normalized rows and columns at the selected vacuum. Both external
probes lie in the factor slice, but every sampling label remains in the full
product and the original sampling measure is retained. Neither a product
measure nor a support restriction, Fubini theorem, or normalization of a
marginal measure is needed.

The actual carried-convolution transition supplies integrability and exact
return together. Thus a contradictory subset of the factor's convolution
requirements already excludes the composite transition or branch. These
lemmas do not assert factorwise trace or determinant return from global
volume preservation.
-/

noncomputable section
namespace Drk.DRK.ProductConvolutionRestriction

open MeasureTheory CarriedKernelConvolution ProductKernelRestriction

variable {X Y Ω State : Type*} [MeasurableSpace Ω]
    (K : X → X → ℂ) (L : Y → Y → ℂ) (b : Y)
    (hleft : ∀ y, L b y = 1) (hright : ∀ y, L y b = 1)
    (μ : Measure Ω) (label : Ω → X × Y)

include hleft hright

/-- Integrability of product-kernel evaluations supplies factor integrability
under the same measure, using the first coordinate of every sampling label. -/
-- Review role: BRIDGE | ProductConvolutionRestriction.integrable_restricts
theorem integrable_restricts
    (hi : IntegrableKernel μ label (fun a c => a * c) (productKernel K L)) :
    IntegrableKernel μ (fun a => (label a).1) (fun a c => a * c) K := by
  intro x y
  simpa only [productKernel, hleft, hright, mul_one] using hi (x, b) (y, b)

/-- The actual integrands agree on the vacuum slice; this identity does not
need an exchange of integrals or a separate analytic hypothesis. -/
-- Review role: BRIDGE | ProductConvolutionRestriction.convolution_on_slice
theorem convolution_on_slice (x y : X) :
    convolution μ label (fun a c => a * c) (productKernel K L) (x, b) (y, b) =
      convolution μ (fun a => (label a).1) (fun a c => a * c) K x y := by
  simp only [convolution, productKernel, hleft, hright, mul_one]

/-- Literal product-kernel reproduction restricts to literal factor
reproduction, without altering the kernel or measure normalization. -/
-- Review role: MAIN | ProductConvolutionRestriction.reproduction_restricts
theorem reproduction_restricts
    (hr : convolution μ label (fun a c => a * c) (productKernel K L) =
      productKernel K L) :
    convolution μ (fun a => (label a).1) (fun a c => a * c) K = K := by
  funext x y
  have h := congrFun (congrFun hr (x, b)) (y, b)
  rw [convolution_on_slice K L b hleft hright μ label x y] at h
  simpa only [productKernel, hleft, mul_one] using h

/-- One joint factor obstruction suffices; no claim is made that its
requirements must fail separately. -/
-- Review role: MAIN | ProductConvolutionRestriction.no_reproduction_of_factor_failure
theorem no_reproduction_of_factor_failure
    (hfail : ¬ (IntegrableKernel μ (fun a => (label a).1) (fun a c => a * c) K ∧
      convolution μ (fun a => (label a).1) (fun a c => a * c) K = K)) :
    ¬ (IntegrableKernel μ label (fun a c => a * c) (productKernel K L) ∧
      convolution μ label (fun a c => a * c) (productKernel K L) = productKernel K L) := by
  rintro ⟨hi, hr⟩
  exact hfail ⟨integrable_restricts K L b hleft hright μ label hi,
    reproduction_restricts K L b hleft hright μ label hr⟩

/-- Both factor requirements are obtained from the SAME admitted composite
transition, including its analytic domain guard. -/
-- Review role: MAIN | ProductConvolutionRestriction.factor_reproduction_of_transition
theorem factor_reproduction_of_transition
    (hK : productKernel K L ≠ 0)
    (kernelIn : State → (X × Y) → (X × Y) → ℂ)
    (extra : State → Prop) (next : State → State)
    (D : (proposal (productKernel K L) hK μ label (fun a c => a * c)
      kernelIn extra next).AdmittedDomain)
    {s t : State} (ht : D.Transition s t) :
    IntegrableKernel μ (fun a => (label a).1) (fun a c => a * c) K ∧
      convolution μ (fun a => (label a).1) (fun a c => a * c) K = K := by
  obtain ⟨hi, hr⟩ := reproduction_of_transition (productKernel K L) hK μ label
    (fun a c => a * c) kernelIn extra next D ht
  exact ⟨integrable_restricts K L b hleft hright μ label hi,
    reproduction_restricts K L b hleft hright μ label hr⟩

/-- A factor's convolution obstruction rules out the actual composite
reproductive branch even when the rest of its whole-state update is arbitrary. -/
-- Review role: MAIN | ProductConvolutionRestriction.no_branch_of_factor_failure
theorem no_branch_of_factor_failure
    (hK : productKernel K L ≠ 0)
    (kernelIn : State → (X × Y) → (X × Y) → ℂ)
    (extra : State → Prop) (next : State → State)
    (D : (proposal (productKernel K L) hK μ label (fun a c => a * c)
      kernelIn extra next).AdmittedDomain)
    (hfail : ¬ (IntegrableKernel μ (fun a => (label a).1) (fun a c => a * c) K ∧
      convolution μ (fun a => (label a).1) (fun a c => a * c) K = K)) :
    ¬ D.ReproductiveBranch := by
  intro B
  obtain ⟨s, hs⟩ := B.nonempty
  obtain ⟨t, ht⟩ := B.continues hs
  exact hfail (factor_reproduction_of_transition K L b hleft hright μ label
    hK kernelIn extra next D ht)

end Drk.DRK.ProductConvolutionRestriction
