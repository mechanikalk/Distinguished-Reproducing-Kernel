import Concise.CompactCubicCore
import Drk.Papers.NoFreeParameters.CompactCubicSections

/-!
# From the core cubic certificate to the actual compact kernel

The natural coefficients below are computed by the Init-only distributive
multiplication certificate. These theorems identify its ordered exponents and
coefficients with the existing complex model and recover the actual kernel
expansion. This bridge uses the complex Mathlib foundation; the finite core
certificate does not import it. Neither layer claims a foundation-free theory
of complex geometry.
-/

noncomputable section
namespace Concise.CubicBridge

open Drk.FPL Drk.FPL.KernelJetCarrier

theorem first_degree (i : Fin 10) : CompactCubicSections.firstDegree i = (CompactCubicCore.exponent i).1 := by
  fin_cases i <;> rfl

theorem second_degree (i : Fin 10) : CompactCubicSections.secondDegree i = (CompactCubicCore.exponent i).2 := by
  fin_cases i <;> rfl

/-- The existing weights are the multiplicities of actual distributed products. -/
theorem model_weights (i : Fin 10) : CompactCubicSections.weights i = (CompactCubicCore.coefficient i : ℂ) := by
  rw [CompactCubicCore.coefficient_table]
  fin_cases i <;> norm_num [CompactCubicSections.weights, CompactCubicCore.table]

def monomial (i : Fin 10) (z : CompactCubicSections.Vec) : ℂ :=
  z 0 ^ (CompactCubicCore.exponent i).1 * z 1 ^ (CompactCubicCore.exponent i).2

theorem model_monomial (i : Fin 10) (z : CompactCubicSections.Vec) :
    CompactCubicSections.monomial i z = monomial i z := by
  rw [CompactCubicSections.monomial, first_degree, second_degree]
  rfl

/-- Coefficients of the implemented compact kernel, sourced from the checked
finite multiplication rather than a separately chosen coefficient vector. -/
def kernelCoefficients (w : CompactCubicSections.Vec) (i : Fin 10) : ℂ :=
  (CompactCubicCore.coefficient i : ℂ) * star (monomial i w)

theorem model_kernelCoefficients (w : CompactCubicSections.Vec) (i : Fin 10) :
    CompactCubicSections.kernelCoefficients w i = kernelCoefficients w i := by
  simp only [CompactCubicSections.kernelCoefficients, kernelCoefficients, model_weights, model_monomial]

/-- Exact correspondence to the maintained CP² affine cubic kernel. -/
theorem actual_kernel_expansion (z w : CompactCubicSections.Vec) :
    kernel true 3 z w =
      ∑ i : Fin 10, (CompactCubicCore.coefficient i : ℂ) * star (monomial i w) * monomial i z := by
  have h := congrFun (CompactCubicSections.kernelSection_eq_synthesis w) z
  simpa only [kernelSection, CompactCubicSections.synthesis_apply, CompactCubicSections.kernelCoefficients,
    model_weights, model_monomial] using h

/-- The existing coefficients can be read directly as counts in the 27-term
product at the existing model's own exponent pair. -/
theorem coefficient_source (i : Fin 10) :
    CompactCubicSections.weights i =
      (CompactCubicCore.multiplicity
        (CompactCubicSections.firstDegree i, CompactCubicSections.secondDegree i) CompactCubicCore.expanded : ℂ) := by
  rw [model_weights, first_degree, second_degree]
  rfl

end Concise.CubicBridge
