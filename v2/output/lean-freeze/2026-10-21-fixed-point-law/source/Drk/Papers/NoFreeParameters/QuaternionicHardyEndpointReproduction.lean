import Drk.Papers.NoFreeParameters.QuaternionicHardyEndpoint
import Mathlib.Analysis.Quaternion
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
Finite-section norm identities from the SAME quaternion-valued reproducing
products. The constant section and one kernel section suffice; their difference
is not replaced by a postulated first jet or a separately chosen Hilbert norm.

All integrability is derived from the products appearing in reproduction.
Taking real parts commutes with their Bochner integrals, but the factors are
never replaced by their real parts before multiplication. The later Hardy
endpoint limit and any identification of a DRK candidate with its literal
kernel are separate obligations.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicHardyEndpointReproduction

open Quaternion MeasureTheory

private def realPart : ℍ →L[ℝ] ℝ :=
  ⟨QuaternionAlgebra.reₗ (-1) 0 (-1), Quaternion.continuous_re⟩

private theorem realPart_integrable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℍ} (hf : Integrable f μ) :
    Integrable (fun x => (f x).re) μ := realPart.integrable_comp hf

private theorem integral_realPart {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℍ} (hf : Integrable f μ) :
    (∫ x, (f x).re ∂μ) = (∫ x, f x ∂μ).re := realPart.integral_comp_comm hf

/-- The norm of a genuine two-section difference is determined by its
quaternionic Gram entries. Only three reproduced products are used. -/
-- Review role: BRIDGE | QuaternionicHardyEndpointReproduction.two_section_norm_integral
theorem two_section_norm_integral
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (g : X → ℍ)
    (d : ℍ) (t : ℝ)
    (hI0 : Integrable (fun _ : X => (1 : ℍ)) μ)
    (hIg : Integrable g μ)
    (hIgg : Integrable (fun x => star (g x) * g x) μ)
    (hR0 : (∫ _ : X, (1 : ℍ) ∂μ) = 1)
    (hRg : (∫ x, g x ∂μ) = 1)
    (hRgg : (∫ x, star (g x) * g x ∂μ) = d) :
    Integrable (fun x => normSq (t⁻¹ • (g x - 1))) μ ∧
      (∫ x, normSq (t⁻¹ • (g x - 1)) ∂μ) = t⁻¹ ^ 2 * (d.re - 1) := by
  have hI0R : Integrable (fun _ : X => (1 : ℝ)) μ := by
    simpa using realPart_integrable hI0
  have hIgR := realPart_integrable hIg
  have hIggR := realPart_integrable hIgg
  have hR0R : (∫ _ : X, (1 : ℝ) ∂μ) = 1 := by
    simpa only [hR0, Quaternion.re_one] using integral_realPart hI0
  have hRgR : (∫ x, (g x).re ∂μ) = 1 := by
    simpa only [hRg, Quaternion.re_one] using integral_realPart hIg
  have hRggR : (∫ x, (star (g x) * g x).re ∂μ) = d.re := by
    simpa only [hRgg] using integral_realPart hIgg
  have hformula : (fun x => normSq (t⁻¹ • (g x - 1))) =
      (fun x => t⁻¹ ^ 2 * ((star (g x) * g x).re - 2 * (g x).re + 1)) := by
    funext x
    rw [Quaternion.normSq_smul]
    congr 1
    simp only [Quaternion.normSq_def', Quaternion.re_sub, Quaternion.imI_sub,
      Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_one, Quaternion.imI_one,
      Quaternion.imJ_one, Quaternion.imK_one, Quaternion.re_mul, Quaternion.re_star,
      Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
    ring
  constructor
  · rw [hformula]
    exact ((hIggR.sub (hIgR.const_mul 2)).add hI0R).const_mul _
  · have hadd := integral_add (hIggR.sub (hIgR.const_mul 2)) hI0R
    have hsub := integral_sub hIggR (hIgR.const_mul 2)
    simp only [Pi.sub_apply] at hadd hsub
    rw [hformula, integral_const_mul, hadd, hsub, integral_const_mul,
      hRggR, hRgR, hR0R]
    ring

open QuaternionicHardyEndpoint

/-- The two labels used by the actual finite expansion. -/
-- Review role: SUPPORT | QuaternionicHardyEndpointReproduction.probe
def probe (a : Fin 4) (t : ℝ) : Fin 2 → ℍ := ![0, marker a t]

/-- The normalized origin product derives finite scalar mass from the same
quaternion-valued integral, without a separate probability assumption. -/
-- Review role: BRIDGE | QuaternionicHardyEndpointReproduction.mass_of_origin
theorem mass_of_origin
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (label : X → ℍ)
    (hInt : Integrable (fun x => kernel 0 (label x) * kernel (label x) 0) μ)
    (hrep : (∫ x, kernel 0 (label x) * kernel (label x) 0 ∂μ) = kernel 0 0) :
    Integrable (fun _ : X => (1 : ℝ)) μ ∧ (∫ _ : X, (1 : ℝ) ∂μ) = 1 := by
  have hI : Integrable (fun _ : X => (1 : ℍ)) μ := by
    simpa only [kernel_zero_left, kernel_zero_right, one_mul] using hInt
  have hR : (∫ _ : X, (1 : ℍ) ∂μ) = 1 := by
    simpa only [kernel_zero_left, kernel_zero_right, one_mul] using hrep
  constructor
  · simpa only [Quaternion.re_one] using realPart_integrable hI
  · simpa only [hR, Quaternion.re_one] using integral_realPart hI

/-- The finite difference's norm is calculated from exact reproduction at
the origin and the same axis marker. Both integrability and the numerical
norm come from these quaternionic products; no spatial jet norm is assumed. -/
-- Review role: MAIN | QuaternionicHardyEndpointReproduction.section_difference_norm_integral
theorem section_difference_norm_integral
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (label : X → ℍ)
    (a : Fin 4) (t : ℝ) (ht0 : t ≠ 0) (ht : |t| < 1)
    (hInt : ∀ i j : Fin 2,
      Integrable (fun x => kernel (probe a t i) (label x) *
        kernel (label x) (probe a t j)) μ)
    (hrep : ∀ i j : Fin 2,
      (∫ x, kernel (probe a t i) (label x) * kernel (label x) (probe a t j) ∂μ) =
        kernel (probe a t i) (probe a t j)) :
    Integrable (fun x => normSq (sectionDifference a t (label x))) μ ∧
      (∫ x, normSq (sectionDifference a t (label x)) ∂μ) =
        (3 - 3 * t ^ 2 + t ^ 4) / (1 - t ^ 2) ^ 3 := by
  have hI0 : Integrable (fun _ : X => (1 : ℍ)) μ := by
    simpa [probe, kernel_zero_left, kernel_zero_right] using hInt 0 0
  have hIg : Integrable (fun x => kernel (label x) (marker a t)) μ := by
    simpa [probe, kernel_zero_left] using hInt 0 1
  have hIgg : Integrable (fun x => star (kernel (label x) (marker a t)) *
      kernel (label x) (marker a t)) μ := by
    simpa [probe, kernel_star] using hInt 1 1
  have hR0 : (∫ _ : X, (1 : ℍ) ∂μ) = 1 := by
    simpa [probe, kernel_zero_left, kernel_zero_right] using hrep 0 0
  have hRg : (∫ x, kernel (label x) (marker a t) ∂μ) = 1 := by
    simpa [probe, kernel_zero_left] using hrep 0 1
  have hRgg : (∫ x, star (kernel (label x) (marker a t)) *
      kernel (label x) (marker a t) ∂μ) = kernel (marker a t) (marker a t) := by
    simpa [probe, kernel_star] using hrep 1 1
  have h := two_section_norm_integral μ (fun x => kernel (label x) (marker a t))
    (kernel (marker a t) (marker a t)) t hI0 hIg hIgg hR0 hRg hRgg
  refine ⟨h.1, ?_⟩
  change (∫ x, normSq (t⁻¹ • (kernel (label x) (marker a t) - 1)) ∂μ) = _
  rw [h.2, axis_diagonal a t ht, Quaternion.re_coe]
  have hden : 1 - t ^ 2 ≠ 0 := by
    have habs := abs_lt.mp ht
    nlinarith
  field_simp [ht0, hden]
  ring

end Drk.FPL.QuaternionicHardyEndpointReproduction
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
