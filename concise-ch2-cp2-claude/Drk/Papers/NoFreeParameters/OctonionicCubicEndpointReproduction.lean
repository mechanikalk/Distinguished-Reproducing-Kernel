import Drk.Papers.NoFreeParameters.OctonionicCubicEndpoint
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
Finite-section norm identities from the SAME octonion-valued reproducing
products. The constant section and one kernel section suffice; their difference
is not replaced by a postulated first jet or a separately chosen Hilbert norm.

All integrability is derived from the products appearing in reproduction.
The first-coordinate projection commutes with their Bochner integrals, but
the factors remain full octonions and every binary product retains its
parenthesization. No associativity or complex scalar carrier is used. The later cubic
endpoint limit and any identification of a DRK candidate with its literal
kernel are separate obligations.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.OctonionicCubicEndpointReproduction

open MeasureTheory OctonionicBoundaryObstruction OctonionicCubicEndpoint

private def realPart : Horizontal →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ Vertical

private theorem realPart_integrable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → Horizontal} (hf : Integrable f μ) :
    Integrable (fun x => (f x).1) μ := realPart.integrable_comp hf

private theorem integral_realPart {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → Horizontal} (hf : Integrable f μ) :
    (∫ x, (f x).1 ∂μ) = (∫ x, f x ∂μ).1 := realPart.integral_comp_comm hf

/-- The norm of a genuine two-section difference is determined by its
octonionic Gram entries. Only three reproduced products are used. -/
-- Review role: BRIDGE | OctonionicCubicEndpointReproduction.two_section_norm_integral
theorem two_section_norm_integral
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (g : X → Horizontal)
    (d : Horizontal) (t : ℝ)
    (hI0 : Integrable (fun _ : X => OctonionicCubicEndpoint.one) μ)
    (hIg : Integrable g μ)
    (hIgg : Integrable (fun x => octMul (octConj (g x)) (g x)) μ)
    (hR0 : (∫ _ : X, OctonionicCubicEndpoint.one ∂μ) = OctonionicCubicEndpoint.one)
    (hRg : (∫ x, g x ∂μ) = OctonionicCubicEndpoint.one)
    (hRgg : (∫ x, octMul (octConj (g x)) (g x) ∂μ) = d) :
    Integrable (fun x => normSq (t⁻¹ • (g x - OctonionicCubicEndpoint.one))) μ ∧
      (∫ x, normSq (t⁻¹ • (g x - OctonionicCubicEndpoint.one)) ∂μ) = t⁻¹ ^ 2 * (d.1 - 1) := by
  have hI0R : Integrable (fun _ : X => (1 : ℝ)) μ := by
    simpa using realPart_integrable hI0
  have hIgR := realPart_integrable hIg
  have hIggR := realPart_integrable hIgg
  have hR0R : (∫ _ : X, (1 : ℝ) ∂μ) = 1 := by
    calc
      _ = (∫ _ : X, OctonionicCubicEndpoint.one ∂μ).1 := integral_realPart hI0
      _ = 1 := by rw [hR0]; rfl
  have hRgR : (∫ x, (g x).1 ∂μ) = 1 := by
    simpa only [hRg, OctonionicCubicEndpoint.one] using integral_realPart hIg
  have hRggR : (∫ x, (octMul (octConj (g x)) (g x)).1 ∂μ) = d.1 := by
    simpa only [hRgg] using integral_realPart hIgg
  have hformula : (fun x => normSq (t⁻¹ • (g x - OctonionicCubicEndpoint.one))) =
      (fun x => t⁻¹ ^ 2 * ((octMul (octConj (g x)) (g x)).1 - 2 * (g x).1 + 1)) := by
    funext x
    rw [normSq_smul, conj_mul_self]
    change t⁻¹ ^ 2 * normSq (g x - OctonionicCubicEndpoint.one) = t⁻¹ ^ 2 * (normSq (g x) - 2 * (g x).1 + 1)
    congr 1
    simp only [normSq, OctonionicCubicEndpoint.one, Prod.fst_sub, Prod.snd_sub, sub_zero]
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

open OctonionicCubicEndpoint

/-- The two labels used by the actual finite expansion. -/
-- Review role: SUPPORT | OctonionicCubicEndpointReproduction.probe
def probe (a : Fin 8) (t : ℝ) : Fin 2 → Horizontal := ![0, marker a t]

/-- The normalized origin product derives finite scalar mass from the same
octonion-valued integral, without a separate probability assumption. -/
-- Review role: BRIDGE | OctonionicCubicEndpointReproduction.mass_of_origin
theorem mass_of_origin
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (label : X → Horizontal)
    (hInt : Integrable (fun x => octMul (kernel 0 (label x)) (kernel (label x) 0)) μ)
    (hrep : (∫ x, octMul (kernel 0 (label x)) (kernel (label x) 0) ∂μ) = kernel 0 0) :
    Integrable (fun _ : X => (1 : ℝ)) μ ∧ (∫ _ : X, (1 : ℝ) ∂μ) = 1 := by
  have hI : Integrable (fun _ : X => OctonionicCubicEndpoint.one) μ := by
    simpa only [kernel_zero_left, kernel_zero_right, OctonionicCubicEndpoint.one_mul] using hInt
  have hR : (∫ _ : X, OctonionicCubicEndpoint.one ∂μ) = OctonionicCubicEndpoint.one := by
    simpa only [kernel_zero_left, kernel_zero_right, OctonionicCubicEndpoint.one_mul] using hrep
  constructor
  · simpa only [OctonionicCubicEndpoint.one] using realPart_integrable hI
  · calc
      _ = (∫ _ : X, OctonionicCubicEndpoint.one ∂μ).1 := integral_realPart hI
      _ = 1 := by rw [hR]; rfl

/-- The finite difference's norm is calculated from exact reproduction at
the origin and the same axis marker. Both integrability and the numerical
norm come from these octonionic products; no spatial jet norm is assumed. -/
-- Review role: MAIN | OctonionicCubicEndpointReproduction.section_difference_norm_integral
theorem section_difference_norm_integral
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (label : X → Horizontal)
    (a : Fin 8) (t : ℝ) (ht0 : t ≠ 0) (ht : |t| < 1)
    (hInt : ∀ i j : Fin 2,
      Integrable (fun x => octMul (kernel (probe a t i) (label x))
        (kernel (label x) (probe a t j))) μ)
    (hrep : ∀ i j : Fin 2,
      (∫ x, octMul (kernel (probe a t i) (label x)) (kernel (label x) (probe a t j)) ∂μ) =
        kernel (probe a t i) (probe a t j)) :
    Integrable (fun x => normSq (sectionDifference a t (label x))) μ ∧
      (∫ x, normSq (sectionDifference a t (label x)) ∂μ) =
        (3 - 3 * t ^ 2 + t ^ 4) / (1 - t ^ 2) ^ 3 := by
  have hI0 : Integrable (fun _ : X => OctonionicCubicEndpoint.one) μ := by
    simpa [probe, kernel_zero_left, kernel_zero_right, OctonionicCubicEndpoint.one_mul] using hInt 0 0
  have hIg : Integrable (fun x => kernel (label x) (marker a t)) μ := by
    simpa [probe, kernel_zero_left, OctonionicCubicEndpoint.one_mul] using hInt 0 1
  have hIgg : Integrable (fun x => octMul (octConj (kernel (label x) (marker a t)))
      (kernel (label x) (marker a t))) μ := by
    simpa [probe, kernel_conj] using hInt 1 1
  have hR0 : (∫ _ : X, OctonionicCubicEndpoint.one ∂μ) = OctonionicCubicEndpoint.one := by
    simpa [probe, kernel_zero_left, kernel_zero_right, OctonionicCubicEndpoint.one_mul] using hrep 0 0
  have hRg : (∫ x, kernel (label x) (marker a t) ∂μ) = OctonionicCubicEndpoint.one := by
    simpa [probe, kernel_zero_left, OctonionicCubicEndpoint.one_mul] using hrep 0 1
  have hRgg : (∫ x, octMul (octConj (kernel (label x) (marker a t)))
      (kernel (label x) (marker a t)) ∂μ) = kernel (marker a t) (marker a t) := by
    simpa [probe, kernel_conj] using hrep 1 1
  have h := two_section_norm_integral μ (fun x => kernel (label x) (marker a t))
    (kernel (marker a t) (marker a t)) t hI0 hIg hIgg hR0 hRg hRgg
  refine ⟨h.1, ?_⟩
  change (∫ x, normSq (t⁻¹ • (kernel (label x) (marker a t) - OctonionicCubicEndpoint.one)) ∂μ) = _
  rw [h.2, axis_diagonal a t ht]
  change t⁻¹ ^ 2 * (((1 - t ^ 2) ^ 3)⁻¹ - 1) = _
  have hden : 1 - t ^ 2 ≠ 0 := by
    have habs := abs_lt.mp ht
    nlinarith
  field_simp [ht0, hden]
  ring

end Drk.FPL.OctonionicCubicEndpointReproduction
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
