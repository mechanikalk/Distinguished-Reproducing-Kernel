import Drk.Papers.NoFreeParameters.QuaternionicCubicMeasureObstruction

/-!
A same-measure reproduction obstruction for the FULL quaternion-valued
comparison kernel. The Bochner integrals contain quaternionic products.
Only the origin row is subsequently mapped to real parts; no theorem or
premise says that the real part of a quaternion-valued reproducing kernel
reproduces by real scalar convolution.

The even origin-row section derives a nonnegative radial integral equal to
zero. Positive measure then concentrates every sampled label at the origin,
contradicting the same quaternionic kernel's half-axis diagonal. Integrability
is supplied only for the actual products required by reproduction and derived
for the radial observable. This rejects this explicit alternative, not every
quaternionic or octonionic realization of the full reproductive datum.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicValuedMeasureObstruction

open Quaternion MeasureTheory
open QuaternionicCubicMeasureObstruction (marker probe)

/-- The imaginary components are retained throughout the evaluated product. -/
-- Review role: SUPPORT | QuaternionicValuedMeasureObstruction.kernel
def kernel (q r : ℍ) : ℍ :=
  1 + (3 : ℝ) • (q * star r) + ((3 * normSq q * normSq r : ℝ) : ℍ) +
    (normSq q * normSq r) • (q * star r)

/-- Identification of individual real readouts, not a claim about multiplying
those real readouts before integration. -/
-- Review role: BRIDGE | QuaternionicValuedMeasureObstruction.kernel_real_part
theorem kernel_real_part (q r : ℍ) :
    (kernel q r).re = QuaternionicCubicMetricAudit.kernel q r := by
  simp [kernel, QuaternionicCubicMetricAudit.kernel]

-- Review role: SUPPORT | QuaternionicValuedMeasureObstruction.kernel_zero_left
theorem kernel_zero_left (q : ℍ) : kernel 0 q = 1 := by simp [kernel]

-- Review role: SUPPORT | QuaternionicValuedMeasureObstruction.kernel_zero_right
theorem kernel_zero_right (q : ℍ) : kernel q 0 = 1 := by simp [kernel]

/-- The radial observable is the real part of the actual even origin-row
section, evaluated before taking any integrals. -/
-- Review role: MAIN | QuaternionicValuedMeasureObstruction.averaged_section
theorem averaged_section (q : ℍ) :
    (kernel q marker).re + (kernel q (-marker)).re =
      2 + (3 / 2 : ℝ) * normSq q := by
  rw [kernel_real_part, kernel_real_part]
  exact QuaternionicCubicMeasureObstruction.averaged_section q

private def realPart : ℍ →L[ℝ] ℝ :=
  ⟨QuaternionAlgebra.reₗ (-1) 0 (-1), Quaternion.continuous_re⟩

private theorem realPart_integrable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℍ} (hf : Integrable f μ) :
    Integrable (fun x => (f x).re) μ := realPart.integrable_comp hf

private theorem integral_realPart {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℍ} (hf : Integrable f μ) :
    (∫ x, (f x).re ∂μ) = (∫ x, f x ∂μ).re := realPart.integral_comp_comm hf

/-- No positive sampling measure reproduces this SAME quaternion-valued
kernel at the three interior probes. The order of quaternionic multiplication
is fixed and no replacement by products of real parts occurs. -/
-- Review role: MAIN | QuaternionicValuedMeasureObstruction.no_positive_reproducing_measure
theorem no_positive_reproducing_measure
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (label : X → ℍ)
    (hInt : ∀ a b : Fin 3,
      Integrable (fun x => kernel (probe a) (label x) * kernel (label x) (probe b)) μ)
    (hrep : ∀ a b : Fin 3,
      (∫ x, kernel (probe a) (label x) * kernel (label x) (probe b) ∂μ) =
        kernel (probe a) (probe b)) : False := by
  have hI0H : Integrable (fun _ : X => (1 : ℍ)) μ := by
    simpa [probe, kernel_zero_left, kernel_zero_right] using hInt 0 0
  have hIpH : Integrable (fun x => kernel (label x) marker) μ := by
    simpa [probe, kernel_zero_left] using hInt 0 1
  have hImH : Integrable (fun x => kernel (label x) (-marker)) μ := by
    simpa [probe, kernel_zero_left] using hInt 0 2
  have hR0H : (∫ _ : X, (1 : ℍ) ∂μ) = 1 := by
    simpa [probe, kernel_zero_left, kernel_zero_right] using hrep 0 0
  have hRpH : (∫ x, kernel (label x) marker ∂μ) = 1 := by
    simpa [probe, kernel_zero_left] using hrep 0 1
  have hRmH : (∫ x, kernel (label x) (-marker) ∂μ) = 1 := by
    simpa [probe, kernel_zero_left] using hrep 0 2
  have hI0 : Integrable (fun _ : X => (1 : ℝ)) μ := by
    simpa using realPart_integrable hI0H
  have hIp := realPart_integrable hIpH
  have hIm := realPart_integrable hImH
  have hR0 : (∫ _ : X, (1 : ℝ) ∂μ) = 1 := by
    simpa only [hR0H, Quaternion.re_one] using integral_realPart hI0H
  have hRp : (∫ x, (kernel (label x) marker).re ∂μ) = 1 := by
    simpa only [hRpH, Quaternion.re_one] using integral_realPart hIpH
  have hRm : (∫ x, (kernel (label x) (-marker)).re ∂μ) = 1 := by
    simpa only [hRmH, Quaternion.re_one] using integral_realPart hImH
  have heven := averaged_section
  have hradial : (fun x => normSq (label x)) =
      (fun x => (2 / 3 : ℝ) *
        (((kernel (label x) marker).re + (kernel (label x) (-marker)).re) - 2 * 1)) := by
    funext x
    rw [heven]
    ring
  have hIN : Integrable (fun x => normSq (label x)) μ := by
    rw [hradial]
    exact ((hIp.add hIm).sub (hI0.const_mul 2)).const_mul (2 / 3)
  have hRN : (∫ x, normSq (label x) ∂μ) = 0 := by
    have hadd := integral_add hIp hIm
    have hsub := integral_sub (hIp.add hIm) (hI0.const_mul 2)
    simp only [Pi.add_apply] at hadd hsub
    rw [hradial, integral_const_mul, hsub, hadd, integral_const_mul, hR0, hRp, hRm]
    norm_num
  have hzero : ∀ᵐ x ∂μ, label x = 0 := by
    have hn := (integral_eq_zero_iff_of_nonneg
      (fun x => Quaternion.normSq_nonneg) hIN).mp hRN
    filter_upwards [hn] with x hx
    exact Quaternion.normSq_eq_zero.mp hx
  have hdiag : (∫ x, kernel (probe 1) (label x) * kernel (label x) (probe 1) ∂μ) = 1 := by
    calc
      _ = ∫ _ : X, (1 : ℍ) ∂μ := integral_congr_ae (by
        filter_upwards [hzero] with x hx
        rw [hx, kernel_zero_left, kernel_zero_right, one_mul])
      _ = 1 := hR0H
  have hbad := hrep 1 1
  rw [hdiag] at hbad
  have hbadR := congrArg (fun z : ℍ => z.re) hbad
  change (1 : ℝ) = (kernel (probe 1) (probe 1)).re at hbadR
  rw [kernel_real_part] at hbadR
  norm_num [probe, marker, QuaternionicCubicMetricAudit.kernel, Quaternion.normSq_def'] at hbadR

end Drk.FPL.QuaternionicValuedMeasureObstruction
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
