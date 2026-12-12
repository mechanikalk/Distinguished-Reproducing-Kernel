import Drk.Papers.NoFreeParameters.QuaternionicCubicMetricAudit
import Drk.Papers.DistinguishedReproducingKernel.FixedMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
The positive real comparison kernel from `QuaternionicCubicMetricAudit`
has no positive scalar reproducing measure with its calculated feature
metric. Only the reproduction identities at three interior labels are used.
Integrability of every product used in reproduction is explicit; integrability
of the nonnegative radial function is then derived, not postulated.

This rejects that concrete comparison kernel even though its finite Gram
matrices are positive and it has the desired cubic diagonal. It does not
identify the kernel of every quaternionic candidate, nor replace the full
reproductive datum by these finite identities.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicCubicMeasureObstruction

open Quaternion MeasureTheory
open QuaternionicCubicMetricAudit

-- Review role: SUPPORT | QuaternionicCubicMeasureObstruction.marker
def marker : ℍ := ⟨1 / 2, 0, 0, 0⟩

-- Review role: SUPPORT | QuaternionicCubicMeasureObstruction.probe
def probe : Fin 3 → ℍ := ![0, marker, -marker]

-- Review role: SUPPORT | QuaternionicCubicMeasureObstruction.kernel_zero_left
theorem kernel_zero_left (q : ℍ) : kernel 0 q = 1 := by simp [kernel]

-- Review role: SUPPORT | QuaternionicCubicMeasureObstruction.kernel_zero_right
theorem kernel_zero_right (q : ℍ) : kernel q 0 = 1 := by simp [kernel]

/-- The finite even section detects a nonnegative radial function. -/
-- Review role: MAIN | QuaternionicCubicMeasureObstruction.averaged_section
theorem averaged_section (q : ℍ) :
    kernel q marker + kernel q (-marker) =
      2 + (3 / 2 : ℝ) * normSq q := by
  norm_num [kernel, marker, Quaternion.normSq_def']
  ring

-- Review role: SUPPORT | QuaternionicCubicMeasureObstruction.probes_inside
theorem probes_inside (a : Fin 3) : normSq (probe a) < 1 := by
  fin_cases a <;> norm_num [probe, marker, Quaternion.normSq_def']

/-- No positive scalar measure reproduces this SAME kernel, even just at
these three labels. The sampling space and label map are unrestricted. -/
-- Review role: MAIN | QuaternionicCubicMeasureObstruction.no_positive_reproducing_measure
theorem no_positive_reproducing_measure
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (label : X → ℍ)
    (hInt : ∀ a b : Fin 3,
      Integrable (fun x => kernel (probe a) (label x) * kernel (label x) (probe b)) μ)
    (hrep : ∀ a b : Fin 3,
      (∫ x, kernel (probe a) (label x) * kernel (label x) (probe b) ∂μ) =
        kernel (probe a) (probe b)) : False := by
  have hI0 : Integrable (fun _ : X => (1 : ℝ)) μ := by
    simpa [probe, kernel_zero_left, kernel_zero_right] using hInt 0 0
  have hIp : Integrable (fun x => kernel (label x) marker) μ := by
    simpa [probe, kernel_zero_left] using hInt 0 1
  have hIm : Integrable (fun x => kernel (label x) (-marker)) μ := by
    simpa [probe, kernel_zero_left] using hInt 0 2
  have hR0 : (∫ _ : X, (1 : ℝ) ∂μ) = 1 := by
    simpa [probe, kernel_zero_left, kernel_zero_right] using hrep 0 0
  have hRp : (∫ x, kernel (label x) marker ∂μ) = 1 := by
    simpa [probe, kernel_zero_left] using hrep 0 1
  have hRm : (∫ x, kernel (label x) (-marker) ∂μ) = 1 := by
    simpa [probe, kernel_zero_left] using hrep 0 2
  have hradial : (fun x => normSq (label x)) =
      (fun x => (2 / 3 : ℝ) *
        ((kernel (label x) marker + kernel (label x) (-marker)) - 2 * 1)) := by
    funext x
    rw [averaged_section]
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
      _ = ∫ _ : X, (1 : ℝ) ∂μ := integral_congr_ae (by
        filter_upwards [hzero] with x hx
        rw [hx, kernel_zero_left, kernel_zero_right, one_mul])
      _ = 1 := hR0
  have hbad := hrep 1 1
  rw [hdiag] at hbad
  norm_num [probe, marker, kernel, Quaternion.normSq_def'] at hbad

/-- The existing fixed-measure interface cannot reproduce the complex coercion
of this same REAL kernel. This is not a claim about taking real parts of a
general quaternion-valued reproducing kernel. -/
-- Review role: BRIDGE | QuaternionicCubicMeasureObstruction.not_fixed_measure_reproduces
theorem not_fixed_measure_reproduces [MeasurableSpace ℍ] (μ : Measure ℍ) :
    ¬ Drk.DRK.FixedMeasure.ReproducesWith μ (fun q r => (kernel q r : ℂ)) := by
  intro h
  apply no_positive_reproducing_measure μ id
  · intro a b
    simpa using (h.1 (probe a) (probe b)).re
  · intro a b
    have hr := integral_re (h.1 (probe a) (probe b))
    have hrep := h.2 (probe a) (probe b)
    unfold Drk.DRK.FixedMeasure.convolution at hrep
    rw [hrep] at hr
    simpa using hr

end Drk.FPL.QuaternionicCubicMeasureObstruction
