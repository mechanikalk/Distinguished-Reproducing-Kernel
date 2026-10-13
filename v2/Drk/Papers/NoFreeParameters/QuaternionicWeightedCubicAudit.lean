import Drk.Papers.NoFreeParameters.QuaternionicRadialGaugeAudit
import Drk.Papers.NoFreeParameters.QuaternionicCubicMeasureObstruction

/-!
The quaternion-valued kernel `τ * normSq τ`, where `τ = 1 + q * star r`,
has the compact cubic diagonal and real mixed-jet coefficient three, but its
imaginary mixed-jet coefficient is one. The same full-valued kernel cannot
reproduce by positive point-evaluation measure: its normalized origin row
and the even section at two interior labels force all sampled labels to zero.

The integral below retains the quaternionic product; it is not a convolution
of real parts. No assertion identifies this formula with every quaternionic
candidate, and agreement of a diagonal or real jet is not agreement of the
complete reproductive datum.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicWeightedCubicAudit

open Quaternion MeasureTheory
open QuaternionicCubicMeasureObstruction (marker probe)

-- Review role: SUPPORT | QuaternionicWeightedCubicAudit.kernel
def kernel (q r : ℍ) : ℍ :=
  normSq (1 + q * star r) • (1 + q * star r)

-- Review role: SUPPORT | QuaternionicWeightedCubicAudit.kernel_zero_left
theorem kernel_zero_left (q : ℍ) : kernel 0 q = 1 := by simp [kernel]

-- Review role: SUPPORT | QuaternionicWeightedCubicAudit.kernel_zero_right
theorem kernel_zero_right (q : ℍ) : kernel q 0 = 1 := by simp [kernel]

-- Review role: MAIN | QuaternionicWeightedCubicAudit.diagonal
theorem diagonal (q : ℍ) :
    kernel q q = (((1 + normSq q) ^ 3 : ℝ) : ℍ) := by
  have h : (1 : ℍ) + q * star q = ((1 + normSq q : ℝ) : ℍ) := by
    simp [self_mul_star]
  rw [kernel, h]
  simp only [normSq_coe, Quaternion.smul_coe]
  congr 1

/-- Its norm overlap agrees exactly with the literal cube; its phase does not. -/
-- Review role: MAIN | QuaternionicWeightedCubicAudit.normSq_kernel
theorem normSq_kernel (q r : ℍ) :
    normSq (kernel q r) = normSq (1 + q * star r) ^ 3 := by
  rw [kernel, normSq_smul]
  ring

-- Review role: MAIN | QuaternionicWeightedCubicAudit.normalized_overlap_eq_cubic
theorem normalized_overlap_eq_cubic (q r : ℍ) :
    QuaternionicRadialGaugeAudit.normalizedOverlap kernel q r =
      QuaternionicRadialGaugeAudit.normalizedOverlap
        (QuaternionicCubicPositivity.powerKernel 3) q r := by
  rw [QuaternionicRadialGaugeAudit.cubic_overlap,
    QuaternionicRadialGaugeAudit.overlap_formula]
  simp only [QuaternionicRadialGaugeAudit.normalizedOverlap,
    normSq_kernel, diagonal, Quaternion.re_coe,
    QuaternionicRadialGaugeAudit.radial, div_pow, mul_pow]

/-- This is the full left/right factor law, with its positive norm weights.
It is not an assertion of bare-kernel invariance under projective transport. -/
-- Review role: BRIDGE | QuaternionicWeightedCubicAudit.weighted_pair_covariance
theorem weighted_pair_covariance (A B τ : ℍ) :
    normSq (A * τ * star B) • (A * τ * star B) =
      (normSq A * normSq B) • (A * (normSq τ • τ) * star B) := by
  simp only [map_mul, normSq_star, mul_smul_comm, smul_mul_assoc, smul_smul]
  congr 1
  ring

private theorem normSq_affine (p : ℍ) (a : ℝ) :
    normSq (1 + a • p) = 1 + 2 * a * p.re + a ^ 2 * normSq p := by
  simp [Quaternion.normSq_def']
  ring

-- Review role: BRIDGE | QuaternionicWeightedCubicAudit.scaled_formula
theorem scaled_formula (u v : ℍ) (s t : ℝ) :
    kernel (s • u) (t • v) =
      (1 + 2 * (s * t) * (u * star v).re + (s * t) ^ 2 * normSq (u * star v)) •
        (1 + (s * t) • (u * star v)) := by
  simp only [kernel, Quaternion.star_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm t s, normSq_affine]

-- Review role: BRIDGE | QuaternionicWeightedCubicAudit.first_label_derivative
theorem first_label_derivative (u v : ℍ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => kernel (s • u) (t • v))
      (s • (u * star v + ((2 * (u * star v).re : ℝ) : ℍ))) 0 := by
  have hscale := (hasDerivAt_id (0 : ℝ)).const_mul s
  have hfactor := ((hscale.const_mul 2).mul_const (u * star v).re).const_add 1
  have hquad := (hscale.pow 2).mul_const (normSq (u * star v))
  have hlinear := (hscale.smul_const (u * star v)).const_add 1
  have h := (hfactor.add hquad).smul hlinear
  convert h using 1
  · funext t
    exact scaled_formula u v s t
  · simp only [id_eq, mul_zero, zero_smul, add_zero]
    simp only [smul_add, Quaternion.smul_coe, mul_one]
    ext <;> (simp; try ring)

/-- The real component is `3 Re(u * star v)` but each imaginary component
is the corresponding component of `u * star v`, with coefficient one. -/
-- Review role: MAIN | QuaternionicWeightedCubicAudit.mixed_jet
theorem mixed_jet (u v : ℍ) :
    HasDerivAt (fun s : ℝ => deriv (fun t : ℝ => kernel (s • u) (t • v)) 0)
      (u * star v + ((2 * (u * star v).re : ℝ) : ℍ)) 0 := by
  have h := (hasDerivAt_id (0 : ℝ)).smul_const
    (u * star v + ((2 * (u * star v).re : ℝ) : ℍ))
  convert h using 1
  · funext s
    exact (first_label_derivative u v s).deriv
  · simp

/-- The same kernel read on the fixed complex slice, with real second label
`1/2`. Both real and imaginary value coordinates are retained. -/
-- Review role: SUPPORT | QuaternionicWeightedCubicAudit.complexSlice
def complexSlice (K : ℍ → ℍ → ℍ) (z : ℂ) : ℂ :=
  let v := K (QuaternionicPhaseEmbedding.complexScalar z)
    (QuaternionicPhaseEmbedding.complexScalar (1 / 2))
  ⟨v.re, v.imI⟩

private theorem complexScalar_half :
    QuaternionicPhaseEmbedding.complexScalar (1 / 2) = (⟨1 / 2, 0, 0, 0⟩ : ℍ) := by
  change (⟨(1 / 2 : ℂ).re, (1 / 2 : ℂ).im, 0, 0⟩ : ℍ) = _
  apply Quaternion.ext <;> norm_num

/-- The actual slice has the compact cubic derivative on the real axis. -/
-- Review role: MAIN | QuaternionicWeightedCubicAudit.complexSlice_real_hasDerivAt
theorem complexSlice_real_hasDerivAt :
    HasDerivAt (fun t : ℝ => complexSlice kernel (t : ℂ)) (3 / 2 : ℂ) 0 := by
  have heq (t : ℝ) : complexSlice kernel (t : ℂ) = (1 + (t : ℂ) / 2) ^ 3 := by
    simp only [complexSlice, complexScalar_half]
    apply Complex.ext
    · simp [kernel, QuaternionicPhaseEmbedding.complexScalar,
        Quaternion.normSq_def', pow_succ]
      ring
    · simp [kernel, QuaternionicPhaseEmbedding.complexScalar,
        Quaternion.normSq_def', pow_succ]
  have h := ((((hasDerivAt_id (0 : ℂ)).div_const 2).const_add 1).pow 3).comp_ofReal
  convert h using 1
  · funext t
    exact heq t
  · norm_num

/-- Its imaginary-axis derivative has coefficient one, in the same value
coordinates and with the same second label. -/
-- Review role: MAIN | QuaternionicWeightedCubicAudit.complexSlice_imag_hasDerivAt
theorem complexSlice_imag_hasDerivAt :
    HasDerivAt (fun t : ℝ => complexSlice kernel ((t : ℂ) * Complex.I))
      (Complex.I / 2) 0 := by
  have heq (t : ℝ) : complexSlice kernel ((t : ℂ) * Complex.I) =
      (1 + ((t : ℂ) / 2) ^ 2) * (1 + (t : ℂ) / 2 * Complex.I) := by
    simp only [complexSlice, complexScalar_half]
    apply Complex.ext <;>
      simp [kernel, QuaternionicPhaseEmbedding.complexScalar,
        Quaternion.normSq_def', pow_succ] <;> ring
  have ht := (hasDerivAt_id (0 : ℂ)).div_const 2
  have h := (((ht.pow 2).const_add 1).mul ((ht.mul_const Complex.I).const_add 1)).comp_ofReal
  convert h using 1
  · funext t
    exact heq t
  · norm_num
    ring

/-- The full norm-cubic value law fails complex differentiability already
on a shared complex slice at the origin; no global kernel equality is used. -/
-- Review role: MAIN | QuaternionicWeightedCubicAudit.not_differentiableAt_complexSlice
theorem not_differentiableAt_complexSlice :
    ¬ DifferentiableAt ℂ (complexSlice kernel) 0 := by
  intro hd
  have hr := hd.hasDerivAt.comp_ofReal (z := (0 : ℝ))
  have he : deriv (complexSlice kernel) 0 = (3 / 2 : ℂ) :=
    hr.unique complexSlice_real_hasDerivAt
  have hi := (hd.hasDerivAt.comp_of_eq (0 : ℂ)
    ((hasDerivAt_id (0 : ℂ)).mul_const Complex.I) (by simp)).comp_ofReal
  have hh := hi.unique complexSlice_imag_hasDerivAt
  rw [he] at hh
  have him := congrArg Complex.im hh
  norm_num at him

/-- The even section has a strictly nonnegative excess over its origin value. -/
-- Review role: MAIN | QuaternionicWeightedCubicAudit.averaged_section
theorem averaged_section (q : ℍ) :
    (kernel q marker).re + (kernel q (-marker)).re =
      2 + (1 / 2 : ℝ) * normSq q + q.re ^ 2 := by
  norm_num [kernel, marker, Quaternion.normSq_def']
  ring

private def realPart : ℍ →L[ℝ] ℝ := innerSL ℝ (1 : ℍ)

private theorem realPart_apply (q : ℍ) : realPart q = q.re := by
  simp [realPart, Quaternion.inner_def]

/-- No positive measure reproduces this same quaternion-valued kernel even
at the three interior probes. The real coordinate is taken only after the
quaternionic integral identities are supplied. -/
-- Review role: MAIN | QuaternionicWeightedCubicAudit.no_positive_reproducing_measure
theorem no_positive_reproducing_measure
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (label : X → ℍ)
    (hInt : ∀ a b : Fin 3,
      Integrable (fun x => kernel (probe a) (label x) * kernel (label x) (probe b)) μ)
    (hrep : ∀ a b : Fin 3,
      (∫ x, kernel (probe a) (label x) * kernel (label x) (probe b) ∂μ) =
        kernel (probe a) (probe b)) : False := by
  have hI0 : Integrable (fun _ : X => (1 : ℍ)) μ := by
    simpa [probe, kernel_zero_left, kernel_zero_right] using hInt 0 0
  have hIp : Integrable (fun x => kernel (label x) marker) μ := by
    simpa [probe, kernel_zero_left] using hInt 0 1
  have hIm : Integrable (fun x => kernel (label x) (-marker)) μ := by
    simpa [probe, kernel_zero_left] using hInt 0 2
  have hR0 : (∫ _ : X, (1 : ℍ) ∂μ) = 1 := by
    simpa [probe, kernel_zero_left, kernel_zero_right] using hrep 0 0
  have hRp : (∫ x, kernel (label x) marker ∂μ) = 1 := by
    simpa [probe, kernel_zero_left] using hrep 0 1
  have hRm : (∫ x, kernel (label x) (-marker) ∂μ) = 1 := by
    simpa [probe, kernel_zero_left] using hrep 0 2
  have hi0 : Integrable (fun _ : X => (1 : ℝ)) μ := by
    simpa only [realPart_apply, Quaternion.re_one] using realPart.integrable_comp hI0
  have hip : Integrable (fun x => (kernel (label x) marker).re) μ := by
    simpa only [realPart_apply] using realPart.integrable_comp hIp
  have him : Integrable (fun x => (kernel (label x) (-marker)).re) μ := by
    simpa only [realPart_apply] using realPart.integrable_comp hIm
  have hr0 : (∫ _ : X, (1 : ℝ) ∂μ) = 1 := by
    simpa only [realPart_apply, Quaternion.re_one, hR0] using realPart.integral_comp_comm hI0
  have hrp : (∫ x, (kernel (label x) marker).re ∂μ) = 1 := by
    simpa only [realPart_apply, hRp, Quaternion.re_one] using realPart.integral_comp_comm hIp
  have hrm : (∫ x, (kernel (label x) (-marker)).re ∂μ) = 1 := by
    simpa only [realPart_apply, hRm, Quaternion.re_one] using realPart.integral_comp_comm hIm
  let g : X → ℝ := fun x => (1 / 2 : ℝ) * normSq (label x) + (label x).re ^ 2
  have hg : g = (fun x => ((kernel (label x) marker).re +
      (kernel (label x) (-marker)).re) - 2 * 1) := by
    funext x
    rw [averaged_section]
    dsimp [g]
    ring
  have hig : Integrable g μ := by
    rw [hg]
    exact (hip.add him).sub (hi0.const_mul 2)
  have hrg : (∫ x, g x ∂μ) = 0 := by
    have hadd := integral_add hip him
    have hsub := integral_sub (hip.add him) (hi0.const_mul 2)
    simp only [Pi.add_apply] at hadd hsub
    rw [hg, hsub, hadd, integral_const_mul, hr0, hrp, hrm]
    norm_num
  have hzero : ∀ᵐ x ∂μ, label x = 0 := by
    have hn := (integral_eq_zero_iff_of_nonneg
      (fun x => add_nonneg (mul_nonneg (by norm_num) Quaternion.normSq_nonneg)
        (sq_nonneg (label x).re)) hig).mp hrg
    filter_upwards [hn] with x hx
    apply Quaternion.normSq_eq_zero.mp
    have hN := Quaternion.normSq_nonneg (a := label x)
    have hsq := sq_nonneg (label x).re
    dsimp [g] at hx
    nlinarith
  have hdiag : (∫ x, kernel (probe 1) (label x) * kernel (label x) (probe 1) ∂μ) = 1 := by
    calc
      _ = ∫ _ : X, (1 : ℍ) ∂μ := integral_congr_ae (by
        filter_upwards [hzero] with x hx
        rw [hx, kernel_zero_left, kernel_zero_right, one_mul])
      _ = 1 := hR0
  have hbad := congrArg (fun q : ℍ => q.re) (hrep 1 1)
  rw [hdiag] at hbad
  norm_num [probe, marker, kernel, Quaternion.normSq_def'] at hbad

end Drk.FPL.QuaternionicWeightedCubicAudit
