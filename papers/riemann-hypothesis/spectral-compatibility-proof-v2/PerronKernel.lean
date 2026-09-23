import BaezDuarteApproximant
import MellinPlancherel
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The Perron kernel for the smoothed Möbius weights.

The weights `(1 - log n / log N)₊` arise from the kernel identity
`(1/2πi) ∫_{(c)} x^w / w² dw = log⁺ x`, proved here as Fourier inversion for
the profile `max(u,0) e^{-cu}` whose transform is `1/(c + 2πit)²`
(`perron_kernel_integral`). This is the first half of the Perron step; the
contour shift to the left of the line of absolute convergence is not carried
out here. -/

noncomputable section

namespace CompactDualSpectrum

open MeasureTheory Set Filter Topology
open scoped FourierTransform InnerProductSpace

/-- The Perron profile `max(u,0) e^{-cu}`. -/
def perronProfile (c : ℝ) (u : ℝ) : ℂ := ((max u 0 * Real.exp (-c * u) : ℝ) : ℂ)

theorem perronProfile_continuous (c : ℝ) : Continuous (perronProfile c) :=
  Complex.continuous_ofReal.comp ((continuous_id.max continuous_const).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)))

theorem perronProfile_of_nonpos {c u : ℝ} (hu : u ≤ 0) : perronProfile c u = 0 := by
  simp [perronProfile, max_eq_right hu]

theorem perronProfile_of_pos {c u : ℝ} (hu : 0 < u) :
    perronProfile c u = ((u * Real.exp (-c * u) : ℝ) : ℂ) := by
  simp [perronProfile, max_eq_left hu.le]

/-- Domination `u e^{-cu} ≤ (2/c) e^{-(c/2)u}` for `u ≥ 0`. -/
theorem mul_exp_neg_le {c u : ℝ} (hc : 0 < c) :
    u * Real.exp (-c * u) ≤ (2 / c) * Real.exp (-(c / 2) * u) := by
  have hc0 : c ≠ 0 := hc.ne'
  have h : c / 2 * u ≤ Real.exp (c / 2 * u) := by linarith [Real.add_one_le_exp (c / 2 * u)]
  have h2 : u ≤ (2 / c) * Real.exp (c / 2 * u) := by
    have := mul_le_mul_of_nonneg_left h (div_pos two_pos hc).le
    rwa [show 2 / c * (c / 2 * u) = u by field_simp] at this
  calc u * Real.exp (-c * u) ≤ (2 / c) * Real.exp (c / 2 * u) * Real.exp (-c * u) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = (2 / c) * Real.exp (-(c / 2) * u) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

theorem integrableOn_mul_exp_neg {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u : ℝ => u * Real.exp (-c * u)) (Ioi 0) := by
  have hexp : IntegrableOn (fun u : ℝ => (2 / c) * Real.exp (-(c / 2) * u)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (by positivity : 0 < c / 2)).const_mul _
  refine hexp.mono' ?_ ?_
  · exact (continuous_id.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun u hu => ?_
    have hu' : 0 < u := hu
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_exp_neg_le hc

theorem perronProfile_integrable {c : ℝ} (hc : 0 < c) : Integrable (perronProfile c) := by
  refine ((integrable_indicator_iff measurableSet_Ioi).mpr
    (integrableOn_mul_exp_neg hc)).mono' (perronProfile_continuous c).aestronglyMeasurable
    (Eventually.of_forall fun u => ?_)
  by_cases hu : 0 < u
  · rw [perronProfile_of_pos hu, indicator_of_mem (mem_Ioi.mpr hu), Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  · rw [perronProfile_of_nonpos (not_lt.mp hu), indicator_of_notMem (fun h => hu (mem_Ioi.mp h)),
      norm_zero]

/-- The line variable `c + 2πit`. -/
def perronLine (c t : ℝ) : ℂ := c + 2 * Real.pi * t * Complex.I

theorem perronLine_re (c t : ℝ) : (perronLine c t).re = c := by simp [perronLine]

theorem perronLine_im (c t : ℝ) : (perronLine c t).im = 2 * Real.pi * t := by simp [perronLine]

theorem perronLine_ne_zero {c : ℝ} (hc : 0 < c) (t : ℝ) : perronLine c t ≠ 0 := fun h => by
  have := congrArg Complex.re h
  rw [perronLine_re] at this
  simp at this
  linarith

theorem neg_perronLine_mul_re (c t u : ℝ) : (-perronLine c t * u).re = -c * u := by
  simp [Complex.mul_re, perronLine_re, perronLine_im]

/-- `∫₀^∞ u e^{-zu} du = 1/z²` for `z` on the line `Re z = c > 0`. -/
theorem integral_mul_exp_neg_perronLine {c : ℝ} (hc : 0 < c) (t : ℝ) :
    (∫ u in Ioi (0 : ℝ), (u : ℂ) * Complex.exp (-perronLine c t * u)) =
      1 / (perronLine c t) ^ 2 := by
  set z := perronLine c t with hz
  have hz0 : z ≠ 0 := perronLine_ne_zero hc t
  have hre : ∀ u : ℝ, (-z * u).re = -c * u := neg_perronLine_mul_re c t
  let F : ℝ → ℂ := fun u => -((u : ℂ) / z + 1 / z ^ 2) * Complex.exp (-z * u)
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt F ((u : ℂ) * Complex.exp (-z * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun u : ℝ => ((u : ℝ) : ℂ)) 1 u := by
      simpa using (hasDerivAt_id u).ofReal_comp
    have h2 : HasDerivAt (fun u : ℝ => -((u : ℂ) / z + 1 / z ^ 2)) (-(1 / z)) u :=
      ((h1.div_const z).add_const (1 / z ^ 2)).neg
    have h3 : HasDerivAt (fun u : ℝ => Complex.exp (-z * u)) (Complex.exp (-z * u) * (-z)) u := by
      have := (h1.const_mul (-z)).cexp
      simpa using this
    have := h2.mul h3
    convert this using 1
    field_simp
    ring
  have hint : IntegrableOn (fun u : ℝ => (u : ℂ) * Complex.exp (-z * u)) (Ioi 0) := by
    refine (integrableOn_mul_exp_neg hc).mono' ?_ ?_
    · exact (Complex.continuous_ofReal.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun u hu => ?_
      have hu' : 0 < u := hu
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu'.le, Complex.norm_exp, hre]
  have hlim : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ u : ℝ, 0 ≤ u → ‖F u‖ ≤
        (1 / ‖z‖) * (u * Real.exp (-c * u)) + (1 / ‖z‖ ^ 2) * Real.exp (-c * u) := by
      intro u hu
      simp only [F]
      rw [norm_mul, norm_neg, Complex.norm_exp, hre]
      calc ‖(u : ℂ) / z + 1 / z ^ 2‖ * Real.exp (-c * u)
          ≤ (‖(u : ℂ) / z‖ + ‖1 / z ^ 2‖) * Real.exp (-c * u) := by
            gcongr
            exact norm_add_le _ _
        _ = _ := by
            rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hu, norm_one, norm_pow]
            ring
    have h1 : Tendsto (fun u : ℝ => u * Real.exp (-c * u)) atTop (𝓝 0) := by
      have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop hc)
      have h2 : (fun u : ℝ => u * Real.exp (-c * u)) =
          fun u => (1 / c) * ((c * u) ^ 1 * Real.exp (-(c * u))) := by
        funext u
        field_simp
      rw [h2]
      simpa [Function.comp_def] using this.const_mul (1 / c)
    have h2 : Tendsto (fun u : ℝ => Real.exp (-c * u)) atTop (𝓝 0) := by
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
      simpa [Function.comp_def] using this
    have hsum := (h1.const_mul (1 / ‖z‖)).add (h2.const_mul (1 / ‖z‖ ^ 2))
    simp only [mul_zero, add_zero] at hsum
    exact squeeze_zero' (Eventually.of_forall fun u => norm_nonneg _)
      (eventually_atTop.mpr ⟨0, hbound⟩) hsum
  have hF0 : F 0 = -(1 / z ^ 2) := by simp [F]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim, hF0]
  ring

/-- The Fourier transform of the profile is `1/(c + 2πit)²`. -/
theorem fourier_perronProfile {c : ℝ} (hc : 0 < c) (t : ℝ) :
    𝓕 (perronProfile c) t = 1 / (perronLine c t) ^ 2 := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_mul_exp_neg_perronLine hc t]
  have h : ∀ u : ℝ, Complex.exp (↑(-2 * Real.pi * u * t) * Complex.I) • perronProfile c u =
      (Ioi (0 : ℝ)).indicator (fun u => (u : ℂ) * Complex.exp (-perronLine c t * u)) u := by
    intro u
    by_cases hu : 0 < u
    · rw [perronProfile_of_pos hu, indicator_of_mem (mem_Ioi.mpr hu), smul_eq_mul]
      push_cast
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      rw [perronLine]
      ring
    · rw [perronProfile_of_nonpos (not_lt.mp hu),
        indicator_of_notMem (fun h => hu (mem_Ioi.mp h)), smul_zero]
  simp_rw [h]
  rw [integral_indicator measurableSet_Ioi]

theorem norm_perronLine_sq (c t : ℝ) : ‖perronLine c t‖ ^ 2 = c ^ 2 + (2 * Real.pi * t) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, perronLine_re, perronLine_im]
  ring

theorem fourier_perronProfile_integrable {c : ℝ} (hc : 0 < c) :
    Integrable (𝓕 (perronProfile c)) := by
  have hm : 0 < min (c ^ 2) 1 := lt_min (by positivity) one_pos
  refine (integrable_inv_one_add_sq.const_mul (1 / min (c ^ 2) 1)).mono'
    (continuous_fourier_of_integrable (perronProfile_integrable hc)).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [fourier_perronProfile hc, norm_div, norm_one, norm_pow]
  have hpi := Real.two_le_pi
  have h1 : min (c ^ 2) 1 ≤ c ^ 2 := min_le_left _ _
  have h2 : min (c ^ 2) 1 ≤ 1 := min_le_right _ _
  have hge : min (c ^ 2) 1 * (1 + t ^ 2) ≤ ‖perronLine c t‖ ^ 2 := by
    rw [norm_perronLine_sq]
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg t), sq_nonneg t,
      mul_nonneg (sq_nonneg t) (by nlinarith [hpi] : (0 : ℝ) ≤ 4 * Real.pi ^ 2 - 1)]
  calc 1 / ‖perronLine c t‖ ^ 2 ≤ 1 / (min (c ^ 2) 1 * (1 + t ^ 2)) :=
        one_div_le_one_div_of_le (by positivity) hge
    _ = 1 / min (c ^ 2) 1 * (1 + t ^ 2)⁻¹ := by rw [one_div, one_div, mul_inv]

/-- The Perron kernel identity: `∫ x^{c+2πit}/(c+2πit)² dt = log⁺ x`. -/
theorem perron_kernel_integral {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 < x) :
    (∫ t : ℝ, (x : ℂ) ^ (perronLine c t) / (perronLine c t) ^ 2) =
      ((max (Real.log x) 0 : ℝ) : ℂ) := by
  set u := Real.log x with hu
  have hinv := congrFun ((perronProfile_continuous c).fourierInv_fourier_eq
    (perronProfile_integrable hc) (fourier_perronProfile_integrable hc)) u
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hinv
  have hpt : ∀ t : ℝ, (x : ℂ) ^ (perronLine c t) / (perronLine c t) ^ 2 =
      ((Real.exp (c * u) : ℝ) : ℂ) •
        (Complex.exp (↑(-2 * Real.pi * t * -u) * Complex.I) • 𝓕 (perronProfile c) t) := by
    intro t
    rw [fourier_perronProfile hc t, smul_eq_mul, smul_eq_mul,
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.ofReal_log hx.le, ← hu,
      Complex.ofReal_exp, div_eq_mul_one_div, ← mul_assoc, ← Complex.exp_add]
    congr 2
    rw [perronLine]
    push_cast
    ring
  simp_rw [hpt]
  rw [integral_smul, hinv, perronProfile, smul_eq_mul, ← Complex.ofReal_mul]
  congr 1
  rw [← mul_assoc, mul_comm (Real.exp (c * u)), mul_assoc, ← Real.exp_add]
  simp

end CompactDualSpectrum

end

#print axioms CompactDualSpectrum.integral_mul_exp_neg_perronLine
#print axioms CompactDualSpectrum.fourier_perronProfile
#print axioms CompactDualSpectrum.perron_kernel_integral
