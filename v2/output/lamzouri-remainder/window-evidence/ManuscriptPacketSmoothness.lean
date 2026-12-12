import ManuscriptSmoothWindow
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open MeasureTheory Set Filter Finset
open scoped FourierTransform ContDiff
namespace CompactDualHeight

/-- At imaginary arguments the transform of every tail is bounded by its
probability mass. -/
private theorem tail_imag_le (k : ℕ) (t : ℝ) :
    ‖∏' i : ℕ, pairedBox (k+i) ((t : ℂ) * Complex.I)‖ ≤ 1 := by
  rw [← packetTailLaw_laplace k _ (by simp)]
  apply (norm_integral_le_integral_norm _).trans
  simp [Complex.norm_exp, Complex.mul_re]

/-- The first k pairs give arbitrarily high powers of decay; later pairs
cannot increase the modulus on the imaginary axis. -/
theorem boxResponse_imag_decay (k : ℕ) {t : ℝ} (ht : t ≠ 0) :
    ‖boxResponse ((t : ℂ)*Complex.I)‖^2 ≤
      (2 : ℝ)^(2*k*(k+1)+16*k) * ((3/4)/|t|)^(4*k) := by
  let z := (t : ℂ)*Complex.I
  have hz : |z.re| ≤ 1/2 := by simp [z]
  have htail : Multipliable fun i : ℕ ↦ pairedBox (i+k) z := by
    simpa only [Nat.add_comm k] using multipliable_tail_pairedBox k z hz
  have hsplit : boxProduct k z * (∏' i : ℕ, pairedBox (i+k) z) = boxResponse z :=
    Multipliable.prod_mul_tprod_nat_mul' (f := fun j ↦ pairedBox j z) htail
  have hnorm : ‖∏' i : ℕ, pairedBox (i+k) z‖ ≤ 1 := by
    simpa only [Nat.add_comm k] using tail_imag_le k t
  have hzk : 0 < |z.im| := by simpa [z] using abs_pos.mpr ht
  change ‖boxResponse z‖^2 ≤ _
  rw [← hsplit, norm_mul, mul_pow]
  calc
    _ ≤ ‖boxProduct k z‖^2 * 1 := mul_le_mul_of_nonneg_left
      (by simpa using pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (sq_nonneg _)
    _ ≤ _ := by simpa [z] using boxProduct_sq_le k z hz hzk

private theorem imag_moment_le (n : ℕ) (w : ℝ) :
    |w|^n * ‖boxResponse (((-2 * Real.pi * w : ℝ) : ℂ)*Complex.I)‖^2 ≤
      (2 * (2:ℝ)^(2*(n+1)*(n+2)+16*(n+1))) * (1+w^2)⁻¹ := by
  let k := n+1
  let C := (2:ℝ)^(2*k*(k+1)+16*k)
  let t := -2*Real.pi*w
  let R := ‖boxResponse ((t:ℂ)*Complex.I)‖^2
  change |w|^n * R ≤ (2*C)*(1+w^2)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hc : 1 ≤ C := one_le_pow₀ (by norm_num)
  have hs : 0 ≤ R := sq_nonneg _
  by_cases h : |w| ≤ 1
  · have hR : R ≤ 1 := by
      have hh : ‖boxResponse ((t:ℂ)*Complex.I)‖ ≤ 1 := by
        simpa only [Nat.zero_add, boxResponse] using tail_imag_le 0 t
      simpa [R] using pow_le_pow_left₀ (norm_nonneg _) hh 2
    have hp : |w|^n ≤ 1 := pow_le_one₀ (abs_nonneg _) h
    have hw : w^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
    have h1 := mul_le_mul hp hR hs (by norm_num : (0:ℝ) ≤ 1)
    nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1+w^2 by positivity)]
  · have h1 := le_of_lt (lt_of_not_ge h)
    have hw : 0 < |w| := by linarith
    have ht : |w| ≤ |t| := by
      rw [show |t| = (2*Real.pi)*|w| by simp [t, abs_mul, abs_of_pos Real.pi_pos]]
      exact le_mul_of_one_le_left (abs_nonneg w) (by linarith [Real.two_le_pi])
    have ht0 := hw.trans_le ht
    have hdec := boxResponse_imag_decay k (abs_pos.mp ht0)
    have hfrac : (3/4)/|t| ≤ 1/|w| := by
      rw [div_le_div_iff₀ ht0 hw]
      nlinarith
    have hR : R ≤ C / |w|^(4*k) := by
      refine hdec.trans ?_
      rw [div_eq_mul_inv C, ← one_div, ← one_div_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hfrac _) (by positivity)
    have hmain : R * |w|^(4*k) ≤ C := (le_div_iff₀ (by positivity)).mp hR
    have hd : n+2 ≤ 4*k := by dsimp [k]; omega
    have hpow : |w|^(n+2) ≤ |w|^(4*k) := pow_le_pow_right₀ h1 hd
    have he : |w|^n * w^2 ≤ |w|^(4*k) := by simpa [pow_add] using hpow
    have hl : |w|^n ≤ |w|^(4*k) := pow_le_pow_right₀ h1 (by omega)
    nlinarith [mul_le_mul_of_nonneg_left he hs, mul_le_mul_of_nonneg_left hl hs]

/-- A continuous compactly supported real density with the manuscript's
squared product as its Fourier transform is infinitely differentiable. -/
theorem contDiff_of_boxResponse_fourier {f : ℝ → ℝ} (hc : Continuous f)
    (hs : HasCompactSupport f)
    (hF : ∀ w : ℝ, 𝓕 (fun x ↦ (f x : ℂ)) w =
      boxResponse (((-2 * Real.pi * w : ℝ) : ℂ)*Complex.I)^2) :
    ContDiff ℝ ∞ f := by
  let g := fun x ↦ (f x : ℂ)
  have hgc : Continuous g := Complex.continuous_ofReal.comp hc
  have hgis : HasCompactSupport g := hs.comp_left (show ((0:ℝ) : ℂ) = 0 by simp)
  have hgi : Integrable g := hgc.integrable_of_hasCompactSupport hgis
  have hgcF : Continuous (𝓕 g) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hgi
  have hm (n : ℕ) : Integrable (fun w : ℝ ↦ ‖w‖^n * ‖𝓕 g w‖) := by
    apply (integrable_inv_one_add_sq.const_mul
      (2 * (2:ℝ)^(2*(n+1)*(n+2)+16*(n+1)))).mono'
    · exact ((continuous_id.norm.pow n).mul hgcF.norm).aestronglyMeasurable
    · refine ae_of_all _ fun w ↦ ?_
      simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (norm_nonneg _))]
      rw [show 𝓕 g w = _ from hF w, norm_pow]
      exact imag_moment_le n w
  have hFi : Integrable (𝓕 g) := (integrable_norm_iff hgcF.aestronglyMeasurable).mp
    (by simpa using hm 0)
  have hD : ContDiff ℝ ∞ (𝓕 (𝓕 g)) := Real.contDiff_fourier (fun n _ ↦ hm n)
  have hinv : ContDiff ℝ ∞ g := by
    rw [← hgc.fourierInv_fourier_eq hgi hFi]
    have e : 𝓕⁻ (𝓕 g) = fun t ↦ 𝓕 (𝓕 g) (-t) := by ext; rw [Real.fourierInv_eq_fourier_neg]
    rw [e]
    exact hD.comp contDiff_neg
  exact Complex.reCLM.contDiff.comp hinv

/-- Fourier inversion for the manuscript's actual log-density. -/
theorem manuscriptAutocorrelation_contDiff : ContDiff ℝ ∞ manuscriptAutocorrelation := by
  apply contDiff_of_boxResponse_fourier manuscriptAutocorrelation_continuous
    (compact_of_support_interval manuscriptAutocorrelation_support)
  intro w
  let z := ((-2*Real.pi*w : ℝ) : ℂ)*Complex.I
  have h := manuscriptAutocorrelation_laplace z (by simp [z])
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine (integral_congr_ae (ae_of_all _ (fun t : ℝ ↦ ?_))).trans h
  change Complex.exp _ * _ = Complex.exp _ * _
  congr 2
  dsimp only [z]
  push_cast
  ring

/-- The radial test obtained from the infinite convolution is smooth at
every real argument, including the zero extension outside the annulus. -/
theorem manuscriptWindow_contDiff : ContDiff ℝ ∞ manuscriptWindow :=
  logPacketWindow_contDiff manuscriptAutocorrelation_contDiff manuscriptAutocorrelation_support

end CompactDualHeight
#print axioms CompactDualHeight.boxResponse_imag_decay
#print axioms CompactDualHeight.contDiff_of_boxResponse_fourier
#print axioms CompactDualHeight.manuscriptAutocorrelation_contDiff
#print axioms CompactDualHeight.manuscriptWindow_contDiff
