import SelbergZeta.EisensteinResidues
import SelbergZeta.TotientSeries

/-! Evaluation of the Fourier constant term of the actual nonholomorphic modular
Eisenstein series. Every reindexing and integral interchange is justified by
absolute convergence; the scattering coefficient is obtained by calculation. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Complex

namespace SelbergZeta

theorem hasSum_positive_totient_weights {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun c : ℕ+ ↦ (c : ℂ) ^ (-(2 * s)) * ((c : ℕ).totient : ℂ))
      (LSeries totientArithmetic (2 * s)) := by
  have h := hasSum_totient_zeta_quotient hs
  rw [← LSeries_totient_eq_zeta_quotient (by
    norm_num [Complex.mul_re]; linarith : 2 < (2 * s).re)] at h
  have ht := tsum_zero_pnat_eq_tsum_nat h.summable
  simp only [Nat.totient_zero, Nat.cast_zero, zero_div, zero_add] at ht
  have hp := (summable_pnat_iff_summable_nat.mpr h.summable).hasSum
  rw [ht, h.tsum_eq] at hp
  apply HasSum.congr_fun hp
  intro c
  rw [cpow_neg, div_eq_mul_inv]
  ring

theorem summable_absolute_totient_weights {s : ℂ} (hs : 1 < s.re) :
    Summable (fun c : ℕ+ ↦ ‖(c : ℂ) ^ (-(2 * s))‖ * ((c : ℕ).totient : ℝ)) := by
  simpa only [norm_mul, Complex.norm_natCast] using
    (hasSum_positive_totient_weights hs).summable.norm

theorem summable_integral_norm_eisensteinResidueRows {s : ℂ} (hs : 1 < s.re)
    {y : ℝ} (hy : 0 < y) :
    Summable (fun c : ℕ+ ↦ ∫ x in Ioc (0 : ℝ) 1, ‖eisensteinResidueRow s c y x‖) :=
  ((summable_absolute_totient_weights hs).mul_right
    (∫ x : ℝ, ‖eisensteinCuspKernel s y x‖)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _))
      (fun c ↦ integral_norm_eisensteinResidueRow_le hs c hy)

theorem modularEisenstein_cusp_expansion {s : ℂ} (hs : 1 < s.re)
    (x y : ℝ) (hy : 0 < y) :
    modularEisenstein s (cuspPoint x y hy) =
      (y : ℂ) ^ s + ∑' c : ℕ+, eisensteinResidueRow s c y x := by
  rw [modularEisenstein_eq_positive_rows hs]
  congr 1
  exact tsum_congr (fun c ↦ eisenstein_row_eq_residues hs c x y hy)

theorem integrableOn_modularEisenstein_horizontal {s : ℂ} (hs : 1 < s.re)
    {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun x ↦ modularEisenstein s (cuspPoint x y hy)) (Ioc 0 1) := by
  simp_rw [modularEisenstein_cusp_expansion hs]
  exact (integrable_const _).add
    (integrable_series_of_norm_integrals (volume.restrict (Ioc 0 1))
      (fun c : ℕ+ ↦ eisensteinResidueRow s c y)
      (fun c ↦ integrableOn_eisensteinResidueRow hs c hy)
      (summable_integral_norm_eisensteinResidueRows hs hy))

/-- The modular scattering quotient is the coefficient of y^(1-s) in the
constant term, derived from the primitive-row series on Re(s)>1. -/
theorem modularEisenstein_constantTerm {s : ℂ} (hs : 1 < s.re)
    {y : ℝ} (hy : 0 < y) :
    (∫ x in Ioc (0 : ℝ) 1, modularEisenstein s (cuspPoint x y hy)) =
      (y : ℂ) ^ s + modularScattering s * (y : ℂ) ^ (1 - s) := by
  have hi := integrable_series_of_norm_integrals (volume.restrict (Ioc 0 1))
    (fun c : ℕ+ ↦ eisensteinResidueRow s c y)
    (fun c ↦ integrableOn_eisensteinResidueRow hs c hy)
    (summable_integral_norm_eisensteinResidueRows hs hy)
  simp_rw [modularEisenstein_cusp_expansion hs]
  rw [integral_add (integrable_const _) hi,
    ← integral_tsum_of_summable_integral_norm
      (fun c ↦ integrableOn_eisensteinResidueRow hs c hy)
      (summable_integral_norm_eisensteinResidueRows hs hy)]
  simp only [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, ENNReal.toReal_ofReal zero_le_one, one_smul,
    integral_eisensteinResidueRow hs _ hy]
  rw [tsum_mul_right, (hasSum_positive_totient_weights hs).tsum_eq,
    integral_eisensteinCuspKernel (by linarith : 1 / 2 < s.re) hy,
    modularScattering_eq_gamma_totient hs]
  ring

end SelbergZeta
