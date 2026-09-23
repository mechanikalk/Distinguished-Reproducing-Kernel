import ScaleOrbitClosure
import Mathlib.Analysis.MellinTransform
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.MeasureTheory.Function.Floor

/-! The Mellin transform of the fractional-part tail in the critical strip.

For `Re s > 1` Abel summation gives `ζ(s) = s ∫₁^∞ ⌊t⌋ t^{-s-1} dt`; writing
`⌊t⌋ = t - {t}` produces
`∫₁^∞ {t} t^{-s-1} dt = 1/(s-1) - ζ(s)/s`. The left side is a Mellin
transform of a bounded function supported on `(1,∞)`, hence analytic on
`Re s > 0`; the right side continues analytically once the pole of `ζ` is
absorbed. The identity theorem extends the equality to `0 < Re s`, `s ≠ 1`.
This is the arithmetic section's Mellin identity in the scale variable; the
zeta factor enters through the lattice count `⌊t⌋`, exactly as the Gaussian
lattice sum enters the CH2 factor in the manuscripts. -/

noncomputable section

namespace CompactDualSpectrum

open MeasureTheory Set Filter Topology Asymptotics

/-- The fractional-part tail, supported on `(1, ∞)`. -/
def fractTail (t : ℝ) : ℂ := if 1 < t then ((Int.fract t : ℝ) : ℂ) else 0

theorem fractTail_measurable : Measurable fractTail := by
  unfold fractTail
  exact Measurable.ite measurableSet_Ioi
    (Complex.measurable_ofReal.comp measurable_fract) measurable_const

theorem fractTail_norm_le (t : ℝ) : ‖fractTail t‖ ≤ 1 := by
  unfold fractTail
  split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t)]
    exact (Int.fract_lt_one t).le
  · simp

theorem fractTail_locallyIntegrableOn : LocallyIntegrableOn fractTail (Ioi 0) := by
  refine (locallyIntegrable_iff.mpr fun k hk => ?_).locallyIntegrableOn _
  exact Measure.integrableOn_of_bounded hk.measure_lt_top.ne
    fractTail_measurable.aestronglyMeasurable (Eventually.of_forall fractTail_norm_le)

theorem fractTail_isBigO_top : fractTail =O[atTop] fun t : ℝ => t ^ (-(0 : ℝ)) := by
  refine IsBigO.of_bound 1 (Filter.eventually_atTop.mpr ⟨1, fun t _ => ?_⟩)
  rw [neg_zero, Real.rpow_zero, norm_one, one_mul]
  exact fractTail_norm_le t

theorem fractTail_isBigO_zero (b : ℝ) : fractTail =O[𝓝[>] 0] fun t : ℝ => t ^ (-b) := by
  refine IsBigO.of_bound 0 ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  simp [fractTail, not_lt.mpr ht.2.le]

theorem fractTail_mellin_differentiableAt {w : ℂ} (hw : w.re < 0) :
    DifferentiableAt ℂ (mellin fractTail) w :=
  mellin_differentiableAt_of_isBigO_rpow fractTail_locallyIntegrableOn fractTail_isBigO_top hw
    (fractTail_isBigO_zero (w.re - 1)) (by linarith)

/-- The tail integral `∫₁^∞ {t} t^{-s-1} dt`, defined as a Mellin transform. -/
def fractTailIntegral (s : ℂ) : ℂ := mellin fractTail (-s)

theorem fractTailIntegral_eq (s : ℂ) :
    fractTailIntegral s = ∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) := by
  unfold fractTailIntegral mellin
  have h : ∀ t : ℝ, (t : ℂ) ^ (-s - 1) • fractTail t =
      (Ioi (1 : ℝ)).indicator (fun t : ℝ => ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) t := by
    intro t
    simp only [fractTail, indicator, mem_Ioi, smul_eq_mul]
    split_ifs <;> ring
  simp_rw [h]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    Ioi_inter_Ioi, sup_of_le_left zero_le_one]

theorem fractTailIntegral_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ fractTailIntegral s := by
  have h := fractTail_mellin_differentiableAt (w := -s) (by simp [hs])
  exact h.comp s differentiable_neg.differentiableAt

/-- Abel summation for the zeta function with the floor count. -/
theorem riemannZeta_eq_floor_integral {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * ∫ t in Ioi (1 : ℝ), ((⌊t⌋₊ : ℕ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖(1 : ℕ → ℂ) k‖) =O[atTop]
      fun n => (n : ℝ) ^ (1 : ℝ) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    simp [Nat.card_Icc]
  rw [← LSeries_one_eq_riemannZeta hs, LSeries_eq_mul_integral' (1 : ℕ → ℂ) zero_le_one hs hO]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp [Nat.card_Icc]

theorem fractTail_integrableOn {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi 1) := by
  have hpow : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 1)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) one_pos
  refine (integrableOn_Ioi_rpow_of_lt (a := -s.re - 1) (by linarith) one_pos).mono' ?_ ?_
  · exact (Complex.measurable_ofReal.comp measurable_fract).aestronglyMeasurable.mul
      hpow.aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun t ht => ?_
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t),
      Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    calc Int.fract t * t ^ (-s.re - 1) ≤ 1 * t ^ (-s.re - 1) := by
          gcongr
          exact (Int.fract_lt_one t).le
      _ = t ^ (-s.re - 1) := one_mul _

/-- The tail identity to the right of the pole. -/
theorem fractTailIntegral_eq_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    fractTailIntegral s = 1 / (s - 1) - riemannZeta s / s := by
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
  have hs1 : s - 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hpow : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) one_pos
  have hfr := fractTail_integrableOn (s := s) (by linarith)
  have hsplit : (∫ t in Ioi (1 : ℝ), ((⌊t⌋₊ : ℕ) : ℂ) * (t : ℂ) ^ (-(s + 1))) =
      (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s)) -
        ∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) := by
    rw [← integral_sub hpow hfr]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
    have htne : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have hfloor : ((⌊t⌋₊ : ℕ) : ℂ) = (t : ℂ) - ((Int.fract t : ℝ) : ℂ) := by
      have h1 : ((⌊t⌋₊ : ℕ) : ℝ) = ⌊t⌋ := natCast_floor_eq_intCast_floor ht0.le
      have h2 : (⌊t⌋ : ℝ) = t - Int.fract t := by
        have := Int.self_sub_floor t
        linarith
      rw [← Complex.ofReal_natCast, h1, h2, Complex.ofReal_sub]
    have hcp : (t : ℂ) ^ (-s) = (t : ℂ) * (t : ℂ) ^ (-s - 1) := by
      have h1 : (t : ℂ) * (t : ℂ) ^ (-s - 1) = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-s - 1) := by
        rw [Complex.cpow_one]
      rw [h1, ← Complex.cpow_add _ _ htne]
      congr 1
      ring
    rw [hfloor, neg_add', hcp]
    ring
  have hint : (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s)) = 1 / (s - 1) := by
    rw [integral_Ioi_cpow_of_lt (by simp; linarith) one_pos, Complex.ofReal_one, Complex.one_cpow,
      neg_div,
      show (-s + 1 : ℂ) = -(s - 1) by ring, div_neg, neg_neg]
  rw [fractTailIntegral_eq, riemannZeta_eq_floor_integral hs, hsplit, hint]
  field_simp
  ring

/-- `(s-1) ζ(s)` written through the entire completed zeta, so that it is
visibly differentiable on the right half-plane. -/
def zetaPoleProduct (s : ℂ) : ℂ :=
  ((s - 1) * completedRiemannZeta₀ s - (s - 1) / s + 1) * (Complex.Gammaℝ s)⁻¹

theorem zetaPoleProduct_eq {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    zetaPoleProduct s = (s - 1) * riemannZeta s := by
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
  have hΓ : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs
  have h1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  rw [zetaPoleProduct, riemannZeta_def_of_ne_zero hs0, completedRiemannZeta_eq]
  field_simp
  ring

theorem zetaPoleProduct_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ zetaPoleProduct s := by
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
  unfold zetaPoleProduct
  apply DifferentiableAt.mul
  · apply DifferentiableAt.add
    · apply DifferentiableAt.sub
      · exact (differentiableAt_id.sub_const 1).mul differentiable_completedZeta₀.differentiableAt
      · exact (differentiableAt_id.sub_const 1).div differentiableAt_id hs0
    · exact differentiableAt_const 1
  · exact Complex.differentiable_Gammaℝ_inv.differentiableAt

/-- The tail identity throughout the right half-plane away from the pole.
This is the analytic input for the Nyman–Beurling family. -/
theorem fractTailIntegral_eq_of_re_pos {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    fractTailIntegral s = 1 / (s - 1) - riemannZeta s / s := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  let Φ : ℂ → ℂ := fun z => z * (z - 1) * fractTailIntegral z - (z - zetaPoleProduct z)
  have hΦ : AnalyticOnNhd ℂ Φ U := by
    rw [Complex.analyticOnNhd_iff_differentiableOn hUo]
    intro z hz
    have hz' : 0 < z.re := hz
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.sub
    · exact (differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul
        (fractTailIntegral_differentiableAt hz')
    · exact differentiableAt_id.sub (zetaPoleProduct_differentiableAt hz')
  have h2 : (2 : ℂ) ∈ U := by simp [U]
  have hev : Φ =ᶠ[𝓝 (2 : ℂ)] 0 := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by simp)] with z hz
    have hz : 1 < z.re := hz
    have hz0 : z ≠ 0 := fun h => by rw [h] at hz; norm_num at hz
    have hz1 : z ≠ 1 := fun h => by rw [h] at hz; norm_num at hz
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    simp only [Φ, Pi.zero_apply]
    rw [fractTailIntegral_eq_of_one_lt hz, zetaPoleProduct_eq (by linarith) hz1]
    field_simp
    ring
  have hzero := hΦ.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc h2 hev hs
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  simp only [Φ, Pi.zero_apply] at hzero
  rw [zetaPoleProduct_eq hs hs1] at hzero
  have hkey : s * (s - 1) * fractTailIntegral s = s - (s - 1) * riemannZeta s :=
    sub_eq_zero.mp hzero
  field_simp
  linear_combination hkey

end CompactDualSpectrum

end

#print axioms CompactDualSpectrum.fractTailIntegral_eq
#print axioms CompactDualSpectrum.riemannZeta_eq_floor_integral
#print axioms CompactDualSpectrum.fractTailIntegral_eq_of_one_lt
#print axioms CompactDualSpectrum.fractTailIntegral_eq_of_re_pos
