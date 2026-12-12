import ManuscriptPrimeSquareBias
import GaussianOddWindow

noncomputable section
open Filter Set ArithmeticFunction
open scoped Topology
namespace CompactDualSpectrum.FloorIteration
open CompactDualHeight ArithmeticFunction.vonMangoldt

private abbrev W (t : ℝ) : ℂ := manuscriptWindow t

private theorem odd_progression_coeff (n : ℕ) :
    (if Even n then 0 else (gaussianMangoldt n : ℂ)) = 2*(residueClass (1 : ZMod 4) n : ℂ) := by
  have hm : (n : ZMod 4) = 1 ↔ n%4=1 := by
    rw [← (ZMod.val_injective 4).eq_iff,ZMod.val_natCast,ZMod.val_one_eq_one_mod]
  by_cases he : Even n
  · have hne : n%4 ≠ 1 := by have := Nat.even_iff.mp he; omega
    simp [he,residueClass,hm,hne]
  · have ho : n%2 ≠ 0 := fun h ↦ he (Nat.even_iff.mpr h)
    rw [if_neg he,gaussianMangoldt,ZMod.χ₄_nat_eq_if_mod_four,if_neg ho]
    by_cases h : n%4=1 <;> norm_num [h,residueClass,hm]

/-- The unfiltered Gaussian window is the ordinary progression window plus
the contribution of the ramified powers of two at the same physical scale. -/
theorem manuscript_gaussian_eq_progression_add_ramified {x : ℝ} (hx : 0 < x) :
    normWindowSum (fun n ↦ (gaussianMangoldt n : ℂ)) (fun t ↦ (manuscriptWindow t : ℂ)) x =
      (manuscriptProgressionWindow x : ℂ) + ramifiedWindow (fun t ↦ (manuscriptWindow t : ℂ)) x := by
  have hs : Function.support W ⊆ Icc (1/2) 2 := fun _ hy ↦ Ioc_subset_Icc_self
    (manuscriptWindow_support (Complex.ofReal_ne_zero.mp hy))
  rw [gaussian_window_eq_odd_add_ramified hs hx]
  congr 1
  simp only [oddPrimeWindow,normWindowSum,manuscriptProgressionWindow,Complex.ofReal_mul,
    Complex.ofReal_ofNat,Complex.ofReal_tsum,odd_progression_coeff, ← tsum_mul_left]
  apply tsum_congr
  intro n
  dsimp only
  ring

private theorem ramified_re_div_sqrt_limit :
    Tendsto (fun x : ℝ ↦ (ramifiedWindow W x).re / Real.sqrt x) atTop (𝓝 0) := by
  have hs : Function.support W ⊆ Icc (1/2) 2 := fun _ hy ↦ Ioc_subset_Icc_self
    (manuscriptWindow_support (Complex.ofReal_ne_zero.mp hy))
  have hW (t : ℝ) : ‖W t‖ ≤ 32 := by
    simpa only [W,Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (manuscriptWindow_nonneg t)]
      using manuscriptWindow_le_thirtyTwo t
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hlim := Real.tendsto_sqrt_atTop.inv_tendsto_atTop.const_mul (3*32*Real.log 2)
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) _ (by simpa using hlim)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _), ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans
    (ramifiedWindow_norm_le_three hs hW hx)) (Real.sqrt_nonneg _)

/-- Odd prime squares give the unit bias in the unfiltered Gaussian window
relative to ordinary split primes. Ramified powers have bounded total weight. -/
theorem manuscript_gaussian_sub_split_bias :
    Tendsto (fun x : ℝ ↦
      ((normWindowSum (fun n ↦ (gaussianMangoldt n : ℂ)) (fun t ↦ (manuscriptWindow t : ℂ)) x).re
        - splitWindow manuscriptWindow x) / Real.sqrt x) atTop (𝓝 1) := by
  have h := manuscript_prime_power_bias.add ramified_re_div_sqrt_limit
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [manuscript_gaussian_eq_progression_add_ramified hx,Complex.add_re,Complex.ofReal_re]
  ring

/-- Subtracting at adjacent scales gives the corresponding physical bias
of the signed Gaussian window relative to the ordinary split-prime sum. -/
theorem manuscript_gaussian_signed_sub_split_bias :
    Tendsto (fun x : ℝ ↦
      ((gaussianDifference (fun t ↦ (manuscriptWindow t : ℂ)) x).re -
        splitDifference manuscriptWindow x) / Real.sqrt x) atTop (𝓝 (2-Real.sqrt 2)) := by
  have h := manuscript_gaussian_sub_split_bias
  have hd := h.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))
  have H := (h.const_mul 2).sub (hd.const_mul (Real.sqrt 2))
  simp only [mul_one] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hs : splitDifference manuscriptWindow x =
      2*splitWindow manuscriptWindow x - splitWindow manuscriptWindow (2*x) := by
    rw [splitWindow_eq_of_cutoff _ manuscriptWindow_support hx (show 2*x ≤ 4*x by linarith),
      splitWindow_eq_of_cutoff _ manuscriptWindow_support (show 0 < 2*x by positivity)
        (show 2*(2*x) ≤ 4*x by linarith)]
    rfl
  rw [hs]
  dsimp only [Function.comp_apply,id_eq,gaussianDifference]
  rw [Complex.sub_re,Complex.mul_re]
  norm_num only [Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero]
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hx),ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2))]
  ring

/-- On any sequence where the centered Gaussian count is negligible at
square-root scale, the ordinary split-prime count has bias exactly -1. -/
theorem manuscript_centered_bias_on_scales {u : ℕ → ℝ} {D : ℝ}
    (hu : Tendsto u atTop atTop)
    (hG : Tendsto (fun j ↦
      ((normWindowSum (fun n ↦ (gaussianMangoldt n : ℂ)) (fun t ↦ (manuscriptWindow t : ℂ)) (u j)).re
        - D*u j) / Real.sqrt (u j)) atTop (𝓝 0)) :
    Tendsto (fun j ↦ (splitWindow manuscriptWindow (u j) - D*u j)/Real.sqrt (u j))
      atTop (𝓝 (-1)) := by
  have h := hG.sub (manuscript_gaussian_sub_split_bias.comp hu)
  rw [zero_sub] at h
  refine h.congr (fun j ↦ ?_)
  dsimp only [Function.comp_apply]
  ring

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.FloorIteration.manuscript_gaussian_eq_progression_add_ramified
#print axioms CompactDualSpectrum.FloorIteration.manuscript_gaussian_sub_split_bias
#print axioms CompactDualSpectrum.FloorIteration.manuscript_gaussian_signed_sub_split_bias

#print axioms CompactDualSpectrum.FloorIteration.manuscript_centered_bias_on_scales
