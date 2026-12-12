import TiltedPacketHeight
import GaussianPrimeWindowMellin
import Mathlib.Analysis.Convex.Deriv

open Filter Set
open scoped Topology

namespace CompactDualHeight

private theorem sinh_scaled_le {h a : ℝ} (hh : 0 ≤ h) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Real.sinh (h*a) ≤ a * Real.sinh h := by
  have hc : ConvexOn ℝ (Ici 0) Real.sinh := by
    apply convexOn_of_deriv2_nonneg' (convex_Ici _) Real.differentiable_sinh.differentiableOn
    · rw [Real.deriv_sinh]
      exact Real.differentiable_cosh.differentiableOn
    · intro x hx
      simpa [Function.iterate_succ_apply', Real.deriv_sinh, Real.deriv_cosh] using Real.sinh_nonneg_iff.mpr hx
  have hbound := hc.2 (show h ∈ Ici 0 from hh) (show (0:ℝ) ∈ Ici 0 by simp) ha
    (sub_nonneg.mpr ha') (show a+(1-a)=1 by ring)
  simpa [smul_eq_mul, mul_comm a h] using hbound

private theorem pair_real_ge_one {h a : ℝ} (hh : 0 < h) (ha : 0 ≤ a) (ha' : a ≤ 1/2) :
    1 ≤ ‖tilted h (1+(a:ℂ)) * tilted h (1-(a:ℂ))‖ := by
  have hs := Real.sinh_pos_iff.mpr hh
  have hp : 0 < 1+a := by linarith
  have hm : 0 < 1-a := by linarith
  have hproduct : Real.sinh (h*(1+a)) * Real.sinh (h*(1-a)) =
      Real.sinh h ^ 2 - Real.sinh (h*a) ^ 2 := by
    rw [mul_add, mul_sub, mul_one, Real.sinh_add, Real.sinh_sub]
    linear_combination Real.sinh h ^ 2 * Real.cosh_sq_sub_sinh_sq (h*a) -
      Real.sinh (h*a) ^ 2 * Real.cosh_sq_sub_sinh_sq h
  have hcore := pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr (mul_nonneg hh.le ha))
    (sinh_scaled_le hh.le ha (by linarith : a ≤ 1)) 2
  let P := Real.sinh (h*(1+a)) / ((1+a)*Real.sinh h) *
    (Real.sinh (h*(1-a)) / ((1-a)*Real.sinh h))
  have hP : 1 ≤ P := by
    dsimp [P]
    rw [div_mul_div_comm, one_le_div (mul_pos (mul_pos hp hs) (mul_pos hm hs)), hproduct]
    nlinarith
  have he : tilted h (1+(a:ℂ)) * tilted h (1-(a:ℂ)) = (P : ℂ) := by
    dsimp [tilted, P]
    push_cast
    rfl
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hP)]
  exact hP

/-- The original paired box never loses gain at a real point of the strip. -/
theorem boxResponse_real_gain (a : ℝ) (ha : |a| ≤ 1/2) :
    1 ≤ ‖boxResponse (a:ℂ)‖ := by
  have hpair (i : ℕ) : 1 ≤ ‖pairedBox i (a:ℂ)‖ := by
    have hh : 0 < boxWidth i := by unfold boxWidth; positivity
    obtain h | h := le_total 0 a
    · exact pair_real_ge_one hh h (le_trans (le_abs_self _) ha)
    · have h' := pair_real_ge_one hh (neg_nonneg.mpr h) (le_trans (neg_le_abs _) ha)
      simpa [pairedBox, sub_eq_add_neg, mul_comm] using h'
  have ht := (multipliable_pairedBox (a:ℂ) (by simpa using ha)).tendsto_prod_tprod_nat.norm
  apply ge_of_tendsto ht
  exact Eventually.of_forall fun k ↦ by
    rw [norm_prod]
    exact Finset.one_le_prod (fun i _ ↦ hpair i)

/-- Translation by the candidate ordinate puts its response on the real axis,
uniformly in height. -/
theorem boxResponse_gain_at_ordinate (z : ℂ) (h : |z.re| ≤ 1/2) :
    1 ≤ ‖boxResponse (z - (z.im : ℂ)*Complex.I)‖ := by
  rw [show z - (z.im : ℂ)*Complex.I = (z.re:ℂ) by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]]
  exact boxResponse_real_gain z.re h

/-- At a high ordinate, the original upper bound is strictly below the
squared gain obtained by centering the packet at that ordinate. -/
theorem centered_gain_exceeds_height_bound (z : ℂ) (h : |z.re| ≤ 1/2)
    (hγ : (2:ℝ)^24 ≤ |z.im|) :
    1 / ((2:ℝ)^712 * |z.im|^2) < ‖boxResponse (z - (z.im:ℂ)*Complex.I)‖^2 := by
  have h1 : 1 ≤ |z.im| := le_trans (by norm_num : (1:ℝ) ≤ 2^24) hγ
  have h2 : 1 ≤ |z.im|^2 := one_le_pow₀ h1
  have hd : 1 < (2:ℝ)^712 * |z.im|^2 := calc
    1 < (2:ℝ)^712 := one_lt_pow₀ (by norm_num) (by decide)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) h2
  exact ((div_lt_one (zero_lt_one.trans hd)).mpr hd).trans_le
    (one_le_pow₀ (boxResponse_gain_at_ordinate z h))

/-- The dyadic factor also gives a quantitative lower bound on the
absolute residue weight at the selected frequency. -/
theorem centered_dyadic_weight_lower (s : ℂ) (h : |(s-1/2).re| ≤ 1/2) :
    2 - (2:ℝ)^s.re ≤
      ‖((2:ℂ) - (2:ℂ)^s) * boxResponse ((s-1/2) - ((s-1/2).im:ℂ)*Complex.I)^2‖ := by
  have hd := norm_sub_norm_le (2:ℂ) ((2:ℂ)^s)
  have he : ‖(2:ℂ)^s‖ = (2:ℝ)^s.re :=
    Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : 0 < (2:ℝ)) s
  rw [Complex.norm_ofNat, he] at hd
  rw [norm_mul, norm_pow]
  exact hd.trans (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (boxResponse_gain_at_ordinate _ h)))

end CompactDualHeight

namespace CompactDualSpectrum

/-- Modulating the norm window moves its Mellin argument by the imaginary shift. -/
noncomputable def frequencyWindow (W : ℝ → ℂ) (γ y : ℝ) : ℂ :=
  (y:ℂ)^(-(γ:ℂ)*Complex.I) * W y

theorem norm_frequencyWindow (W : ℝ → ℂ) (γ : ℝ) {y : ℝ} (hy : 0 < y) :
    ‖frequencyWindow W γ y‖ = ‖W y‖ := by
  rw [frequencyWindow, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
  simp [Complex.mul_re]

theorem mellin_frequencyWindow (W : ℝ → ℂ) (γ : ℝ) (s : ℂ) :
    mellin (frequencyWindow W γ) s = mellin W (s - (γ:ℂ)*Complex.I) := by
  change mellin (fun t : ℝ ↦ (t:ℂ)^(-(γ:ℂ)*Complex.I) * W t) s = _
  simpa [sub_eq_add_neg, neg_mul] using
    mellin_cpow_smul W s (-(γ:ℂ)*Complex.I)

/-- In the arithmetic Dirichlet series the zeta factors stay at s. Only the
packet transform is translated when its norm weight is modulated. -/
theorem gaussian_frequency_window_mellin (W : ℝ → ℂ) (γ : ℝ) {a b : ℝ}
    (ha : 0 < a) (hW : ContinuousOn W (Icc a b)) (hsupp : Function.support W ⊆ Icc a b)
    {s : ℂ} (hs : 1 < s.re) :
    let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
    let S := normWindowSum (fun n ↦ (gaussianMangoldt n : ℂ)) (frequencyWindow W γ)
    mellin (fun x ↦ 2*S x - S (2*x)) (-s) =
      ((2:ℂ)-(2:ℂ)^s) * mellin W (s - (γ:ℂ)*Complex.I) *
      (-deriv (fun z ↦ riemannZeta z * χ.LFunction z) s / (riemannZeta s * χ.LFunction s)) := by
  have hc : ContinuousOn (frequencyWindow W γ) (Icc a b) := by
    apply ContinuousOn.mul _ hW
    intro y hy
    exact (Complex.continuousAt_ofReal_cpow_const y _ (.inr (ha.trans_le hy.1).ne')).continuousWithinAt
  have hsup : Function.support (frequencyWindow W γ) ⊆ Icc a b :=
    (Function.support_mul_subset_right _ _).trans hsupp
  simpa only [mellin_frequencyWindow] using gaussian_dyadic_window_mellin (frequencyWindow W γ) ha hc hsup hs

end CompactDualSpectrum

#print axioms CompactDualHeight.boxResponse_gain_at_ordinate
#print axioms CompactDualHeight.centered_gain_exceeds_height_bound
#print axioms CompactDualHeight.centered_dyadic_weight_lower
#print axioms CompactDualSpectrum.norm_frequencyWindow
#print axioms CompactDualSpectrum.gaussian_frequency_window_mellin
