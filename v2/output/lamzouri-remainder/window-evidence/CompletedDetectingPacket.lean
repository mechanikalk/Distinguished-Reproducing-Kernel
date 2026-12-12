import CompletedCutoffDetection
import CompletedPrimePowerError

open Set Complex

noncomputable section
namespace CompactDualSpectrum.FloorIteration

/-- A continuous tent supported on [1/2,2], of height one at t = 1. -/
def detectingTent (t : ℝ) : ℝ :=
  max (2 - t) 0 - 3 * max (1 - t) 0 + 2 * max (1/2 - t) 0

theorem detectingTent_continuous : Continuous detectingTent := by
  unfold detectingTent
  fun_prop

theorem detectingTent_nonneg (t : ℝ) : 0 ≤ detectingTent t := by
  simp only [detectingTent, max_def]
  split_ifs <;> linarith

theorem detectingTent_support : Function.support detectingTent ⊆ Icc (1/2) 2 := by
  intro t ht
  by_contra h
  change detectingTent t ≠ 0 at ht
  apply ht
  simp only [mem_Icc, not_and_or, not_le] at h
  rcases h with h | h <;> simp only [detectingTent, max_def] <;> split_ifs <;> linarith

private def unitRamp : ℝ → ℂ :=
  fun t ↦ (Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) t -
    (Ioc (0 : ℝ) 1).indicator (fun u : ℝ ↦ (u : ℂ) ^ (1 : ℂ)) t

private theorem unitRamp_value (t : ℝ) :
    unitRamp t = if 0 < t then ((max (1-t) 0 : ℝ) : ℂ) else 0 := by
  by_cases h : 0 < t
  · by_cases h1 : t ≤ 1
    · simp [unitRamp, mem_Ioc, h, h1]
    · simp [unitRamp, mem_Ioc, h, h1, max_eq_right (sub_nonpos.mpr (le_of_not_ge h1))]
  · simp [unitRamp, mem_Ioc, h]

private theorem unitRamp_hasMellin {s : ℂ} (hs : 0 < s.re) :
    HasMellin unitRamp s (1 / (s * (s+1))) := by
  have h₀ := hasMellin_one_Ioc hs
  have h₁ := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simp; linarith)
  have hc := hasMellin_sub h₀.1 h₁.1
  rw [h₀.2, h₁.2] at hc
  have hsz : s ≠ 0 := by rintro rfl; simp at hs
  have hsz1 : s + 1 ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    simp only [add_re, one_re, zero_re] at hr
    linarith
  convert hc using 1
  field_simp
  ring

private theorem detectingTent_as_ramps :
    (fun t ↦ (detectingTent t : ℂ)) =
      fun t : ℝ ↦ ((2 : ℂ) • unitRamp ((2 : ℝ)⁻¹ * t) - (3 : ℂ) • unitRamp t) +
        unitRamp (2*t) := by
  funext t
  simp only [unitRamp_value, smul_eq_mul]
  by_cases ht : 0 < t
  · simp only [if_pos ht, if_pos (mul_pos (by norm_num : (0 : ℝ) < 2⁻¹) ht),
      if_pos (mul_pos (by norm_num : (0 : ℝ) < 2) ht)]
    norm_cast
    simp only [detectingTent, max_def]
    split_ifs <;> linarith
  · have h₂ : ¬ (0 : ℝ) < 2*t := by linarith
    have hh : ¬ (0 : ℝ) < 2⁻¹*t := by linarith
    simp only [if_neg ht, if_neg h₂, if_neg hh, mul_zero, sub_zero, add_zero, ofReal_eq_zero]
    simp only [detectingTent, max_def]
    split_ifs <;> linarith

/-- The Mellin transform factors explicitly, with z = 2^s. -/
theorem detectingTent_mellin {s : ℂ} (hs : 0 < s.re) :
    mellin (fun t ↦ (detectingTent t : ℂ)) s =
      (((2 : ℂ)^s - 1) * (2 * (2 : ℂ)^s - 1)) / ((2 : ℂ)^s * s * (s+1)) := by
  have hr := unitRamp_hasMellin hs
  have half := (MellinConvergent.comp_mul_left (f := unitRamp) (s := s)
    (a := (2 : ℝ)⁻¹) (by norm_num)).mpr hr.1
  have twice := (MellinConvergent.comp_mul_left (f := unitRamp) (s := s)
    (a := (2 : ℝ)) (by norm_num)).mpr hr.1
  have hdiff := hasMellin_sub (half.const_smul (2 : ℂ)) (hr.1.const_smul (3 : ℂ))
  rw [detectingTent_as_ramps, (hasMellin_add hdiff.1 twice).2, hdiff.2,
    mellin_const_smul, mellin_const_smul,
    mellin_comp_mul_left unitRamp s (a := (2 : ℝ)⁻¹) (by norm_num),
    mellin_comp_mul_left unitRamp s (a := (2 : ℝ)) (by norm_num), hr.2]
  rw [ofReal_inv, ofReal_ofNat, Complex.inv_cpow _ _ (by simp [Real.pi_ne_zero.symm]),
    Complex.cpow_neg, inv_inv]
  simp only [smul_eq_mul]
  have hz : (2 : ℂ)^s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  have hsz : s ≠ 0 := by rintro rfl; simp at hs
  have hsz1 : s + 1 ≠ 0 := by
    intro he
    have hr' := congrArg Complex.re he
    simp only [add_re, one_re, zero_re] at hr'
    linarith
  field_simp
  ring

/-- The same fixed packet detects every complex frequency in the open right half-plane. -/
theorem detectingTent_mellin_ne_zero {s : ℂ} (hs : 0 < s.re) :
    mellin (fun t ↦ (detectingTent t : ℂ)) s ≠ 0 := by
  rw [detectingTent_mellin hs]
  have hnorm : 1 < ‖(2 : ℂ)^s‖ := by
    have h := Complex.norm_cpow_eq_rpow_re_of_pos (x := (2 : ℝ)) (by norm_num) s
    rw [ofReal_ofNat] at h
    rw [h]
    exact Real.one_lt_rpow (by norm_num) hs
  have h1 : (2 : ℂ)^s - 1 ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he, norm_one] at hnorm
    exact lt_irrefl _ hnorm
  have h2 : 2 * (2 : ℂ)^s - 1 ≠ 0 := by
    intro he
    have hv := congrArg norm (sub_eq_zero.mp he)
    rw [norm_mul, Complex.norm_ofNat, norm_one] at hv
    linarith
  apply div_ne_zero (mul_ne_zero h1 h2)
  have hsz : s ≠ 0 := by rintro rfl; simp at hs
  have hsz1 : s+1 ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    simp only [add_re, one_re, zero_re] at hr
    linarith
  exact mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))) hsz) hsz1

/-- After removing the two powers of frequency from the Mellin integral,
the detector has a uniform positive lower bound on the closed half-plane Re(s) ≥ 1/2. -/
theorem detectingTent_mellin_norm_lower {s : ℂ} (hs : 1/2 ≤ s.re) :
    1/4 ≤ ‖mellin (fun t ↦ (detectingTent t : ℂ)) s‖ * ‖s‖ * ‖s+1‖ := by
  let z := (2 : ℂ)^s
  have hz : 4/3 ≤ ‖z‖ := by
    have ha := Complex.norm_cpow_eq_rpow_re_of_pos (x := (2 : ℝ)) (by norm_num) s
    simp only [ofReal_ofNat] at ha
    change 4/3 ≤ ‖(2 : ℂ)^s‖
    rw [ha]
    calc
      4/3 ≤ Real.sqrt 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      _ = (2 : ℝ)^(1/2 : ℝ) := Real.sqrt_eq_rpow _
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs
  have ha : ‖z‖/4 ≤ ‖z-1‖ := by
    have h := norm_sub_norm_le z 1
    rw [norm_one] at h
    linarith
  have hb : 1 ≤ ‖2*z-1‖ := by
    have h := norm_sub_norm_le (2*z) 1
    rw [norm_one, norm_mul, Complex.norm_ofNat] at h
    linarith
  have hsz : s ≠ 0 := by rintro rfl; norm_num at hs
  have hsz1 : s + 1 ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    simp only [add_re, one_re, zero_re] at hr
    linarith
  calc
    1/4 ≤ (‖z-1‖ * ‖2*z-1‖) / ‖z‖ := by
      apply (le_div_iff₀ (by linarith : 0 < ‖z‖)).mpr
      have := mul_le_mul ha hb (by norm_num : (0 : ℝ) ≤ 1) (norm_nonneg _)
      linarith
    _ = _ := by
      rw [detectingTent_mellin (by linarith), norm_div, norm_mul, norm_mul, norm_mul]
      change _ = ‖z-1‖ * ‖2*z-1‖ / (‖z‖ * ‖s‖ * ‖s+1‖) * ‖s‖ * ‖s+1‖
      field_simp [norm_ne_zero_iff.mpr hsz, norm_ne_zero_iff.mpr hsz1]

/-- The sole estimate required for this explicit test is at the arithmetic phase
of one completed cutoff at each sufficiently large scale. -/
theorem riemannHypothesis_of_detectingTent_bound
    (hb : ∃ C X : ℝ, ∀ x : ℝ, max 4 X < x → ∃ N : ℕ, 2*x < (N : ℝ) ∧
      ‖completedEulerCutoff detectingTent x N‖ ≤ C*Real.sqrt x) : RiemannHypothesis :=
  riemannHypothesis_of_completed_cutoff_bound detectingTent_continuous detectingTent_support
    (fun _ hs _ _ ↦ detectingTent_mellin_ne_zero (by linarith)) hb

/-- A square-root estimate for just the signed first powers of split rational
primes, for this one explicit weight, implies the Riemann hypothesis. -/
theorem riemannHypothesis_of_detectingTent_split_bound
    (hb : ∃ C : ℝ, ∀ x : ℝ, 4 ≤ x → |splitDifference detectingTent x| ≤ C*Real.sqrt x) :
    RiemannHypothesis := by
  have hW (t : ℝ) : 0 ≤ detectingTent t ∧ detectingTent t ≤ 1 := by
    refine ⟨detectingTent_nonneg t, ?_⟩
    simp only [detectingTent, max_def]
    split_ifs <;> linarith
  have hsup : Function.support detectingTent ⊆ Ioc (1/2) 2 := by
    intro t ht
    obtain ⟨hlo, hhi⟩ := detectingTent_support ht
    exact ⟨lt_of_le_of_ne hlo (by rintro rfl; exact ht (by norm_num [detectingTent])), hhi⟩
  obtain ⟨C, hC⟩ := (gaussian_sqrt_bound_iff_split detectingTent (by norm_num) hW hsup).mpr hb
  apply riemannHypothesis_of_detectingTent_bound
  refine ⟨C, 4, fun x hx ↦ ?_⟩
  have hx4 : 4 < x := (le_max_left _ _).trans_lt hx
  obtain ⟨N, hN⟩ := exists_nat_gt (2*x)
  refine ⟨N, hN, ?_⟩
  simpa only [completedEulerCutoff, ← gaussian_difference_eq_finite_euler_window
    detectingTent_support (show 2 < x by linarith) N hN] using hC x hx4.le

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.FloorIteration.detectingTent_continuous
#print axioms CompactDualSpectrum.FloorIteration.detectingTent_nonneg
#print axioms CompactDualSpectrum.FloorIteration.detectingTent_support
#print axioms CompactDualSpectrum.FloorIteration.detectingTent_mellin
#print axioms CompactDualSpectrum.FloorIteration.detectingTent_mellin_ne_zero
#print axioms CompactDualSpectrum.FloorIteration.detectingTent_mellin_norm_lower
#print axioms CompactDualSpectrum.FloorIteration.riemannHypothesis_of_detectingTent_bound
#print axioms CompactDualSpectrum.FloorIteration.riemannHypothesis_of_detectingTent_split_bound
