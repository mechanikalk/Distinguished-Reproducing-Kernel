import ManuscriptCompactTailRate

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace CompactDualSpectrum.FloorIteration
open CompactDualHeight

/-- The Lebesgue density on the rescaled physical shell, against the same two
logarithmic phases as the progression-one prime polynomial. -/
def manuscriptShellDensity (n : ℤ) (t : ℝ) : ℂ :=
  ((Real.sqrt t)⁻¹ : ℝ) * (2 * manuscriptOrbitPhase n (Real.log t) -
    (Real.sqrt 2 : ℂ) * manuscriptOrbitPhase n (Real.log (t/2)))

/-- Replacing the split-prime logarithmic measure by its density gives
`sqrt x * manuscriptDensityMode n` at scale `x`. -/
def manuscriptDensityMode (n : ℤ) : ℂ :=
  ∫ t : ℝ in Icc (1/2) 4, manuscriptShellDensity n t

/-- The change of variables `p = x t` gives the predicted mode with its
physical normalization on precisely the same endpoints as the prime shell. -/
theorem manuscriptDensityMode_physical {x : ℝ} (hx : 0 < x) (n : ℤ) :
    (∫ p in x/2..4*x, ((((Real.sqrt p)⁻¹ : ℝ):ℂ) *
      (2 * manuscriptOrbitPhase n (Real.log (p/x)) -
       (Real.sqrt 2 : ℂ) * manuscriptOrbitPhase n (Real.log (p/(2*x)))))) =
      (Real.sqrt x : ℂ) * manuscriptDensityMode n := by
  let f := fun p : ℝ ↦ ((((Real.sqrt p)⁻¹ : ℝ):ℂ) *
      (2 * manuscriptOrbitPhase n (Real.log (p/x)) -
       (Real.sqrt 2 : ℂ) * manuscriptOrbitPhase n (Real.log (p/(2*x)))))
  change (∫ p in x/2..4*x, f p) = _
  rw [show x/2 = (1/2)*x by ring,
    ← intervalIntegral.smul_integral_comp_mul_right f x]
  have he (t : ℝ) : f (t*x) = ((((Real.sqrt x)⁻¹ : ℝ):ℂ) * manuscriptShellDensity n t) := by
    dsimp [f, manuscriptShellDensity]
    rw [mul_div_cancel_right₀ t hx.ne', show t*x/(2*x) = t/2 by field_simp,
      mul_comm t x, Real.sqrt_mul hx.le, mul_inv_rev]
    push_cast
    ring
  simp_rw [he]
  erw [intervalIntegral.integral_const_mul (((Real.sqrt x)⁻¹ : ℝ):ℂ) (manuscriptShellDensity n)]
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
  let D := manuscriptDensityMode n
  change x • ((((Real.sqrt x)⁻¹ : ℝ):ℂ) * D) = (Real.sqrt x : ℂ) * D
  have hs : x / Real.sqrt x = Real.sqrt x :=
    (div_eq_iff (Real.sqrt_pos.mpr hx).ne').mpr (Real.mul_self_sqrt hx.le).symm
  calc
    _ = (x:ℂ) * ((((Real.sqrt x)⁻¹ : ℝ):ℂ) * D) := Complex.real_smul
    _ = _ := by rw [← mul_assoc, ← Complex.ofReal_mul, ← div_eq_mul_inv, hs]

theorem manuscriptShell_inv_sqrt_mass : (∫ t : ℝ in Icc (1/2) 4, (Real.sqrt t)⁻¹) = 4-Real.sqrt 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (1/2:ℝ)≤4)]
  calc
    _ = ∫ t : ℝ in (1/2)..4, t ^ (-(1/2:ℝ)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 4)] at ht
      change (Real.sqrt t)⁻¹ = t^(-(1/2:ℝ))
      rw [Real.rpow_neg (by linarith [ht.1] : 0 ≤ t), ← Real.sqrt_eq_rpow]
    _ = _ := by
      rw [integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -(1/2))),
        show -(1/2:ℝ)+1 = 1/2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
        Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1)]
      norm_num
      field_simp
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

/-- The constant harmonic alone carries a positive main term. The other
harmonics cancel this specific amount in the complete expansion. -/
theorem manuscriptDensityMode_zero :
    manuscriptDensityMode 0 = ((10 - 6*Real.sqrt 2 : ℝ):ℂ) := by
  simp only [manuscriptDensityMode, manuscriptShellDensity, manuscriptOrbitPhase, fourier_zero, mul_one]
  erw [integral_mul_const, integral_complex_ofReal, manuscriptShell_inv_sqrt_mass]
  push_cast
  have h : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  linear_combination h

private theorem norm_phase (n : ℤ) (v : ℝ) : ‖manuscriptOrbitPhase n v‖ = 1 :=
  Circle.norm_coe _

private theorem shellDensity_le (n : ℤ) {t : ℝ} (ht : t ∈ Icc (1/2 : ℝ) 4) :
    ‖manuscriptShellDensity n t‖ ≤ 8 := by
  have hs : (1/2:ℝ) ≤ Real.sqrt t := by
    apply Real.le_sqrt_of_sq_le
    linarith [ht.1]
  have hi : (Real.sqrt t)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith : 0 < Real.sqrt t)]
    linarith
  unfold manuscriptShellDensity
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ 2 * (‖(2:ℂ)*manuscriptOrbitPhase n (Real.log t)‖ +
        ‖(Real.sqrt 2 : ℂ)*manuscriptOrbitPhase n (Real.log (t/2))‖) :=
      mul_le_mul hi (norm_sub_le ..) (norm_nonneg _) (by norm_num)
    _ ≤ 8 := by
      simp only [norm_mul, norm_phase, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_two]
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]

private theorem continuousOn_shellDensity (n : ℤ) :
    ContinuousOn (manuscriptShellDensity n) (Icc (1/2 : ℝ) 4) := by
  intro t ht
  have ht0 : 0 < t := by linarith [ht.1]
  unfold manuscriptShellDensity manuscriptOrbitPhase
  simp only [fourier_coe_apply]
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := first | positivity | exact ht0.ne' | exact (div_pos ht0 (by norm_num)).ne' |
    exact (Real.sqrt_pos.mpr ht0).ne')

theorem norm_manuscriptDensityMode_le (n : ℤ) : ‖manuscriptDensityMode n‖ ≤ 28 := by
  unfold manuscriptDensityMode
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (C := 8)
    (isCompact_Icc (α := ℝ)).measure_lt_top (fun t ht ↦ shellDensity_le n ht)
  rw [Real.volume_real_Icc_of_le (by norm_num : (1/2:ℝ) ≤ 4)] at h
  norm_num at h ⊢
  exact h

private theorem shell_log_small {t : ℝ} (hl : 1/4 ≤ t) (hr : t ≤ 4) :
    |Real.log t| ≤ 2 := by
  have h₄ : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  refine abs_le.mpr ⟨?_, (Real.log_le_log (by linarith) hr).trans h₄⟩
  have h := Real.log_le_log (by norm_num : (0:ℝ)<1/4) hl
  rw [one_div, Real.log_inv] at h
  linarith

private theorem window_sqrt {t : ℝ} (ht : 0 < t) : manuscriptWindow t =
    (Real.sqrt t)⁻¹ * manuscriptAutocorrelation (Real.log t) := by
  rw [manuscriptWindow, logPacketWindow, if_pos ht, neg_div, Real.exp_neg,
    Real.exp_half, Real.exp_log ht]

private theorem shellDensity_hasSum {t : ℝ} (ht : t ∈ Icc (1/2 : ℝ) 4) :
    HasSum (fun n : ℤ ↦ manuscriptOrbitCoeff n * manuscriptShellDensity n t)
      (manuscriptDyadicWeight t : ℂ) := by
  have h0 : 0 < t := by linarith [ht.1]
  have h₁ := manuscriptOrbit_hasSum (u := Real.log t) (shell_log_small (by linarith [ht.1]) ht.2)
  have h₂ := manuscriptOrbit_hasSum (u := Real.log (t/2))
    (shell_log_small (by linarith [ht.1]) (by linarith [ht.2]))
  have h := ((h₁.mul_left (2:ℂ)).sub (h₂.mul_left (Real.sqrt 2 : ℂ))).mul_left
    (((Real.sqrt t)⁻¹ : ℝ):ℂ)
  convert h using 1
  · funext n
    dsimp [manuscriptShellDensity]
    ring
  · rw [manuscriptDyadicWeight, window_sqrt h0, window_sqrt (div_pos h0 (by norm_num)),
      Real.sqrt_div h0.le, inv_div]
    push_cast
    field_simp [ne_of_gt (Real.sqrt_pos.mpr h0)]

private theorem dyadic_integral_shell :
    ∫ t : ℝ in Icc (1/2) 4, (manuscriptDyadicWeight t : ℂ) = 0 := by
  have hs : Function.support manuscriptDyadicWeight ⊆ Icc (1/2 : ℝ) 4 := by
    intro t ht
    by_contra h
    have h₁ : manuscriptWindow t = 0 := by
      by_contra hw
      obtain ⟨a,b⟩ := manuscriptWindow_support hw
      exact h ⟨a.le, by linarith⟩
    have h₂ : manuscriptWindow (t / 2) = 0 := by
      by_contra hw
      obtain ⟨a,b⟩ := manuscriptWindow_support hw
      exact h ⟨by linarith, by linarith⟩
    exact ht (by simp [manuscriptDyadicWeight,h₁,h₂])
  have hz (t : ℝ) (ht : t ∉ Icc (1/2 : ℝ) 4) : manuscriptDyadicWeight t = 0 :=
    Function.notMem_support.mp (fun h ↦ ht (hs h))
  have he : ∫ t : ℝ in Ioi 0, manuscriptDyadicWeight t = ∫ t : ℝ, manuscriptDyadicWeight t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ hz t (fun h ↦ ht (by
      change 0 < t; linarith [h.1]))
  rw [integral_complex_ofReal, setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← he, manuscript_dyadic_mass_zero, Complex.ofReal_zero]

/-- The complete compact expansion cancels the continuum prime-density main
term exactly, although the zero mode by itself has a nonzero density. -/
theorem manuscriptDensityMode_hasSum_zero :
    HasSum (fun n : ℤ ↦ manuscriptOrbitCoeff n * manuscriptDensityMode n) 0 := by
  let F := fun (n : ℤ) (t : ℝ) ↦ manuscriptOrbitCoeff n * manuscriptShellDensity n t
  let S : Set ℝ := Icc (1/2) 4
  have hF (n : ℤ) : IntegrableOn (F n) S :=
    ((continuousOn_shellDensity n).integrableOn_Icc).const_mul _
  have hb (n : ℤ) : ∫ t in S, ‖F n t‖ ≤ 28 * ‖manuscriptOrbitCoeff n‖ := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun t ↦ ‖F n t‖)
      (C := ‖manuscriptOrbitCoeff n‖ * 8) (isCompact_Icc (α := ℝ)).measure_lt_top
      (fun t ht ↦ by simpa only [Real.norm_of_nonneg (norm_nonneg _), F, norm_mul] using
        mul_le_mul_of_nonneg_left (shellDensity_le n ht) (norm_nonneg (manuscriptOrbitCoeff n)))
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      Real.volume_real_Icc_of_le (by norm_num : (1/2:ℝ) ≤ 4)] at h
    dsimp [S]
    linarith
  have hsum := hasSum_integral_of_summable_integral_norm (μ := volume.restrict S) hF
    (.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hb
      (summable_manuscriptOrbitCoeff.mul_left 28))
  have hval : (∫ t in S, ∑' n, F n t) = 0 := by
    rw [← dyadic_integral_shell]
    apply setIntegral_congr_fun measurableSet_Icc
    exact fun _ ht ↦ (shellDensity_hasSum ht).tsum_eq
  rw [hval] at hsum
  have he (n : ℤ) : (∫ t in S, F n t) = manuscriptOrbitCoeff n * manuscriptDensityMode n :=
    integral_const_mul _ _
  simpa only [he] using hsum

/-- The common continuum contribution of the retained band at scale `x`. -/
def manuscriptCompactMainTerm (x : ℝ) : ℂ :=
  (Real.sqrt x : ℂ) * ∑ n ∈ manuscriptOrbitBand (manuscriptOrbitDepth x),
    manuscriptOrbitCoeff n * manuscriptDensityMode n

/-- Subtract the continuum term separately in every retained prime mode. -/
def manuscriptCompactCenteredSum (x : ℝ) : ℂ :=
  ∑ n ∈ manuscriptOrbitBand (manuscriptOrbitDepth x), manuscriptOrbitCoeff n *
    (manuscriptOrbitPrimeMode x n - (Real.sqrt x : ℂ) * manuscriptDensityMode n)

theorem manuscriptCompactCenteredSum_eq (x : ℝ) :
    manuscriptCompactCenteredSum x = manuscriptCompactPrimeSum x - manuscriptCompactMainTerm x := by
  unfold manuscriptCompactCenteredSum manuscriptCompactPrimeSum manuscriptCompactMainTerm
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intros
  ring

/-- For an arbitrary finite set of modes, the continuum contribution is
controlled by the coefficient mass left outside that set. -/
theorem manuscriptDensityMode_partial_bound (F : Finset ℤ) :
    ‖∑ n ∈ F, manuscriptOrbitCoeff n * manuscriptDensityMode n‖ ≤
      28 * ∑' n : {j : ℤ // j ∉ F}, ‖manuscriptOrbitCoeff n.val‖ := by
  let f := fun n : ℤ ↦ manuscriptOrbitCoeff n * manuscriptDensityMode n
  have h := manuscriptDensityMode_hasSum_zero
  have hs : Summable f := h.summable
  have hc := hs.sum_add_tsum_subtype_compl F
  rw [show ∑' n, f n = 0 from h.tsum_eq] at hc
  have he : ∑ n ∈ F, f n = -(∑' n : {j : ℤ // j ∉ F}, f n.val) := eq_neg_of_add_eq_zero_left hc
  change ‖∑ n ∈ F, f n‖ ≤ _
  rw [he, norm_neg]
  have ht := hs.norm.subtype (↑F : Set ℤ)ᶜ
  apply (norm_tsum_le_tsum_norm ht).trans
  rw [← tsum_mul_left]
  apply ht.tsum_le_tsum _ ((summable_manuscriptOrbitCoeff.subtype (↑F : Set ℤ)ᶜ).mul_left 28)
  intro n
  change ‖manuscriptOrbitCoeff n.val * manuscriptDensityMode n.val‖ ≤ 28 * ‖manuscriptOrbitCoeff n.val‖
  rw [norm_mul, mul_comm (28:ℝ)]
  exact mul_le_mul_of_nonneg_left (norm_manuscriptDensityMode_le _) (norm_nonneg _)

/-- On any admissible band, its summed continuum contribution is already an
inverse-square tail, including the physical factor `sqrt x`. -/
theorem manuscriptCompactMainTerm_bound {x : ℝ} (hx : 0 < x) (k : ℕ) (hk : 2 ≤ k)
    (hcut : Real.sqrt x ≤ (2:ℝ)^(k^2)) :
    ‖(Real.sqrt x : ℂ) * ∑ n ∈ manuscriptOrbitBand k,
        manuscriptOrbitCoeff n * manuscriptDensityMode n‖ ≤
      28 * ∑' n : {j : ℤ // j ∉ manuscriptOrbitBand k}, 1/(n.val:ℝ)^2 := by
  let F := manuscriptOrbitBand k
  have hr : Summable (fun n : ℤ ↦ 1/(n:ℝ)^2) := Real.summable_one_div_int_pow.mpr (by norm_num)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_pos.mpr hx).le]
  apply (mul_le_mul_of_nonneg_left (manuscriptDensityMode_partial_bound F) (Real.sqrt_nonneg x)).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← tsum_mul_left]
  exact ((summable_manuscriptOrbitCoeff.subtype (↑F : Set ℤ)ᶜ).mul_left _).tsum_le_tsum
    (fun n ↦ manuscriptOrbitCoeff_bound_outside_band hk hcut n.property) (hr.subtype _)

/-- Even before dividing by any additional power of `x`, the continuum
contribution of the canonical finite band tends to zero. -/
theorem tendsto_manuscriptCompactMainTerm :
    Tendsto manuscriptCompactMainTerm atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hlim := ((tendsto_tsum_compl_atTop_zero (fun n : ℤ ↦ 1/(n:ℝ)^2)).comp
    tendsto_manuscriptOrbitBand).const_mul 28
  apply squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) _ (by simpa using hlim)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simpa only [manuscriptCompactMainTerm, one_div] using
    manuscriptCompactMainTerm_bound hx (manuscriptOrbitDepth x) (le_max_left ..)
      (manuscriptOrbitDepth_covers hx)

/-- For the actual split primes, the centered finite modes recover the signed
dyadic discrepancy at square-root normalization with an error tending to zero. -/
theorem tendsto_manuscriptCompactCenteredSum_sub_normalized :
    Tendsto (fun x : ℝ ↦ manuscriptCompactCenteredSum x -
      ((splitDifference manuscriptWindow x / Real.sqrt x : ℝ):ℂ)) atTop (𝓝 0) := by
  have h := tendsto_manuscriptCompactPrimeSum_sub_normalized.sub tendsto_manuscriptCompactMainTerm
  rw [sub_zero] at h
  refine h.congr (fun x ↦ ?_)
  rw [manuscriptCompactCenteredSum_eq]
  ring

/-- On the scale of the original prime count, the density contribution
of the entire retained band still tends to zero. -/
theorem tendsto_sqrt_mul_manuscriptCompactMainTerm :
    Tendsto (fun x : ℝ ↦ (Real.sqrt x : ℂ) * manuscriptCompactMainTerm x) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hlim := tendsto_manuscriptOrbitCoeff_scale_mul_tail.const_mul 28
  apply squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) _ (by simpa using hlim)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  unfold manuscriptCompactMainTerm
  rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt hx.le,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le]
  apply (mul_le_mul_of_nonneg_left (manuscriptDensityMode_partial_bound _) hx.le).trans_eq
  ring

/-- Subtracting the continuum in every mode preserves the original signed
prime sum with absolute reconstruction error tending to zero. -/
theorem tendsto_manuscriptCompactCenteredSum_absolute_error :
    Tendsto (fun x : ℝ ↦ (splitDifference manuscriptWindow x : ℂ) -
      (Real.sqrt x : ℂ)*manuscriptCompactCenteredSum x) atTop (𝓝 0) := by
  have h := tendsto_manuscriptCompactPrimeSum_absolute_error.add tendsto_sqrt_mul_manuscriptCompactMainTerm
  rw [add_zero] at h
  refine h.congr fun x ↦ ?_
  rw [manuscriptCompactCenteredSum_eq]
  ring

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.FloorIteration.manuscriptDensityMode_hasSum_zero
#print axioms CompactDualSpectrum.FloorIteration.manuscriptCompactMainTerm_bound
#print axioms CompactDualSpectrum.FloorIteration.tendsto_manuscriptCompactMainTerm
#print axioms CompactDualSpectrum.FloorIteration.tendsto_manuscriptCompactCenteredSum_sub_normalized

#print axioms CompactDualSpectrum.FloorIteration.tendsto_sqrt_mul_manuscriptCompactMainTerm
#print axioms CompactDualSpectrum.FloorIteration.manuscriptDensityMode_zero
#print axioms CompactDualSpectrum.FloorIteration.manuscriptDensityMode_physical

#print axioms CompactDualSpectrum.FloorIteration.tendsto_manuscriptCompactCenteredSum_absolute_error
