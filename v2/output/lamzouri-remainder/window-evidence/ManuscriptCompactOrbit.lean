import ManuscriptSplitDensity
import Mathlib.Analysis.Fourier.PoissonSummation

noncomputable section
open Real Function Set Filter MeasureTheory FourierTransform
open scoped Topology ContDiff FourierTransform SchwartzMap

namespace CompactDualSpectrum.FloorIteration
open CompactDualHeight

private def logOrbitTest : 𝓢(ℝ, ℂ) :=
  let R t := (manuscriptAutocorrelation t : ℂ)
  have h : HasCompactSupport (fun t : ℝ ↦ R (4*t)) := by
    have hs : Function.support (fun t : ℝ ↦ manuscriptAutocorrelation (4*t)) ⊆ Icc (-1) 1 := by
      intro t ht
      obtain ⟨h₁,h₂⟩ := manuscriptAutocorrelation_support ht
      exact ⟨by linarith, by linarith⟩
    exact (compact_of_support_interval hs).comp_left (g := fun x : ℝ ↦ (x : ℂ)) rfl
  h.toSchwartzMap ((Complex.ofRealCLM.contDiff.comp manuscriptAutocorrelation_contDiff).comp
    (contDiff_const.mul contDiff_id))

/-- The Fourier coefficient for the period-four log autocorrelation. -/
def manuscriptOrbitCoeff (n : ℤ) : ℂ :=
  (1/4) * boxResponse (((-2*Real.pi*(n:ℝ)/4 : ℝ) : ℂ) * Complex.I)^2

private theorem logOrbitTest_fourier (n : ℤ) : 𝓕 logOrbitTest n = manuscriptOrbitCoeff n := by
  let z := (((-2*Real.pi*(n:ℝ)/4 : ℝ) : ℂ) * Complex.I)
  have hL := manuscriptAutocorrelation_laplace z (by simp [z])
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  calc
    _ = ∫ t : ℝ, laplaceIntegrand z manuscriptAutocorrelation (4*t) := by
      apply integral_congr_ae
      refine .of_forall fun t ↦ ?_
      change Complex.exp _ * _ = Complex.exp _ * _
      congr 2
      simp only [z]
      push_cast
      ring
    _ = |(4:ℝ)⁻¹| • ∫ t : ℝ, laplaceIntegrand z manuscriptAutocorrelation t :=
      Measure.integral_comp_mul_left _ _
    _ = _ := by
      rw [hL, Complex.real_smul]
      norm_num [manuscriptOrbitCoeff,z]

/-- The compact frequencies are absolutely summable. -/
theorem summable_manuscriptOrbitCoeff : Summable fun n : ℤ ↦ ‖manuscriptOrbitCoeff n‖ := by
  have h := (𝓕 logOrbitTest).isBigO_cocompact_rpow (-2)
  have hs : Summable fun n : ℤ ↦ 𝓕 logOrbitTest n :=
    summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      (h.comp_tendsto Int.tendsto_coe_cofinite)
  simpa only [logOrbitTest_fourier] using hs.norm

/-- Every polynomial moment of the compact spectral coefficients is summable.
This supplies bounds for tails at growing frequency cutoffs. -/
theorem summable_manuscriptOrbitCoeff_moment (k : ℕ) :
    Summable (fun n : ℤ ↦ |(n:ℝ)|^k * ‖manuscriptOrbitCoeff n‖) := by
  let g : 𝓢(ℝ, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun t : ℝ ↦ t^k) (𝓕 logOrbitTest)
  have hg : Summable fun n : ℤ ↦ g n := summable_of_isBigO
    (Real.summable_abs_int_rpow one_lt_two)
    ((g.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)
  have htemp : (fun t : ℝ ↦ t^k).HasTemperateGrowth := by fun_prop
  apply hg.norm.congr
  intro n
  simp only [g, SchwartzMap.smulLeftCLM_apply_apply htemp, norm_smul, norm_pow,
    Real.norm_eq_abs, logOrbitTest_fourier]

private theorem imag_response_real (t : ℝ) : ∃ a : ℝ, boxResponse ((t:ℂ)*Complex.I) = a := by
  let z := (t:ℂ)*Complex.I
  have hz : |z.re| ≤ 1/2 := by simp [z]
  apply Complex.conj_eq_iff_real.mp
  change (starRingEnd ℂ) (boxResponse z) = boxResponse z
  calc
    _ = (starRingEnd ℂ) (∫ y, laplaceIntegrand z manuscriptPacket y) :=
      congrArg _ (manuscriptPacket_laplace z hz).symm
    _ = ∫ y, (starRingEnd ℂ) (laplaceIntegrand z manuscriptPacket y) :=
      (integral_conj (f := laplaceIntegrand z manuscriptPacket)).symm
    _ = ∫ y : ℝ, laplaceIntegrand (-z) manuscriptPacket y := by
      apply integral_congr_ae
      refine .of_forall fun y ↦ ?_
      simp [laplaceIntegrand, z, ← Complex.exp_conj]
    _ = boxResponse (-z) := manuscriptPacket_laplace _ (by simpa only [Complex.neg_re, abs_neg] using hz)
    _ = boxResponse z := by
      unfold boxResponse
      congr 1
      ext i
      simp [pairedBox, sub_eq_add_neg, mul_comm]

/-- Each compact spectral weight is real and nonnegative. -/
theorem manuscriptOrbitCoeff_eq_norm (n : ℤ) :
    manuscriptOrbitCoeff n = (‖manuscriptOrbitCoeff n‖ : ℂ) := by
  obtain ⟨a, ha⟩ := imag_response_real (-2*Real.pi*(n:ℝ)/4)
  rw [manuscriptOrbitCoeff, ha]
  have h : (0:ℝ) ≤ (1/4)*a^2 := by positivity
  have hh : (((1/4)*a^2 : ℝ) : ℂ) = (‖(((1/4)*a^2 : ℝ):ℂ)‖ : ℂ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h]
  push_cast at hh
  exact hh

/-- The phase on the compact circle obtained by reducing log scale modulo four. -/
def manuscriptOrbitPhase (n : ℤ) (u : ℝ) : ℂ :=
  _root_.fourier n ((u/4 : ℝ) : UnitAddCircle)

/-- On the full prime shell the periodic copies of the manuscript packet have
disjoint support. Poisson summation therefore recovers its actual autocorrelation. -/
theorem manuscriptOrbit_hasSum {u : ℝ} (hu : |u| ≤ 2) :
    HasSum (fun n : ℤ ↦ manuscriptOrbitCoeff n * manuscriptOrbitPhase n u)
      (manuscriptAutocorrelation u : ℂ) := by
  have hs : Summable (fun n : ℤ ↦ manuscriptOrbitCoeff n * manuscriptOrbitPhase n u) := by
    apply Summable.of_norm
    have hn (n : ℤ) : ‖manuscriptOrbitPhase n u‖ = 1 := Circle.norm_coe _
    simpa only [norm_mul, hn, mul_one] using summable_manuscriptOrbitCoeff
  apply hs.hasSum_iff.mpr
  have hp := logOrbitTest.tsum_eq_tsum_fourier (u/4)
  simp only [logOrbitTest_fourier] at hp
  unfold manuscriptOrbitPhase
  rw [← hp]
  calc
    _ = logOrbitTest (u/4 + ((0 : ℤ) : ℝ)) := by
      apply tsum_eq_single 0
      intro n hn
      change (manuscriptAutocorrelation (4*(u/4+n)) : ℂ) = 0
      apply Complex.ofReal_eq_zero.mpr
      apply Function.notMem_support.mp
      intro h
      obtain ⟨h₁,h₂⟩ := manuscriptAutocorrelation_support h
      rcases lt_or_gt_of_ne hn with hn | hn
      · have ht : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
        linarith [(abs_le.mp hu).2]
      · have ht : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        linarith [(abs_le.mp hu).1]
    _ = _ := by change (manuscriptAutocorrelation _ : ℂ) = _; congr 2; push_cast; ring

/-- The mass of the positive compact spectral measure is the autocorrelation
at zero displacement. -/
theorem manuscriptOrbit_mass :
    ∑' n : ℤ, ‖manuscriptOrbitCoeff n‖ = manuscriptAutocorrelation 0 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_tsum]
  simpa only [← manuscriptOrbitCoeff_eq_norm, manuscriptOrbitPhase, zero_div,
    AddCircle.coe_zero, fourier_eval_zero, mul_one] using
    (manuscriptOrbit_hasSum (u := 0) (by norm_num)).tsum_eq

/-- Every phase of the compact circle is bounded by its zero-displacement
covariance, with the exact mass of the manuscript's spectral coefficients. -/
theorem manuscriptOrbit_phase_bound (u : ℝ) :
    ‖∑' n : ℤ, manuscriptOrbitCoeff n * manuscriptOrbitPhase n u‖ ≤ manuscriptAutocorrelation 0 := by
  have hn (n : ℤ) : ‖manuscriptOrbitPhase n u‖ = 1 := Circle.norm_coe _
  have he (n : ℤ) : ‖manuscriptOrbitCoeff n * manuscriptOrbitPhase n u‖ =
      ‖manuscriptOrbitCoeff n‖ := by rw [norm_mul, hn, mul_one]
  have hs : Summable fun n : ℤ ↦ ‖manuscriptOrbitCoeff n * manuscriptOrbitPhase n u‖ := by
    simpa only [he] using summable_manuscriptOrbitCoeff
  exact (norm_tsum_le_tsum_norm hs).trans_eq ((tsum_congr he).trans manuscriptOrbit_mass)

/-- Only the primes in this shell occur in either dyadic window. -/
def manuscriptPrimeShell (x : ℝ) : Finset ℕ :=
  (PrimeTorus.splitPrimes ⌊4*x⌋₊).filter fun p ↦ x/2 ≤ p

private theorem abs_log_shell {y : ℝ} (h₁ : 1/4 ≤ y) (h₂ : y ≤ 4) : |Real.log y| ≤ 2 := by
  have h₄ : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hy : 0 < y := by linarith
  refine abs_le.mpr ⟨?_, (Real.log_le_log hy h₂).trans h₄⟩
  have h := Real.log_le_log (by norm_num : (0:ℝ)<1/4) h₁
  rw [one_div, Real.log_inv] at h
  linarith

private theorem shell_properties {x : ℝ} (hx : 0 < x) {p : ℕ} (hp : p ∈ manuscriptPrimeShell x) :
    0 < (p : ℝ) ∧ |Real.log (p/x)| ≤ 2 ∧ |Real.log (p/(2*x))| ≤ 2 := by
  obtain ⟨hs, hlo⟩ := Finset.mem_filter.mp hp
  have hhi : (p:ℝ) ≤ 4*x :=
    (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hs).1).2
  refine ⟨by linarith, abs_log_shell ((le_div_iff₀ hx).mpr (by linarith))
    ((div_le_iff₀ hx).mpr hhi), abs_log_shell ?_ ?_⟩
  · apply (le_div_iff₀ (by positivity)).mpr
    linarith
  · apply (div_le_iff₀ (by positivity)).mpr
    linarith

private theorem manuscript_normalized_prime {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    2 * Real.log p * manuscriptDyadicWeight (p / x) / Real.sqrt x =
    (2 * Real.log p / Real.sqrt p) *
      (2 * manuscriptAutocorrelation (Real.log (p/x)) -
        Real.sqrt 2 * manuscriptAutocorrelation (Real.log (p/(2*x)))) := by
  have hs (a : ℝ) (ha : 0 < a) : manuscriptWindow (p/a) =
      (Real.sqrt a / Real.sqrt p) * manuscriptAutocorrelation (Real.log (p/a)) := by
    rw [manuscriptWindow, logPacketWindow, if_pos (div_pos hp ha), neg_div,
      Real.exp_neg, Real.exp_half, Real.exp_log (div_pos hp ha), Real.sqrt_div hp.le, inv_div]
  rw [manuscriptDyadicWeight, show p/x/2 = p/(2*x) by ring, hs x hx, hs _ (by positivity),
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hx), ne_of_gt (Real.sqrt_pos.mpr hp)]

private theorem manuscript_split_shell {x : ℝ} (hx : 0 < x) :
    splitDifference manuscriptWindow x / Real.sqrt x =
      ∑ p ∈ manuscriptPrimeShell x, (2*Real.log p / Real.sqrt p) *
        (2*manuscriptAutocorrelation (Real.log (p/x)) -
          Real.sqrt 2 * manuscriptAutocorrelation (Real.log (p/(2*x)))) := by
  rw [manuscript_split_sum, Finset.sum_div, manuscriptPrimeShell, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  by_cases hlo : x/2 ≤ p
  · rw [if_pos hlo]
    exact manuscript_normalized_prime (by linarith) hx
  · rw [if_neg hlo]
    have hw (y : ℝ) (hy : y ≤ 1/2) : manuscriptWindow y = 0 :=
      Function.notMem_support.mp fun h ↦ (not_lt_of_ge hy) (manuscriptWindow_support h).1
    have hy : (p:ℝ)/x ≤ 1/2 := (div_le_iff₀ hx).mpr (by linarith)
    simp [manuscriptDyadicWeight, hw _ hy, hw _ (show (p:ℝ)/x/2 ≤ 1/2 by linarith)]

/-- The split-prime polynomial coupled to compact frequency `n`. Both phases
are evaluated on exactly the same physical prime shell. -/
def manuscriptOrbitPrimeMode (x : ℝ) (n : ℤ) : ℂ :=
  ∑ p ∈ manuscriptPrimeShell x, ((2*Real.log p / Real.sqrt p : ℝ) : ℂ) *
    (2*manuscriptOrbitPhase n (Real.log (p/x)) -
      (Real.sqrt 2 : ℂ) * manuscriptOrbitPhase n (Real.log (p/(2*x))))

private theorem manuscriptOrbitPhase_add (n : ℤ) (u v : ℝ) :
    manuscriptOrbitPhase n (u+v) = manuscriptOrbitPhase n u * manuscriptOrbitPhase n v := by
  simp only [manuscriptOrbitPhase, fourier_coe_apply, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_ofNat, Complex.ofReal_one, div_one, ← Complex.exp_add]
  congr 1
  ring

/-- Each compact frequency samples a split-prime Dirichlet polynomial. All
dependence on the two dyadic phase shifts is explicit outside the prime sum. -/
theorem manuscriptOrbitPrimeMode_eq {x : ℝ} (hx : 0 < x) (n : ℤ) :
    manuscriptOrbitPrimeMode x n =
      (2 - (Real.sqrt 2 : ℂ) * manuscriptOrbitPhase n (-Real.log 2)) *
      manuscriptOrbitPhase n (-Real.log x) *
        ∑ p ∈ manuscriptPrimeShell x, ((2*Real.log p / Real.sqrt p : ℝ) : ℂ) *
          manuscriptOrbitPhase n (Real.log p) := by
  rw [manuscriptOrbitPrimeMode, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hp0 := (shell_properties hx hp).1
  have hd : Real.log ((p:ℝ)/(2*x)) = (Real.log (p:ℝ) + -Real.log x) + -Real.log 2 := by
    rw [Real.log_div hp0.ne' (by positivity), Real.log_mul (by norm_num) hx.ne']
    ring
  rw [hd, show Real.log ((p:ℝ)/x) = Real.log (p:ℝ) + -Real.log x by
    rw [Real.log_div hp0.ne' hx.ne', sub_eq_add_neg]]
  simp only [manuscriptOrbitPhase_add]
  ring

/-- Poisson summation of the periodized physical packet gives the exact
normalized ordinary split-prime sum at its prescribed arithmetic phase. -/
theorem manuscriptOrbit_split_hasSum {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℤ ↦ manuscriptOrbitCoeff n * manuscriptOrbitPrimeMode x n)
      ((splitDifference manuscriptWindow x / Real.sqrt x : ℝ) : ℂ) := by
  rw [manuscript_split_shell hx]
  push_cast
  simp only [manuscriptOrbitPrimeMode, Finset.mul_sum]
  apply hasSum_sum
  intro p hp
  obtain ⟨_,h₁,h₂⟩ := shell_properties hx hp
  have h := (((manuscriptOrbit_hasSum h₁).mul_left (2 : ℂ)).sub
      ((manuscriptOrbit_hasSum h₂).mul_left (Real.sqrt 2 : ℂ))).mul_left
      (((2 * Real.log p / Real.sqrt p : ℝ) : ℂ))
  convert h using 1
  · ext n
    ring
  · push_cast
    ring

/-- Sum of the nonnegative log-prime amplitudes in the physical shell. -/
def manuscriptShellMass (x : ℝ) : ℝ :=
  ∑ p ∈ manuscriptPrimeShell x, 2*Real.log p / Real.sqrt p

private theorem manuscriptShellMass_nonneg (x : ℝ) : 0 ≤ manuscriptShellMass x := by
  apply Finset.sum_nonneg
  intro p hp
  obtain ⟨hS,_⟩ := Finset.mem_filter.mp hp
  have hprime := (Finset.mem_filter.mp hS).2.1
  exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hprime.one_le)))
    (Real.sqrt_nonneg _)

private theorem unsignedWindow_le_manuscriptShellMass {x : ℝ} (hx : 0 < x) :
    splitWindow manuscriptWindow x ≤ 64 * Real.sqrt x * manuscriptShellMass x := by
  rw [splitWindow_eq_of_cutoff _ manuscriptWindow_support hx (show 2*x ≤ 4*x by linarith),
    PrimeTorus.primeSum, manuscriptShellMass, manuscriptPrimeShell, Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hmem,hp'⟩ := Finset.mem_filter.mp hp
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp'.1.pos
  have hlog : 0 ≤ 2 * Real.log p :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hp'.1.one_le))
  by_cases hlow : x/2 ≤ p
  · simp only [if_pos hlow]
    have hu : (p:ℝ) ≤ 4*x := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hmem).2
    have hs := Real.sqrt_le_sqrt hu
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num] at hs
    have hsp := Real.sqrt_pos.mpr hp0
    rw [← mul_div_assoc, le_div_iff₀ hsp]
    calc
      _ = 2*Real.log p * (manuscriptWindow (p/x)*Real.sqrt p) := by ring
      _ ≤ 2*Real.log p * (32*(2*Real.sqrt x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (manuscriptWindow_le_thirtyTwo _) hs hsp.le
          (by norm_num)) hlog
      _ = _ := by ring
  · simp only [if_neg hlow]
    have hz : manuscriptWindow (p/x) = 0 := Function.notMem_support.mp fun h ↦ by
      have h' := (lt_div_iff₀ hx).mp (manuscriptWindow_support h).1
      linarith
    simp [hz]

/-- The constant compact frequency is real and equals a fixed multiple of
the physical shell mass. -/
theorem manuscriptOrbit_zero_value (x : ℝ) :
    manuscriptOrbitCoeff 0 * manuscriptOrbitPrimeMode x 0 =
      (((2 - Real.sqrt 2)/4 * manuscriptShellMass x : ℝ) : ℂ) := by
  have h₀ : boxResponse 0 = 1 := by simpa using (packetLaw_laplace 0 (by norm_num)).symm
  have he : manuscriptOrbitPrimeMode x 0 = (manuscriptShellMass x : ℂ) * (2 - (Real.sqrt 2 : ℂ)) := by
    simp only [manuscriptOrbitPrimeMode, manuscriptOrbitPhase, fourier_zero, mul_one, manuscriptShellMass,
      Complex.ofReal_sum, Finset.sum_mul]
  rw [he]
  simp only [manuscriptOrbitCoeff, Int.cast_zero, mul_zero, zero_div, Complex.ofReal_zero,
    zero_mul, h₀, one_pow, mul_one]
  push_cast
  ring

/-- The modulus of the constant compact frequency is its real value. -/
theorem manuscriptOrbit_zero_eq_shellMass (x : ℝ) :
    ‖manuscriptOrbitCoeff 0 * manuscriptOrbitPrimeMode x 0‖ =
      (2 - Real.sqrt 2)/4 * manuscriptShellMass x := by
  have h : 0 ≤ 2 - Real.sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [manuscriptOrbit_zero_value, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (div_nonneg h (by norm_num)) (manuscriptShellMass_nonneg x))]

/-- The single constant compact frequency already grows at least as fast as
`sqrt x`. Bounding the compact frequencies separately loses the cancellation. -/
theorem manuscriptOrbit_zero_sqrt_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
      c*Real.sqrt x ≤ ‖manuscriptOrbitCoeff 0 * manuscriptOrbitPrimeMode x 0‖ := by
  let D := ∫ y : ℝ in Set.Ioi 0, manuscriptWindow y
  have hD : 0 < D := manuscript_split_density_pos
  let a := (2 - Real.sqrt 2)/4
  have ha : 0 < a := by dsimp [a]; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  refine ⟨a*(D/128), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),
    tendsto_manuscript_splitWindow_div.eventually_const_lt (show D/2 < D by linarith)] with x hx h
  rw [manuscriptOrbit_zero_eq_shellMass, show a*(D/128)*Real.sqrt x = a*((D/128)*Real.sqrt x) by ring]
  apply mul_le_mul_of_nonneg_left _ ha.le
  have hl := (lt_div_iff₀ hx).mp h
  have hu := unsignedWindow_le_manuscriptShellMass hx
  have hs := Real.sqrt_pos.mpr hx
  apply (mul_le_mul_iff_of_pos_right hs).mp
  rw [mul_assoc, ← sq, Real.sq_sqrt hx.le]
  nlinarith

/-- The total shell mass satisfies a square-root bound after removing the
window and retaining the explicit inverse square root at each prime. -/
theorem manuscriptShellMass_le {x : ℝ} (hx : 0 < x) :
    manuscriptShellMass x ≤ 16 * Real.log 4 * Real.sqrt x := by
  have hθ : ∑ p ∈ manuscriptPrimeShell x, Real.log p ≤ Chebyshev.theta (4*x) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      have hm := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_filter.mpr ⟨hm.1, hm.2.1⟩
    · exact fun p _ _ ↦ Real.log_natCast_nonneg p
  have hs := Real.sqrt_pos.mpr hx
  calc
    _ ≤ ∑ p ∈ manuscriptPrimeShell x, (4 / Real.sqrt x)*Real.log p := by
      apply Finset.sum_le_sum
      intro p hp
      have hlo := (Finset.mem_filter.mp hp).2
      have hp0 := (shell_properties hx hp).1
      have hsp := Real.sqrt_pos.mpr hp0
      have hbound : Real.sqrt x ≤ 2*Real.sqrt p := by
        have h := Real.sqrt_le_sqrt (show x ≤ 4*(p:ℝ) by linarith)
        simpa only [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num] using h
      have hfrac : 2 / Real.sqrt p ≤ 4 / Real.sqrt x := by
        rw [div_le_div_iff₀ hsp hs]
        linarith
      calc
        _ = (2 / Real.sqrt p) * Real.log p := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hfrac (Real.log_natCast_nonneg _)
    _ = (4 / Real.sqrt x) * ∑ p ∈ manuscriptPrimeShell x, Real.log p := (Finset.mul_sum ..).symm
    _ ≤ (4 / Real.sqrt x) * (Real.log 4 * (4*x)) := mul_le_mul_of_nonneg_left
      (hθ.trans (Chebyshev.theta_le_log4_mul_x (by positivity))) (by positivity)
    _ = _ := by
      field_simp
      nlinarith [Real.sq_sqrt hx.le]

private theorem norm_primeMode_le (x : ℝ) (n : ℤ) :
    ‖manuscriptOrbitPrimeMode x n‖ ≤ (2 + Real.sqrt 2)*manuscriptShellMass x := by
  rw [manuscriptShellMass, Finset.mul_sum]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro p hp
  let b : ℝ := 2*Real.log p / Real.sqrt p
  have hb : 0 ≤ b := div_nonneg (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))
    (Real.sqrt_nonneg _)
  have hn (u : ℝ) : ‖manuscriptOrbitPhase n u‖ = 1 := Circle.norm_coe _
  change ‖(b:ℂ) * _‖ ≤ _*b
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb, mul_comm _ b]
  apply mul_le_mul_of_nonneg_left _ hb
  apply (norm_sub_le ..).trans
  simp only [norm_mul, hn, mul_one, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), le_refl]

/-- Truncating to any finite set of compact frequencies gives a uniform,
explicit error at the requested real scale. -/
theorem manuscriptOrbit_truncation_bound {x : ℝ} (hx : 0 < x) (F : Finset ℤ) :
    ‖((splitDifference manuscriptWindow x / Real.sqrt x : ℝ) : ℂ) -
      ∑ n ∈ F, manuscriptOrbitCoeff n * manuscriptOrbitPrimeMode x n‖ ≤
      (2+Real.sqrt 2)*(16*Real.log 4*Real.sqrt x) *
        ∑' n : {j : ℤ // j ∉ F}, ‖manuscriptOrbitCoeff n.val‖ := by
  let f := fun n : ℤ ↦ manuscriptOrbitCoeff n * manuscriptOrbitPrimeMode x n
  let C := (2+Real.sqrt 2)*(16*Real.log 4*Real.sqrt x)
  have hb (n : ℤ) : ‖f n‖ ≤ C*‖manuscriptOrbitCoeff n‖ := by
    rw [show ‖f n‖ = ‖manuscriptOrbitCoeff n‖ * ‖manuscriptOrbitPrimeMode x n‖ from norm_mul ..,
      mul_comm C]
    exact mul_le_mul_of_nonneg_left ((norm_primeMode_le x n).trans
      (mul_le_mul_of_nonneg_left (manuscriptShellMass_le hx) (by positivity))) (norm_nonneg _)
  have hsum := manuscriptOrbit_split_hasSum hx
  have hcom := hsum.summable.sum_add_tsum_subtype_compl F
  rw [← hsum.tsum_eq, ← hcom, add_sub_cancel_left]
  have ht := hsum.summable.norm.subtype (↑F : Set ℤ)ᶜ
  apply (norm_tsum_le_tsum_norm ht).trans
  change (∑' n : {j : ℤ // j ∉ F}, ‖f n.val‖) ≤ C * _
  rw [← tsum_mul_left]
  exact ht.tsum_le_tsum (fun n ↦ hb n.val)
    ((summable_manuscriptOrbitCoeff.subtype (↑F : Set ℤ)ᶜ).mul_left C)

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.FloorIteration.manuscriptOrbit_hasSum
#print axioms CompactDualSpectrum.FloorIteration.summable_manuscriptOrbitCoeff
#print axioms CompactDualSpectrum.FloorIteration.manuscriptOrbit_split_hasSum
#print axioms CompactDualSpectrum.FloorIteration.manuscriptOrbit_zero_sqrt_lower
#print axioms CompactDualSpectrum.FloorIteration.manuscriptOrbit_truncation_bound

#print axioms CompactDualSpectrum.FloorIteration.summable_manuscriptOrbitCoeff_moment

#print axioms CompactDualSpectrum.FloorIteration.manuscriptOrbit_phase_bound
#print axioms CompactDualSpectrum.FloorIteration.manuscriptOrbitPrimeMode_eq
