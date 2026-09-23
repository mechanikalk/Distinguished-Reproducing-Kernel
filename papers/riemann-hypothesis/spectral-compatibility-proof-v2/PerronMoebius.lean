import PerronKernel

/-! Perron's formula for the smoothed Möbius sums on the line of absolute
convergence.

For `Re s + c > 1`,
`Σ_n μ(n) n^{-s} log⁺(N/n) = ∫ ζ(s + c + 2πit)⁻¹ N^{c+2πit} / (c+2πit)² dt`
(`perron_moebius_inv_zeta`). The left side is `log N` times the smoothed
Dirichlet polynomial `Σ_{n ≤ N} μ(n)(1 - log n/log N) n^{-s}`
(`perron_smoothed_moebius`). The contour shift of the right side to the left
of the line of absolute convergence, which is where the growth bounds on
`1/ζ` enter, is not carried out here. -/

noncomputable section

namespace CompactDualSpectrum

open MeasureTheory Set Filter Topology

/-- The Möbius function as complex coefficients. -/
abbrev moebiusC (n : ℕ) : ℂ := ((ArithmeticFunction.moebius n : ℤ) : ℂ)

theorem norm_moebiusC_le (n : ℕ) : ‖moebiusC n‖ ≤ 1 := by
  rw [moebiusC, Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

theorem moebiusC_zero : moebiusC 0 = 0 := by simp [moebiusC]

theorem perronLine_continuous (c : ℝ) : Continuous (perronLine c) := by
  unfold perronLine
  fun_prop

theorem perronKernel_norm_integrable {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => ‖1 / (perronLine c t) ^ 2‖) :=
  (fourier_perronProfile_integrable hc).norm.congr
    (Eventually.of_forall fun t => by simp only [fourier_perronProfile hc t])

/-- One term of the Perron integrand. -/
def perronTerm (c : ℝ) (s : ℂ) (N n : ℕ) (t : ℝ) : ℂ :=
  moebiusC n * (n : ℂ) ^ (-s) *
    ((((N : ℝ) / n : ℝ) : ℂ) ^ (perronLine c t) / (perronLine c t) ^ 2)

theorem perronTerm_continuous {c : ℝ} (hc : 0 < c) (s : ℂ) (N n : ℕ) :
    Continuous (perronTerm c s N n) := by
  unfold perronTerm
  refine continuous_const.mul (Continuous.div ?_ ((perronLine_continuous c).pow 2)
    fun t => pow_ne_zero 2 (perronLine_ne_zero hc t))
  exact (perronLine_continuous c).const_cpow (Or.inr (perronLine_ne_zero hc))

/-- The dominating coefficient `n^{-Re s} (N/n)^c`. -/
def perronCoeff (c : ℝ) (s : ℂ) (N n : ℕ) : ℝ := (n : ℝ) ^ (-s.re) * ((N : ℝ) / n) ^ c

theorem perronCoeff_nonneg (c : ℝ) (s : ℂ) (N n : ℕ) : 0 ≤ perronCoeff c s N n := by
  unfold perronCoeff
  positivity

theorem norm_perronTerm_le {c : ℝ} (hc : 0 < c) (s : ℂ) (N n : ℕ) (t : ℝ) :
    ‖perronTerm c s N n t‖ ≤ perronCoeff c s N n * ‖1 / (perronLine c t) ^ 2‖ := by
  unfold perronTerm perronCoeff
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [moebiusC_zero, zero_mul, norm_zero]
    positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero, zero_div, Complex.ofReal_zero,
      Complex.zero_cpow (perronLine_ne_zero hc t), zero_div, mul_zero, norm_zero]
    positivity
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 : ‖(n : ℂ) ^ (-s)‖ = (n : ℝ) ^ (-s.re) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn', Complex.neg_re]
  have e2 : ‖((((N : ℝ) / n : ℝ) : ℂ)) ^ (perronLine c t)‖ = ((N : ℝ) / n) ^ c := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hN' hn'), perronLine_re]
  have e3 : ‖1 / (perronLine c t) ^ 2‖ = 1 / ‖perronLine c t‖ ^ 2 := by
    rw [norm_div, norm_one, norm_pow]
  rw [norm_mul, norm_mul, norm_div, e1, e2, norm_pow, e3]
  have h1 := norm_moebiusC_le n
  calc ‖moebiusC n‖ * (n : ℝ) ^ (-s.re) * (((N : ℝ) / n) ^ c / ‖perronLine c t‖ ^ 2)
      ≤ 1 * (n : ℝ) ^ (-s.re) * (((N : ℝ) / n) ^ c / ‖perronLine c t‖ ^ 2) := by
        gcongr
    _ = (n : ℝ) ^ (-s.re) * ((N : ℝ) / n) ^ c * (1 / ‖perronLine c t‖ ^ 2) := by ring

theorem perronTerm_integrable {c : ℝ} (hc : 0 < c) (s : ℂ) (N n : ℕ) :
    Integrable (perronTerm c s N n) :=
  ((perronKernel_norm_integrable hc).const_mul (perronCoeff c s N n)).mono'
    (perronTerm_continuous hc s N n).aestronglyMeasurable
    (Eventually.of_forall fun t => norm_perronTerm_le hc s N n t)

theorem integral_norm_perronTerm_le {c : ℝ} (hc : 0 < c) (s : ℂ) (N n : ℕ) :
    (∫ t, ‖perronTerm c s N n t‖) ≤
      perronCoeff c s N n * ∫ t, ‖1 / (perronLine c t) ^ 2‖ := by
  rw [← integral_const_mul]
  exact integral_mono (perronTerm_integrable hc s N n).norm
    ((perronKernel_norm_integrable hc).const_mul _) fun t => norm_perronTerm_le hc s N n t

theorem perronCoeff_le {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : 1 < s.re + c) (N n : ℕ) :
    perronCoeff c s N n ≤ (N : ℝ) ^ c * ((n : ℝ) ^ (s.re + c))⁻¹ := by
  unfold perronCoeff
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hp : s.re + c ≠ 0 := by linarith
    have hc0 : c ≠ 0 := hc.ne'
    rw [Nat.cast_zero, div_zero, Real.zero_rpow hc0, mul_zero, Real.zero_rpow hp, inv_zero,
      mul_zero]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply le_of_eq
  rw [Real.div_rpow (Nat.cast_nonneg N) hn'.le, Real.rpow_add hn', Real.rpow_neg hn'.le, mul_inv]
  ring

theorem summable_perronCoeff {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : 1 < s.re + c) (N : ℕ) :
    Summable fun n : ℕ => perronCoeff c s N n :=
  Summable.of_nonneg_of_le (fun n => perronCoeff_nonneg c s N n)
    (fun n => perronCoeff_le hc hs N n)
    ((Real.summable_nat_rpow_inv.mpr hs).mul_left _)

/-- Termwise Perron: each term integrates to the smoothed coefficient. -/
theorem integral_perronTerm {c : ℝ} (hc : 0 < c) (s : ℂ) {N : ℕ} (hN : 0 < N) (n : ℕ) :
    (∫ t, perronTerm c s N n t) =
      moebiusC n * (n : ℂ) ^ (-s) * ((max (Real.log ((N : ℝ) / n)) 0 : ℝ) : ℂ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [perronTerm, moebiusC_zero]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h : perronTerm c s N n = fun t =>
      (moebiusC n * (n : ℂ) ^ (-s)) • (((((N : ℝ) / n : ℝ) : ℂ)) ^ (perronLine c t) / (perronLine c t) ^ 2) := by
    funext t
    simp [perronTerm]
  rw [h, integral_smul, perron_kernel_integral hc (div_pos hN' hn'), smul_eq_mul]

/-- The integrand of the Perron integral is the Möbius `L`-series times the kernel. -/
theorem tsum_perronTerm_eq (c : ℝ) (s : ℂ) (N : ℕ) (t : ℝ) :
    (∑' n : ℕ, perronTerm c s N n t) =
      LSeries moebiusC (s + perronLine c t) * ((N : ℂ) ^ (perronLine c t) / (perronLine c t) ^ 2) := by
  rw [LSeries, ← tsum_mul_right]
  congr 1
  funext n
  unfold perronTerm LSeries.term
  split_ifs with h
  · subst h
    simp [moebiusC_zero]
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn'.ne'
  have harg : (n : ℂ).arg ≠ Real.pi := by
    rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg hn'.le]
    exact Real.pi_pos.ne
  have hcp : ((((N : ℝ) / n : ℝ) : ℂ)) ^ (perronLine c t) =
      (N : ℂ) ^ (perronLine c t) * ((n : ℂ) ^ (perronLine c t))⁻¹ := by
    rw [div_eq_mul_inv, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg N) (inv_nonneg.mpr hn'.le),
      Complex.ofReal_natCast, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.inv_cpow _ _ harg]
  rw [hcp, Complex.cpow_add _ _ hnC, Complex.cpow_neg]
  have h1 : (n : ℂ) ^ s ≠ 0 := fun h0 => hnC ((Complex.cpow_eq_zero_iff _ _).mp h0).1
  have h2 : (n : ℂ) ^ (perronLine c t) ≠ 0 :=
    fun h0 => hnC ((Complex.cpow_eq_zero_iff _ _).mp h0).1
  field_simp

/-- Perron's formula for the smoothed Möbius sums, on the line of absolute convergence. -/
theorem perron_moebius {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : 1 < s.re + c) {N : ℕ} (hN : 0 < N) :
    (∑' n : ℕ, moebiusC n * (n : ℂ) ^ (-s) * ((max (Real.log ((N : ℝ) / n)) 0 : ℝ) : ℂ)) =
      ∫ t : ℝ, LSeries moebiusC (s + perronLine c t) *
        ((N : ℂ) ^ (perronLine c t) / (perronLine c t) ^ 2) := by
  have hint := perronTerm_integrable hc s N
  have hsum : Summable fun n : ℕ => ∫ t, ‖perronTerm c s N n t‖ :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg fun t => norm_nonneg _)
      (fun n => integral_norm_perronTerm_le hc s N n)
      ((summable_perronCoeff hc hs N).mul_right _)
  have hf' : (∑' n : ℕ, ∫⁻ t, ‖perronTerm c s N n t‖ₑ) ≠ ⊤ := by
    have : ∀ n, (∫⁻ t, ‖perronTerm c s N n t‖ₑ) = ENNReal.ofReal (∫ t, ‖perronTerm c s N n t‖) :=
      fun n => (ofReal_integral_norm_eq_lintegral_enorm (hint n)).symm
    simp_rw [this]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg fun t => norm_nonneg _) hsum]
    exact ENNReal.ofReal_ne_top
  have hinter := integral_tsum (fun n => (perronTerm_continuous hc s N n).aestronglyMeasurable) hf'
  calc (∑' n : ℕ, moebiusC n * (n : ℂ) ^ (-s) * ((max (Real.log ((N : ℝ) / n)) 0 : ℝ) : ℂ))
      = ∑' n : ℕ, ∫ t, perronTerm c s N n t := tsum_congr fun n => (integral_perronTerm hc s hN n).symm
    _ = ∫ t, ∑' n : ℕ, perronTerm c s N n t := hinter.symm
    _ = _ := integral_congr_ae (Eventually.of_forall fun t => tsum_perronTerm_eq c s N t)

/-- The same with `1/ζ` in place of the Möbius series. -/
theorem perron_moebius_inv_zeta {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : 1 < s.re + c) {N : ℕ}
    (hN : 0 < N) :
    (∑' n : ℕ, moebiusC n * (n : ℂ) ^ (-s) * ((max (Real.log ((N : ℝ) / n)) 0 : ℝ) : ℂ)) =
      ∫ t : ℝ, (riemannZeta (s + perronLine c t))⁻¹ *
        ((N : ℂ) ^ (perronLine c t) / (perronLine c t) ^ 2) := by
  rw [perron_moebius hc hs hN]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have hre : 1 < (s + perronLine c t).re := by rw [Complex.add_re, perronLine_re]; exact hs
  have hμ := riemannZeta_mul_moebius hre
  change riemannZeta _ * LSeries moebiusC _ = 1 at hμ
  dsimp only
  rw [eq_inv_of_mul_eq_one_right hμ]

/-- The smoothed sum is finite: `Σ_{1 ≤ n ≤ N} μ(n) n^{-s} (log N - log n)`. -/
theorem tsum_moebius_logplus_eq_sum (s : ℂ) {N : ℕ} (hN : 0 < N) :
    (∑' n : ℕ, moebiusC n * (n : ℂ) ^ (-s) * ((max (Real.log ((N : ℝ) / n)) 0 : ℝ) : ℂ)) =
      ∑ n ∈ Finset.Icc 1 N, moebiusC n * (n : ℂ) ^ (-s) *
        ((Real.log N - Real.log n : ℝ) : ℂ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [tsum_eq_sum (s := Finset.Icc 1 N)]
  · refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast h1
    have hlog : 0 ≤ Real.log ((N : ℝ) / n) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hn0, one_mul]
      exact_mod_cast h2
    rw [max_eq_left hlog, Real.log_div hN'.ne' hn0.ne']
  · intro n hn
    rw [Finset.mem_Icc, not_and_or] at hn
    rcases hn with h | h
    · have : n = 0 := by omega
      simp [this, moebiusC_zero]
    · have h' : N < n := by omega
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (hN.trans h')
      have : Real.log ((N : ℝ) / n) < 0 := by
        apply Real.log_neg (div_pos hN' hn0)
        rw [div_lt_one hn0]
        exact_mod_cast h'
      simp [max_eq_right this.le]

/-- Perron's formula for the smoothed Dirichlet polynomial: for `N ≥ 2`,
`log N · Σ_{n ≤ N} μ(n)(1 - log n/log N) n^{-s} = ∫ ζ(s+w)⁻¹ N^w / w² dt`. -/
theorem perron_smoothed_moebius {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : 1 < s.re + c) {N : ℕ}
    (hN : 2 ≤ N) :
    ((Real.log N : ℝ) : ℂ) * ∑ n ∈ Finset.Icc 1 N,
        moebiusC n * ((1 - Real.log n / Real.log N : ℝ) : ℂ) * (n : ℂ) ^ (-s) =
      ∫ t : ℝ, (riemannZeta (s + perronLine c t))⁻¹ *
        ((N : ℂ) ^ (perronLine c t) / (perronLine c t) ^ 2) := by
  have hN0 : 0 < N := by omega
  have hlogN : Real.log N ≠ 0 := by
    have : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    exact (Real.log_pos this).ne'
  rw [← perron_moebius_inv_zeta hc hs hN0, tsum_moebius_logplus_eq_sum s hN0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have : ((Real.log N - Real.log n : ℝ) : ℂ) =
      ((Real.log N : ℝ) : ℂ) * ((1 - Real.log n / Real.log N : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp
  rw [this]
  ring

end CompactDualSpectrum

end

#print axioms CompactDualSpectrum.perron_moebius
#print axioms CompactDualSpectrum.perron_moebius_inv_zeta
#print axioms CompactDualSpectrum.perron_smoothed_moebius
