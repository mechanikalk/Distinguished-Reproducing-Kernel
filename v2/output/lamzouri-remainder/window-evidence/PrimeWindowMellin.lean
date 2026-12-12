import Mathlib.Analysis.MellinTransform
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

open Complex MeasureTheory Set
noncomputable section
namespace CompactDualSpectrum

/-- Inversion followed by a positive scaling diagonalizes each prime norm. -/
theorem mellin_norm_window (W : ℝ → ℂ) (s : ℂ) {a : ℝ} (ha : 0 < a) :
    mellin (fun x : ℝ ↦ W (a / x)) (-s) = (a : ℂ)^(-s) * mellin W s := by
  have h := mellin_comp_inv (fun t : ℝ ↦ W (a*t)) (-s)
  simpa only [div_eq_mul_inv, neg_neg, mellin_comp_mul_left W s ha, smul_eq_mul] using h

theorem mellinConvergent_norm_window (W : ℝ → ℂ) {s : ℂ} (hW : MellinConvergent W s)
    {a : ℝ} (ha : 0 < a) : MellinConvergent (fun x : ℝ ↦ W (a/x)) (-s) := by
  have h := (MellinConvergent.comp_mul_left (f := W) (s := s) ha).mpr hW
  have h' := (MellinConvergent.comp_rpow (f := fun x : ℝ ↦ W (a*x)) (s := -s)
    (a := -1) (by norm_num)).mpr (by simpa using h)
  simpa only [Real.rpow_neg_one, div_eq_mul_inv] using h'

/-- Fubini for a Dirichlet-weighted arithmetic window. The absolute-integral
hypothesis can be checked on the transform's original half-plane. -/
theorem mellin_prime_window_of_summable_integral (c : ℕ → ℂ) (hc : c 0 = 0)
    (W : ℝ → ℂ) (s : ℂ) (hW : MellinConvergent W s)
    (habs : Summable (fun n : ℕ ↦ ∫ x : ℝ in Ioi 0,
      ‖(x : ℂ)^(-s-1) * (c n * W (n / x))‖)) :
    mellin (fun x : ℝ ↦ ∑' n : ℕ, c n * W (n / x)) (-s) =
      LSeries c s * mellin W s := by
  let F := fun (n : ℕ) (x : ℝ) ↦ (x : ℂ)^(-s-1) * (c n * W (n/x))
  have hF (n : ℕ) : IntegrableOn (F n) (Ioi 0) := by
    by_cases hn : n = 0
    · simp [F, hn, hc]
    · have h := (mellinConvergent_norm_window W hW (a := (n:ℝ)) (by positivity)).const_smul (c n)
      simpa only [MellinConvergent, smul_eq_mul, F] using h
  have hsingle (n : ℕ) : (∫ x : ℝ in Ioi 0, F n x) = LSeries.term c s n * mellin W s := by
    by_cases hn : n = 0
    · simp [F, hn, hc]
    · change mellin (fun x : ℝ ↦ c n • W (n/x)) (-s) = _
      rw [mellin_const_smul, smul_eq_mul, mellin_norm_window W s (by positivity),
        LSeries.term_def₀ hc, Complex.ofReal_natCast, mul_assoc]
  change (∫ x : ℝ in Ioi 0, (x : ℂ)^(-s-1) * ∑' n : ℕ, c n * W (n/x)) = _
  simp_rw [← tsum_mul_left]
  rw [← integral_tsum_of_summable_integral_norm hF habs]
  change (∑' n : ℕ, ∫ x : ℝ in Ioi 0, F n x) = _
  simp_rw [hsingle, tsum_mul_right]
  rfl

private theorem real_mellin_as_complex (G : ℝ → ℝ) (r : ℝ) :
    ((∫ x : ℝ in Ioi 0, x ^ (r - 1) * G x : ℝ) : ℂ) =
      mellin (fun x ↦ (G x : ℂ)) (r : ℂ) := by
  rw [← integral_complex_ofReal, mellin]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [ofReal_mul, ofReal_cpow hx.le, ofReal_sub, ofReal_one, smul_eq_mul]

private theorem real_norm_window_scale (G : ℝ → ℝ) (r : ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ in Ioi 0, x ^ (-r-1) * G (a/x)) =
      a^(-r) * ∫ x : ℝ in Ioi 0, x^(r-1) * G x := by
  apply Complex.ofReal_injective
  rw [ofReal_mul, real_mellin_as_complex _ (-r), real_mellin_as_complex G r,
    ofReal_neg, mellin_norm_window (fun x ↦ (G x : ℂ)) (r : ℂ) ha, ofReal_cpow ha.le, ofReal_neg]

/-- The L¹ norm of a dilated reciprocal packet equals the absolute Dirichlet
coefficient times one fixed weighted packet norm. -/
theorem mellin_norm_window_integral (c : ℕ → ℂ) (hc : c 0 = 0) (W : ℝ → ℂ)
    (s : ℂ) (n : ℕ) :
    (∫ x : ℝ in Ioi 0, ‖(x : ℂ)^(-s-1) * (c n * W (n/x))‖) =
      ‖LSeries.term c s n‖ * ∫ x : ℝ in Ioi 0, x^(s.re-1) * ‖W x‖ := by
  by_cases hn : n = 0
  · simp [hn, hc]
  have ha : 0 < (n:ℝ) := by positivity
  have h := real_norm_window_scale (fun x ↦ ‖W x‖) s.re ha
  rw [LSeries.term_def₀ hc, norm_mul, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos ha, neg_re, mul_assoc, ← h, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, sub_re, neg_re, one_re]
  ring

theorem mellin_prime_window (c : ℕ → ℂ) (hc : c 0 = 0) (W : ℝ → ℂ)
    (s : ℂ) (hW : MellinConvergent W s) (hsum : LSeriesSummable c s) :
    mellin (fun x : ℝ ↦ ∑' n : ℕ, c n * W (n / x)) (-s) =
      LSeries c s * mellin W s := by
  apply mellin_prime_window_of_summable_integral c hc W s hW
  simp_rw [mellin_norm_window_integral c hc W s]
  exact hsum.norm.mul_right _

/-- Mellin transform of the signed adjacent-scale weight itself. -/
theorem hasMellin_dyadic_weight {W : ℝ → ℂ} {s : ℂ} (hW : MellinConvergent W s) :
    HasMellin (fun y ↦ 2*W y - W (y/2)) s (((2:ℂ) - (2:ℂ)^s) * mellin W s) := by
  have hmul : MellinConvergent (fun y ↦ W (y/2)) s := by
    simpa only [div_eq_mul_inv, mul_comm (2:ℝ)⁻¹] using
      (MellinConvergent.comp_mul_left (f := W) (s := s) (a := (2:ℝ)⁻¹)
        (by norm_num)).mpr hW
  have hdouble := hasMellin_sub (hW.const_smul (2:ℂ)) hmul
  have htrans : mellin (fun y ↦ W (y/2)) s = (2:ℂ)^s * mellin W s := by
    have h := mellin_comp_mul_right W s (a := (2:ℝ)⁻¹) (by norm_num)
    rw [ofReal_inv, ofReal_ofNat, Complex.inv_cpow _ _ (by rw [show (2:ℂ).arg = 0 by simp]; exact Real.pi_pos.ne),
      Complex.cpow_neg, inv_inv, smul_eq_mul] at h
    simpa only [div_eq_mul_inv] using h
  have hcalc := hdouble.2
  rw [mellin_const_smul, htrans, smul_eq_mul] at hcalc
  simp only [smul_eq_mul] at hcalc
  exact ⟨hdouble.1, hcalc.trans (by ring)⟩

/-- The dyadic transform multiplier on the open half-plane of convergence
of the coefficient series. -/
theorem mellin_dyadic_prime_window (c : ℕ → ℂ) (hc : c 0 = 0) (W : ℝ → ℂ)
    (s : ℂ) (hW : MellinConvergent W s) (hsum : LSeriesSummable c s) :
    mellin (fun x : ℝ ↦ ∑' n : ℕ, c n * (2 * W (n/x) - W ((n/x)/2))) (-s) =
      ((2:ℂ) - (2:ℂ)^s) * mellin W s * LSeries c s := by
  have h := hasMellin_dyadic_weight hW
  rw [mellin_prime_window c hc _ s h.1 hsum, h.2]
  ring

/-- An ordinary continuous test supported in a compact positive annulus satisfies
the transform convergence hypothesis at every complex argument. -/
theorem mellinConvergent_compact_window {W : ℝ → ℂ} {a b : ℝ} (ha : 0 < a)
    (hW : ContinuousOn W (Icc a b)) (hsupp : Function.support W ⊆ Icc a b)
    (s : ℂ) : MellinConvergent W s := by
  let f := fun x : ℝ ↦ (x:ℂ)^(s-1) • W x
  have hfc : ContinuousOn f (Icc a b) := by
    apply ContinuousOn.smul _ hW
    intro x hx
    exact (Complex.continuousAt_ofReal_cpow_const x (s-1) (.inr (ha.trans_le hx.1).ne')).continuousWithinAt
  have hfs : Function.support f ⊆ Icc a b :=
    (Function.support_mul_subset_right (fun x : ℝ ↦ (x:ℂ)^(s-1)) W).trans hsupp
  exact ((integrableOn_iff_integrable_of_support_subset hfs).mp hfc.integrableOn_Icc).integrableOn


/-- The actual weighted arithmetic sum; its defining sum is finite at
each positive x for a bounded-support weight. -/
def normWindowSum (c : ℕ → ℂ) (W : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑' n : ℕ, c n * W (n/x)

/-- A bounded-support window uses only finitely many norms at each positive scale. -/
theorem normWindowSummable {a b x : ℝ} (hx : 0 < x) (c : ℕ → ℂ)
    {W : ℝ → ℂ} (hsupp : Function.support W ⊆ Icc a b) :
    Summable (fun n : ℕ ↦ c n * W (n/x)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (b*x)
  apply summable_of_hasFiniteSupport <| (Set.finite_Iic N).subset ?_
  intro n hn
  change c n * W (n/x) ≠ 0 at hn
  have hi := (hsupp (right_ne_zero_of_mul hn)).2
  have hle : (n:ℝ) ≤ N := ((div_le_iff₀ hx).mp hi).trans hN
  exact_mod_cast hle

theorem mellin_dyadic_normWindowSum (c : ℕ → ℂ) (hc : c 0 = 0)
    (W : ℝ → ℂ) {a b : ℝ} (ha : 0 < a) (hW : ContinuousOn W (Icc a b))
    (hsupp : Function.support W ⊆ Icc a b) (s : ℂ) (hsum : LSeriesSummable c s) :
    mellin (fun x ↦ 2 * normWindowSum c W x - normWindowSum c W (2*x)) (-s) =
      ((2:ℂ) - (2:ℂ)^s) * mellin W s * LSeries c s := by
  rw [← mellin_dyadic_prime_window c hc W s (mellinConvergent_compact_window ha hW hsupp s) hsum]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  congr 1
  have hx' : 0 < x := hx
  have hsum1 := normWindowSummable hx' c hsupp
  have hsum2 := normWindowSummable (x := 2*x) (by positivity) c hsupp
  unfold normWindowSum
  rw [← tsum_mul_left, ← (hsum1.mul_left 2).tsum_sub hsum2]
  apply tsum_congr
  intro n
  rw [show (n:ℝ)/(2*x) = ((n:ℝ)/x)/2 by ring]
  ring

end CompactDualSpectrum
#print axioms CompactDualSpectrum.mellin_prime_window_of_summable_integral

#print axioms CompactDualSpectrum.mellin_dyadic_prime_window

#print axioms CompactDualSpectrum.mellin_dyadic_normWindowSum
