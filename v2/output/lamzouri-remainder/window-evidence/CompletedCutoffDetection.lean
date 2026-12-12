import GaussianEulerSignedSum
import FloorArithmeticDetection
import SplitModeOrthogonality

open Set Finset

noncomputable section
namespace CompactDualSpectrum.FloorIteration

/-- The finite inverse Euler filter on the dyadic window at physical scale x. -/
def completedEulerCutoff (W : ℝ → ℝ) (x : ℝ) (N : ℕ) : ℂ :=
  gaussianEulerWindow ((range (2*N+1)).filter Nat.Prime) gaussianParityLog
    (fun t ↦ (W t : ℂ)) (2*x)

/-- At each unit frequency the full two-mode expression evaluates to the
physical Euler cutoff at scale x. -/
theorem completedModeWindow_eq_physical_cutoff {W : ℝ → ℝ}
    (hsupp : Function.support W ⊆ Icc (1/2) 2) {x : ℝ} (hx : 2 < x)
    (N Q : ℕ) (hN : 2*x < (N : ℝ)) (hQ : ∀ n : ℕ, 0 < n → n < 2*N → n ∣ Q)
    {a : ℕ} (ha : Q.Coprime a) :
    completedModeWindow N (fun n ↦ W ((n : ℝ)/(2*x))) a = completedEulerCutoff W x N := by
  have hx0 : 0 < x := by linarith
  have h2 : W (((2 : ℕ) : ℝ)/(2*x)) = 0 := by
    by_contra h
    have := (hsupp h).1
    norm_num at this
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hdouble (m : ℕ) : W (((2*m : ℕ) : ℝ)/(2*x)) = W ((m : ℝ)/x) := by
    congr 1
    push_cast
    field_simp
  change _ = gaussianEulerWindow _ _ _ _
  rw [← gaussian_difference_eq_finite_euler_window hsupp hx N hN, gaussianDifference,
    normWindowSum_eq_real_range gaussianMangoldt hsupp hx0 N hN,
    normWindowSum_eq_real_range gaussianMangoldt hsupp (by positivity) (2*N)
      (by push_cast; linarith), completedModeWindow_eq_signed_of_coprime N Q _ h2 hQ ha]
  change ((2*(∑ m ∈ range N, gaussianMangoldt m * W (((2*m : ℕ) : ℝ)/(2*x))) -
    ∑ n ∈ range (2*N), gaussianMangoldt n * W (n/(2*x)) : ℝ) : ℂ) = _
  simp_rw [hdouble]
  push_cast
  rfl

/-- The normalized second moment needed for the actual physical-scale cutoff.
Every unit residue reproduces the signed arithmetic sum. -/
theorem completed_cutoff_square_le_mode_energy {W : ℝ → ℝ}
    (hsupp : Function.support W ⊆ Icc (1/2) 2) {x : ℝ} (hx : 2 < x)
    (N Q : ℕ) (hN : 2*x < (N : ℝ)) (hQ : ∀ n : ℕ, 0 < n → n < 2*N → n ∣ Q) :
    (Nat.totient Q : ℝ) * ‖completedEulerCutoff W x N‖^2 ≤
      ∑ a ∈ range Q, ‖completedModeWindow N (fun n ↦ W ((n : ℝ)/(2*x))) a‖^2 := by
  calc
    _ = ∑ _a ∈ (range Q).filter Q.Coprime, ‖completedEulerCutoff W x N‖^2 := by
      simp [Nat.totient_eq_card_coprime]
    _ = ∑ a ∈ (range Q).filter Q.Coprime,
        ‖completedModeWindow N (fun n ↦ W ((n : ℝ)/(2*x))) a‖^2 := by
      exact sum_congr rfl fun a ha ↦ by
        rw [completedModeWindow_eq_physical_cutoff hsupp hx N Q hN hQ (mem_filter.mp ha).2]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ sq_nonneg _)

/-- A zero detected by the packet forces the same large excursion at every
cutoff that includes the whole window. The scale can be taken arbitrarily late. -/
theorem gaussian_zero_forces_completed_cutoff_excursion {W : ℝ → ℝ} (hW : Continuous W)
    (hsupp : Function.support W ⊆ Icc (1/2) 2) {ρ : ℂ} (hz : GaussianStripZero ρ)
    {α : ℝ} (hα : α < ρ.re) (hm : mellin (fun t ↦ (W t : ℂ)) ρ ≠ 0) (C X : ℝ) :
    ∃ x : ℝ, max 4 X < x ∧ ∀ N : ℕ, 2*x < (N : ℝ) →
      C*x^α < ‖completedEulerCutoff W x N‖ := by
  have hsc : Function.support (fun t ↦ (W t : ℂ)) ⊆ Icc (1/2) 2 :=
    fun t ht ↦ hsupp (fun h ↦ ht (by simp [h]))
  obtain ⟨x, hx, hbig⟩ := gaussian_zero_forces_late_excursion
    (Complex.continuous_ofReal.comp hW) (by norm_num) (by norm_num) hsc hz hα hm C X
  refine ⟨x, hx, fun N hN ↦ ?_⟩
  have hx4 := (le_max_left 4 X).trans_lt hx
  simpa only [completedEulerCutoff, ← gaussian_difference_eq_finite_euler_window hsupp
    (show 2 < x by linarith) N hN] using hbig

/-- An eventual estimate at even one completed cutoff per scale excludes
every Gaussian strip zero to its right which the weight detects. -/
theorem re_le_half_of_completed_cutoff_bound {W : ℝ → ℝ} (hW : Continuous W)
    (hsupp : Function.support W ⊆ Icc (1/2) 2)
    (hb : ∃ C X : ℝ, ∀ x : ℝ, max 4 X < x → ∃ N : ℕ, 2*x < (N : ℝ) ∧
      ‖completedEulerCutoff W x N‖ ≤ C*Real.sqrt x) {ρ : ℂ}
    (hz : GaussianStripZero ρ) (hm : mellin (fun t ↦ (W t : ℂ)) ρ ≠ 0) :
    ρ.re ≤ 1/2 := by
  by_contra! hoff
  obtain ⟨C, X, hCX⟩ := hb
  obtain ⟨x, hx, hlarge⟩ :=
    gaussian_zero_forces_completed_cutoff_excursion hW hsupp hz hoff hm C X
  obtain ⟨N, hN, hsmall⟩ := hCX x hx
  exact (not_lt_of_ge (by simpa only [Real.sqrt_eq_rpow] using hsmall)) (hlarge N hN)

/-- If the fixed packet detects the right-of-line Riemann zeros, the proposed
cutoff estimate implies mathlib's RiemannHypothesis by reflection in the strip. -/
theorem riemannHypothesis_of_completed_cutoff_bound {W : ℝ → ℝ} (hW : Continuous W)
    (hsupp : Function.support W ⊆ Icc (1/2) 2)
    (hdetect : ∀ s : ℂ, 1/2 < s.re → s.re < 1 → riemannZeta s = 0 →
      mellin (fun t ↦ (W t : ℂ)) s ≠ 0)
    (hb : ∃ C X : ℝ, ∀ x : ℝ, max 4 X < x → ∃ N : ℕ, 2*x < (N : ℝ) ∧
      ‖completedEulerCutoff W x N‖ ≤ C*Real.sqrt x) : RiemannHypothesis := by
  have upper (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) (hz : riemannZeta s = 0) :
      s.re ≤ 1/2 := by
    by_contra! h
    exact (not_le_of_gt h) (re_le_half_of_completed_cutoff_bound hW hsupp hb
      ⟨h0, h1, by rw [hz, zero_mul]⟩ (hdetect s h h1 hz))
  apply riemannHypothesis_of_strip_critical_line
  intro s h0 h1 hz
  have hneg (n : ℕ) : s ≠ -(n : ℂ) := by
    intro h
    rw [h] at h0
    simp at h0
    exact (not_lt_of_ge (Nat.cast_nonneg n)) h0
  have hs1 : s ≠ 1 := by
    rintro rfl
    norm_num at h1
  have hzero : riemannZeta (1-s) = 0 := by rw [riemannZeta_one_sub hneg hs1, hz, mul_zero]
  have hleft := upper (1-s) (by simp; linarith) (by simp; linarith) hzero
  have hright := upper s h0 h1 hz
  simp only [Complex.sub_re, Complex.one_re] at hleft
  linarith

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.FloorIteration.gaussian_zero_forces_completed_cutoff_excursion
#print axioms CompactDualSpectrum.FloorIteration.completedModeWindow_eq_physical_cutoff
#print axioms CompactDualSpectrum.FloorIteration.completed_cutoff_square_le_mode_energy
#print axioms CompactDualSpectrum.FloorIteration.re_le_half_of_completed_cutoff_bound
#print axioms CompactDualSpectrum.FloorIteration.riemannHypothesis_of_completed_cutoff_bound
