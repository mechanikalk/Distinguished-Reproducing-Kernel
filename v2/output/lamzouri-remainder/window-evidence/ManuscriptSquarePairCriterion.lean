import ManuscriptCompactSquarePair
import ManuscriptSquareInterpolation
import ManuscriptSquareDyadicRecursion

noncomputable section
open Filter MeasureTheory CompactDualHeight
open scoped Topology
namespace CompactDualSpectrum.FloorIteration

private abbrev P := splitWindow manuscriptWindow
private abbrev D := ∫ y in Set.Ioi 0, manuscriptWindow y

private theorem normalized_le_iff {n : ℕ} (hn : 0 < n) {C : ℝ} :
    |manuscriptSquareCountError n| ≤ C ↔ |P ((n:ℝ)^2)-D*(n:ℝ)^2| ≤ C*n := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  rw [manuscriptSquareCountError, abs_div,abs_of_pos h,div_le_iff₀ h]

/-- The normalized difference of ordinary counts at n² and (2n)² is the
arithmetic estimate required to bound F on the full tail of integer squares. -/
theorem manuscript_square_F_iff_dyadic_difference :
    (∃ B : ℝ, ∀ᶠ n : ℕ in atTop, ‖manuscriptCompactPrimeSum ((n:ℝ)^2)‖ ≤ B) ↔
      ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |manuscriptSquareDyadicDifference n| ≤ C := by
  rw [manuscript_square_F_iff_centered_square_count]
  constructor
  · rintro ⟨C,hC⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp hC
    refine ⟨3*C,?_⟩
    filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hn'
    have h₂ : 0 < 2*n := by omega
    have h₁c := (normalized_le_iff hn').mpr (hN n hn)
    have h₂c := (normalized_le_iff h₂).mpr (hN (2*n) (by omega))
    rw [manuscriptSquareDyadicDifference_eq hn']
    have h := abs_sub (2*manuscriptSquareCountError n) (manuscriptSquareCountError (2*n))
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    linarith only [h,h₁c,h₂c]
  · rintro ⟨C,hC⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp hC
    refine ⟨C,?_⟩
    filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hn'
    exact (normalized_le_iff hn').mp (manuscriptSquareCountError_of_dyadicDifference hN hn' hn)

private theorem pair_error_lt_one {n : ℕ} (hn : 0 < n) :
    ‖manuscriptCompactSquarePair n - (manuscriptSquareDyadicDifference n : ℂ)‖ < 1 := by
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h := manuscriptCompactSquarePair_error hn
  unfold manuscriptSquareDyadicDifference
  push_cast
  push_cast at h
  exact h.trans (by rw [div_lt_iff₀ (by positivity)]; linarith)

/-- It suffices to bound the signed pair of finite compact Fourier sums. -/
theorem manuscript_square_F_iff_compact_pair :
    (∃ B : ℝ, ∀ᶠ n : ℕ in atTop, ‖manuscriptCompactPrimeSum ((n:ℝ)^2)‖ ≤ B) ↔
      ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ‖manuscriptCompactSquarePair n‖ ≤ C := by
  rw [manuscript_square_F_iff_dyadic_difference]
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨C+1,?_⟩
    filter_upwards [hC,eventually_gt_atTop 0] with n hN hn
    have h := norm_le_norm_sub_add (manuscriptCompactSquarePair n) (manuscriptSquareDyadicDifference n : ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs] at h
    linarith only [h,hN,pair_error_lt_one hn]
  · rintro ⟨C,hC⟩
    refine ⟨C+1,?_⟩
    filter_upwards [hC,eventually_gt_atTop 0] with n hN hn
    have h := norm_le_norm_sub_add (manuscriptSquareDyadicDifference n : ℂ) (manuscriptCompactSquarePair n)
    rw [norm_sub_rev,Complex.norm_real,Real.norm_eq_abs] at h
    linarith only [h,hN,pair_error_lt_one hn]

/-- On the ladder starting at radius two, inserting a radius/log(radius)
majorant term by term gives a divergent harmonic series. -/
theorem manuscript_square_dyadic_log_majorant_diverges :
    Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.range m,
      ((2:ℝ)^(j+1)/Real.log ((2:ℝ)^(j+1)))/(2:ℝ)^(j+1)) atTop atTop := by
  have hlog := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h := Real.tendsto_sum_range_one_div_nat_succ_atTop.atTop_mul_const (inv_pos.mpr hlog)
  apply h.congr
  intro m
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Real.log_pow]
  push_cast
  field_simp

theorem riemannHypothesis_of_compact_square_bound
    (h : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ‖manuscriptCompactPrimeSum ((n:ℝ)^2)‖ ≤ C) :
    RiemannHypothesis :=
  riemannHypothesis_of_compactPrimeSum_bound (manuscript_compact_uniform_iff_square_tail.mpr h)

end CompactDualSpectrum.FloorIteration
#print axioms CompactDualSpectrum.FloorIteration.manuscript_square_F_iff_dyadic_difference
#print axioms CompactDualSpectrum.FloorIteration.manuscript_square_F_iff_compact_pair
#print axioms CompactDualSpectrum.FloorIteration.riemannHypothesis_of_compact_square_bound
#print axioms CompactDualSpectrum.FloorIteration.manuscript_square_dyadic_log_majorant_diverges
