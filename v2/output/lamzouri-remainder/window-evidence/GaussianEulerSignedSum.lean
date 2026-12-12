import GaussianEulerCutoff
import GaussianEulerScale
import FloorIteration
open Finset Set ArithmeticFunction
noncomputable section
namespace CompactDualSpectrum.FloorIteration

theorem normWindowSum_eq_real_range (c : ℕ → ℝ) {W : ℝ → ℝ}
    (hsupp : Function.support W ⊆ Icc (1/2) 2) {x : ℝ} (hx : 0 < x)
    (N : ℕ) (hN : 2*x < (N : ℝ)) :
    normWindowSum (fun n ↦ (c n : ℂ)) (fun t ↦ (W t : ℂ)) x =
      ((∑ n ∈ range N, c n * W (n/x) : ℝ) : ℂ) := by
  unfold normWindowSum
  rw [tsum_eq_sum (s := range N) (fun n hn ↦ ?_)]
  · push_cast
    rfl
  · have hge : (N : ℝ) ≤ n := by exact_mod_cast Nat.le_of_not_gt (Finset.mem_range.not.mp hn)
    have hz : W (n/x) = 0 := by
      by_contra hn'
      exact (not_le_of_gt ((lt_div_iff₀ hx).mpr (hN.trans_le hge))) (hsupp hn').2
    simp [hz]

/-- Matching the inverse coefficients on the support reproduces the signed
difference at every scale, including the boundary correction at norm two. -/
theorem gaussian_difference_of_inverse_prefix {W : ℝ → ℝ}
    (hsupp : Function.support W ⊆ Icc (1/2) 2) {x : ℝ} (hx : 0 < x)
    (N : ℕ) (hN1 : 1 < N) (hN : 2*x < (N : ℝ)) (f : ArithmeticFunction ℝ)
    (hf : ∀ d, d < 2*N → f d = gaussianInverseCoeff d) :
    gaussianDifference (fun t ↦ (W t : ℂ)) x + ((2 * Real.log 2 * W (1/x) : ℝ) : ℂ) =
      normWindowSum (fun n ↦ ((f * gaussianParityLog) n : ℂ)) (fun t ↦ (W t : ℂ)) (2*x) := by
  have h2x : 0 < 2*x := by positivity
  have h2N : 2*(2*x) < ((2*N : ℕ) : ℝ) := by push_cast; linarith
  have hatom : (2 : ℝ)/(2*x) = 1/x := by field_simp
  have hweight (m : ℕ) : W (((2*m : ℕ) : ℝ)/(2*x)) = W ((m : ℝ)/x) := by
    congr 1
    push_cast
    field_simp
  have hsum := gaussian_parity_weighted_dyadic_of_prefix_with_atom N hN1
    (fun n : ℕ ↦ W (n/(2*x))) f hf
  change (∑ n ∈ range (2*N), (f * gaussianParityLog) n * W (n/(2*x))) =
    2*(∑ m ∈ range N, gaussianMangoldt m * W ((2*m : ℕ)/(2*x))) -
      (∑ n ∈ range (2*N), gaussianMangoldt n * W (n/(2*x))) +
        2 * Real.log 2 * W (2/(2*x)) at hsum
  simp_rw [hweight, hatom] at hsum
  dsimp only [gaussianDifference]
  rw [normWindowSum_eq_real_range gaussianMangoldt hsupp hx N hN,
    normWindowSum_eq_real_range gaussianMangoldt hsupp h2x (2*N) h2N,
    normWindowSum_eq_real_range (fun n ↦ (f * gaussianParityLog) n) hsupp h2x (2*N) h2N]
  exact_mod_cast hsum.symm

/-- Every positive-scale signed sum is a finite Euler evaluation with the
single explicit ramification term subtracted. -/
theorem gaussian_difference_eq_euler_at_positive_scale {W : ℝ → ℝ}
    (hsupp : Function.support W ⊆ Icc (1/2) 2) {x : ℝ} (hx : 0 < x)
    (N : ℕ) (hN1 : 1 < N) (hN : 2*x < (N : ℝ)) :
    gaussianDifference (fun t ↦ (W t : ℂ)) x =
      gaussianEulerWindow ((range (2*N+1)).filter Nat.Prime) gaussianParityLog
        (fun t ↦ (W t : ℂ)) (2*x) - ((2 * Real.log 2 * W (1/x) : ℝ) : ℂ) := by
  apply eq_sub_iff_add_eq.mpr
  exact gaussian_difference_of_inverse_prefix hsupp hx N hN1 hN _
    (fun n hn ↦ gaussianEulerPrefix_eq_inverseCoeff_of_le (2*N) n hn.le)

/-- For every physical scale above the norm-two boundary atom, a finite
set of rational Euler filters produces the actual signed Gaussian sum. -/
theorem gaussian_difference_eq_finite_euler_window {W : ℝ → ℝ}
    (hsupp : Function.support W ⊆ Icc (1/2) 2) {x : ℝ} (hx : 2 < x)
    (N : ℕ) (hN : 2*x < (N : ℝ)) :
    gaussianDifference (fun t ↦ (W t : ℂ)) x =
      gaussianEulerWindow ((range (2*N+1)).filter Nat.Prime) gaussianParityLog
        (fun t ↦ (W t : ℂ)) (2*x) := by
  have hxpos : 0 < x := by linarith
  have hN1 : (1 : ℝ) < N := by linarith
  have hcut : W (1/x) = 0 := by
    by_contra hn
    exact (not_le_of_gt ((div_lt_iff₀ hxpos).mpr (by linarith) : 1/x < 1/2)) (hsupp hn).1
  simpa only [hcut, mul_zero, Complex.ofReal_zero, sub_zero] using
    gaussian_difference_eq_euler_at_positive_scale hsupp hxpos N (by exact_mod_cast hN1) hN

end CompactDualSpectrum.FloorIteration
#print axioms CompactDualSpectrum.FloorIteration.gaussian_difference_of_inverse_prefix
#print axioms CompactDualSpectrum.FloorIteration.gaussian_difference_eq_euler_at_positive_scale
#print axioms CompactDualSpectrum.FloorIteration.gaussian_difference_eq_finite_euler_window
