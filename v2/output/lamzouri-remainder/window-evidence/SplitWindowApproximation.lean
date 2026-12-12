import FloorSplitPrimes

noncomputable section
open Finset
namespace CompactDualSpectrum.FloorIteration

/-- Uniform error in a physical window, propagated through the actual two
split-prime sums at the common cutoff floor(4x). -/
theorem splitDifference_approximation (W V : ℝ → ℝ) {δ x : ℝ} (hδ : 0 ≤ δ)
    (hWV : ∀ t, |W t - V t| ≤ δ) (hx : 0 < x) :
    |splitDifference W x - splitDifference V x| ≤ 24 * Real.log 4 * δ * x := by
  let P := PrimeTorus.splitPrimes ⌊4*x⌋₊
  have hθ : ∑ p ∈ P, Real.log p ≤ Chebyshev.theta (4*x) := by
    apply sum_le_sum_of_subset_of_nonneg
    · exact fun p hp ↦ mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩
    · exact fun p _ _ ↦ Real.log_natCast_nonneg p
  have hP (y : ℝ) : |PrimeTorus.primeSum ⌊4*x⌋₊ W y - PrimeTorus.primeSum ⌊4*x⌋₊ V y|
      ≤ 2*δ*(Real.log 4*(4*x)) := by
    unfold PrimeTorus.primeSum
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ p ∈ P, (2*δ)*Real.log p := by
        apply sum_le_sum
        intro p _
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.log p)]
        exact (mul_le_mul_of_nonneg_left (hWV _) (by positivity)).trans_eq (by ring)
      _ = (2*δ)*∑ p ∈ P, Real.log p := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (hθ.trans (Chebyshev.theta_le_log4_mul_x (by positivity))) (by positivity)
  let A := PrimeTorus.primeSum ⌊4*x⌋₊ W x - PrimeTorus.primeSum ⌊4*x⌋₊ V x
  let B := PrimeTorus.primeSum ⌊4*x⌋₊ W (2*x) - PrimeTorus.primeSum ⌊4*x⌋₊ V (2*x)
  rw [show splitDifference W x - splitDifference V x = 2*A-B by
    dsimp [splitDifference,A,B]; ring]
  have h := abs_sub (2*A) B
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  linarith only [h, hP x, hP (2*x)]

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.FloorIteration.splitDifference_approximation
