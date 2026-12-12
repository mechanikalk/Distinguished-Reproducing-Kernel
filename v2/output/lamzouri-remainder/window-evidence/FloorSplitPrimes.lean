import FloorIteration
import CompactPrimeTorus

noncomputable section
open Finset
namespace CompactDualSpectrum.FloorIteration

/-- Both prime windows use the same cutoff so that this is also the section
value at arithmetic phase zero in the compact torus. -/
def splitDifference (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  let N := ⌊4*x⌋₊
  2 * PrimeTorus.primeSum N W x - PrimeTorus.primeSum N W (2*x)

def finiteGaussianSum (W : ℝ → ℝ) (Y x : ℝ) : ℝ :=
  ∑ n ∈ Ioc 0 ⌊Y⌋₊, W (n/x) * gaussianMangoldt n

theorem primeWindow_comparison (W : ℝ → ℝ) {B Y y : ℝ} (hB : 0 ≤ B)
    (hW : ∀ u, 0 ≤ W u ∧ W u ≤ B) (hs : Function.support W ⊆ Set.Ioc (1/2) 2)
    (hy : 4 ≤ y) (hY : 2*y ≤ Y) :
    normWindowSum (fun n ↦ (gaussianMangoldt n : ℂ)) (fun t ↦ (W t : ℂ)) y =
      (finiteGaussianSum W Y y : ℂ) ∧
    0 ≤ finiteGaussianSum W Y y - PrimeTorus.primeSum ⌊Y⌋₊ W y ∧
    finiteGaussianSum W Y y - PrimeTorus.primeSum ⌊Y⌋₊ W y ≤ 4*B*Real.sqrt Y*Real.log Y := by
  have hy0 : 0 < y := by linarith
  have h2 : W (2/y) = 0 := by
    by_contra hn
    exact (not_lt_of_ge ((div_le_iff₀ hy0).mpr (by linarith))) (hs hn).1
  have hcut (n : ℕ) (hn : n ∉ Ioc 0 ⌊Y⌋₊) :
      (gaussianMangoldt n : ℂ) * (W (n/y) : ℂ) = 0 := by
    rcases eq_or_ne n 0 with rfl | hpos
    · simp [gaussianMangoldt]
    · have hzero : W (n/y) = 0 := by
        by_contra h
        have hny : (n : ℝ) ≤ 2*y := (div_le_iff₀ hy0).mp (hs h).2
        exact hn (mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hpos, Nat.le_floor (hny.trans hY)⟩)
      simp [hzero]
  constructor
  · rw [normWindowSum, tsum_eq_sum hcut, finiteGaussianSum, Complex.ofReal_sum]
    exact sum_congr rfl (fun n _ ↦ by simp [mul_comm])
  · have h := gaussian_sum_sub_split_primes (Y := Y) (by linarith) hB (fun n ↦ W (n/y))
      (fun n ↦ hW _) (by exact_mod_cast h2)
    simpa only [finiteGaussianSum, PrimeTorus.primeSum, PrimeTorus.splitPrimes, mul_comm] using h

/-- Removing the higher prime powers at both scales gives the signed
one-sided bound for the original sum over p ≡ 1 (mod 4). -/
theorem split_bound_from_gaussian (W : ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hW : ∀ u, 0 ≤ W u ∧ W u ≤ B) (hs : Function.support W ⊆ Set.Ioc (1/2) 2)
    {x : ℝ} (hx : 4 ≤ x)
    (hg : ‖gaussianDifference (fun t ↦ (W t : ℂ)) x‖ ≤ 10282 * Real.sqrt x) :
    splitDifference W x ≤ (10282 + 8*B*Real.log (4*x)) * Real.sqrt x := by
  obtain ⟨h1, h1pos, _⟩ := primeWindow_comparison W hB hW hs hx (show 2*x ≤ 4*x by linarith)
  obtain ⟨h2, _, h2le⟩ := primeWindow_comparison W hB hW hs (show 4 ≤ 2*x by linarith)
    (show 2*(2*x) ≤ 4*x by linarith)
  have heq : gaussianDifference (fun t ↦ (W t : ℂ)) x =
      ((2 * finiteGaussianSum W (4*x) x - finiteGaussianSum W (4*x) (2*x) : ℝ) : ℂ) := by
    rw [gaussianDifference, h1, h2]
    push_cast
    rfl
  rw [heq, Complex.norm_real, Real.norm_eq_abs] at hg
  have hreal := (le_abs_self _).trans hg
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at h2le
  norm_num at h2le
  dsimp only [splitDifference]
  linarith

/-- The difference between the full and split-prime signed sums is controlled
in absolute value. The large and small scales use one common prime cutoff. -/
theorem gaussian_sub_split_norm_le (W : ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hW : ∀ u, 0 ≤ W u ∧ W u ≤ B) (hs : Function.support W ⊆ Set.Ioc (1/2) 2)
    {x : ℝ} (hx : 4 ≤ x) :
    ‖gaussianDifference (fun t ↦ (W t : ℂ)) x - (splitDifference W x : ℂ)‖ ≤
      16*B*Real.sqrt x*Real.log (4*x) := by
  obtain ⟨h1, h1pos, h1le⟩ := primeWindow_comparison W hB hW hs hx (show 2*x ≤ 4*x by linarith)
  obtain ⟨h2, h2pos, h2le⟩ := primeWindow_comparison W hB hW hs (show 4 ≤ 2*x by linarith)
    (show 2*(2*x) ≤ 4*x by linarith)
  have heq : gaussianDifference (fun t ↦ (W t : ℂ)) x - (splitDifference W x : ℂ) =
      (((2*finiteGaussianSum W (4*x) x - finiteGaussianSum W (4*x) (2*x)) -
        splitDifference W x : ℝ) : ℂ) := by
    rw [gaussianDifference, h1, h2]
    push_cast
    rfl
  rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_le]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at h1le h2le
  norm_num at h1le h2le
  dsimp only [splitDifference]
  constructor <;> linarith

/-- At small scales nonnegativity permits dropping the subtracted prime sum.
Below x=1 the positive window has no prime in its support. -/
private theorem split_small_scales (W : ℝ → ℝ) (hW : ∀ u, 0 ≤ W u ∧ W u ≤ 32)
    (hs : Function.support W ⊆ Set.Ioc (1/2) 2) {x : ℝ} (hx : 0 < x) (hx4 : x < 4) :
    splitDifference W x ≤ 10282 * Real.sqrt x := by
  let N := ⌊4*x⌋₊
  have hsub : 0 ≤ PrimeTorus.primeSum N W (2*x) := by
    apply Finset.sum_nonneg
    intro p _
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.log_natCast_nonneg p)) (hW _).1
  change 2 * PrimeTorus.primeSum N W x - PrimeTorus.primeSum N W (2*x) ≤ _
  rcases lt_or_ge x 1 with hx1 | hx1
  · have hzero : PrimeTorus.primeSum N W x = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.1.two_le
      have hwp : W (p/x) = 0 := by
        by_contra hw
        have he := (div_le_iff₀ hx).mp (hs hw).2
        linarith
      simp [hwp]
    rw [hzero, mul_zero, zero_sub]
    exact (neg_nonpos.mpr hsub).trans (by positivity)
  · have hN : N ≤ 16 := by
      calc N ≤ ⌊(16 : ℝ)⌋₊ := Nat.floor_mono (by linarith)
           _ = 16 := by norm_num
    have hcard : (PrimeTorus.splitPrimes N).card ≤ 16 := by
      have hcut : (PrimeTorus.splitPrimes N).card ≤ (Finset.Ioc 0 N).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      simpa using hcut.trans (by simpa using hN)
    have hlog : Real.log 16 ≤ 4 := by
      rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]
      norm_num
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    have hsum : PrimeTorus.primeSum N W x ≤ 4096 := by
      calc
        _ ≤ ∑ _p ∈ PrimeTorus.splitPrimes N, (256 : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          have hmem := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
          have hp0 : (0 : ℝ) < p := by exact_mod_cast hmem.1
          have hp16 : (p : ℝ) ≤ 16 := by exact_mod_cast hmem.2.trans hN
          have hpLog := (Real.log_le_log hp0 hp16).trans hlog
          calc
            _ ≤ 2 * 4 * (32 : ℝ) :=
              mul_le_mul (by linarith) (hW _).2 (hW _).1 (by norm_num)
            _ = _ := by norm_num
        _ ≤ 4096 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have h : ((PrimeTorus.splitPrimes N).card : ℝ) ≤ 16 := by exact_mod_cast hcard
          linarith
    have hsqrt : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx1
    linarith

/-- The original signed split-prime sum at every positive scale follows from
the same independent finite-height seed, forward estimate and inverse detector.
The cutoff and the constant agree with the finite-height calculation for x≥4. -/
theorem iterate_split_positive_scales (W : ℝ → ℝ) (hW : ∀ u, 0 ≤ W u ∧ W u ≤ 32)
    (hs : Function.support W ⊆ Set.Ioc (1/2) 2) (hseed : HeightFloor (height 0))
    (hforward : ∀ n, HeightFloor (height n) → WindowBound (fun t ↦ (W t : ℂ)) n)
    (hd : DetectsNextSlab (fun t ↦ (W t : ℂ))) :
    ∀ x, 0 < x → splitDifference W x ≤
      (10282 + 256 * max 0 (Real.log (4*x))) * Real.sqrt x := by
  intro x hx
  rcases le_or_gt 4 x with hx4 | hx4
  · have hlarge := (iterate_height_and_scale hseed hforward hd).2 x hx4
    have hpos := Real.log_nonneg (show 1 ≤ 4*x by linarith)
    rw [max_eq_right hpos]
    convert split_bound_from_gaussian W (by norm_num : (0 : ℝ) ≤ 32) hW hs hx4 hlarge using 1
    norm_num
  · apply (split_small_scales W hW hs hx hx4).trans
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (le_max_left _ _))

end CompactDualSpectrum.FloorIteration
#print axioms CompactDualSpectrum.FloorIteration.split_bound_from_gaussian
#print axioms CompactDualSpectrum.FloorIteration.iterate_split_positive_scales

#print axioms CompactDualSpectrum.FloorIteration.gaussian_sub_split_norm_le
