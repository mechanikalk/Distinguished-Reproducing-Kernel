import SignedSplitScaleAverage
import CompletedPrimePowerError
import ManuscriptPacketSmoothness
import ManuscriptPacketTruncation
import Mathlib.Analysis.Calculus.ContDiff.RCLike

open Finset Set
open scoped NNReal
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CompactDualSpectrum.FloorIteration

/-- A common completed cutoff makes the variation between adjacent physical
scales a finite sum. Chebyshev's upper bound cancels the reciprocal scale
from differentiating the radial argument. -/
theorem splitWindow_local_lipschitz {W : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L W)
    (hs : Function.support W ⊆ Ioc (1/2) 2) {x y : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) (hyx : y ≤ 4*x) :
    |splitWindow W y - splitWindow W x| ≤ 32 * Real.log 4 * L * (y-x) := by
  have hy := hx.trans_le hxy
  have hd0 : 0 ≤ y-x := sub_nonneg.mpr hxy
  let P := PrimeTorus.splitPrimes ⌊2*y⌋₊
  have hP : ∑ p ∈ P, Real.log p ≤ Real.log 4 * (2*y) := by
    refine le_trans (b := Chebyshev.theta (2*y)) ?_ (Chebyshev.theta_le_log4_mul_x (by positivity))
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩
    · exact fun p _ _ ↦ Real.log_natCast_nonneg p
  have hpoint (p : ℕ) (hp : p ∈ P) : |W (p/y)-W (p/x)| ≤ L*(2*(y-x)/x) := by
    have hp0 : 0 ≤ (p:ℝ) := by positivity
    have hp2 : (p:ℝ) ≤ 2*y := (Nat.le_floor_iff (by positivity)).mp (mem_Ioc.mp (mem_filter.mp hp).1).2
    have hd : (p:ℝ)/x-(p:ℝ)/y = (p/y)*((y-x)/x) := by field_simp
    have hv : (p:ℝ)/y ≤ p/x := div_le_div_of_nonneg_left hp0 hx hxy
    have hh := hL.dist_le_mul (p/y) (p/x)
    simp only [Real.dist_eq] at hh
    rw [abs_sub_comm ((p:ℝ)/y), abs_of_nonneg (sub_nonneg.mpr hv), hd] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hy).mpr (by linarith))
      (div_nonneg (sub_nonneg.mpr hxy) hx.le)
  rw [splitWindow_eq_of_cutoff W hs hx (show 2*x ≤ 2*y by linarith)]
  change |(∑ p ∈ P, 2 * Real.log p * W (p/y)) -
    ∑ p ∈ P, 2 * Real.log p * W (p/x)| ≤ _
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ P, |2 * Real.log p * W (p/y) - 2 * Real.log p * W (p/x)| :=
      abs_sum_le_sum_abs ..
    _ ≤ ∑ p ∈ P, Real.log p * (2 * L * (2*(y-x)/x)) := by
      apply sum_le_sum
      intro p hp
      rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) (Real.log_natCast_nonneg p))]
      calc
        _ ≤ (2*Real.log p) * (L * (2*(y-x)/x)) :=
          mul_le_mul_of_nonneg_left (hpoint p hp) (by positivity)
        _ = _ := by ring
    _ = (∑ p ∈ P, Real.log p) * (2 * L * (2*(y-x)/x)) := (sum_mul ..).symm
    _ ≤ (Real.log 4 * (2*y)) * (2 * L * (2*(y-x)/x)) :=
      mul_le_mul_of_nonneg_right hP (by positivity)
    _ ≤ _ := by
      have hh : y/x ≤ 4 := (div_le_iff₀ hx).mpr hyx
      calc
        _ = (y/x) * (8*Real.log 4*L*(y-x)) := by ring
        _ ≤ 4 * (8*Real.log 4*L*(y-x)) := mul_le_mul_of_nonneg_right hh (by positivity)
        _ = _ := by ring

/-- The dyadic difference uses both physical windows with their own scales. -/
theorem splitDifference_local_lipschitz {W : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L W)
    (hs : Function.support W ⊆ Ioc (1/2) 2) {x y : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) (hyx : y ≤ 4*x) :
    |splitDifference W y - splitDifference W x| ≤ 128 * Real.log 4 * L * (y-x) := by
  have hform (t : ℝ) (ht : 0 < t) :
      splitDifference W t = 2*splitWindow W t - splitWindow W (2*t) := by
    rw [splitWindow_eq_of_cutoff W hs ht (show 2*t ≤ 4*t by linarith),
      splitWindow_eq_of_cutoff W hs (show 0 < 2*t by positivity) (show 2*(2*t) ≤ 4*t by linarith)]
    rfl
  have h1 := splitWindow_local_lipschitz hL hs hx hxy hyx
  have h2 := splitWindow_local_lipschitz hL hs (x := 2*x) (y := 2*y)
    (by positivity) (by linarith) (by linarith)
  rw [hform _ (hx.trans_le hxy), hform _ hx]
  rw [show (2*splitWindow W y - splitWindow W (2*y)) - (2*splitWindow W x - splitWindow W (2*x)) =
    2*(splitWindow W y - splitWindow W x) - (splitWindow W (2*y) - splitWindow W (2*x)) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
  linarith

/-- Every real scale at least four lies within three square roots of its
preceding integer square. The modulus estimate transfers a square-root
bound with a scale-independent additive change in the constant. -/
theorem split_sqrt_bound_of_square_scales {W : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L W)
    (hs : Function.support W ⊆ Ioc (1/2) 2) {C : ℝ}
    (hC : ∀ n : ℕ, 2 ≤ n → |splitDifference W ((n:ℝ)^2)| ≤ C*n) {y : ℝ} (hy : 4 ≤ y) :
    |splitDifference W y| ≤ (|C|+384*Real.log 4*L)*Real.sqrt y := by
  let n := ⌊Real.sqrt y⌋₊
  have hroot : 2 ≤ Real.sqrt y := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hn2 : 2 ≤ n := Nat.le_floor (by simpa using hroot)
  have hnr : (n:ℝ) ≤ Real.sqrt y := Nat.floor_le (Real.sqrt_nonneg y)
  have hsu : Real.sqrt y < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hnreal : (2:ℝ) ≤ n := by exact_mod_cast hn2
  have hsqr := Real.sq_sqrt (by linarith : 0 ≤ y)
  have hlo : (n:ℝ)^2 ≤ y := by nlinarith [sq_le_sq' (by linarith : -Real.sqrt y ≤ (n:ℝ)) hnr]
  have hu : y < ((n:ℝ)+1)^2 := by nlinarith [mul_self_lt_mul_self (Real.sqrt_nonneg y) hsu]
  have hfactor : y ≤ 4*(n:ℝ)^2 := by
    have hm := mul_self_lt_mul_self (by linarith : 0 ≤ (n:ℝ)+1) (show (n:ℝ)+1 < 2*n by linarith)
    nlinarith
  have hgap : y-(n:ℝ)^2 ≤ 3*Real.sqrt y := by nlinarith
  have hnear := splitDifference_local_lipschitz hL hs (by positivity : 0 < (n:ℝ)^2) hlo hfactor
  calc
    _ ≤ |splitDifference W ((n:ℝ)^2)| + |splitDifference W y - splitDifference W ((n:ℝ)^2)| := by
      convert abs_add_le (splitDifference W ((n:ℝ)^2)) (splitDifference W y - splitDifference W ((n:ℝ)^2)) using 1
      congr 1
      ring
    _ ≤ |C| * Real.sqrt y + (128 * Real.log 4 * L) * (3*Real.sqrt y) := by
      apply add_le_add
      · exact (hC n hn2).trans (mul_le_mul (le_abs_self _) hnr (by positivity) (abs_nonneg _))
      · exact hnear.trans (mul_le_mul_of_nonneg_left hgap (by positivity))
    _ = _ := by ring

theorem manuscript_split_sqrt_iff_square_scales :
    (∃ C : ℝ, ∀ y : ℝ, 0 < y → |splitDifference CompactDualHeight.manuscriptWindow y| ≤ C*Real.sqrt y) ↔
    (∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → |splitDifference CompactDualHeight.manuscriptWindow ((n:ℝ)^2)| ≤ C*n) := by
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨C, fun n hn ↦ ?_⟩
    have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    calc
      _ ≤ C * Real.sqrt ((n:ℝ)^2) := hC ((n:ℝ)^2) (pow_pos hnpos _)
      _ = C * n := congrArg (fun t : ℝ ↦ C*t) (Real.sqrt_sq hnpos.le)
  · rintro ⟨C,hC⟩
    obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
      (CompactDualHeight.compact_of_support_interval (CompactDualHeight.manuscriptWindow_support.trans Ioc_subset_Icc_self))
      CompactDualHeight.manuscriptWindow_contDiff (by simp)
    exact split_all_positive_scales_of_large_bound _ (by norm_num : (0:ℝ) ≤ 32)
      (fun t ↦ ⟨CompactDualHeight.manuscriptWindow_nonneg t,CompactDualHeight.manuscriptWindow_le_thirtyTwo t⟩)
      (fun y hy ↦ split_sqrt_bound_of_square_scales hL CompactDualHeight.manuscriptWindow_support hC hy)


/-- At the square scale n² the ceiling of log base two of n gives sufficient
depth in the actual tilted-box construction. A single constant controlling
those finite signed sums is equivalent to the desired bound on every scale. -/
theorem manuscript_split_sqrt_iff_finite_square_scales :
    (∃ C : ℝ, ∀ y : ℝ, 0 < y →
      |splitDifference CompactDualHeight.manuscriptWindow y| ≤ C * Real.sqrt y) ↔
    (∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      |splitDifference (CompactDualHeight.finiteManuscriptWindow (Nat.clog 2 n)) ((n:ℝ)^2)| ≤ C*n) := by
  rw [manuscript_split_sqrt_iff_square_scales]
  obtain ⟨A, _, hA⟩ := manuscript_split_truncation_sqrt
  have he (n : ℕ) (hn : 2 ≤ n) :
      |splitDifference CompactDualHeight.manuscriptWindow ((n:ℝ)^2) -
        splitDifference (CompactDualHeight.finiteManuscriptWindow (Nat.clog 2 n)) ((n:ℝ)^2)| ≤ A*n := by
    have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hd : (n:ℝ) ≤ (2:ℝ)^(Nat.clog 2 n) := by exact_mod_cast (Nat.le_pow_clog (by decide : 1 < 2) n)
    calc
      _ ≤ A * Real.sqrt ((n:ℝ)^2) := hA (x := (n:ℝ)^2) (Nat.clog 2 n)
        (pow_pos hnpos _) (by rwa [Real.sqrt_sq hnpos.le])
      _ = A * n := congrArg (fun t : ℝ ↦ A*t) (Real.sqrt_sq hnpos.le)
  constructor <;> rintro ⟨C,hC⟩ <;> refine ⟨C+A, fun n hn ↦ ?_⟩
  · have habs := abs_abs_sub_abs_le_abs_sub
      (splitDifference CompactDualHeight.manuscriptWindow ((n:ℝ)^2))
      (splitDifference (CompactDualHeight.finiteManuscriptWindow (Nat.clog 2 n)) ((n:ℝ)^2))
    have hp := (abs_le.mp (habs.trans (he n hn))).1
    linarith [hC n hn]
  · have habs := abs_abs_sub_abs_le_abs_sub
      (splitDifference CompactDualHeight.manuscriptWindow ((n:ℝ)^2))
      (splitDifference (CompactDualHeight.finiteManuscriptWindow (Nat.clog 2 n)) ((n:ℝ)^2))
    have hp := (abs_le.mp (habs.trans (he n hn))).2
    linarith [hC n hn]

end CompactDualSpectrum.FloorIteration
#print axioms CompactDualSpectrum.FloorIteration.splitDifference_local_lipschitz
#print axioms CompactDualSpectrum.FloorIteration.split_sqrt_bound_of_square_scales
#print axioms CompactDualSpectrum.FloorIteration.manuscript_split_sqrt_iff_square_scales

#print axioms CompactDualSpectrum.FloorIteration.manuscript_split_sqrt_iff_finite_square_scales
