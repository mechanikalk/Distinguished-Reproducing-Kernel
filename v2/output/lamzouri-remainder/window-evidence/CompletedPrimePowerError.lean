import FloorSplitPrimes
import FloorArithmeticDetection

noncomputable section
open Finset
namespace CompactDualSpectrum.FloorIteration

/-- The squares contribute at most θ(√Y). All higher exponents have
base at most Y^(1/3), leaving room to absorb the number of exponents. -/
theorem psi_sub_theta_le_fourteen_sqrt {Y : ℝ} (hY : 2 ≤ Y) :
    Chebyshev.psi Y - Chebyshev.theta Y ≤ 14 * Real.sqrt Y := by
  have h1 : 1 ≤ Y := by linarith
  have h0 : 0 < Y := by linarith
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  let m := ⌊Real.log Y / Real.log 2⌋₊
  have hc : ((Icc 2 m).card : ℝ) ≤ Real.log Y / Real.log 2 := by
    calc
      _ ≤ (m : ℝ) := by exact_mod_cast (show (Icc 2 m).card ≤ m by simp)
      _ ≤ _ := Nat.floor_le (div_nonneg (Real.log_nonneg h1) hlog.le)
  have hthree : ∀ k ∈ Icc 2 m,
      Chebyshev.theta (Y ^ ((1:ℝ)/k)) ≤
        (if k = 2 then Real.log 4 * Real.sqrt Y else 0) +
        Real.log 4 * Y^((1:ℝ)/3) := by
    intro k hk
    apply (Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg h0.le _)).trans
    by_cases he : k = 2
    · subst k
      simp only [Nat.cast_ofNat, if_true, ← Real.sqrt_eq_rpow]
      exact le_add_of_nonneg_right (by positivity)
    · rw [if_neg he, zero_add]
      apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg (by norm_num))
      apply Real.rpow_le_rpow_of_exponent_le h1
      apply one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3)
      exact_mod_cast (show 3 ≤ k by have := (mem_Icc.mp hk).1; omega)
  have hsum :=
    Finset.sum_le_sum (s := Icc 2 m) hthree
  rw [sum_add_distrib, sum_ite_eq', sum_const, nsmul_eq_mul] at hsum
  have hsingle : (if 2 ∈ Icc 2 m then Real.log 4 * Real.sqrt Y else 0) ≤
      Real.log 4 * Real.sqrt Y := by
    split_ifs
    · exact le_rfl
    · positivity
  have hlogY := Real.log_le_rpow_div (ε := (1:ℝ)/6) h0.le (by norm_num)
  have hexp : Y^((1:ℝ)/6) * Y^((1:ℝ)/3) = Real.sqrt Y := by
    rw [← Real.rpow_add h0, Real.sqrt_eq_rpow]
    norm_num
  have htail : (Real.log Y / Real.log 2) * (Real.log 4 * Y^((1:ℝ)/3))
      ≤ 12 * Real.sqrt Y := by
    rw [hl4, ← hexp]
    calc
      _ = 2 * Real.log Y * Y^((1:ℝ)/3) := by field_simp
      _ ≤ 2 * (Y^((1:ℝ)/6) / (1/6)) * Y^((1:ℝ)/3) := by gcongr
      _ = _ := by ring
  have hweight : Real.log 4 ≤ 2 := by
    rw [hl4]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [Chebyshev.psi_eq_theta_add_sum_theta hY, add_sub_cancel_left]
  calc
    _ ≤ _ := hsum
    _ ≤ Real.log 4 * Real.sqrt Y + (Real.log Y / Real.log 2) * (Real.log 4 * Y^((1:ℝ)/3)) :=
      add_le_add hsingle (mul_le_mul_of_nonneg_right hc (by positivity))
    _ ≤ 2 * Real.sqrt Y + 12 * Real.sqrt Y :=
      add_le_add (mul_le_mul_of_nonneg_right hweight (Real.sqrt_nonneg _)) htail
    _ = _ := by ring

private theorem finiteGaussian_sub_split_le_sqrt (W : ℝ → ℝ) {B Y y : ℝ}
    (hB : 0 ≤ B) (hW : ∀ u, 0 ≤ W u ∧ W u ≤ B) (hs : Function.support W ⊆ Set.Ioc (1/2) 2)
    (hy : 4 ≤ y) (hY : 2*y ≤ Y) :
    finiteGaussianSum W Y y - PrimeTorus.primeSum ⌊Y⌋₊ W y ≤ 28*B*Real.sqrt Y := by
  have h2 : W (2/y) = 0 := by
    by_contra hn
    exact (not_lt_of_ge ((div_le_iff₀ (show 0 < y by linarith)).mpr (by linarith))) (hs hn).1
  let s := Ioc 0 ⌊Y⌋₊
  have hprime : (∑ p ∈ s with p.Prime, W (p/y) * gaussianMangoldt p) =
      PrimeTorus.primeSum ⌊Y⌋₊ W y := by
    rw [gaussian_weighted_prime_part s (fun n : ℕ ↦ W (n/y)) (by exact_mod_cast h2)]
    exact sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hsplit := sum_filter_add_sum_filter_not s Nat.Prime (fun n ↦ W (n/y) * gaussianMangoldt n)
  calc
    _ = ∑ n ∈ s with ¬n.Prime, W (n/y) * gaussianMangoldt n := by
      unfold finiteGaussianSum
      rw [← hprime]
      linarith
    _ ≤ 2*B*(Chebyshev.psi Y - Chebyshev.theta Y) :=
      (weighted_nonprime_norms_le (Y := Y) (by linarith) hB _ _ (fun n ↦ hW (n/y))
        (fun n ↦ (gaussianMangoldt_bounds n).2)).1
    _ ≤ 2*B*(14*Real.sqrt Y) := by
      gcongr
      apply psi_sub_theta_le_fourteen_sqrt
      linarith
    _ = _ := by ring

/-- All terms other than ordinary split primes cost square-root size even
at the completed cutoff. The same uniform constant works for every x ≥ 4. -/
theorem gaussian_sub_split_norm_le_sqrt (W : ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hW : ∀ u, 0 ≤ W u ∧ W u ≤ B) (hs : Function.support W ⊆ Set.Ioc (1/2) 2)
    {x : ℝ} (hx : 4 ≤ x) :
    ‖gaussianDifference (fun t ↦ (W t : ℂ)) x - (splitDifference W x : ℂ)‖ ≤
      112*B*Real.sqrt x := by
  have hx' : 4 ≤ 2*x := by linarith
  have hy : 2*x ≤ 4*x := by linarith
  have hy' : 2*(2*x) ≤ 4*x := by linarith
  obtain ⟨h1, h1pos, _⟩ := primeWindow_comparison W hB hW hs hx hy
  obtain ⟨h2, h2pos, _⟩ := primeWindow_comparison W hB hW hs hx' hy'
  have h1le := finiteGaussian_sub_split_le_sqrt W hB hW hs hx hy
  have h2le := finiteGaussian_sub_split_le_sqrt W hB hW hs hx' hy'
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

/-- A uniform square-root estimate above four is equivalent for the full
Gaussian signed sum and the ordinary split-prime signed sum. -/
theorem gaussian_sqrt_bound_iff_split (W : ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hW : ∀ u, 0 ≤ W u ∧ W u ≤ B) (hs : Function.support W ⊆ Set.Ioc (1/2) 2) :
    (∃ C : ℝ, ∀ x : ℝ, 4 ≤ x → ‖gaussianDifference (fun t ↦ (W t : ℂ)) x‖ ≤ C*Real.sqrt x) ↔
    (∃ C : ℝ, ∀ x : ℝ, 4 ≤ x → |splitDifference W x| ≤ C*Real.sqrt x) := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C + 112*B, fun x hx ↦ ?_⟩
    have h := norm_le_norm_sub_add (splitDifference W x : ℂ)
      (gaussianDifference (fun t ↦ (W t : ℂ)) x)
    rw [Complex.norm_real, Real.norm_eq_abs, norm_sub_rev] at h
    rw [add_mul]
    linarith [hC x hx, gaussian_sub_split_norm_le_sqrt W hB hW hs hx]
  · rintro ⟨C, hC⟩
    refine ⟨C + 112*B, fun x hx ↦ ?_⟩
    have h := norm_le_norm_sub_add (gaussianDifference (fun t ↦ (W t : ℂ)) x)
      (splitDifference W x : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    rw [add_mul]
    linarith [hC x hx, gaussian_sub_split_norm_le_sqrt W hB hW hs hx]

/-- A Gaussian strip zero to the right of one half detected by this
window forces arbitrarily late square-root excursions in the signed sum
over ordinary split primes. -/
theorem gaussian_zero_forces_late_split_sqrt_excursion {W : ℝ → ℝ} (hc : Continuous W)
    {B : ℝ} (hB : 0 ≤ B) (hW : ∀ t, 0 ≤ W t ∧ W t ≤ B)
    (hs : Function.support W ⊆ Set.Ioc (1/2) 2)
    {ρ : ℂ} (hρ : GaussianStripZero ρ) (hhalf : 1/2 < ρ.re)
    (hne : mellin (fun t ↦ (W t : ℂ)) ρ ≠ 0) (C X : ℝ) :
    ∃ x : ℝ, max 4 X < x ∧ C*Real.sqrt x < |splitDifference W x| := by
  have hsc : Function.support (fun t ↦ (W t : ℂ)) ⊆ Set.Icc (1/2) 2 := by
    intro t ht
    exact Set.Ioc_subset_Icc_self (hs (Complex.ofReal_ne_zero.mp ht))
  obtain ⟨x, hx, hlarge⟩ := gaussian_zero_forces_late_excursion
    (Complex.continuous_ofReal.comp hc) (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (0:ℝ) < 2) hsc hρ hhalf hne (C + 112*B) X
  have herr := gaussian_sub_split_norm_le_sqrt W hB hW hs ((le_max_left 4 X).trans hx.le)
  have hnorm := norm_le_norm_sub_add (gaussianDifference (fun t ↦ (W t : ℂ)) x)
    (splitDifference W x : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
  change (C + 112*B)*x^((1:ℝ)/2) < ‖gaussianDifference (fun t ↦ (W t : ℂ)) x‖ at hlarge
  rw [← Real.sqrt_eq_rpow, add_mul] at hlarge
  exact ⟨x, hx, by linarith only [hlarge, hnorm, herr]⟩

/-- Below scale four only split primes up to sixteen can occur.
Below scale one the completed sum vanishes. -/
private theorem split_small_scales (W : ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hW : ∀ t, 0 ≤ W t ∧ W t ≤ B) :
    ∃ K : ℝ, ∀ x : ℝ, 0 < x → x < 4 → |splitDifference W x| ≤ K*Real.sqrt x := by
  let A := ∑ p ∈ PrimeTorus.splitPrimes 16, 2*Real.log p*B
  have hA : 0 ≤ A := sum_nonneg fun p _ ↦
    mul_nonneg (mul_nonneg (by norm_num) (Real.log_natCast_nonneg p)) hB
  refine ⟨2*A, fun x hx hx4 ↦ ?_⟩
  let N := ⌊4*x⌋₊
  have hN : (N:ℝ) ≤ 4*x := Nat.floor_le (by positivity)
  by_cases hx1 : x < 1
  · have he : PrimeTorus.splitPrimes N = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hpN, hprime, hmod⟩ := mem_filter.mp hp
      have hp' : p ≤ N := (mem_Ioc.mp hpN).2
      have hNl : N < 4 := by exact_mod_cast (show (N:ℝ) < 4 by linarith)
      have := hprime.two_le
      omega
    simp only [splitDifference, PrimeTorus.primeSum, show ⌊4*x⌋₊ = N from rfl, he, sum_empty,
      mul_zero, sub_self, abs_zero]
    positivity
  have hsub : PrimeTorus.splitPrimes N ⊆ PrimeTorus.splitPrimes 16 := by
    intro p hp
    obtain ⟨hm, hs⟩ := mem_filter.mp hp
    have h16 : N ≤ 16 := by exact_mod_cast (show (N:ℝ) ≤ 16 by linarith)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1, (mem_Ioc.mp hm).2.trans h16⟩, hs⟩
  have hsum (y : ℝ) : 0 ≤ PrimeTorus.primeSum N W y ∧ PrimeTorus.primeSum N W y ≤ A := by
    constructor
    · exact sum_nonneg fun p _ ↦ mul_nonneg (mul_nonneg (by norm_num) (Real.log_natCast_nonneg p)) (hW _).1
    · unfold PrimeTorus.primeSum
      refine le_trans (Finset.sum_le_sum (g := fun p : ℕ ↦ 2*Real.log p*B) fun p _ ↦ ?_) ?_
      · exact mul_le_mul_of_nonneg_left (hW _).2 (mul_nonneg (by norm_num) (Real.log_natCast_nonneg p))
      · exact sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦
          mul_nonneg (mul_nonneg (by norm_num) (Real.log_natCast_nonneg p)) hB
  have hs1 : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt (le_of_not_gt hx1)
  have hvar : |splitDifference W x| ≤ 2*A := by
    change |2*PrimeTorus.primeSum N W x - PrimeTorus.primeSum N W (2*x)| ≤ 2*A
    obtain ⟨h0, hm⟩ := hsum x
    obtain ⟨h0', hm'⟩ := hsum (2*x)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact hvar.trans (le_mul_of_one_le_right (by positivity) hs1)

/-- Any uniform square-root bound on the completed split sum above four
extends to every positive scale. -/
theorem split_all_positive_scales_of_large_bound (W : ℝ → ℝ) {B L : ℝ} (hB : 0 ≤ B)
    (hW : ∀ t, 0 ≤ W t ∧ W t ≤ B)
    (hL : ∀ x : ℝ, 4 ≤ x → |splitDifference W x| ≤ L*Real.sqrt x) :
    ∃ C : ℝ, ∀ x : ℝ, 0 < x → |splitDifference W x| ≤ C*Real.sqrt x := by
  obtain ⟨K, hK⟩ := split_small_scales W hB hW
  refine ⟨max L K, fun x hx ↦ ?_⟩
  rcases le_or_gt 4 x with h4 | h4
  · exact (hL x h4).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  · exact (hK x hx h4).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

/-- Bounds at every positive scale for the Gaussian and split-prime sums
are equivalent. Small scales add only a finite constant. -/
theorem gaussian_sqrt_bound_iff_split_all_positive (W : ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hW : ∀ u, 0 ≤ W u ∧ W u ≤ B) (hs : Function.support W ⊆ Set.Ioc (1/2) 2) :
    (∃ C : ℝ, ∀ x : ℝ, 0 < x → ‖gaussianDifference (fun t ↦ (W t : ℂ)) x‖ ≤ C*Real.sqrt x) ↔
    (∃ C : ℝ, ∀ x : ℝ, 0 < x → |splitDifference W x| ≤ C*Real.sqrt x) := by
  have hiff := gaussian_sqrt_bound_iff_split W hB hW hs
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨L, hL⟩ := hiff.mp ⟨C, fun x hx ↦ hC x (by linarith)⟩
    exact split_all_positive_scales_of_large_bound W hB hW hL
  · rintro ⟨C, hC⟩
    obtain ⟨L, hL⟩ := hiff.mpr ⟨C, fun x hx ↦ hC x (by linarith)⟩
    apply all_positive_scales_of_large_bound hB _ _ hL
    · intro u
      simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW u).1] using (hW u).2
    · intro t ht
      exact Set.Ioc_subset_Icc_self (hs (Complex.ofReal_ne_zero.mp ht))

end CompactDualSpectrum.FloorIteration
#print axioms CompactDualSpectrum.FloorIteration.psi_sub_theta_le_fourteen_sqrt
#print axioms CompactDualSpectrum.FloorIteration.gaussian_sub_split_norm_le_sqrt
#print axioms CompactDualSpectrum.FloorIteration.gaussian_sqrt_bound_iff_split
#print axioms CompactDualSpectrum.FloorIteration.gaussian_zero_forces_late_split_sqrt_excursion
#print axioms CompactDualSpectrum.FloorIteration.gaussian_sqrt_bound_iff_split_all_positive
#print axioms CompactDualSpectrum.FloorIteration.split_all_positive_scales_of_large_bound
