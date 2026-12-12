import SriramRamanujanModes
import GaussianEulerCutoff
import GaussianEvenPrimePowers

noncomputable section
open Finset ArithmeticFunction
namespace CompactDualSpectrum

/-- The signed parity-log coefficient at a single norm after summing the two
coprimality Fourier modes over every ordered factorization. -/
def completedModeCoeff (n : ℕ) : ℂ :=
  ∑ dt ∈ n.divisorsAntidiagonal,
    (∑ uv ∈ dt.1.divisorsAntidiagonal, (ZMod.χ₄ uv.2 : ℂ) *
      coprimalityFirstMode uv.1 * coprimalityFirstMode uv.2) * (gaussianParityLog dt.2 : ℂ)

theorem completedModeCoeff_eq_convolution (n : ℕ) :
    completedModeCoeff n = ((gaussianInverseCoeff * gaussianParityLog) n : ℂ) := by
  simp only [completedModeCoeff, mul_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    gaussianInverseCoeff_eq_firstMode_sum]

/-- The full mode sum already occurs at a finite Euler cutoff containing all
prime divisors of n. -/
theorem completedModeCoeff_eq_eulerPrefix (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (n : ℕ) (hdiv : ∀ p, Nat.Prime p → p ∣ n → p ∈ S) :
    completedModeCoeff n = ((gaussianEulerPrefix S * gaussianParityLog) n : ℂ) := by
  rw [completedModeCoeff_eq_convolution]
  congr 1
  simp only [mul_apply]
  refine sum_congr rfl fun uv huv ↦ ?_
  have hd : uv.1 ∣ n := ⟨uv.2, (Nat.mem_divisorsAntidiagonal.mp huv).1.symm⟩
  rw [gaussianEulerPrefix_eq_inverseCoeff S hS uv.1 (fun p hp hpu ↦ hdiv p hp (hpu.trans hd))]

private theorem gaussianMangoldt_double_odd_eq_zero {n : ℕ} (hn : 1 < n) (ho : Odd n) :
    gaussianMangoldt (2*n) = 0 := by
  apply not_ne_iff.mp
  intro h
  obtain ⟨j, hj⟩ := (gaussianMangoldt_even_ne_zero_iff (even_two_mul n)).mp h
  have hn' : n = 2^j := by rw [pow_succ, Nat.mul_comm] at hj; omega
  cases j with
  | zero => simp_all
  | succ k =>
    have he : Even n := hn' ▸ even_two.pow_of_ne_zero (by omega)
    exact Nat.not_even_iff_odd.mpr ho he

private theorem modeCoefficient_formula (n : ℕ) :
    completedModeCoeff n = ((if Even n then 2 * gaussianMangoldt (n/2) else 0) -
      gaussianMangoldt n + (if n = 2 then 2 * Real.log 2 else 0) : ℝ) := by
  rw [completedModeCoeff_eq_convolution, gaussianInverseCoeff_mul_parityLog]
  rfl

/-- The exact two coefficients associated with each odd norm exceeding one. -/
theorem completedModeCoeff_odd_pair {n : ℕ} (hn : 1 < n) (ho : Odd n) :
    completedModeCoeff n = -(gaussianMangoldt n : ℂ) ∧
      completedModeCoeff (2*n) = 2 * (gaussianMangoldt n : ℂ) := by
  have hne : ¬ Even n := Nat.not_even_iff_odd.mpr ho
  have hn₂ : n ≠ 2 := by rintro rfl; exact hne even_two
  have htwo : 2*n ≠ 2 := by omega
  simp only [modeCoefficient_formula, if_neg hne, if_neg hn₂, zero_sub, add_zero,
    if_pos (even_two_mul n), Nat.mul_div_cancel_left n (by decide : 0 < 2),
    gaussianMangoldt_double_odd_eq_zero hn ho, sub_zero, if_neg htwo,
    Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat, and_self]

/-- All factorizations at an odd norm with at least two distinct prime factors
cancel, both at that norm and its double. -/
theorem completedModeCoeff_mixed_odd_pair {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (h : ¬ IsPrimePow n) :
    completedModeCoeff n = 0 ∧ completedModeCoeff (2*n) = 0 := by
  simpa [gaussianMangoldt, vonMangoldt_eq_zero_iff.mpr h] using completedModeCoeff_odd_pair hn ho

/-- At a split prime every positive power, together with its double, survives
the complete divisor sum with explicit opposite coefficients. -/
theorem completedModeCoeff_split_prime_pair {p : ℕ} (hp : p.Prime) (hs : p % 4 = 1) (k : ℕ) :
    completedModeCoeff (p^(k+1)) = -2 * (Real.log p : ℂ) ∧
      completedModeCoeff (2*p^(k+1)) = 4 * (Real.log p : ℂ) := by
  have ho : Odd p := hp.odd_of_ne_two (by rintro rfl; norm_num at hs)
  have hn : 1 < p^(k+1) := Nat.one_lt_pow (Nat.succ_ne_zero _) hp.one_lt
  have hΛ : gaussianMangoldt (p^(k+1)) = 2 * Real.log p := by
    rw [gaussianMangoldt_prime_pow hp (Nat.succ_ne_zero _), ZMod.χ₄_nat_one_mod_four hs]
    norm_num
  obtain ⟨h₁,h₂⟩ := completedModeCoeff_odd_pair hn ho.pow
  rw [h₁,h₂,hΛ]
  push_cast
  constructor <;> ring

/-- Summing all paired occurrences for any finite collection of split-prime
powers leaves precisely the signed dyadic weight of those prime powers. -/
theorem completedModeCoeff_split_weighted_pairs (s : Finset (ℕ × ℕ))
    (hp : ∀ pk ∈ s, pk.1.Prime ∧ pk.1 % 4 = 1) (W : ℕ → ℂ) :
    (∑ pk ∈ s, (completedModeCoeff (pk.1^(pk.2+1)) * W (pk.1^(pk.2+1)) +
      completedModeCoeff (2*pk.1^(pk.2+1)) * W (2*pk.1^(pk.2+1)))) =
    ∑ pk ∈ s, (2 * (Real.log pk.1 : ℂ)) *
      (2 * W (2*pk.1^(pk.2+1)) - W (pk.1^(pk.2+1))) := by
  refine sum_congr rfl fun pk hk ↦ ?_
  obtain ⟨h₁,h₂⟩ := completedModeCoeff_split_prime_pair (hp pk hk).1 (hp pk hk).2 pk.2
  rw [h₁,h₂]
  ring

private theorem split_power_window_le {p : ℕ} (hp : 4 < p) {x B : ℝ} (hx : 0 < x)
    {W : ℝ → ℂ} (hs : Function.support W ⊆ Set.Icc (1/2) 2) (hW : ∀ u, ‖W u‖ ≤ B)
    (E : Finset ℕ) :
    ‖∑ k ∈ E, W ((p : ℝ)^(k+1)/x)‖ ≤ B := by
  have hpr : (4 : ℝ) < p := by exact_mod_cast hp
  have hpow (i j : ℕ) (hij : i < j) (hi : W ((p : ℝ)^(i+1)/x) ≠ 0)
      (hj : W ((p : ℝ)^(j+1)/x) ≠ 0) : False := by
    have hsmall := (le_div_iff₀ hx).mp (hs hi).1
    have hlarge := (div_le_iff₀ hx).mp (hs hj).2
    have hgap := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ p) (by omega : (i+1)+1 ≤ j+1)
    rw [pow_succ (p : ℝ) (i+1)] at hgap
    have hlt := mul_lt_mul_of_pos_left hpr (by positivity : 0 < (p : ℝ)^(i+1))
    linarith
  by_cases hex : ∃ k ∈ E, W ((p : ℝ)^(k+1)/x) ≠ 0
  · obtain ⟨j,hj,hw⟩ := hex
    rw [Finset.sum_eq_single_of_mem j hj]
    · exact hW _
    · intro i _ hij
      by_contra hi
      rcases lt_or_gt_of_ne hij with h | h
      · exact hpow i j h hi hw
      · exact hpow j i h hw hi
  · push Not at hex
    rw [Finset.sum_eq_zero hex, norm_zero]
    exact (norm_nonneg _).trans (hW 0)

/-- The part of the completed Fourier-mode sum carried by a chosen set of
exponents of a single split prime. Both locations of each dyadic pair are
evaluated in the common norm window at scale 2x. -/
def splitPrimeModeBlock (p : ℕ) (E : Finset ℕ) (W : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ k ∈ E, (completedModeCoeff (p^(k+1)) * W ((p : ℝ)^(k+1)/(2*x)) +
    completedModeCoeff (2*p^(k+1)) * W ((p : ℝ)^(k+1)/x))

/-- At most one power of each split prime meets each of the two windows, so
even the full finite ladder of that prime has a uniform logarithmic cost. -/
theorem splitPrimeModeBlock_norm_le {p : ℕ} (hp : p.Prime) (hp₄ : p % 4 = 1)
    (E : Finset ℕ) {W : ℝ → ℂ} {B x : ℝ} (hx : 0 < x)
    (hs : Function.support W ⊆ Set.Icc (1/2) 2) (hW : ∀ u, ‖W u‖ ≤ B) :
    ‖splitPrimeModeBlock p E W x‖ ≤ 6 * B * Real.log p := by
  have hp5 : 4 < p := by have := hp.two_le; omega
  have hlog := Real.log_natCast_nonneg p
  let S := fun y : ℝ ↦ ∑ k ∈ E, W ((p : ℝ)^(k+1)/y)
  have he : splitPrimeModeBlock p E W x =
      (-2 * (Real.log p : ℂ)) * S (2*x) + (4 * (Real.log p : ℂ)) * S x := by
    simp only [splitPrimeModeBlock, S, Finset.mul_sum, ←Finset.sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    obtain ⟨h₁,h₂⟩ := completedModeCoeff_split_prime_pair hp hp₄ k
    rw [h₁,h₂]
  have h₁ := split_power_window_le hp5 hx hs hW E
  have h₂ := split_power_window_le hp5 (by positivity : 0 < 2*x) hs hW E
  change ‖S x‖ ≤ B at h₁
  change ‖S (2*x)‖ ≤ B at h₂
  rw [he]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hlog]
  nlinarith [mul_le_mul_of_nonneg_left h₁ hlog, mul_le_mul_of_nonneg_left h₂ hlog]

/-- At every positive scale, summing the complete split-prime ladders for
all bases through 2 sqrt(x), with arbitrary finite exponent cutoffs, costs
at most a constant times sqrt(x). -/
theorem completed_small_split_prime_sum_le (P : Finset ℕ) (E : ℕ → Finset ℕ)
    {W : ℝ → ℂ} {B x : ℝ} (hx : 0 < x)
    (hs : Function.support W ⊆ Set.Icc (1/2) 2) (hW : ∀ u, ‖W u‖ ≤ B)
    (hP : ∀ p ∈ P, p.Prime ∧ p%4 = 1 ∧ (p : ℝ) ≤ 2 * Real.sqrt x) :
    ‖∑ p ∈ P, splitPrimeModeBlock p (E p) W x‖ ≤
      12 * Real.log 4 * B * Real.sqrt x := by
  let y := 2 * Real.sqrt x
  have hB : 0 ≤ B := (norm_nonneg _).trans (hW 0)
  have hsub : P ⊆ (Ioc 0 ⌊y⌋₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨hprime,_,hy⟩ := hP p hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hprime.pos, Nat.le_floor hy⟩, hprime⟩
  have hsum : (∑ p ∈ P, Real.log p) ≤ Chebyshev.theta y :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ ↦ Real.log_natCast_nonneg i)
  calc
    _ ≤ ∑ p ∈ P, ‖splitPrimeModeBlock p (E p) W x‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ P, 6*B*Real.log p := sum_le_sum fun p hp ↦
      splitPrimeModeBlock_norm_le (hP p hp).1 (hP p hp).2.1 (E p) hx hs hW
    _ = 6*B*∑ p ∈ P, Real.log p := (Finset.mul_sum ..).symm
    _ ≤ 6*B*(Real.log 4*y) := mul_le_mul_of_nonneg_left
      (hsum.trans (Chebyshev.theta_le_log4_mul_x (by dsimp [y]; positivity))) (by positivity)
    _ = _ := by dsimp [y]; ring

/-- Above the square-root threshold only the first power can meet either
half of the signed window. -/
theorem splitPrimeModeBlock_eq_first_of_large {p : ℕ} (hp : p.Prime) (hp₄ : p % 4 = 1)
    (E : Finset ℕ) {W : ℝ → ℂ} {x : ℝ} (hx : 0 < x)
    (hs : Function.support W ⊆ Set.Icc (1/2) 2) (hlarge : 2 * Real.sqrt x < (p : ℝ)) :
    splitPrimeModeBlock p E W x = if 0 ∈ E then
      (2 * (Real.log p : ℂ)) * (2 * W (p/x) - W (p/(2*x))) else 0 := by
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hsq : 4*x < (p : ℝ)^2 := by
    have h := mul_self_lt_mul_self (by positivity : 0 ≤ 2 * Real.sqrt x) hlarge
    nlinarith [Real.sq_sqrt hx.le]
  have hzero (k : ℕ) (hk : k ≠ 0) :
      completedModeCoeff (p^(k+1)) * W ((p : ℝ)^(k+1)/(2*x)) +
        completedModeCoeff (2*p^(k+1)) * W ((p : ℝ)^(k+1)/x) = 0 := by
    have hpk := hsq.trans_le (pow_le_pow_right₀ hp1 (by omega : 2 ≤ k+1))
    have h₂ : W ((p : ℝ)^(k+1)/(2*x)) = 0 := by
      by_contra h
      have hh := (div_le_iff₀ (by positivity : 0 < 2*x)).mp (hs h).2
      linarith
    have h₁ : W ((p : ℝ)^(k+1)/x) = 0 := by
      by_contra h
      have hh := (div_le_iff₀ hx).mp (hs h).2
      linarith
    simp [h₂,h₁]
  rw [splitPrimeModeBlock]
  by_cases hem : 0 ∈ E
  · rw [if_pos hem, sum_eq_single_of_mem 0 hem (fun k _ hk ↦ hzero k hk)]
    obtain ⟨h₁,h₂⟩ := completedModeCoeff_split_prime_pair hp hp₄ 0
    rw [h₁,h₂]
    simp only [Nat.zero_add, pow_one]
    ring
  · rw [if_neg hem]
    exact sum_eq_zero (fun k hk ↦ hzero k (fun he ↦ hem (he ▸ hk)))

/-- The completed split-prime Fourier mass differs from the large first
powers by at most 12 B log(4) sqrt(x), for any finite cutoffs in the prime
bases and exponents. -/
theorem completed_split_sum_sub_large_first_le (P : Finset ℕ) (E : ℕ → Finset ℕ)
    {W : ℝ → ℂ} {B x : ℝ} (hx : 0 < x)
    (hs : Function.support W ⊆ Set.Icc (1/2) 2) (hW : ∀ u, ‖W u‖ ≤ B)
    (hP : ∀ p ∈ P, p.Prime ∧ p%4 = 1) :
    ‖(∑ p ∈ P, splitPrimeModeBlock p (E p) W x) -
      ∑ p ∈ P.filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ 2 * Real.sqrt x), (if 0 ∈ E p then
        (2 * (Real.log p : ℂ)) * (2 * W (p/x) - W (p/(2*x))) else 0)‖ ≤
      12 * Real.log 4 * B * Real.sqrt x := by
  let small := fun p : ℕ ↦ (p : ℝ) ≤ 2 * Real.sqrt x
  let f := fun p : ℕ ↦ splitPrimeModeBlock p (E p) W x
  have h := Finset.sum_filter_add_sum_filter_not P small f
  have hbig : (∑ p ∈ P with ¬ small p, f p) = ∑ p ∈ P with ¬ small p, (if 0 ∈ E p then
      (2 * (Real.log p : ℂ)) * (2 * W (p/x) - W (p/(2*x))) else 0) := by
    apply sum_congr rfl
    intro p hp
    obtain ⟨hmem,hgt⟩ := mem_filter.mp hp
    exact splitPrimeModeBlock_eq_first_of_large (hP p hmem).1 (hP p hmem).2 (E p)
      hx hs (lt_of_not_ge hgt)
  rw [← hbig, ← h, add_sub_cancel_right]
  exact completed_small_split_prime_sum_le (P.filter small) E hx hs hW (fun p hp ↦
    ⟨(hP p (mem_filter.mp hp).1).1, (hP p (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩)

end CompactDualSpectrum

#print axioms CompactDualSpectrum.completedModeCoeff_eq_convolution
#print axioms CompactDualSpectrum.completedModeCoeff_eq_eulerPrefix
#print axioms CompactDualSpectrum.completedModeCoeff_odd_pair
#print axioms CompactDualSpectrum.completedModeCoeff_mixed_odd_pair
#print axioms CompactDualSpectrum.completedModeCoeff_split_prime_pair
#print axioms CompactDualSpectrum.completedModeCoeff_split_weighted_pairs
#print axioms CompactDualSpectrum.splitPrimeModeBlock_norm_le
#print axioms CompactDualSpectrum.completed_small_split_prime_sum_le
#print axioms CompactDualSpectrum.splitPrimeModeBlock_eq_first_of_large
#print axioms CompactDualSpectrum.completed_split_sum_sub_large_first_le
