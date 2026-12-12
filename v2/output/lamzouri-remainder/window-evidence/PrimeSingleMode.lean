import PrimeFactorialMode
import PrimeModeObstruction
import PrimePolynomialCompression

/-!
Use a frequency divisible by every possible least prime divisor of a composite
modulus. A factorial gives such a frequency and its residue can be obtained by
block polynomial evaluation. No floating point evaluation of a root is needed.
-/

open Polynomial Finset
namespace CompactDualSpectrum

theorem eval_coprimality_mode (n : ℕ) (z : ℂ) :
    (coprimalityPolynomial n).eval₂ (Int.castRingHom ℂ) z =
      ∑ k ∈ (range n).filter (fun k ↦ k.Coprime n), z ^ k := by
  change eval₂RingHom (Int.castRingHom ℂ) z _ = _
  simp [coprimalityPolynomial]

theorem eval_full_mode {n : ℕ} (hn : 1 < n) {z : ℂ} (hz : z ^ n = 1) (hne : z ≠ 1) :
    (fullResiduePolynomial n).eval₂ (Int.castRingHom ℂ) z = -1 := by
  have hg : ∑ k ∈ range n, z ^ k = 0 := by
    refine eq_zero_of_ne_zero_of_mul_left_eq_zero (sub_ne_zero_of_ne hne) ?_
    rw [mul_geom_sum, hz, sub_self]
  change eval₂RingHom (Int.castRingHom ℂ) z _ = _
  rw [fullResiduePolynomial, map_sum]
  simp [sum_erase_eq_sub (mem_range.mpr (show 0 < n by omega)), hg]

/-- For an odd modulus, a mode returning the prime value must be primitive. -/
theorem coprime_frequency_of_neg_one {n m : ℕ} (ho : Odd n) {ζ : ℂ} (hζ : ζ ^ n = 1)
    (he : (coprimalityPolynomial n).eval₂ (Int.castRingHom ℂ) (ζ ^ m) = -1) :
    n.Coprime m := by
  by_contra hc
  obtain ⟨p, hp, hpn, a, ha⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hz : (ζ ^ m) ^ (n / p) = 1 := by
    rw [ha, pow_mul, pow_right_comm (ζ ^ p) a, ← pow_mul ζ p, Nat.mul_div_cancel' hpn,
      hζ, one_pow]
  rw [eval_coprimality_mode] at he
  exact coprime_sum_ne_neg_one_of_prime_dvd ho hp hpn hz he

/-- On odd inputs a single chosen Fourier sample is a necessary and sufficient
condition. The sample can wrap to frequency zero for a composite input. -/
theorem prime_iff_single_factorial_mode {n b : ℕ} (hn : 1 < n) (ho : Odd n)
    (hlo : n.sqrt ≤ b) (hhi : b < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    n.Prime ↔ (coprimalityPolynomial n).eval₂ (Int.castRingHom ℂ) (ζ ^ b.factorial) = -1 := by
  have hc := prime_iff_coprime_factorial hn hlo hhi
  constructor
  · intro hp
    rw [coprimalityPolynomial_of_prime hp]
    have h := hζ.pow_of_coprime _ (hc.mp hp).symm
    exact eval_full_mode hn h.pow_eq_one (h.ne_one hn)
  · exact fun he ↦ hc.mpr (coprime_frequency_of_neg_one ho hζ.pow_eq_one he)

/-- Equality of the two page-20 polynomials at just this root suffices,
including the case when the chosen root is one. -/
theorem prime_iff_single_polynomial_match {n b : ℕ} (hn : 1 < n) (ho : Odd n)
    (hlo : n.sqrt ≤ b) (hhi : b < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    n.Prime ↔ (coprimalityPolynomial n).eval₂ (Int.castRingHom ℂ) (ζ ^ b.factorial) =
      (fullResiduePolynomial n).eval₂ (Int.castRingHom ℂ) (ζ ^ b.factorial) := by
  refine ⟨fun hp ↦ by rw [coprimalityPolynomial_of_prime hp], fun he ↦ ?_⟩
  by_cases h : ζ ^ b.factorial = 1
  · have h1 : IsPrimitiveRoot (ζ ^ b.factorial) 1 := by rw [h]; exact IsPrimitiveRoot.one
    have hd := (eval₂_eq_iff_cyclotomic_dvd_sub (by decide : 0 < 1) h1).mp he.symm
    rw [cyclotomic_one] at hd
    exact (prime_iff_cyclic_fold hn 1).mpr (by rwa [pow_one])
  · have hz : (ζ ^ b.factorial) ^ n = 1 := by rw [pow_right_comm, hζ.pow_eq_one, one_pow]
    exact (prime_iff_single_factorial_mode hn ho hlo hhi hζ).mpr
      (he.trans (eval_full_mode hn hz h))

/-- Check the chosen Fourier predicate using only modular integer operations.
The complexity of the multipoint evaluator is separate from this identity. -/
theorem factorial_mode_iff_modular_blocks {n : ℕ} (hn : 5 ≤ n) (ho : Odd n)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    let s := n.sqrt.sqrt + 1
    (coprimalityPolynomial n).eval₂ (Int.castRingHom ℂ) (ζ ^ (s ^ 2).factorial) = -1 ↔
      Nat.gcd n ((∏ j ∈ range s, ∏ i ∈ range s, (s * j + i + 1)) % n) = 1 := by
  exact (prime_iff_single_factorial_mode (by omega) ho
    (fourth_root_cutoff hn).1 (fourth_root_cutoff hn).2 hζ).symm.trans
      (prime_iff_gcd_blocks_mod_eq_one hn)

/-- The much smaller polynomial used for the product tree. -/
noncomputable def modeBlockPolynomial (n s : ℕ) : (ZMod n)[X] :=
  ∏ i ∈ range s, (X + C ((i : ZMod n) + 1))

theorem modeBlockPolynomial_product (n s : ℕ) :
    (∏ j ∈ range s, (modeBlockPolynomial n s).eval ((s : ZMod n) * j)).val =
      (∏ j ∈ range s, ∏ i ∈ range s, (s * j + i + 1)) % n := by
  rw [← ZMod.val_natCast]
  apply congrArg ZMod.val
  simp only [Nat.cast_prod, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  apply prod_congr rfl
  intro j _
  change evalRingHom ((s : ZMod n) * j) _ = _
  rw [modeBlockPolynomial, map_prod]
  simp [add_assoc]

/-- Multipoint evaluation at 0,s,...,(s−1)s suffices to decide the Fourier
predicate. All polynomial arithmetic on the right is performed modulo n. -/
theorem factorial_mode_iff_block_polynomial {n : ℕ} (hn : 5 ≤ n) (ho : Odd n)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    let s := n.sqrt.sqrt + 1
    (coprimalityPolynomial n).eval₂ (Int.castRingHom ℂ) (ζ ^ (s ^ 2).factorial) = -1 ↔
      Nat.gcd n (∏ j ∈ range s, (modeBlockPolynomial n s).eval ((s : ZMod n) * j)).val = 1 := by
  dsimp only
  rw [modeBlockPolynomial_product]
  exact factorial_mode_iff_modular_blocks hn ho hζ

end CompactDualSpectrum

#print axioms CompactDualSpectrum.eval_coprimality_mode
#print axioms CompactDualSpectrum.eval_full_mode
#print axioms CompactDualSpectrum.coprime_frequency_of_neg_one
#print axioms CompactDualSpectrum.prime_iff_single_factorial_mode
#print axioms CompactDualSpectrum.prime_iff_single_polynomial_match
#print axioms CompactDualSpectrum.factorial_mode_iff_modular_blocks
#print axioms CompactDualSpectrum.modeBlockPolynomial_product
#print axioms CompactDualSpectrum.factorial_mode_iff_block_polynomial
