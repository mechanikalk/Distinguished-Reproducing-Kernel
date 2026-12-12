import Mathlib.NumberTheory.LucasLehmer
import PrimeSingleMode
import PrimeMersenneFactors

/-!
On Mersenne inputs, the cyclic divisibility predicate and the chosen
Fourier sample can both be decided by the Lucas–Lehmer recurrence. These
equivalences concern the decision at the prime value. They do not recover
the other coefficients of the coprimality polynomial.
-/

open LucasLehmer

namespace CompactDualSpectrum

/-- For every exponent at least three, the modular integer recurrence starts
at four and reaches zero after `p - 2` steps exactly on Mersenne primes. -/
theorem mersenne_prime_iff_recurrence {p : ℕ} (hp : 3 ≤ p) :
    (mersenne p).Prime ↔ sMod p (p - 2) = 0 := by
  have h : 1 < p := by omega
  exact Iff.trans ⟨lucas_lehmer_necessity p hp, lucas_lehmer_sufficiency p h⟩
    (residue_eq_zero_iff_sMod_eq_zero p h)

/-- Each iteration doubles the exponent on the reciprocal pair
`2 + √3` and `2 - √3` in the quadratic ring modulo the candidate. -/
theorem mersenne_recurrence_trace {p : ℕ} (hp : 1 < p) (i : ℕ) :
    (sMod p i : ZMod (mersenne p)) =
      ((X.ω : X (mersenne p)) ^ (2 ^ i) + X.ωb ^ (2 ^ i)).1 := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  rw [← X.closed_form, X.fst_intCast]
  exact (sZMod_eq_sMod (q + 2) i).symm.trans (sZMod_eq_s q i)

/-- Every cyclic fold gives the same decision. The exponent two is accepted
separately because the zero-step residue is one modulo three. -/
theorem mersenne_cyclic_fold_iff_recurrence {p : ℕ} (hp : 1 < p) (r : ℕ) :
    Polynomial.X ^ r - 1 ∣ fullResiduePolynomial (mersenne p) -
      coprimalityPolynomial (mersenne p) ↔ p = 2 ∨ sMod p (p - 2) = 0 := by
  rw [← prime_iff_cyclic_fold (one_lt_mersenne.mpr hp)]
  by_cases h : p = 2
  · subst p
    exact iff_of_true (by decide) (Or.inl rfl)
  · rw [or_iff_right h]
    exact mersenne_prime_iff_recurrence (by omega)

/-- The recurrence decides the exact factorial-frequency sample without
constructing either the factorial or a complex root of unity. -/
theorem mersenne_factorial_mode_iff_recurrence {p : ℕ} (hp : 3 ≤ p)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (mersenne p)) :
    (coprimalityPolynomial (mersenne p)).eval₂ (Int.castRingHom ℂ)
      (ζ ^ (mersenne p).sqrt.factorial) = -1 ↔ sMod p (p - 2) = 0 := by
  have hn := one_lt_mersenne.mpr (show 1 < p by omega)
  exact (prime_iff_single_factorial_mode hn (mersenne_odd.mpr (by omega))
    le_rfl (Nat.sqrt_lt_self hn) hζ).symm.trans (mersenne_prime_iff_recurrence hp)

/-- For odd prime exponents a shorter progression can replace the factorial.
The same recurrence decides whether this restricted mode returns −1. -/
theorem mersenne_progression_mode_iff_recurrence {p : ℕ} (hp : p.Prime) (ho : Odd p)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (mersenne p)) :
    (coprimalityPolynomial (mersenne p)).eval₂ (Int.castRingHom ℂ)
      (ζ ^ progressionMode (mersenne p) (2 * p)) = -1 ↔ sMod p (p - 2) = 0 := by
  have hn := one_lt_mersenne.mpr hp.one_lt
  have h3 : 3 ≤ p := by
    have := hp.two_le
    have := ho.ne_two_of_dvd_nat (dvd_refl p)
    omega
  have hc : (mersenne p).Prime ↔ (mersenne p).Coprime (progressionMode (mersenne p) (2 * p)) :=
    mersenne_prime_iff_coprime_progression hp ho
  rw [← mersenne_prime_iff_recurrence h3]
  constructor
  · exact fun h ↦ hc.mpr (coprime_frequency_of_neg_one (mersenne_odd.mpr hp.ne_zero)
      hζ.pow_eq_one h)
  · intro h
    have hz := hζ.pow_of_coprime _ (hc.mp h).symm
    rw [coprimalityPolynomial_of_prime h]
    exact eval_full_mode hn hz.pow_eq_one (hz.ne_one hn)

end CompactDualSpectrum

#print axioms CompactDualSpectrum.mersenne_prime_iff_recurrence
#print axioms CompactDualSpectrum.mersenne_recurrence_trace
#print axioms CompactDualSpectrum.mersenne_cyclic_fold_iff_recurrence
#print axioms CompactDualSpectrum.mersenne_factorial_mode_iff_recurrence
#print axioms CompactDualSpectrum.mersenne_progression_mode_iff_recurrence
