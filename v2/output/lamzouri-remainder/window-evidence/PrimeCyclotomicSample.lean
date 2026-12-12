import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
An exact sample at a primitive root can be represented by a polynomial remainder.
For a prime order the sample also determines the value at one modulo the prime.
These implications do not prescribe how to compute the sample from an input integer.
-/

open Polynomial

namespace CompactDualSpectrum

/-- The kernel of evaluation at a primitive root of order `m` over the integers. -/
theorem eval₂_eq_iff_cyclotomic_dvd_sub {m : ℕ} (hm : 0 < m)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {f g : ℤ[X]} :
    f.eval₂ (Int.castRingHom ℂ) ζ = g.eval₂ (Int.castRingHom ℂ) ζ ↔
      cyclotomic m ℤ ∣ f - g := by
  rw [cyclotomic_eq_minpoly hζ hm, ← minpoly.isIntegrallyClosed_dvd_iff (hζ.isIntegral hm),
    map_sub, sub_eq_zero]
  rfl

/-- Exact equality of complex samples can be checked using integer arithmetic. -/
theorem eval₂_eq_iff_cyclotomic_remainder_eq {m : ℕ} (hm : 0 < m)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {f g : ℤ[X]} :
    f.eval₂ (Int.castRingHom ℂ) ζ = g.eval₂ (Int.castRingHom ℂ) ζ ↔
      f %ₘ cyclotomic m ℤ = g %ₘ cyclotomic m ℤ := by
  rw [eval₂_eq_iff_cyclotomic_dvd_sub hm hζ,
    ← modByMonic_eq_zero_iff_dvd (cyclotomic.monic m ℤ), sub_modByMonic, sub_eq_zero]

/-- Equal samples at one primitive `p`th root force congruence of the sums of
coefficients modulo `p`, since the prime cyclotomic polynomial takes value `p` at one. -/
theorem prime_dvd_eval_one_sub_of_eval₂_eq {p : ℕ} (hp : p.Prime)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) {f g : ℤ[X]}
    (h : f.eval₂ (Int.castRingHom ℂ) ζ = g.eval₂ (Int.castRingHom ℂ) ζ) :
    (p : ℤ) ∣ f.eval 1 - g.eval 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hd := (eval₂_eq_iff_cyclotomic_dvd_sub hp.pos hζ).mp h
  simpa only [eval_one_cyclotomic_prime, eval_sub] using eval_dvd (x := (1 : ℤ)) hd

end CompactDualSpectrum

#print axioms CompactDualSpectrum.eval₂_eq_iff_cyclotomic_dvd_sub
#print axioms CompactDualSpectrum.eval₂_eq_iff_cyclotomic_remainder_eq
#print axioms CompactDualSpectrum.prime_dvd_eval_one_sub_of_eval₂_eq
