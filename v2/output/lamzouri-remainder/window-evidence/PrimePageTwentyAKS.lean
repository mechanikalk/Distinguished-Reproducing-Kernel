import PrimeAKS
import PrimeSingleMode

/-!
Two routes to the same prime decision. The tests use different polynomials.
The executable side does not build the coprimality polynomial, compute a
factorial, or enumerate its n coefficients.
-/

namespace CompactDualSpectrum

/-- Every integer cyclic fold of the page-20 comparison has this decision. -/
theorem fastPrime_iff_page_twenty {n : ℕ} (hn : 1 < n) (r : ℕ) :
    fastPrime n = true ↔ Polynomial.X ^ r - 1 ∣
      fullResiduePolynomial n - coprimalityPolynomial n :=
  (fastPrime_iff n).trans (prime_iff_cyclic_fold hn r)

/-- The original chosen Fourier predicate for odd n can be decided in the
auxiliary cyclic ring. This equivalence is for the predicate, not the value. -/
theorem fastPrime_iff_selected_mode {n b : ℕ} (hn : 1 < n) (ho : Odd n)
    (hl : n.sqrt ≤ b) (hu : b < n) {z : ℂ} (hz : IsPrimitiveRoot z n) :
    fastPrime n = true ↔
      (coprimalityPolynomial n).eval₂ (Int.castRingHom ℂ) (z ^ b.factorial) = -1 :=
  (fastPrime_iff n).trans (prime_iff_single_factorial_mode hn ho hl hu hz)

/-- For every complex primitive root on the auxiliary grid, the successive
frequency multipliers select distinct modes through the threshold. -/
theorem selected_higher_modes {n : ℕ} (hn : 1 < n)
    {z : ℂ} (hz : IsPrimitiveRoot z (aksOrder n)) :
    Set.InjOn (fun j : ℕ ↦ z ^ (n ^ j)) (Set.Iic (aksThreshold n)) :=
  frequency_orbit_injective hn (aksOrder_spec hn).1 (aksOrder_spec hn).2.2.1
    (aksOrder_spec hn).2.2.2 hz

end CompactDualSpectrum

#print axioms CompactDualSpectrum.fastPrime_iff_page_twenty
#print axioms CompactDualSpectrum.fastPrime_iff_selected_mode
#print axioms CompactDualSpectrum.selected_higher_modes
