import PrimeHarmonicP256
import PrimeHarmonicGrid
import PrimeCubicHarmonic

/-!
# Three roles for the secondary harmonic

The generator can provide an abscissa, a coordinate frequency, or the
unit step of the point group. The last two use different moduli.
The trace identity below has no Fourier-grid choice.
-/

namespace CompactDualSpectrum

/-- The curve determines x times the second harmonic even at x = 0.
No division and no primality assumption on the residue ring are needed. -/
theorem generator_second_link {R : Type*} [CommRing R] (x y b : R)
    (he : y^2 = x^3 - 3*x + b) : x * secondTrace x = y^2 - b + x := by
  rw [he, secondTrace]
  ring

namespace GridComparison

/-- An exact test allowing both orientations of the frequency. -/
def secondMatch (r a b : ℕ) : Bool := decide (2*a ≡ b [MOD r] ∨ r ∣ 2*a+b)

theorem secondMatch_iff {r : ℕ} (hr : r ≠ 0) {ζ : ℂ} (hz : IsPrimitiveRoot ζ r)
    (a b : ℕ) : secondMatch r a b = true ↔
    gaussianPair ((ζ^a)^2) = gaussianPair (ζ^b) := by
  rw [secondMatch, decide_eq_true_eq, second_grid_pair hr hz]

/-- Coordinate frequencies 2Gx and 2Gy, compared with the frequencies
of b and p on the p-grid, with p on the b-grid, and with the appropriate
coordinate of the doubled point on the p-grid. The b index in the
subgroup is compared to the second multiple of its generator. -/
theorem p256_second_frequency_checks :
    secondMatch pR xR bR.toNat = false ∧ secondMatch pR yR bR.toNat = false ∧
    secondMatch pR xR pR = false ∧ secondMatch pR yR pR = false ∧
    secondMatch bR.toNat xR pR = false ∧ secondMatch bR.toNat yR pR = false ∧
    secondMatch pR xR x2R = false ∧ secondMatch pR yR y2R = false ∧
    secondMatch nR 1 bR.toNat = false ∧ secondMatch nR 1 pR = false := by
  decide +kernel

/-- The same comparison for the full compact responses follows too,
since a response equality would force the oriented congruence. -/
theorem p256_second_responses {ζ : ℂ} (hz : IsPrimitiveRoot ζ pR) :
    PrimeChart.modeResponse ((ζ^xR)^2) ≠ PrimeChart.modeResponse (ζ^bR.toNat) ∧
    PrimeChart.modeResponse ((ζ^yR)^2) ≠ PrimeChart.modeResponse (ζ^bR.toNat) := by
  rw [ne_eq, ne_eq, second_grid_response (by decide) hz, second_grid_response (by decide) hz]
  decide +kernel

theorem p256_second_link :
    (xR : ZMod pR) * h2R = (yR : ZMod pR)^2 - bR + xR ∧
    (2 * yR : ZMod pR) * slopeR = 3 * ((h2R : ZMod pR) + 1) ∧
    cubicTrace (h2R : ZMod pR) = ((yR : ZMod pR)^2 - bR)^2 - 2 := by
  rw [← p256_harmonic_value]
  refine ⟨generator_second_link _ _ _ p256_generator_on_curve, ?_,
    secondTrace_short_curve _ _ _ p256_generator_on_curve⟩
  rw [p256_tangent.2.1]
  ring

end GridComparison
end CompactDualSpectrum

#print axioms CompactDualSpectrum.generator_second_link
#print axioms CompactDualSpectrum.GridComparison.secondMatch_iff
#print axioms CompactDualSpectrum.GridComparison.p256_second_frequency_checks
#print axioms CompactDualSpectrum.GridComparison.p256_second_responses
#print axioms CompactDualSpectrum.GridComparison.p256_second_link
