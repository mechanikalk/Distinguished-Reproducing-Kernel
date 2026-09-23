import unittest
from fractions import Fraction

from radial_compact_gram_checks import (
    amplitude, as_arb, compact_wave, density, jacobi_polynomial,
    normalized_gram_closed, normalized_gram_partial, phase_lower_bound,
    precision, report, scalar_pairing, tail_coefficient_bound, threshold_pairing,
)

try:
    from flint import acb, arb
except ImportError:
    arb = None


class ExactRadialChecks(unittest.TestCase):
    def test_jacobi_native_norm_and_orthogonality(self):
        for l in range(9):
            for m in range(9):
                expected = Fraction(1, 2*(l+1)**3) if l == m else 0
                self.assertEqual(scalar_pairing(jacobi_polynomial(l), jacobi_polynomial(m)),
                                 expected)

    def test_exact_threshold_wave_coefficients(self):
        for l in range(16):
            self.assertEqual(threshold_pairing(jacobi_polynomial(l)),
                             Fraction((-1)**l, (l+1)**3))

    def test_positive_mixed_series_and_tail_bound(self):
        for t, s in [(0, 1), (1, 2), (Fraction(1, 2), Fraction(3, 2))]:
            first, bound = normalized_gram_partial(t, s, 30)
            second, _ = normalized_gram_partial(t, s, 90)
            self.assertGreater(first, 0)
            self.assertGreater(second, first)
            self.assertLess(second-first, bound)

    def test_phase_estimate_with_rational_unit_circle_values(self):
        r = Fraction(7, 10)
        for tau in (10, 11, 20, 100):
            for j in range(-20, 21):
                p = Fraction(j, 7)
                # Cayley parametrization supplies exact unit-modulus phases.
                z_re, z_im = (1-p*p)/(1+p*p), 2*p/(1+p*p)
                n_re, n_im = 1-r*z_re, -r*z_im
                actual = (Fraction(tau, 2)*n_re-n_im)/(Fraction(tau*tau, 4)+1)
                self.assertGreaterEqual(actual, phase_lower_bound(r, tau))

    def test_invalid_tail_threshold_and_degree(self):
        with self.assertRaises(ValueError):
            phase_lower_bound(Fraction(7, 10), 9)
        with self.assertRaises(ValueError):
            jacobi_polynomial(-1)
        with self.assertRaises(ValueError):
            normalized_gram_partial(1, 2, 0)


@unittest.skipIf(arb is None, "python-flint required for interval checks")
class CertifiedRadialChecks(unittest.TestCase):
    def test_closed_gram_against_exact_series_with_proved_tail(self):
        with precision():
            for t, s in [(0, 0), (0, 1), (1, 1), (Fraction(1, 2), 1), (2, 3)]:
                partial, bound = normalized_gram_partial(t, s, 180)
                value = normalized_gram_closed(t, s)
                self.assertTrue(as_arb(partial) < value < as_arb(partial+bound))

    def test_plancherel_density_from_gamma_quotient(self):
        with precision():
            for t in (Fraction(1, 2), 1, 2):
                value = as_arb(t)
                c = acb(0, 2*value).gamma()/acb(1, value).gamma()**2
                from_gamma = 1/(2*arb.pi()*abs(c)**2)
                self.assertTrue((from_gamma-density(t)).contains(0))

    def test_plancherel_normalization_on_beta_packet(self):
        with precision():
            spectral = 15*arb(4).zeta()/arb.pi()**4
            self.assertTrue((spectral-as_arb(Fraction(1, 6))).contains(0))

    def test_hypergeometric_positive_wave_and_euler_bound(self):
        with precision():
            for t in (0, Fraction(1, 2), 1, 2):
                for y in (Fraction(1, 4), Fraction(1, 2), Fraction(3, 4)):
                    value = compact_wave(t, y)
                    bound = amplitude(t)*(-(1-as_arb(y)).log())/as_arb(y)
                    self.assertTrue(value.imag.contains(0))
                    self.assertTrue(value.real > 1)
                    if t == 0:
                        self.assertTrue((value.real-bound).contains(0))
                    else:
                        self.assertTrue(value.real < bound)

    def test_tail_lower_bounds_diverge(self):
        with precision():
            values = [tail_coefficient_bound(r) for r in (11, 12, 15)]
            self.assertTrue(0 < values[0] < values[1] < values[2])
            self.assertTrue(values[2] > 10**12)

    def test_report_does_not_claim_the_abstract_response_is_scalar(self):
        result = report()
        self.assertFalse(result["abstract_drk_compact_gram_preservation_proved"])
        self.assertFalse(result["rh_proved"])
        self.assertFalse(result["ordinary_unchanged_coefficient_boundary_synthesis_converges"])


if __name__ == "__main__":
    unittest.main()
