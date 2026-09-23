"""Numerical diagnostics of the written kernel-root construction.

Requires mpmath and numpy. Parameters below are general complex test values,
not numerical zeta roots. No primality or root-location oracle is used.
"""

import unittest

import mpmath as mp
import numpy as np


def return_factor(s):
    return mp.gamma(2 * s + 1) * mp.gamma(3 - 2 * s) / 2


def projected_coefficient_by_quadrature(s, n):
    """Integrate the angular coefficient after the w2 disk integral.

    This does not use Gauss summation at one or the proposed return factor.
    """
    alpha = mp.mpf((n + 1) * (n + 2)) / 2
    moment = mp.quad(
        lambda x: x**n * (1 - x) ** (2 * s + 1)
        * mp.hyp2f1(2 * s + n, 2 * s, n + 1, x),
        [0, mp.mpf("0.5"), mp.mpf("0.9"), 1],
    )
    return alpha * 2 / (2 * s + 1) * mp.rf(2 * s, n) / mp.factorial(n) * moment


class KernelRootConstructionTests(unittest.TestCase):
    def setUp(self):
        self.precision = mp.workdps(35)
        self.precision.__enter__()
        self.addCleanup(self.precision.__exit__, None, None, None)

    def assert_close(self, actual, expected, tolerance=mp.mpf("1e-24")):
        self.assertLess(abs(actual - expected), tolerance * max(1, abs(expected)))

    def test_noncompact_projection_coefficients_by_integral(self):
        for s in (mp.mpc("0.3", "0.2"), mp.mpc("0.5", "0.35"),
                  mp.mpc("0.85", "0.25")):
            for n in (0, 1, 3):
                with self.subTest(s=s, n=n):
                    actual = projected_coefficient_by_quadrature(s, n)
                    expected = return_factor(s) * mp.rf(2 * s, n) / mp.factorial(n)
                    self.assert_close(actual, expected)

    def test_direct_disk_projection_retains_angular_dependence(self):
        # Independently integrate the original kernel against the boundary
        # response, after analytically integrating w2. Endpoint quadrature
        # near omega is deliberately checked at a looser numerical tolerance.
        nodes, weights = np.polynomial.legendre.leggauss(300)
        r = ((nodes + 1) / 2)[:, None]
        theta = (np.arange(2400) + 0.5) * (2 * np.pi / 2400)
        w1 = r * np.exp(1j * theta)
        s, z = 0.35 + 0.2j, 0.2 + 0.1j
        values = (1 - z * w1.conj()) ** -3
        values *= np.exp(-2 * s * np.log(abs(1 - w1) ** 2))
        radial = r[:, 0] * (1 - r[:, 0]**2) ** (2 * s + 1)
        actual = 4 / (2 * s + 1) * np.dot(weights / 2, radial * values.mean(axis=1))
        expected = complex(return_factor(s)) * (1 - z) ** (-2 * s)
        self.assertLess(abs(actual - expected), 2e-6)

    def test_full_radial_recurrence_matches_hypergeometric_germ(self):
        for s in (mp.mpc("0.3", "0.7"), mp.mpc("0.5", "1.1")):
            lam = 4 * s * (s - 1)
            for y in (mp.mpf("-0.2"), mp.mpf("0.3")):
                coefficient = mp.mpf(1)
                value = coefficient
                for n in range(120):
                    coefficient *= (n * (n + 2) - lam) / ((n + 1) * (n + 2))
                    value += coefficient * y ** (n + 1)
                self.assert_close(value, mp.hyp2f1(2 - 2 * s, 2 * s, 2, y))

    def test_native_norm_at_a_directly_integrable_parameter(self):
        # s=1/2 gives v=(1/2)/(1-z1); the angular integral is elementary.
        actual = mp.mpf("0.25") * 4 * mp.quad(lambda r: r, [0, 1])
        s = mp.mpf("0.5")
        expected = abs(return_factor(s)) ** 2 * 2 * mp.gamma(3 - 4 * s) \
            / abs(mp.gamma(3 - 2 * s)) ** 2
        self.assert_close(actual, expected)

    def test_existing_compact_tensor_transport_preserves_each_moment(self):
        for m in range(40):
            d = 3 * ((m + 2) // 3)
            weight_sq = 2 * mp.factorial(d) / (mp.factorial(d - m) * mp.factorial(m + 2))
            compact_moment = mp.factorial(m) * mp.factorial(d - m) / mp.factorial(d)
            ball_moment = 2 * mp.factorial(m) / mp.factorial(m + 2)
            self.assert_close(weight_sq * compact_moment, ball_moment)


if __name__ == "__main__":
    unittest.main()
