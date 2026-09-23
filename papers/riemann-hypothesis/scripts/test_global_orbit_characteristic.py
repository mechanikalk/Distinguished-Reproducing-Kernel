"""Regression checks for the global-orbit obstruction's characteristic.

This independent q=I interval model checks signs and estimates only.
Its elementary frequencies are not arithmetic spectrum inputs.
"""

import unittest

import numpy as np

from faithful_packet_cancellation import sinhc


def ordinary_b(z, width, sign):
    a = width/2
    return width*sinhc((1j*np.asarray(z)+sign)*a)/np.sqrt(np.sinh(width))


def ordinary_characteristic(z, width, theta):
    z = np.asarray(z)
    return ((1j-z)*ordinary_b(z, width, 1)
            -np.exp(1j*theta)*(z+1j)*ordinary_b(z, width, -1))


def jensen_bound(height, width, delta, defect_norm):
    return (width*(height+1.5)
            +np.log(np.sqrt(width/delta)*(2*height+4)/defect_norm))/np.log(2)


class GlobalOrbitCharacteristicTests(unittest.TestCase):
    def test_b_functions_match_direct_quadrature(self):
        nodes, weights = np.polynomial.legendre.leggauss(160)
        for width in (.7, 1., 2.):
            t = nodes*width/2
            n = np.sqrt(np.sinh(width))
            for z in (0., 1j, -1j, 2.+.3j):
                for sign in (-1, 1):
                    integral = np.dot(weights*width/2, np.exp((1j*z+sign)*t))/n
                    np.testing.assert_allclose(ordinary_b(z, width, sign), integral, atol=2e-14)

    def test_nonzero_normalization_at_i(self):
        for width in (.7, 1., 2.):
            n = np.sqrt(np.sinh(width))
            for theta in (0., .7, np.pi, 5.9):
                expected = -2j*np.exp(1j*theta)*n
                np.testing.assert_allclose(ordinary_characteristic(1j, width, theta), expected, atol=2e-14)

    def test_periodic_characteristic_is_sine(self):
        z = np.array([0., 1j, -1j, .4+.8j, 3.7, 21.])
        for width in (.7, 1., 2.):
            expected = -4*np.cosh(width/2)/np.sqrt(np.sinh(width))*np.sin(width*z/2)
            np.testing.assert_allclose(ordinary_characteristic(z, width, 0.), expected, atol=2e-14)

    def test_antiperiodic_characteristic_is_cosine(self):
        z = np.array([0., 1j, -1j, .4+.8j, 3.7, 21.])
        for width in (.7, 1., 2.):
            expected = 4j*np.sinh(width/2)/np.sqrt(np.sinh(width))*np.cos(width*z/2)
            np.testing.assert_allclose(ordinary_characteristic(z, width, np.pi), expected, atol=2e-14)

    def test_real_roots_are_the_expected_interval_frequencies(self):
        for width in (.7, 1., 2.):
            k = np.arange(-20, 21)
            periodic = 2*np.pi*k/width
            anti = (2*k+1)*np.pi/width
            amplitude = 4*np.cosh(width/2)/np.sqrt(np.sinh(width))
            for frequencies, theta in ((periodic, 0.), (anti, np.pi)):
                # Trigonometric argument roundoff grows with |X*lambda|.
                tolerance = 8*np.finfo(float).eps*amplitude*(1+np.abs(width*frequencies/2))
                self.assertTrue(np.all(np.abs(ordinary_characteristic(
                    frequencies, width, theta)) <= tolerance))

    def test_uniform_entire_growth_bound_on_complex_grid(self):
        z = (np.linspace(-12, 12, 41)[:, None]
             +1j*np.linspace(-4, 4, 37)[None, :])
        for width in (.7, 1., 2.):
            upper = 2*np.sqrt(width)*(1+np.abs(z))*np.exp(width*np.abs(z.imag)/2)
            for theta in (0., .7, np.pi, 5.9):
                actual = np.abs(ordinary_characteristic(z, width, theta))
                self.assertTrue(np.all(actual <= upper*(1+1e-13)))

    def test_jensen_estimate_dominates_both_exact_counts(self):
        for width in (.7, 1., 2.):
            n = np.sqrt(np.sinh(width))
            for height in (0., 1., 10., 100., 1000.):
                k = np.arange(-1000, 1001)
                bound = jensen_bound(height, width, 1., n)
                for frequencies in (2*np.pi*k/width, (2*k+1)*np.pi/width):
                    count = np.count_nonzero(np.abs(frequencies) <= height)
                    self.assertLessEqual(count, bound)

    def test_fixed_width_bound_has_linear_asymptotic_rate(self):
        # Tests only the algebraic bound, not an arithmetic zero-count asymptotic.
        height = 1e8
        for width in (.7, 1., 2.):
            n = np.sqrt(np.sinh(width))
            ratio = jensen_bound(height, width, 1., n)/height
            self.assertAlmostEqual(ratio, width/np.log(2), places=6)


if __name__ == '__main__':
    unittest.main()
