"""Independent quadrature and structural regression tests for the Gram audit."""

import math
import unittest

import numpy as np

import audit_joint_gram as gram


class JointGramTests(unittest.TestCase):
    def test_packet_contains_all_three_splitting_types(self):
        packet = gram.edges(math.log(10))
        self.assertEqual([n for n, _, _ in packet], [2, 4, 5, 8, 9])
        self.assertEqual(sum(mult for _, _, mult in packet), 6)
        self.assertAlmostEqual(packet[-1][1], 2 * math.log(3))
        self.assertEqual(packet[2][2], 2)
        with self.assertRaises(ValueError):
            gram.edges(math.log(13))

    def test_inert_edge_is_not_only_on_boundary(self):
        np.testing.assert_array_equal(gram.overlap(math.log(9), 6, math.log(9)), 0)
        _, _, _, _, contributions = gram.blocks(math.log(10), 6)
        self.assertGreater(contributions['9'], 0)

    def test_overlap_against_independent_quadrature(self):
        x = math.log(10)
        modes = np.arange(1, 7) * math.pi / x
        nodes, weights = np.polynomial.legendre.leggauss(160)
        for shift in (0, math.log(2), math.log(9)):
            t = (x - shift) * nodes / 2 + (x + shift) / 2
            w = weights * (x - shift) / 2
            left = math.sqrt(2 / x) * np.sin(t[:, None] * modes)
            right = math.sqrt(2 / x) * np.sin((t[:, None] - shift) * modes)
            exact = gram.overlap(x, 6, shift)
            np.testing.assert_allclose(exact, left.T @ (w[:, None] * right), atol=2e-14)
        np.testing.assert_allclose(gram.overlap(x, 6, 0), np.eye(6), atol=2e-14)

    def test_endpoints_against_independent_quadrature(self):
        x = math.log(10)
        nodes, weights = np.polynomial.legendre.leggauss(160)
        t = x * nodes / 2
        modes = math.sqrt(2 / x) * np.sin(
            (t[:, None] + x / 2) * np.arange(1, 7) * math.pi / x)
        for sign, exact in zip((1, -1), gram.endpoints(x, 6)):
            numeric = (weights * x / 2 * np.exp(sign * t / 2)) @ modes
            np.testing.assert_allclose(exact, numeric, atol=2e-14)

    def test_gamma_against_resolvent_series_with_tail(self):
        x, dim, terms = math.log(10), 6, 10000
        k = np.arange(1, dim + 1) * math.pi / x
        parity = (-1.0) ** np.arange(1, dim + 1)
        a = np.arange(terms) + 0.5
        v = k[None, :] / (a[:, None]**2 + k[None, :]**2)
        correction = np.zeros((dim, dim))
        for p in (-1, 1):
            ids = np.flatnonzero(parity == p)
            part = v[:, ids]
            correction[np.ix_(ids, ids)] = 4 / x * part.T @ (
                (1 - p * np.exp(-a * x))[:, None] * part)
        direct = np.diag(2 * (gram.digamma(.5 + 1j * k).real - math.log(math.pi))) - correction
        closed, _ = gram.gamma_matrix(x, dim)
        first = terms + 0.5
        tail_bound = 4 / x * float(k @ k) * (1 + math.exp(-first * x))
        tail_bound *= first**-4 + 1 / (3 * first**3)
        difference = direct - closed
        self.assertLess(np.linalg.norm(difference, 2), tail_bound + 1e-12)
        self.assertGreater(np.linalg.eigvalsh(difference)[0], -1e-12)

    def test_gamma_against_fourier_quadrature(self):
        x, dim = math.log(10), 4
        xi = np.linspace(-700, 700, 100001)
        k = np.arange(1, dim + 1) * math.pi / x
        # Direct integral of exp(-i xi y)sin(k y) on [0,X], evaluated
        # through a centered sinc to remain regular at xi = +/- k.
        def exp_integral(frequency):
            return x * np.exp(-.5j * frequency * x) * np.sinc(frequency * x / (2 * math.pi))
        transforms = math.sqrt(2 / x) * np.exp(.5j * xi[:, None] * x)
        transforms = transforms * (exp_integral(xi[:, None] - k)
                                    - exp_integral(xi[:, None] + k)) / (2j)
        weights = np.full(len(xi), xi[1] - xi[0])
        weights[[0, -1]] /= 2
        multiplier = 2 * (gram.digamma(.5 + 1j * xi).real - math.log(math.pi))
        numeric = (transforms.conj().T @ ((weights * multiplier)[:, None] * transforms)).real / (2 * math.pi)
        exact, _ = gram.gamma_matrix(x, dim)
        # Frequency truncation omits a positive high-frequency tail.
        self.assertLess(np.linalg.norm(exact - numeric, 2), 3e-7)
        self.assertGreater(np.linalg.eigvalsh(exact - numeric)[0], -1e-10)

    def test_joint_block_and_parity(self):
        for dim in (2, 8, 18):
            report = gram.diagnostic(math.log(10), dim, 48)
            self.assertLess(report['joint_congruence_error'], 5e-14)
            self.assertLess(report['G_minus_M_identity_error'], 5e-14)
            self.assertLess(report['cross_parity_error'], 5e-14)
            self.assertFalse(report['compact_kernel_cross_map_constructed'])
            self.assertFalse(report['positivity_enforced'])

    def test_no_false_joint_gram_from_positive_diagonals(self):
        g, m = np.array([[1.0]]), np.array([[2.0]])
        joint = np.block([[g, m], [m, m]])
        self.assertLess(np.linalg.eigvalsh(joint)[0], 0)
        self.assertLess(np.linalg.eigvalsh(g - m)[0], 0)

    def test_explicit_prime_free_factorization_bound(self):
        x = 1 / 8
        ell = 2 * math.log(1 / math.tanh(x / 4))
        beta_minus = x - 2 * math.sinh(x / 2)
        self.assertGreater(ell - gram.ALPHA + beta_minus, 0.59)
        self.assertEqual(gram.edges(x), [])

    def test_explicit_seed_map_against_full_gamma_matrix(self):
        x = 1 / 8
        coefficients = np.array([.3 + .2j, -.6, .4j, .2])
        norm2 = float(np.vdot(coefficients, coefficients).real)
        nodes, weights = np.polynomial.legendre.leggauss(240)
        shifts, weights = (nodes + 1) * x / 2, weights * x / 2
        continuous = 0.0
        for shift, weight in zip(shifts, weights):
            correlation = np.vdot(coefficients, gram.overlap(x, 4, shift) @ coefficients).real
            continuous += weight / (2 * math.sinh(shift / 2)) * (2 * norm2 - 2 * correlation)
        c = 2 * math.log(1 / math.tanh(x / 4)) - gram.ALPHA
        s = 2 * math.sinh(x / 2)
        a_plus, a_minus = gram.endpoints(x, 4)
        even = abs((a_plus + a_minus) @ coefficients) ** 2 / (2 * (s + x))
        odd = abs((a_plus - a_minus) @ coefficients) ** 2 / (2 * (s - x))
        factor_norm2 = continuous + c * (norm2 - even - odd)
        factor_norm2 += (c + x + s) * even + (c + x - s) * odd
        # More terms for the smaller support window; this is still the
        # analytic Gamma formula, independent of the translation integral.
        _, _, q, _, _ = gram.blocks(x, 4, 300)
        self.assertAlmostEqual(factor_norm2, np.vdot(coefficients, q @ coefficients).real, places=10)

    def test_compact_degree_three_kernel(self):
        z = np.array([1, 1j, .5])
        w = np.array([.3j, 1, -.2])
        def feature(v):
            result = []
            for i in range(4):
                for j in range(4 - i):
                    k = 3 - i - j
                    coefficient = math.sqrt(6 / (math.factorial(i) * math.factorial(j) * math.factorial(k)))
                    result.append(coefficient * v[0]**i * v[1]**j * v[2]**k)
            return np.array(result)
        self.assertEqual(len(feature(z)), 10)
        self.assertAlmostEqual(abs(np.vdot(feature(z), feature(w)) - np.vdot(z, w)**3), 0, places=12)

    def test_digamma_does_not_mutate_input(self):
        z = np.array([.5, .5 + 1j])
        before = z.copy()
        result = gram.digamma(z)
        np.testing.assert_array_equal(z, before)
        self.assertAlmostEqual(result[0].real, -gram.EULER_GAMMA - 2 * math.log(2), places=13)


if __name__ == '__main__':
    unittest.main()
