import math
import unittest
from fractions import Fraction

from cross_reading_checks import (
    ball_moment,
    compact_moment,
    kernel_polynomial,
    packet_gram,
    polynomial_pairing,
    report,
    squared_scale,
)


class CrossReadingGramChecks(unittest.TestCase):
    def test_existing_scale_factors(self):
        self.assertEqual([squared_scale(m) for m in range(7)],
                         [1, 1, Fraction(1, 2), Fraction(1, 10),
                          1, Fraction(2, 7), Fraction(1, 28)])

    def test_native_moment_identity_all_indices_through_degree_thirty(self):
        for m in range(31):
            for a in range(m + 1):
                alpha = (a, m-a)
                self.assertEqual(squared_scale(m) * compact_moment(alpha),
                                 ball_moment(alpha))

    def test_normalized_source_basis_has_unit_compact_norm(self):
        for m in range(16):
            for a in range(m + 1):
                alpha = (a, m-a)
                source_coefficient_squared = 1 / ball_moment(alpha)
                self.assertEqual(source_coefficient_squared * squared_scale(m)
                                 * compact_moment(alpha), 1)

    def test_arbitrary_mixed_polynomial_packet_entries(self):
        packets = [{(m, 0): Fraction(m+2, 7), (0, m+1): Fraction(-m-1, 5),
                    (1, 1): Fraction(m+3, 11)} for m in range(9)]
        self.assertEqual(packet_gram(packets), packet_gram(packets, transported=True))

    def test_dependent_packet_has_same_null_relation(self):
        packets = [{(0, 0): 1}, {(2, 0): 1}, {(0, 0): 1, (2, 0): 1}]
        expected = [[Fraction(1), 0, Fraction(1)],
                    [0, Fraction(1, 6), Fraction(1, 6)],
                    [Fraction(1), Fraction(1, 6), Fraction(7, 6)]]
        relation = [1, 1, -1]
        for transported in (False, True):
            gram = packet_gram(packets, transported=transported)
            self.assertEqual(gram, expected)
            self.assertEqual([sum(x*c for x, c in zip(row, relation)) for row in gram],
                             [0, 0, 0])

    def test_mixed_kernel_packet_against_independent_binomial_series(self):
        points = [(Fraction(1, 2), Fraction(1, 3)),
                  (Fraction(-2, 5), Fraction(1, 7)), (0, 0)]
        for degree in (0, 3, 8, 14):
            for w in points:
                for v in points:
                    dot = sum(Fraction(x)*y for x, y in zip(w, v))
                    expected = sum(Fraction(math.comb(m+2, 2)) * dot**m
                                   for m in range(degree + 1))
                    left, right = kernel_polynomial(w, degree), kernel_polynomial(v, degree)
                    self.assertEqual(polynomial_pairing(left, right), expected)
                    self.assertEqual(polynomial_pairing(left, right, transported=True),
                                     expected)

    def test_unchanged_scalar_kernel_is_not_transported_response(self):
        ball_diagonal = (1-Fraction(1, 4))**(-3)
        cubic_diagonal = (1+Fraction(1, 4))**3
        self.assertEqual(ball_diagonal, Fraction(64, 27))
        self.assertEqual(cubic_diagonal, Fraction(125, 64))
        self.assertNotEqual(ball_diagonal, cubic_diagonal)
        self.assertEqual(ball_moment((2, 0)), Fraction(1, 6))
        self.assertEqual(compact_moment((2, 0)), Fraction(1, 3))

    def test_unknown_arithmetic_identification_is_not_marked_proved(self):
        result = report()
        self.assertTrue(result["finite_grams_equal"])
        self.assertFalse(result["arithmetic_readout_identification_verified"])
        self.assertFalse(result["rh_proved"])

    def test_invalid_indices_and_nonball_points_rejected(self):
        for alpha in ((-1, 2), (1, 2, 3), (1.5, 0)):
            with self.assertRaises(ValueError):
                ball_moment(alpha)
        with self.assertRaises(ValueError):
            squared_scale(-1)
        with self.assertRaises(ValueError):
            kernel_polynomial((1, 0), 4)


if __name__ == "__main__":
    unittest.main()
