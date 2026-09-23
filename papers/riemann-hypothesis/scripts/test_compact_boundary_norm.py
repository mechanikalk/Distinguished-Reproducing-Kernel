import math
import unittest
from fractions import Fraction

from compact_boundary_norm import (
    admission_partial_sums,
    completed_gaussian_xi,
    diagnostic_boundary_weights,
    finite_weighted_norm,
    grade_norm_squared,
    real_kernel_section,
    report,
    source_boundary_values,
)

try:
    from flint import arb, ctx
except ImportError:
    arb = None


class NativeCompactNormChecks(unittest.TestCase):
    def test_pure_normalized_section_norm(self):
        for grade in range(6):
            self.assertEqual(grade_norm_squared(grade, {(3*grade, 0, 0): 1}), 1)

    def test_raw_monomial_normalization_is_not_plain_coefficient_sum(self):
        self.assertEqual(grade_norm_squared(1, {(2, 1, 0): Fraction(3)}), 3)
        self.assertEqual(grade_norm_squared(1, {(1, 1, 1): Fraction(6)}), 6)

    def test_kernel_section_diagonal_identity(self):
        for grade in range(4):
            for point in ((1, 1, 1), (Fraction(3, 5), Fraction(4, 5), 0), (2, -1, 3)):
                coefficients = real_kernel_section(grade, point)
                self.assertEqual(len(coefficients), math.comb(3*grade + 2, 2))
                self.assertEqual(grade_norm_squared(grade, coefficients),
                                 sum(Fraction(x)**2 for x in point)**(3*grade))

    def test_unknown_coefficients_do_not_silently_become_zero(self):
        with self.assertRaises(ValueError):
            grade_norm_squared(1, None)
        with self.assertRaises(ValueError):
            finite_weighted_norm([Fraction(1)], None)
        with self.assertRaises(ValueError):
            grade_norm_squared(1, {(1, 0, 0): 1})

    def test_boundary_weights_from_angular_derivatives(self):
        weights = diagnostic_boundary_weights()
        self.assertEqual(weights, [Fraction(16, 169), Fraction(144, 169)])
        self.assertEqual(sum(weights), 1 - Fraction(3, 13)**2)

    def test_supplied_compact_image_norm(self):
        weights = diagnostic_boundary_weights()
        norm = finite_weighted_norm(weights, [4, 9])
        # k has coefficients 4/13 and 12/13 in this model's boundary basis.
        native = (grade_norm_squared(1, {(3, 0, 0): Fraction(8, 13)})
                  + grade_norm_squared(2, {(6, 0, 0): Fraction(36, 13)}))
        self.assertEqual(norm, Fraction(1360, 169))
        self.assertEqual(norm, native)
        self.assertNotEqual(norm, sum(weights))

    def test_finite_source_norm_does_not_bound_compact_partial_sum(self):
        for count in (4, 8, 16):
            values = admission_partial_sums(count)
            self.assertLess(Fraction(values["source_norm_squared"]), 1)
            self.assertEqual(values["source_norm_squared"],
                             values["identity_image_norm_squared"])
            weights = [Fraction(3, 4**j) for j in range(1, count + 1)]
            self.assertEqual(finite_weighted_norm(weights, [4**j for j in range(1, count+1)]),
                             3 * count)

    def test_report_does_not_identify_diagnostic_with_arithmetic_norm(self):
        result = report()
        self.assertIsNone(result["actual_compact_norm_squared"])
        self.assertFalse(result["actual_kernel_covariance_verified"])
        self.assertFalse(result["rh_proved"])


@unittest.skipIf(arb is None, "python-flint is needed for source-only interval checks")
class ArithmeticSourceNormChecks(unittest.TestCase):
    def test_precision_overlap_and_source_bounds(self):
        a192, delta192 = source_boundary_values(192)
        a256, delta256 = source_boundary_values(256)
        self.assertTrue(a192.overlaps(a256))
        self.assertTrue(delta192.overlaps(delta256))
        self.assertTrue(arb(0) < a192 < arb(1))
        self.assertTrue(arb(0) < delta192 < arb(1))
        result = report(include_arithmetic=True)
        self.assertFalse(result["arithmetic_source_only"]["is_compact_norm"])
        self.assertIsNone(result["actual_compact_norm_squared"])

    def test_completed_function_normalization_at_two(self):
        previous = ctx.prec
        try:
            ctx.prec = 160
            self.assertTrue((completed_gaussian_xi(arb(2)) - arb.const_catalan()/3).contains(0))
        finally:
            ctx.prec = previous


if __name__ == "__main__":
    unittest.main()
