import math
import unittest

import numpy as np
from flint import arb, arb_mat, ctx

from audit_joint_gram import blocks, gamma_matrix, overlap, endpoints, ALPHA
from compact_schur_identification import (
    ArithmeticWindow, admit, check_zero, identify, joint_matrix,
)


class CompactSchurTests(unittest.TestCase):
    def setUp(self):
        ctx.prec = 1024

    def test_matches_existing_small_width_matrices(self):
        for width in ('1', '2'):
            g, m, q = ArithmeticWindow(width, 128).blocks(8)
            reference = blocks(float(width), 8)
            for ball, expected in zip((g, m, q), reference[:3]):
                np.testing.assert_allclose(np.array(ball.tolist(), dtype=float),
                                           expected, atol=2e-12, rtol=2e-12)

    def test_matches_independent_wide_width_assembly(self):
        model = ArithmeticWindow('4', 128)
        _, _, q = model.blocks(8)
        gamma, _ = gamma_matrix(4., 8, 128)
        plus, minus = endpoints(4., 8)
        expected = gamma+np.outer(plus, minus)+np.outer(minus, plus)
        for norm, base, multiplicity in model.events:
            t = overlap(4., 8, math.log(norm))
            expected -= multiplicity*math.log(base)/math.sqrt(norm)*(t+t.T)
        np.testing.assert_allclose(np.array(q.tolist(), dtype=float), expected,
                                   atol=4e-12, rtol=4e-12)

    def test_complete_arithmetic_types_and_boundaries(self):
        model = ArithmeticWindow('4')
        self.assertIn((5, 5, 2), model.events)
        self.assertIn((9, 9, 1), model.events)
        self.assertIn((16, 2, 1), model.events)
        self.assertIn((49, 49, 1), model.events)
        self.assertIn((53, 53, 2), model.events)
        self.assertTrue(all(n < math.exp(4) for n, _, _ in model.events))
        with self.assertRaises(ArithmeticError):
            ArithmeticWindow(arb(2).log())

    def test_exact_parity_zeros(self):
        for matrix in ArithmeticWindow('4').blocks(7):
            for i in range(7):
                for j in range(7):
                    if i % 2 != j % 2:
                        self.assertEqual(matrix[i, j], 0)

    def test_positive_diagonals_do_not_force_joint_admission(self):
        with self.assertRaises(ArithmeticError):
            admit(joint_matrix(arb_mat([[1]]), arb_mat([[2]])))

    def test_zero_pivot_is_not_reported_as_a_negative_certificate(self):
        with self.assertRaisesRegex(ArithmeticError, 'not certified positive'):
            admit(arb_mat([[1, 1], [1, 1]]))

    def test_three_column_exact_example(self):
        h = arb_mat([[4, 2, 0], [2, 2, 1], [0, 1, 3]])
        c, pivots = admit(h)
        self.assertEqual(pivots, [arb(4), arb(1), arb(2)])
        check_zero(c.transpose()*c-h)

    def test_nested_admissions_keep_old_grade_coefficients(self):
        model = ArithmeticWindow('4', 128)
        small = admit(joint_matrix(*model.blocks(3)[:2]))[0]
        large = admit(joint_matrix(*model.blocks(6)[:2]))[0]
        for i in range(6):
            for j in range(6):
                self.assertTrue((small[i, j]-large[i, j]).contains(0))
        for i in range(6, 12):
            for j in range(6):
                self.assertEqual(large[i, j], 0)

    def test_complex_test_coefficients_and_actual_compact_grade_pairing(self):
        g, m, q = ArithmeticWindow('2', 128).blocks(5)
        c, _ = admit(joint_matrix(g, m))
        numeric = np.array(c.tolist(), dtype=float)
        f, e = numeric[:, ::2], numeric[:, 1::2]
        z = np.array([1+2j, -1j, 0.4, 2-3j, -0.7j])
        w = np.array([0.3j, 2, 1-1j, 0.1, 0.8j])
        # Pure Z_0^(3n) sections have norm one, distinct grades are orthogonal.
        self.assertAlmostEqual(np.vdot(f@z, e@w),
                               np.vdot(z, np.array(m.tolist(), dtype=float)@w),
                               places=10)
        self.assertAlmostEqual(np.vdot((f-e)@z, (f-e)@w),
                               np.vdot(z, np.array(q.tolist(), dtype=float)@w),
                               places=10)

    def test_finite_status_and_all_mixed_checks(self):
        result = identify('4', 6)
        self.assertTrue(result['finite_joint_admission_certified'])
        self.assertEqual(len(result['pairing_error_upper_bounds']), 5)
        for key in ('all_sine_modes_at_this_width_proved', 'unbounded_widths_proved',
                    'geometric_transport_intertwiner_identified',
                    'arithmetic_zeros_used', 'Q_spectral_square_root_used',
                    'positivity_enforced'):
            self.assertFalse(result[key])

    def test_invalid_inputs(self):
        with self.assertRaises(ValueError):
            ArithmeticWindow('0')
        with self.assertRaises(ValueError):
            ArithmeticWindow('2').blocks(0)
        with self.assertRaises(ValueError):
            identify(bits=32)
        with self.assertRaises(ValueError):
            admit(arb_mat([[1, 2], [3, 4]]))


if __name__ == '__main__':
    unittest.main()
