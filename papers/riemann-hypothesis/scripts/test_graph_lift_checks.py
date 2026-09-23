import math
import unittest
from fractions import Fraction

from graph_lift_checks import (
    add,
    boundary_model,
    determinant,
    graph_matrix,
    graph_weights,
    hs_squared,
    inclusion,
    inverse,
    jordan_example,
    multiply,
    pencil,
    rank_one_graph_example,
    reducing_jordan_example,
    report,
    source_shift,
    trace,
    transpose,
    outer,
    zero_matrix,
)


class GraphShiftChecks(unittest.TestCase):
    def test_exact_unilateral_weights(self):
        for size in (2, 3, 8, 16):
            lifted = graph_matrix(source_shift(size), graph_weights(size))
            for i in range(size):
                for j in range(size):
                    self.assertEqual(lifted[i][j], Fraction(i == j + 1))

    def test_exact_dense_inclusion_intertwining(self):
        for size in (2, 5, 12):
            original = source_shift(size)
            weights = graph_weights(size)
            lifted = graph_matrix(original, weights)
            embedding = inclusion(weights)
            self.assertEqual(multiply(original, embedding),
                             multiply(embedding, lifted))

    def test_hs_sums(self):
        for size in (2, 7, 16):
            original = source_shift(size)
            lifted = graph_matrix(original, graph_weights(size))
            self.assertLess(hs_squared(original), Fraction(2, 3))
            self.assertEqual(hs_squared(lifted), size - 1)

    def test_source_power_product(self):
        size = 12
        original = source_shift(size)
        power = original
        for exponent in range(1, 10):
            self.assertEqual(power[exponent][0],
                             Fraction(1, math.factorial(exponent + 1)))
            power = multiply(power, original)

    def test_all_finite_determinants_and_traces_agree(self):
        for size in (2, 5, 9):
            original = source_shift(size)
            lifted = graph_matrix(original, graph_weights(size))
            self.assertEqual(trace(original), 0)
            self.assertEqual(trace(lifted), 0)
            for parameter in (Fraction(1, 3), Fraction(3, 2), Fraction(-2)):
                self.assertEqual(determinant(pencil(original, parameter)), 1)
                self.assertEqual(determinant(pencil(lifted, parameter)), 1)

    def test_inverse_inclusion_has_no_uniform_bound(self):
        for size in (2, 5, 10):
            weights = graph_weights(size)
            self.assertGreater(weights[-1], size)
            self.assertEqual(inclusion(weights)[-1][-1], Fraction(1, weights[-1]))


class ValidTransferChecks(unittest.TestCase):
    def test_nonnormal_jordan_intertwining(self):
        for blocks in (1, 3, 6):
            original, weights = jordan_example(blocks)
            lifted = graph_matrix(original, weights)
            embedding = inclusion(weights)
            self.assertEqual(multiply(original, embedding),
                             multiply(embedding, lifted))
            for n in range(blocks):
                self.assertEqual(lifted[2 * n][2 * n + 1], Fraction(1, (n + 2)**3))

    def test_jordan_roots_multiplicity_and_det2_data(self):
        for blocks in (1, 3, 6):
            original, weights = jordan_example(blocks)
            lifted = graph_matrix(original, weights)
            self.assertEqual(trace(original), trace(lifted))
            for parameter in (Fraction(1, 3), Fraction(3, 2), Fraction(-2)):
                expected = math.prod((1 - parameter / (n + 2))**2
                                     for n in range(blocks))
                self.assertEqual(determinant(pencil(original, parameter)), expected)
                self.assertEqual(determinant(pencil(lifted, parameter)), expected)

    def test_both_jordan_hs_sums_remain_bounded(self):
        for blocks in (1, 3, 8):
            original, weights = jordan_example(blocks)
            lifted = graph_matrix(original, weights)
            self.assertLess(hs_squared(original), Fraction(3, 2))
            self.assertLess(hs_squared(lifted), Fraction(3, 2))

    def test_report_does_not_claim_rh(self):
        result = report()
        self.assertFalse(result["rh_proved"])
        self.assertEqual(result["shift_partial_sums"][-1]["graph_hs_squared"], 999)
        last = result["shift_partial_sums"][-1]["source_hs_squared"]
        self.assertLess(last, result["source_hs_squared_limit"])
        self.assertLess(result["source_hs_squared_limit"] - last, 0.001)
        self.assertFalse(result["actual_kernel_covariance_verified"])
        self.assertFalse(result["actual_compact_boundary_norm_verified"])


class ReducingGraphChecks(unittest.TestCase):
    def test_both_intertwiners_for_nonnormal_reducing_example(self):
        for blocks in (1, 3, 6):
            original, weights = reducing_jordan_example(blocks)
            lifted = graph_matrix(original, weights)
            embedding = inclusion(weights)
            self.assertEqual(multiply(original, embedding),
                             multiply(embedding, lifted))
            self.assertEqual(multiply(transpose(original), embedding),
                             multiply(embedding, transpose(lifted)))
            self.assertNotEqual(multiply(original, transpose(original)),
                                multiply(transpose(original), original))

    def test_reducing_graph_preserves_exact_hs_norm(self):
        for blocks in (1, 4, 7):
            original, weights = reducing_jordan_example(blocks)
            lifted = graph_matrix(original, weights)
            self.assertEqual(lifted, original)
            self.assertEqual(hs_squared(lifted), hs_squared(original))

    def test_unilateral_counterexample_fails_adjoint_condition(self):
        for size in (2, 5, 10):
            original = source_shift(size)
            weights = graph_weights(size)
            lifted = graph_matrix(original, weights)
            embedding = inclusion(weights)
            left = multiply(transpose(original), embedding)
            right = multiply(embedding, transpose(lifted))
            self.assertNotEqual(left, right)
            self.assertEqual(left[0][1] - right[0][1], Fraction(-3, 8))


class RankOneBoundaryChecks(unittest.TestCase):
    def test_one_vector_admission_controls_graph_rank_one_sum(self):
        for size in (2, 8, 16):
            good, weights = rank_one_graph_example(size, admitted=True)
            bad, _ = rank_one_graph_example(size, admitted=False)
            self.assertLess(hs_squared(good), Fraction(1))
            self.assertLess(hs_squared(bad), Fraction(1))
            self.assertEqual(hs_squared(graph_matrix(bad, weights)),
                             Fraction(size, 4))
            self.assertEqual(hs_squared(graph_matrix(good, weights)),
                             sum(Fraction(1, 4 * (n + 1)**2) for n in range(size)))
            self.assertLess(hs_squared(graph_matrix(good, weights)), Fraction(1, 2))

    def test_exact_model_defect_identities(self):
        shift, _, k, k_tilde, _ = boundary_model()
        identity = pencil(zero_matrix(2), 0)
        self.assertEqual(add(identity, multiply(transpose(shift), shift), -1),
                         outer(k_tilde, k_tilde))
        self.assertEqual(add(identity, multiply(shift, transpose(shift)), -1),
                         outer(k, k))
        self.assertEqual(sum(x * x for x in k), Fraction(160, 169))
        self.assertEqual(sum(x * x for x in k_tilde), Fraction(160, 169))

    def test_clark_completion_is_unitary(self):
        identity = pencil(zero_matrix(2), 0)
        for gamma in (Fraction(-1), Fraction(1)):
            _, unitary, _, _, _ = boundary_model(gamma)
            self.assertEqual(multiply(transpose(unitary), unitary), identity)
            self.assertEqual(multiply(unitary, transpose(unitary)), identity)

    def test_retaining_rank_one_term_recovers_arithmetic_resolvent(self):
        for gamma in (Fraction(-1), Fraction(1)):
            shift, unitary, k, k_tilde, coefficient = boundary_model(gamma)
            self.assertEqual(pencil(shift, 1),
                             add(pencil(unitary, 1), outer(k, k_tilde), coefficient))

    def test_boundary_replacement_changes_determinant(self):
        for gamma in (Fraction(-1), Fraction(1)):
            shift, unitary, _, _, _ = boundary_model(gamma)
            original = pencil(shift, 1)
            auxiliary = pencil(unitary, 1)
            self.assertNotEqual(determinant(pencil(original, Fraction(1, 3))),
                                determinant(pencil(auxiliary, Fraction(1, 3))))

    def test_resolvent_basepoint_change_commutes_with_graph_lift(self):
        shift, _, _, _, _ = boundary_model()
        original = pencil(shift, 1)
        weights = [2, 12]
        lifted = graph_matrix(original, weights)
        d = Fraction(1, 3)
        changed = multiply(original, inverse(pencil(original, d)))
        changed_lifted = multiply(lifted, inverse(pencil(lifted, d)))
        self.assertEqual(graph_matrix(changed, weights), changed_lifted)
        self.assertEqual(add(changed, original, -1),
                         [[d * x for x in row] for row in multiply(original, changed)])


if __name__ == "__main__":
    unittest.main()
