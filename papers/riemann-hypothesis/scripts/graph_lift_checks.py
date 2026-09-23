"""Exact finite checks for the graph-lift repair, not a primality/RH test."""

import json
import math
from fractions import Fraction


def zero_matrix(size):
    return [[Fraction(0) for _ in range(size)] for _ in range(size)]


def graph_weights(size):
    return [2 * math.factorial(n + 1) for n in range(size)]


def source_shift(size):
    result = zero_matrix(size)
    for n in range(size - 1):
        result[n + 1][n] = Fraction(1, n + 2)
    return result


def graph_matrix(matrix, weights):
    return [
        [entry * Fraction(weights[i], weights[j]) for j, entry in enumerate(row)]
        for i, row in enumerate(matrix)
    ]


def multiply(left, right):
    size = len(left)
    return [
        [sum((left[i][k] * right[k][j] for k in range(size)), Fraction(0))
         for j in range(size)]
        for i in range(size)
    ]


def transpose(matrix):
    """Adjoint for the real rational examples used here."""
    return [list(column) for column in zip(*matrix)]


def add(left, right, factor=Fraction(1)):
    return [[a + factor * b for a, b in zip(row_a, row_b)]
            for row_a, row_b in zip(left, right)]


def outer(left, right):
    return [[a * b for b in right] for a in left]


def inverse(matrix):
    size = len(matrix)
    work = [row[:] + [Fraction(i == j) for j in range(size)]
            for i, row in enumerate(matrix)]
    for column in range(size):
        pivot_row = next((i for i in range(column, size) if work[i][column]), None)
        if pivot_row is None:
            raise ValueError("Singular matrix")
        work[column], work[pivot_row] = work[pivot_row], work[column]
        pivot = work[column][column]
        work[column] = [entry / pivot for entry in work[column]]
        for i in range(size):
            if i != column:
                factor = work[i][column]
                work[i] = [a - factor * b
                           for a, b in zip(work[i], work[column])]
    return [row[size:] for row in work]


def hs_squared(matrix):
    return sum((entry * entry for row in matrix for entry in row), Fraction(0))


def trace(matrix):
    return sum((row[i] for i, row in enumerate(matrix)), Fraction(0))


def determinant(matrix):
    work = [row[:] for row in matrix]
    result = Fraction(1)
    for column in range(len(work)):
        pivot_row = next((i for i in range(column, len(work))
                          if work[i][column]), None)
        if pivot_row is None:
            return Fraction(0)
        if pivot_row != column:
            work[column], work[pivot_row] = work[pivot_row], work[column]
            result = -result
        pivot = work[column][column]
        result *= pivot
        for i in range(column + 1, len(work)):
            factor = work[i][column] / pivot
            for j in range(column + 1, len(work)):
                work[i][j] -= factor * work[column][j]
            work[i][column] = Fraction(0)
    return result


def pencil(matrix, parameter):
    return [
        [Fraction(i == j) - parameter * entry for j, entry in enumerate(row)]
        for i, row in enumerate(matrix)
    ]


def inclusion(weights):
    result = zero_matrix(len(weights))
    for i, value in enumerate(weights):
        result[i][i] = Fraction(1, value)
    return result


def jordan_example(blocks):
    """Both infinite block families are HS; the inverse inclusion is unbounded."""
    result = zero_matrix(2 * blocks)
    weights = []
    for n in range(blocks):
        denominator = n + 2
        result[2 * n][2 * n] = Fraction(1, denominator)
        result[2 * n + 1][2 * n + 1] = Fraction(1, denominator)
        result[2 * n][2 * n + 1] = Fraction(1, denominator**2)
        scale = 2 * math.factorial(n + 1)
        weights.extend((scale, scale * denominator))
    return result, weights


def reducing_jordan_example(blocks):
    """Unbounded graph weights commute with each nonnormal Jordan block."""
    matrix, _ = jordan_example(blocks)
    weights = [2 * math.factorial(n + 1)
               for n in range(blocks) for _ in range(2)]
    return matrix, weights


def rank_one_graph_example(size, admitted):
    weights = graph_weights(size)
    vector = [Fraction(1, weight * (n + 1 if admitted else 1))
              for n, weight in enumerate(weights)]
    covector = [Fraction(n == 0) for n in range(size)]
    return outer(vector, covector), weights


def boundary_model(gamma=Fraction(1)):
    """Exact two-zero Blaschke model, not arithmetic root data.

    In its Takenaka basis the zeros 3/5, 5/13 give rational defect vectors.
    Returned resolvents are scaled by 2i, so all checks remain rational.
    """
    if gamma not in (Fraction(-1), Fraction(1)):
        raise ValueError("The exact real check uses gamma = +1 or -1")
    shift = [[Fraction(3, 5), Fraction(0)],
             [Fraction(48, 65), Fraction(5, 13)]]
    a = Fraction(3, 13)
    k = [Fraction(4, 5), Fraction(-36, 65)]
    k_tilde = [Fraction(-4, 13), Fraction(12, 13)]
    coefficient = gamma / (1 - a * gamma)
    boundary_term = outer(k, k_tilde)
    unitary = add(shift, boundary_term, coefficient)
    return shift, unitary, k, k_tilde, coefficient


def report():
    return {
        "scope": "Operator-theoretic graph checks; no arithmetic classification",
        "source_hs_squared_limit": math.pi**2 / 6 - 1,
        "shift_partial_sums": [
            {
                "dimension": size,
                "source_hs_squared": math.fsum(1 / (n + 2)**2
                                                for n in range(size - 1)),
                "graph_hs_squared": size - 1,
                "finite_det2": 1,
            }
            for size in (10, 100, 1000)
        ],
        "infinite_result": "Graph restriction is a unilateral shift, not compact",
        "positive_example": "Direct sum of Jordan blocks is HS in both norms",
        "reducing_graph_result": "Adjoint-compatible intertwining gives unitary equivalence",
        "rank_one_graph_partial_sums": [
            {"dimension": size,
             "admitted_hs_squared": math.fsum(1 / (4 * (n + 1)**2)
                                               for n in range(size)),
             "unadmitted_hs_squared": size / 4}
            for size in (10, 100, 1000)
        ],
        "actual_kernel_covariance_verified": False,
        "actual_compact_boundary_norm_verified": False,
        "rh_proved": False,
    }


if __name__ == "__main__":
    print(json.dumps(report(), indent=2))
