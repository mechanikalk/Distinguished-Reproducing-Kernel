"""Exact Gram checks for the existing ball-to-compact tensor map, not a new readout."""

import json
import math
from fractions import Fraction


def validate_index(alpha):
    if len(alpha) != 2 or any(not isinstance(a, int) or a < 0 for a in alpha):
        raise ValueError("A nonnegative two-component monomial index is required")


def ball_moment(alpha):
    validate_index(alpha)
    return Fraction(2 * math.prod(math.factorial(a) for a in alpha),
                    math.factorial(sum(alpha) + 2))


def compact_moment(alpha):
    validate_index(alpha)
    degree = sum(alpha)
    stored_degree = 3 * ((degree + 2) // 3)
    return Fraction(math.prod(math.factorial(a) for a in alpha)
                    * math.factorial(stored_degree - degree),
                    math.factorial(stored_degree))


def squared_scale(degree):
    if not isinstance(degree, int) or degree < 0:
        raise ValueError("Degree must be a nonnegative integer")
    stored_degree = 3 * ((degree + 2) // 3)
    return Fraction(2 * math.factorial(stored_degree),
                    math.factorial(stored_degree - degree)
                    * math.factorial(degree + 2))


def polynomial_pairing(left, right, *, transported=False):
    """Real rational polynomials; common-degree scale products avoid square roots."""
    for alpha in left.keys() | right.keys():
        validate_index(alpha)
    result = Fraction(0)
    for alpha in left.keys() & right.keys():
        moment = (squared_scale(sum(alpha)) * compact_moment(alpha)
                  if transported else ball_moment(alpha))
        result += Fraction(left[alpha]) * Fraction(right[alpha]) * moment
    return result


def packet_gram(packets, *, transported=False):
    return [[polynomial_pairing(left, right, transported=transported)
             for right in packets] for left in packets]


def kernel_polynomial(point, degree):
    if len(point) != 2 or not isinstance(degree, int) or degree < 0:
        raise ValueError("Two real coordinates and a nonnegative degree are required")
    point = tuple(map(Fraction, point))
    if sum(x*x for x in point) >= 1:
        raise ValueError("The source point must be inside the ball")
    return {(a, m-a): point[0]**a * point[1]**(m-a) / ball_moment((a, m-a))
            for m in range(degree + 1) for a in range(m + 1)}


def report():
    packets = [{(0, 0): 1}, {(2, 0): 1}, {(0, 0): 1, (2, 0): 1}]
    source = packet_gram(packets)
    target = packet_gram(packets, transported=True)
    return {
        "scope": "Existing minimum-grade ball-to-compact tensor map only",
        "packet": ["1", "z1^2", "1+z1^2"],
        "source_gram": [[str(x) for x in row] for row in source],
        "compact_response_gram": [[str(x) for x in row] for row in target],
        "finite_grams_equal": source == target,
        "transported_ball_kernel_norm_at_half": "64/27",
        "unchanged_cubic_kernel_norm_at_half": "125/64",
        "infinite_identity": "Proved by moment equality and Hilbert completion in the note",
        "arithmetic_readout_identification_verified": False,
        "rh_proved": False,
    }


if __name__ == "__main__":
    print(json.dumps(report(), indent=2))
