"""Fixed-kernel norm checks; no arbitrary compact image is assigned to k_omega."""

import argparse
import json
import math
from fractions import Fraction


def multi_indices(degree):
    for first in range(degree + 1):
        for second in range(degree - first + 1):
            yield first, second, degree - first - second


def multinomial(alpha):
    return math.factorial(sum(alpha)) // math.prod(math.factorial(a) for a in alpha)


def grade_norm_squared(grade, coefficients):
    """Norm of supplied real rational monomial coefficients for K_n=<Z,W>^(3n)."""
    if not isinstance(grade, int) or grade < 0:
        raise ValueError("Grade must be a nonnegative integer")
    if coefficients is None:
        raise ValueError("Compact image coefficients have not been supplied")
    result = Fraction(0)
    for alpha, coefficient in coefficients.items():
        if (len(alpha) != 3 or any(not isinstance(a, int) or a < 0 for a in alpha)
                or sum(alpha) != 3 * grade):
            raise ValueError("Coefficient index must have total degree 3*grade")
        coefficient = Fraction(coefficient)
        result += coefficient**2 / multinomial(alpha)
    return result


def real_kernel_section(grade, point):
    """Exact coefficients of one specified compact kernel section at a real lift."""
    if not isinstance(grade, int) or grade < 0 or len(point) != 3:
        raise ValueError("Nonnegative grade and three lift coordinates required")
    point = tuple(map(Fraction, point))
    return {
        alpha: multinomial(alpha) * math.prod(z**a for z, a in zip(point, alpha))
        for alpha in multi_indices(3 * grade)
    }


def finite_weighted_norm(source_weights, compact_squared_norms):
    """Finite partial sum only; convergence is a separate analytic question."""
    if compact_squared_norms is None:
        raise ValueError("Actual compact response norms are unspecified")
    if len(source_weights) != len(compact_squared_norms):
        raise ValueError("Each source weight needs its corresponding compact norm")
    if any(x < 0 for x in (*source_weights, *compact_squared_norms)):
        raise ValueError("Squared norms and spectral weights must be nonnegative")
    return sum((Fraction(mu) * Fraction(q)
                for mu, q in zip(source_weights, compact_squared_norms)), Fraction(0))


def diagnostic_boundary_weights():
    zeros = (Fraction(3, 5), Fraction(5, 13))
    a = math.prod(zeros)
    prefactor = (1 - a)**2
    derivatives = [sum((1 - r*r) / (point - r)**2 for r in zeros)
                   for point in (Fraction(1), Fraction(-1))]
    return [prefactor / derivative for derivative in derivatives]


def admission_partial_sums(count):
    if count < 1:
        raise ValueError("At least one term is required")
    source = 1 - Fraction(1, 4**count)
    return {"terms": count, "source_norm_squared": str(source),
            "identity_image_norm_squared": str(source),
            "growing_image_partial_sum": 3 * count}


def completed_gaussian_xi(s):
    """The manuscript's completed function, at real regular arguments only."""
    from flint import arb

    s = arb(s)
    if s.contains(0) or s.contains(1):
        raise ValueError("This evaluation does not handle removable points 0 and 1")
    beta = arb(4)**(-s) * (s.zeta(arb(1)/4) - s.zeta(arb(3)/4))
    return s * (s - 1) * arb.pi()**(-s) * s.gamma() * s.zeta() * beta


def source_boundary_values(precision=192):
    from flint import arb, ctx

    if precision < 64:
        raise ValueError("Use at least 64 bits")
    previous = ctx.prec
    try:
        ctx.prec = precision
        a = completed_gaussian_xi(arb(1)/2) / completed_gaussian_xi(arb(5)/2)
        return a, 1 - a*a
    finally:
        ctx.prec = previous


def report(include_arithmetic=False):
    weights = diagnostic_boundary_weights()
    result = {
        "scope": "Native compact pairing and explicit diagnostic images only",
        "actual_compact_norm_squared": None,
        "reason": ("Neither actual image coefficients nor a source-anchored "
                   "arithmetic cross-reading Gram identity have been established"),
        "shared_gram_alternative": {
            "theorem": "Exact original-source Gram reproduction implies an isometry",
            "consequence": "q_j=1 and compact norm squared equals source norm squared",
            "actual_arithmetic_identity_verified": False,
        },
        "diagnostic_blaschke_model": {
            "zeros": ["3/5", "5/13"],
            "source_weights": list(map(str, weights)),
            "source_norm_squared": str(sum(weights)),
            "supplied_compact_images": ["2 Z0^3", "3 Z0^6"],
            "compact_norm_squared": str(finite_weighted_norm(weights, [4, 9])),
        },
        "infinite_admission_diagnostics": [admission_partial_sums(n) for n in (4, 8, 16)],
        "actual_kernel_covariance_verified": False,
        "rh_proved": False,
    }
    if include_arithmetic:
        a, delta = source_boundary_values()
        result["arithmetic_source_only"] = {
            "omega": 1, "precision_bits": 192,
            "theta_at_zero": a.str(45), "source_norm_squared": delta.str(45),
            "is_compact_norm": False,
        }
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arithmetic", action="store_true",
                        help="Also certify the source norm at omega=1 using python-flint")
    print(json.dumps(report(parser.parse_args().arithmetic), indent=2))
