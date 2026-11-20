#!/usr/bin/env python3
"""Exact finite checks for the deformed Newton/binomial bridge.

Polynomial equalities use rational coefficients, including a symbolic generic
fourth Newton coefficient. No floating roots or arithmetic/Casimir parameter
identification is used. The final arithmetic-prefix test checks only one
explicit proposed direct substitution into the finite recurrence.
"""
from collections import Counter
from fractions import Fraction as Q
from math import comb, factorial, prod
from pathlib import Path
import json
import sys

sys.dont_write_bytecode = True
from check_deformed_projector_hardy import (  # noqa: E402
    newton_coefficients, polynomial_sum, response_polynomials,
)
from check_noncompact_boundary_polynomials import add, mul, scale, value  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


# Sparse multivariate polynomials in (a0, a1, a2, a3, mu).
def mp_const(c):
    return {(0, 0, 0, 0, 0): Q(c)} if c else {}


def mp_var(i):
    exponents = [0] * 5
    exponents[i] = 1
    return {tuple(exponents): Q(1)}


def mp_add(*terms):
    result = {}
    for c, polynomial in terms:
        for key, coefficient in polynomial.items():
            result[key] = result.get(key, Q(0)) + c * coefficient
    return {key: coefficient for key, coefficient in result.items() if coefficient}


def mp_mul(*polynomials):
    result = mp_const(1)
    for polynomial in polynomials:
        updated = {}
        for x, cx in result.items():
            for y, cy in polynomial.items():
                key = tuple(a + b for a, b in zip(x, y))
                updated[key] = updated.get(key, Q(0)) + cx * cy
        result = {key: coefficient for key, coefficient in updated.items() if coefficient}
    return result


def basis_operator(m, k, d):
    """L_{choose(d,m)} applied to choose(d,k+1), evaluated at d."""
    forward = (d + 2) * choose(d, m) * choose(d, k)
    backward = d * choose(d - 1, m) * choose(d - 1, k)
    return forward - backward


def run():
    checks = Counter()

    def require(condition, name):
        assert condition, name
        checks[name] += 1

    degree_bound, binomial_bound = 8, 12
    rows = []
    for n in range(binomial_bound + 1):
        for k in range(n + 3):
            exact = sum((d + 1) * choose(d, k) for d in range(n + 1))
            require(exact == (k + 1) * choose(n + 2, k + 2),
                    'weighted_binomial_moment_identity')
        if n <= 3:
            rows.append([(k + 1) * choose(n + 2, k + 2) for k in range(n + 1)])
        # Coefficients of arbitrary Newton data, rather than chosen numerical data.
        for k in range(n + 2):
            require(choose(n + 1, k) - choose(n, k) == choose(n, k - 1),
                    'arbitrary_newton_step_coefficient_identity')
    require(rows == [[1], [3, 2], [6, 8, 3], [10, 20, 15, 4]],
            'correct_low_degree_moment_rows')
    require(sum((d + 1) * choose(d, 1) for d in range(2)) == 2 and
            2 * choose(3, 3) - choose(2, 2) == 1,
            'subtractive_moment_formula_counterexample')

    profiles = {
        'native': lambda d: Q(d + 3),
        'affine_rational': lambda d: Q(3, 2) + Q(5, 4) * d,
        'affine_slope_two': lambda d: Q(2 + 2 * d),
        'quadratic': lambda d: Q(2 + d + d * d),
        'front_step': lambda d: Q(d + 3 + (2 if d else 0)),
        'staircase': lambda d: Q(d + 2 + d // 2),
    }
    affine_slopes = {'native': Q(1), 'affine_rational': Q(5, 4),
                     'affine_slope_two': Q(2)}
    profile_reports = []
    saved = {}
    for name, profile in profiles.items():
        stiffness = [profile(d) for d in range(degree_bound)]
        v = response_polynomials(stiffness, degree_bound)
        b = newton_coefficients(v)
        saved[name] = (stiffness, v, b)
        for n in range(degree_bound):
            conductance = (n + 1) * (n + 2) * stiffness[n]
            step = polynomial_sum((choose(n, k), b[k + 1]) for k in range(n + 1))
            moment = polynomial_sum(((k + 1) * choose(n + 2, k + 2), b[k])
                                    for k in range(n + 1))
            direct_moment = polynomial_sum((d + 1, v[d]) for d in range(n + 1))
            require(moment == direct_moment, 'canonical_moment_newton_reconstruction')
            require(step == add(v[n + 1], scale(-1, v[n])),
                    'canonical_step_newton_reconstruction')
            require(scale(conductance, step) == mul([Q(0), Q(1)], moment),
                    'correct_triangular_flux_polynomial_identity')
            lower_steps = polynomial_sum((choose(n, k), b[k + 1]) for k in range(n))
            solved = add(scale(1 / conductance, mul([Q(0), Q(1)], moment)),
                         scale(-1, lower_steps))
            require(solved == b[n + 1], 'forward_triangular_coefficient_reconstruction')
            require(b[n][-1] / ((n + 2) * b[n + 1][-1]) == stiffness[n],
                    'stiffness_recovered_from_leading_coefficients')
            require(b[n + 1][-1] == Q(1, factorial(n + 2)) / prod(stiffness[:n + 1]),
                    'all_tested_newton_leading_coefficient_formula')
        a, b1, c, d = stiffness[:4]
        fourth = scale(1 / (120 * a * b1 * c * d), mul([Q(0), Q(1)], [
            60 * (a * b1 * c - 3 * a * b1 * d + 3 * a * c * d - b1 * c * d),
            12 * a * b1 + 21 * a * c + 27 * b1 * c - 45 * a * d - 75 * b1 * d + 60 * c * d,
            3 * a + 5 * b1 + 7 * c - 15 * d,
            Q(1),
        ]))
        require(b[4] == fourth, 'fourth_newton_coefficient_rational_profiles')
        if name in affine_slopes:
            h, a = affine_slopes[name], stiffness[0]
            for k in range(degree_bound + 1):
                numerator = [Q(1)]
                for j in range(k):
                    numerator = mul(numerator, [-h * j * (j + 2), Q(1)])
                require(b[k] == scale(Q(1, factorial(k + 1)) / prod(stiffness[:k]), numerator),
                        'affine_newton_primary_product_formula')
                if k < degree_bound:
                    euler_product = [Q(1)]
                    for j in range(k):
                        euler_product = mul(euler_product,
                                            [Q(1), -1 / ((j + 1) * (j + 3) * h)])
                    d_product = prod(a + j * h for j in range(k + 1))
                    normalized_product = prod((a + j * h) / (j + 1) for j in range(k + 1))
                    rhs = scale((-1) ** k * h ** k * factorial(k) / (2 * d_product),
                                mul([Q(0), Q(1)], euler_product))
                    require(b[k + 1] == rhs, 'affine_correct_euler_product_normalization')
                    rhs_normalized = scale((-1) ** k * h ** k / (2 * (k + 1) * normalized_product),
                                           mul([Q(0), Q(1)], euler_product))
                    require(b[k + 1] == rhs_normalized,
                            'affine_correct_normalized_denominator_product')
                    require(d_product == h ** (k + 1) * prod(a / h + j for j in range(k + 1)),
                            'affine_finite_pochhammer_identity')
                    require(normalized_product == d_product / factorial(k + 1),
                            'affine_denominator_normalization_identity')
                    lhs = scale((k + 2) * (a + h * k), b[k + 1])
                    require(lhs == mul([-h * k * (k + 2), Q(1)], b[k]),
                            'affine_first_order_newton_coefficient_recurrence')
        profile_reports.append({'name': name, 'degree_bound': degree_bound,
                                'stiffness_prefix': [str(x) for x in stiffness]})

    # Clear all stiffness denominators for a fully symbolic, generic b4 check.
    a, b, c, d, mu = (mp_var(i) for i in range(5))
    stiffness_vars = [a, b, c, d]
    monic = [mp_const(1), mp_add((1, mu), (2, a))]
    for n in range(1, 4):
        main = mp_add((1, mu), (n, stiffness_vars[n - 1]), (n + 2, stiffness_vars[n]))
        monic.append(mp_add((1, mp_mul(main, monic[n])),
                           (-n * (n + 1), mp_mul(stiffness_vars[n - 1],
                                                  stiffness_vars[n - 1], monic[n - 1]))))
    cleared_fourth = mp_add((1, monic[4]), (-20, mp_mul(d, monic[3])),
                           (120, mp_mul(c, d, monic[2])),
                           (-240, mp_mul(b, c, d, monic[1])),
                           (120, mp_mul(a, b, c, d)))
    first = mp_add((3, a), (5, b), (7, c), (-15, d))
    second = mp_add((12, mp_mul(a, b)), (21, mp_mul(a, c)), (27, mp_mul(b, c)),
                    (-45, mp_mul(a, d)), (-75, mp_mul(b, d)), (60, mp_mul(c, d)))
    third = mp_add((60, mp_mul(a, b, c)), (-180, mp_mul(a, b, d)),
                   (180, mp_mul(a, c, d)), (-60, mp_mul(b, c, d)))
    expected_fourth = mp_mul(mu, mp_add((1, mp_mul(mu, mu, mu)),
        (1, mp_mul(first, mu, mu)), (1, mp_mul(second, mu)), (1, third)))
    require(cleared_fourth == expected_fourth, 'generic_symbolic_fourth_newton_coefficient')

    # Exact action on the binomial basis: no assumptions on the Newton data.
    for m in range(6):
        for k in range(6):
            for n in range(m + k + 4):
                coefficients = [(j, choose(j, m) * choose(m, j - k))
                                for j in range(max(m, k), m + k + 1)]
                require(choose(n, m) * choose(n, k) ==
                        sum(coefficient * choose(n, j) for j, coefficient in coefficients),
                        'binomial_product_basis_expansion')
                require(basis_operator(m, k, n) ==
                        sum((j + 2) * coefficient * choose(n, j)
                            for j, coefficient in coefficients),
                        'nonlinear_stiffness_exact_basis_action')
    require([(j, (j + 2) * choose(j, 2) * choose(2, j - 2)) for j in range(2, 5)] ==
            [(2, 4), (3, 30), (4, 36)], 'nonlinear_degree_support_counterexample')
    for k in range(degree_bound + 1):
        for n in range(degree_bound + 3):
            require(basis_operator(0, k, n) == (k + 2) * choose(n, k),
                    'affine_basis_conjugacy_constant_component')
            require(basis_operator(1, k, n) == k * (k + 2) * choose(n, k) +
                    (k + 1) * (k + 3) * choose(n, k + 1),
                    'affine_basis_conjugacy_linear_component')

    # Explicit rejection of the attachment's second normalization and of a
    # universal nested product in arbitrary non-affine stiffness profiles.
    correct_native_b2 = value(saved['native'][2][2], Q(1))
    wrong_native_b2 = Q(-1, 108)
    require(correct_native_b2 == Q(-1, 36) and correct_native_b2 != wrong_native_b2,
            'incorrect_euler_normalization_counterexample')
    quadratic_b = saved['quadratic'][2]
    require(value(quadratic_b[2], Q(6)) == 0 and value(quadratic_b[3], Q(6)) == Q(-3, 8),
            'nonaffine_nested_product_counterexample')
    zero_stiffness, example_mu = Q(0), Q(7)
    totalized_division = lambda x, y: x / y if y else Q(0)
    totalized_v1 = totalized_division(2 * zero_stiffness + example_mu, 2 * zero_stiffness)
    actual_b1 = totalized_v1 - 1
    unguarded_b1 = totalized_division(example_mu, 2 * zero_stiffness)
    require(actual_b1 == -1 and unguarded_b1 == 0 and actual_b1 != unguarded_b1,
            'zero_stiffness_totalized_division_guard_counterexample')

    # A deliberately explicit diagnostic, not an arithmetic spectral theorem.
    # For V_d(z)=sum eps^m(2m+1)^(-z), provisionally substitute mu=4z(z-1).
    prefix_reports = []
    expected = {2: Q(36), 3: Q(324), -1: Q(4, 3)}
    for epsilon in [1, -1]:
        recovered = {}
        for z in [2, 3, -1]:
            v0 = Q(1)
            v1 = v0 + epsilon * Q(3) ** (-z)
            casimir = Q(4 * z * (z - 1))
            a0 = casimir * v0 / (2 * (v1 - v0))
            require(a0 == epsilon * casimir * Q(3) ** z / 2 == epsilon * expected[z],
                    'direct_arithmetic_prefix_recovered_initial_stiffness')
            recovered[z] = a0
            prefix_reports.append({'epsilon': epsilon, 'z': z, 'casimir': str(casimir),
                                   'recovered_a0': str(a0)})
        require(recovered[2] != recovered[3],
                'direct_arithmetic_prefix_stiffness_parameter_dependence')
        require(4 * 2 * (2 - 1) == 4 * (-1) * (-1 - 1) and recovered[2] != recovered[-1],
                'direct_arithmetic_prefix_same_casimir_distinct_stiffness')
        if epsilon == -1:
            require(all(a0 < 0 for a0 in recovered.values()),
                    'direct_signed_arithmetic_prefix_not_positive_stiffness')

    report = {
        'status': 'passed',
        'arithmetic': 'exact integers and rational polynomial coefficients only',
        'total_checks': sum(checks.values()),
        'checks': dict(sorted(checks.items())),
        'bounds': {'canonical_response_degree': degree_bound,
                   'weighted_binomial_n': binomial_bound,
                   'nonlinear_basis_m_and_k': 5},
        'profiles': profile_reports,
        'correct_moment_rows': rows,
        'generic_b4': 'mu*(mu^3+(3a+5b+7c-15d)*mu^2+'
            '(12ab+21ac+27bc-45ad-75bd+60cd)*mu+'
            '60*(abc-3abd+3acd-bcd))/(120abcd)',
        'nonlinear_mode_formula': 'L_choose(d,m) choose(d,k+1) = '
            'sum_{j=max(m,k)}^{m+k} (j+2)*choose(j,m)*choose(m,j-k)*choose(d,j)',
        'correct_euler_normalization': 'b_(k+1)=(-1)^k*mu*h^k*k!*E_k/(2*D_k)='
            '(-1)^k*mu*h^k*E_k/(2*(k+1)*P_k), '
            'D_k=prod_{j=0}^k(A+jh), P_k=D_k/(k+1)!',
        'counterexamples': {
            'subtractive_moment_formula': {'N': 1, 'k': 1, 'actual': 2, 'proposed': 1},
            'nonlinear_mode_support': {'m': 2, 'k': 2, 'actual_coefficients': [
                {'degree': 2, 'coefficient': 4}, {'degree': 3, 'coefficient': 30},
                {'degree': 4, 'coefficient': 36}]},
            'incorrect_euler_normalization': {'A': 3, 'h': 1, 'k': 1, 'mu': 1,
                                               'actual': '-1/36', 'proposed': '-1/108'},
            'nonaffine_nested_product': {'stiffness_prefix': [2, 4, 8], 'mu': 6,
                                         'b2': '0', 'b3': '-3/8'},
            'zero_stiffness': {'a0': 0, 'totalized_v1': 0, 'actual_b1': -1,
                              'unguarded_mu_div_2a0': 0},
        },
        'direct_arithmetic_prefix_tests': prefix_reports,
        'scope': [
            'The generic b4 identity is checked symbolically after clearing stiffness denominators.',
            'Affine basis identities are checked separately in the A and h coefficients; '
            'the primary and normalized product formulas are exact polynomial identities '
            'through the stated degree for the three rational affine profiles.',
            'Nonlinear basis action tests certify the displayed finite degree cases; '
            'the all-degree identity has a separate combinatorial derivation.',
            'The raw odd/beta prefix test rejects only direct prefix identification with '
            'one parameter-independent stiffness after the explicitly provisional '
            'mu=4z(z-1) substitution. It does not derive that substitution, '
            'an arithmetic endpoint condition, or an exclusion of all arithmetic realizations.',
            'These diagnostics do not assert that deformed stiffness is selected by the DRK.',
        ],
    }
    destination = ROOT / 'verification' / 'deformed-binomial-bridge-diagnostics.json'
    destination.write_text(json.dumps(report, indent=2) + '\n')
    print(f"Passed {report['total_checks']} exact checks across {len(checks)} families; "
          f"wrote {destination}")


if __name__ == '__main__':
    run()
