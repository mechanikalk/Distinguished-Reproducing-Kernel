#!/usr/bin/env python3
"""Exact finite positive-stiffness energy and square-increment diagnostics.

All matrices and polynomials use rational coefficients. Sturm counts verify
real negative endpoint roots, including for positive profiles with no growth.
This does not identify arithmetic zeros or an infinite spectral realization.
"""
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
import json
import sys

sys.dont_write_bytecode = True
from check_deformed_projector_hardy import (  # noqa: E402
    add_rank_one, matrix_sum, positive_ldl_diagonal, response_polynomials,
    transpose, zero_matrix,
)
from check_noncompact_boundary_polynomials import (  # noqa: E402
    add, compose, derivative, mul, scale, sign, sturm, value, variations,
)

ROOT = Path(__file__).resolve().parents[1]


def square_stiffness(sigma, d):
    return Q(d + 2) + sum((sigma(j) ** 2 for j in range(d + 1)), Q(0))


def matrix_vector(a, v):
    return [sum((a[i][j] * v[j] for j in range(len(v))), Q(0))
            for i in range(len(a))]


def run():
    checks = Counter()

    def require(condition, name):
        assert condition, name
        checks[name] += 1

    degree_bound = 8
    sigma_profiles = {
        'zero': lambda j: Q(0),
        'native': lambda j: Q(1 if j == 0 else 0),
        'signed_linear': lambda j: Q((-1) ** j * (j + 1), 4),
        'sparse': lambda j: Q(2, 3) if j % 3 == 1 else Q(0),
    }
    profiles = {
        'constant_small': lambda d: Q(3, 8),
        'constant_threshold': lambda d: Q(1, 2),
        'constant_unit': lambda d: Q(1),
        'decreasing_geometric': lambda d: Q(2, 2 ** d),
        'decreasing_reciprocal': lambda d: Q(3, d + 1),
        'positive_oscillatory': lambda d: Q(1, 4) if d % 2 else Q(3),
    }
    for name, sigma in sigma_profiles.items():
        profiles['square_' + name] = lambda d, sigma=sigma: square_stiffness(sigma, d)

    results = []
    for name, profile in profiles.items():
        stiffness = [profile(d) for d in range(degree_bound)]
        require(all(a > 0 for a in stiffness), 'finite_positive_stiffness')
        growth = stiffness[0] > 1 and all(
            stiffness[d + 1] - stiffness[d] >= 1 for d in range(degree_bound - 1))
        if not name.startswith('square_'):
            require(not growth, 'positive_profiles_outside_hardy_growth_class')
        v = response_polynomials(stiffness, degree_bound)
        root_reports = []
        for n in range(degree_bound):
            size = n + 2
            energy = zero_matrix(size)
            weighted_operator = zero_matrix(size)
            for d in range(n + 1):
                conductance = (d + 1) * (d + 2) * stiffness[d]
                delta = [Q(0)] * size
                delta[d], delta[d + 1] = Q(-1), Q(1)
                add_rank_one(energy, conductance, delta)
                backward = d * stiffness[max(d - 1, 0)]
                forward = (d + 2) * stiffness[d]
                weighted_operator[d][max(d - 1, 0)] += (d + 1) * backward
                weighted_operator[d][d] -= (d + 1) * (backward + forward)
                weighted_operator[d][d + 1] += (d + 1) * forward
            boundary = zero_matrix(size)
            conductance = (n + 1) * (n + 2) * stiffness[n]
            boundary[n + 1][n] = -conductance
            boundary[n + 1][n + 1] = conductance
            require(weighted_operator == matrix_sum((-1, energy), (1, boundary)),
                    'exact_green_energy_identity_without_growth')
            require(matrix_vector(energy, [Q(1)] * size) == [Q(0)] * size,
                    'unanchored_energy_annihilates_constant_vectors')

            # Setting v_(N+1)=0 leaves a positive definite energy form on
            # all remaining complex components. Exact LDL proves this without
            # selecting or sampling eigenvectors.
            anchored_energy = [row[:n + 1] for row in energy[:n + 1]]
            anchored_operator = [row[:n + 1] for row in weighted_operator[:n + 1]]
            require(positive_ldl_diagonal(anchored_energy) is not None,
                    'positive_anchored_energy_exact_ldl_without_growth')
            require(anchored_operator == matrix_sum((-1, anchored_energy)),
                    'zero_endpoint_weighted_operator_negative_energy')
            require(anchored_operator == transpose(anchored_operator),
                    'finite_operator_self_adjoint_in_rank_metric')
            if growth:
                gap_form = [row[:] for row in anchored_energy]
                for d in range(n + 1):
                    gap_form[d][d] -= d + 1
                require(positive_ldl_diagonal(gap_form) is not None,
                        'square_increment_strict_hardy_gap_exact_ldl')

            endpoint = v[n + 1]
            degree = len(endpoint) - 1
            require(degree == n + 1, 'endpoint_exact_degree')
            require(value(endpoint, Q(0)) == 1, 'endpoint_nonzero_at_zero')
            chain = sturm(endpoint)
            require(len(chain[-1]) == 1, 'endpoint_roots_simple_exact_gcd')
            minus_infinity = variations([sign(p[-1]) * (-1) ** (len(p) - 1)
                                         for p in chain])
            zero = variations([sign(value(p, Q(0))) for p in chain])
            negative_count = minus_infinity - zero
            require(negative_count == degree, 'all_endpoint_roots_negative_exact_sturm')
            entry = {'degree': degree, 'negative_roots': negative_count,
                     'root_at_minus_one': value(endpoint, Q(-1)) == 0}
            if not entry['root_at_minus_one']:
                at_minus_one = variations([sign(value(p, Q(-1))) for p in chain])
                below_minus_one = minus_infinity - at_minus_one
                between_minus_one_and_zero = at_minus_one - zero
                require(below_minus_one + between_minus_one_and_zero == degree,
                        'negative_root_partition_exact_sturm')
                entry.update({'roots_below_minus_one': below_minus_one,
                              'roots_between_minus_one_and_zero': between_minus_one_and_zero})
                if growth:
                    require(below_minus_one == degree,
                            'square_increment_all_endpoint_roots_below_minus_one')
            else:
                require(not growth, 'minus_one_root_confined_to_nongrowth_examples')
            root_reports.append(entry)
        results.append({'name': name, 'stiffness_prefix': [str(x) for x in stiffness],
                        'satisfies_hardy_growth_on_checked_prefix': growth,
                        'endpoint_roots': root_reports})

    for name, sigma in sigma_profiles.items():
        a = [square_stiffness(sigma, d) for d in range(degree_bound)]
        require(a[0] == 2 + sigma(0) ** 2 and a[0] >= 2,
                'square_increment_initial_value_identity')
        for d in range(degree_bound - 1):
            require(a[d + 1] - a[d] == 1 + sigma(d + 1) ** 2,
                    'square_increment_step_identity')
            require(a[d + 1] - a[d] >= 1, 'square_increment_growth')
        for d in range(degree_bound):
            require(a[d] == square_stiffness(lambda j: -sigma(j), d),
                    'square_increment_sign_independence')
            # Recover the squared increments, without choosing square roots.
            excesses = [a[0] - 2] + [a[j] - a[j - 1] - 1 for j in range(1, d + 1)]
            require(excesses == [sigma(j) ** 2 for j in range(d + 1)],
                    'square_increment_exact_excess_reconstruction')
            require(a[d] == d + 2 + sum(excesses, Q(0)),
                    'square_increment_telescoping_reconstruction')
        if name == 'native':
            require(a == [Q(d + 3) for d in range(degree_bound)],
                    'square_increment_native_stiffness_recovery')
            actual = response_polynomials(a, degree_bound)
            native = response_polynomials([Q(d + 3) for d in range(degree_bound)], degree_bound)
            for d in range(degree_bound + 1):
                require(actual[d] == native[d], 'square_increment_native_response_recovery')

    # Minimal positive-only off-line real roots: v_1(mu)=1+4mu/3.
    small = response_polynomials([Q(3, 8)], 1)[1]
    require(small == [Q(1), Q(4, 3)] and value(small, Q(-3, 4)) == 0,
            'positive_only_counterexample_exact_endpoint')
    pullback = compose(small, [Q(0), Q(-4), Q(4)])
    factored = scale(Q(16, 3), mul([Q(-1, 4), Q(1)], [Q(-3, 4), Q(1)]))
    require(pullback == factored, 'positive_only_counterexample_casimir_factorization')
    for z in [Q(1, 4), Q(3, 4)]:
        require(4 * z * (z - 1) == Q(-3, 4) and value(pullback, z) == 0 and z != Q(1, 2),
                'positive_only_counterexample_offcritical_real_roots')
    require(2 * Q(3, 8) > 0 and 2 * Q(3, 8) - 1 == Q(-1, 4),
            'positive_energy_does_not_supply_unit_hardy_gap')

    # At the threshold, a simple Casimir root has a double real pullback root.
    threshold = response_polynomials([Q(1, 2)], 1)[1]
    threshold_pullback = compose(threshold, [Q(0), Q(-4), Q(4)])
    require(threshold_pullback == mul([Q(-1), Q(2)], [Q(-1), Q(2)]) and
            value(threshold_pullback, Q(1, 2)) == value(derivative(threshold_pullback), Q(1, 2)) == 0,
            'positive_only_threshold_real_double_pullback_root')

    report = {
        'status': 'passed', 'arithmetic': 'exact rational matrices and polynomials only',
        'total_checks': sum(checks.values()), 'checks': dict(sorted(checks.items())),
        'degree_bound': degree_bound, 'profiles': results,
        'counterexamples': {
            'positive_only_offcritical_real_roots': {
                'N': 0, 's0': '3/8', 'endpoint': '1+4mu/3', 'mu': '-3/4',
                'casimir_pullback_roots': ['1/4', '3/4'], 'energy': '3/4',
                'rank_norm': '1', 'energy_minus_rank': '-1/4',
            },
            'positive_only_threshold': {
                'N': 0, 's0': '1/2', 'mu': '-1', 'pullback': '(2z-1)^2',
            },
        },
        'scope': [
            'Positive anchored-energy LDL certificates apply to all complex finite vectors at each checked cutoff.',
            'Exact Sturm counts place all endpoint roots on the negative real mu axis through degree eight, '
            'including decreasing, constant and oscillating positive profiles that violate Hardy growth.',
            'For mu=4z(z-1), negative real mu implies either Re(z)=1/2 or a real root in (0,1). '
            'Positivity alone does not exclude that real interval or the threshold z=1/2.',
            'Square-increment profiles encode s0>=2 and increments>=1. This is a sufficient constructed '
            'class, not a consequence of arbitrary positivity and not a new arithmetic identification.',
            'No infinite operator domain, convergence assertion, arithmetic zero realization, or RH assumption is introduced.',
        ],
    }
    destination = ROOT / 'verification' / 'positive-stiffness-energy-diagnostics.json'
    destination.write_text(json.dumps(report, indent=2) + '\n')
    print(f"Passed {report['total_checks']} exact checks across {len(checks)} families; wrote {destination}")


if __name__ == '__main__':
    run()
