#!/usr/bin/env python3
"""Exact checks for coefficient reconstruction and its compatibility limits.

These finite rational calculations complement the all-degree Lean statements.
They introduce no arithmetic spectral parameter or positivity hypothesis.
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


def run():
    checks = Counter()

    def require(condition, name):
        assert condition, name
        checks[name] += 1

    bound = 10
    profiles = {
        'native': lambda d: Q(d + 3),
        'quadratic': lambda d: Q(2 + d + d*d),
        'front_step': lambda d: Q(d + 3 + (2 if d else 0)),
        'affine_rational': lambda d: Q(3, 2) + Q(5, 4)*d,
        'positive_constant_outside_hardy': lambda d: Q(1, 2),
        'nonzero_signed_outside_hardy': lambda d: Q((-1)**d*(d + 2)),
    }
    for name, profile in profiles.items():
        a = [profile(d) for d in range(bound)]
        v = response_polynomials(a, bound)
        b = newton_coefficients(v)
        alpha = [Q(1, factorial(k + 1))/prod(a[:k]) for k in range(bound + 1)]
        for k in range(bound + 1):
            require(len(v[k])-1 == k, 'response_polynomial_exact_degree')
            require(len(b[k])-1 == k, 'newton_polynomial_exact_degree')
            require(v[k][-1] == alpha[k], 'actual_response_leading_coefficient')
            require(b[k][-1] == alpha[k], 'actual_newton_leading_coefficient')
            require(v[k][0] == 1, 'response_zero_parameter_normalization')
            require(b[k][0] == (1 if k == 0 else 0), 'newton_zero_parameter_normalization')
            if k < bound:
                require(alpha[k]/((k+2)*alpha[k+1]) == a[k],
                        'all_tested_stiffness_ratio_recovery')
                require(alpha[k+1] == alpha[k]/((k+2)*a[k]),
                        'leading_coefficient_recurrence')
        if all(x > 0 for x in a):
            require((a[0] > 1) == (alpha[1] < Q(1, 2)),
                    'initial_hardy_ratio_equivalence')
            for k in range(bound-1):
                gap = alpha[k+1]/((k+3)*alpha[k+2]) - alpha[k]/((k+2)*alpha[k+1])
                cleared = ((k+2)*alpha[k+1]**2-(k+3)*alpha[k]*alpha[k+2]
                           -(k+2)*(k+3)*alpha[k+1]*alpha[k+2])
                require(gap == a[k+1]-a[k], 'hardy_gap_ratio_identity')
                require((gap >= 1) == (cleared >= 0),
                        'cleared_positive_ratio_inequality')

    alpha_sequences = {
        'geometric': lambda k: Q(1, 2**k),
        'factorial': lambda k: Q(1, factorial(k+1)),
        'squared_factorial': lambda k: Q(1, factorial(k+1)**2),
        'scaled_squared_factorial': lambda k: Q(1, 2**k*factorial(k+1)**2),
    }
    for _, seq in alpha_sequences.items():
        alpha = [seq(k) for k in range(bound+1)]
        a = [alpha[k]/((k+2)*alpha[k+1]) for k in range(bound)]
        require(all(x > 0 for x in a), 'positive_sequence_induces_positive_stiffness')
        for k in range(bound+1):
            require(Q(1, factorial(k+1))/prod(a[:k]) == alpha[k],
                    'inverse_leading_sequence_reconstruction')

    # Same all-degree leading sequence, degree and constant terms, but a wrong
    # lower coefficient: the full flux condition is not implied by leading data.
    native = [Q(d+3) for d in range(bound)]
    actual = newton_coefficients(response_polynomials(native, bound))
    perturbed = [list(p) for p in actual]
    perturbed[2] = add(perturbed[2], [Q(0), Q(1, 72)])
    for k in range(bound+1):
        require(len(perturbed[k]) == len(actual[k]) and
                perturbed[k][-1] == actual[k][-1] and perturbed[k][0] == actual[k][0],
                'perturbed_target_preserves_degree_leading_and_constant')
    moment = polynomial_sum(((k+1)*comb(3, k+2), perturbed[k]) for k in range(2))
    difference = add(perturbed[1], perturbed[2])
    residual = add(mul([Q(0), Q(1)], moment), scale(-24, difference))
    require(residual == [Q(0), Q(-1, 3)], 'same_leading_data_nonzero_flux_residual')

    # Taylor truncations are not automatically normalized response endpoints.
    for c1, c2 in [(Q(1), Q(1)), (Q(5, 6), Q(1, 6)), (Q(1, 6), Q(1, 72))]:
        b0, b1, b2 = [Q(1)], [Q(0), c1], [Q(0), -c1, c2]
        a1 = c1/(3*c2)
        rhs = mul([Q(0), Q(1)], add(scale(3, b0), scale(2, b1)))
        lhs = scale(6*a1, add(b1, b2))
        require(add(rhs, scale(-1, lhs)) == [Q(0), Q(3)],
                'direct_taylor_truncation_flux_residual')

    # Endpoint positivity/real-negative roots do not alone give this recurrence.
    for a in [Q(1, 2), Q(1), Q(3), Q(7, 2)]:
        for b in [Q(2, 3), Q(2), Q(4)]:
            c1, c2 = (a+b)/(2*a*b), Q(1)/(6*a*b)
            require(c1*c1-6*c2 == (a-b)**2/(4*a*a*b*b),
                    'degree_two_endpoint_discriminant_identity')
    target = [Q(1), Q(5, 6), Q(1, 6)]
    require(value(target, Q(-2)) == value(target, Q(-3)) == 0,
            'degree_two_target_negative_simple_roots')
    require(target[1]**2-6*target[2] == Q(-11, 36),
            'degree_two_target_not_real_stiffness_realizable')

    # Function-level Casimir descent has an exact quadratic fiber factorization.
    for z in [Q(j, 2) for j in range(-8, 9)]:
        for w in [Q(j, 2) for j in range(-8, 9)]:
            cz, cw = 4*z*(z-1), 4*w*(w-1)
            require(cz-cw == 4*(z-w)*(z+w-1), 'casimir_fiber_factorization')
            require((cz == cw) == (z == w or z == 1-w), 'casimir_reflection_fibers')

    report = {
        'status': 'passed', 'arithmetic': 'exact rational coefficients only',
        'total_checks': sum(checks.values()), 'checks': dict(sorted(checks.items())),
        'degree_bound': bound, 'stiffness_profiles': list(profiles),
        'positive_leading_sequences': list(alpha_sequences),
        'counterexamples': {
            'same_leading_sequence': {'perturbation': 'b2 -> b2+mu/72',
                                      'flux_rhs_minus_lhs': '-mu/3'},
            'direct_taylor_truncations': {'V1': '1+c1*mu', 'V2': '1+c1*mu+c2*mu^2',
                                          'flux_rhs_minus_lhs': '3*mu'},
            'degree_two_endpoint': {'polynomial': '1+5*mu/6+mu^2/6',
                                     'roots': [-2, -3], 'c1_squared_minus_6c2': '-11/36'},
        },
        'scope': [
            'Finite rational diagnostics supplement the all-degree polynomial and inverse-ratio Lean proofs.',
            'The positive stiffness/normalized leading sequence bijection does not characterize arbitrary lower coefficients.',
            'Hardy ratio inequalities are explicit conditions, not consequences of completed-readout symmetry.',
            'No arithmetic spectral identification, infinite product, analytic continuation or RH assumption is introduced.',
        ],
    }
    path = ROOT/'verification/deformed-leading-stiffness-diagnostics.json'
    path.write_text(json.dumps(report, indent=2)+'\n')
    print(f"Passed {report['total_checks']} exact checks across {len(checks)} families; wrote {path}")


if __name__ == '__main__':
    run()
