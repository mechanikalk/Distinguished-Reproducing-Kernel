#!/usr/bin/env python3
"""Exact finite diagnostics for stiffness-deformed projector recurrences.

All arithmetic is rational. Matrix identities hold for arbitrary complex
vectors, and Sturm counts cover the stated finite degrees. This script does
not assert that a deformation is selected by the DRK or an arithmetic readout.
"""
from collections import Counter
from fractions import Fraction as Q
from math import comb, factorial, prod
from pathlib import Path
import json
import sys

sys.dont_write_bytecode = True
from check_noncompact_boundary_polynomials import (  # noqa: E402
    add, bivariate_sum, compose, derivative, mul, outer, scale, sign,
    sturm, value, variations,
)

ROOT = Path(__file__).resolve().parents[1]


def zero_matrix(n):
    return [[Q(0) for _ in range(n)] for _ in range(n)]


def matrix_sum(*terms):
    n = len(terms[0][1])
    return [[sum((c*a[i][j] for c, a in terms), Q(0))
             for j in range(n)] for i in range(n)]


def transpose(a):
    return [list(row) for row in zip(*a)]


def add_rank_one(a, c, v):
    for i, x in enumerate(v):
        for j, y in enumerate(v):
            a[i][j] += c*x*y


def positive_ldl_diagonal(a):
    """Exact unpivoted LDL^T certificate of positive definiteness."""
    n = len(a)
    lower, diagonal = zero_matrix(n), []
    for i in range(n):
        lower[i][i] = Q(1)
        pivot = a[i][i]-sum((lower[i][k]**2*diagonal[k] for k in range(i)), Q(0))
        if pivot <= 0:
            return None
        diagonal.append(pivot)
        for j in range(i+1, n):
            lower[j][i] = (a[j][i]-sum(
                (lower[j][k]*lower[i][k]*diagonal[k] for k in range(i)), Q(0)))/pivot
    return diagonal


def response_polynomials(stiffness, degree):
    v = [[Q(1)], [Q(1), Q(1, 2)/stiffness[0]]]
    for d in range(1, degree):
        backward = d*stiffness[d-1]
        forward = (d+2)*stiffness[d]
        v.append(scale(1/forward,
            add(mul([backward+forward, Q(1)], v[d]), scale(-backward, v[d-1]))))
    return v


def newton_coefficients(v):
    result = []
    for k in range(len(v)):
        b = [Q(0)]
        for d in range(k+1):
            b = add(b, scale((-1)**(k-d)*comb(k, d), v[d]))
        result.append(b)
    return result


def polynomial_sum(terms):
    total = [Q(0)]
    for c, p in terms:
        total = add(total, scale(c, p))
    return total


def run():
    checks = Counter()

    def require(condition, name):
        assert condition, name
        checks[name] += 1

    degree_bound = 8
    profiles = {
        'native': lambda d: Q(d+3),
        'affine_rational': lambda d: Q(3, 2)+Q(5, 4)*d,
        'affine_slope_two': lambda d: Q(2+2*d),
        'quadratic': lambda d: Q(2+d+d*d),
        'front_step': lambda d: Q(d+3+(2 if d else 0)),
        'staircase': lambda d: Q(d+2+d//2),
    }
    affine_slopes = {'native': Q(1), 'affine_rational': Q(5, 4), 'affine_slope_two': Q(2)}
    profile_reports = []
    saved = {}
    for name, profile in profiles.items():
        stiffness = [profile(d) for d in range(degree_bound)]
        require(stiffness[0] > 1 and all(stiffness[d+1]-stiffness[d] >= 1
                for d in range(degree_bound-1)), 'finite_stiffness_growth_certificate')
        v = response_polynomials(stiffness, degree_bound)
        b = newton_coefficients(v)
        saved[name] = (stiffness, v, b)
        roots = []

        for d in range(degree_bound+1):
            require(len(v[d]) == d+1 and len(b[d]) == d+1,
                    'response_and_newton_exact_degree')
            require(v[d][-1] == b[d][-1] ==
                    Q(1, factorial(d+1))/prod(stiffness[:d]),
                    'response_and_newton_leading_coefficient')
            require(value(v[d], Q(0)) == 1 and value(b[d], Q(0)) == (1 if d == 0 else 0),
                    'response_and_newton_zero_parameter_normalization')
            recovered = polynomial_sum((comb(d, k), b[k]) for k in range(d+1))
            require(recovered == v[d], 'newton_binomial_inverse_identity')
            if name in affine_slopes:
                h = affine_slopes[name]
                factor = [Q(1)]
                for j in range(d):
                    factor = mul(factor, [-h*j*(j+2), Q(1)])
                factor = scale(Q(1, factorial(d+1))/prod(stiffness[:d]), factor)
                require(b[d] == factor, 'affine_stiffness_newton_product_formula')
            if d:
                chain = sturm(v[d])
                require(len(chain[-1]) == 1, 'endpoint_simple_roots_exact_gcd')
                below = variations([sign(p[-1])*(-1)**(len(p)-1) for p in chain])-\
                        variations([sign(value(p, Q(-1))) for p in chain])
                require(below == d, 'endpoint_roots_below_minus_one_exact_sturm')
                roots.append({'degree': d, 'roots_below_minus_one': below})
                pullback = compose(v[d], [Q(0), Q(-4), Q(4)])
                require(len(sturm(pullback)[-1]) == 1, 'casimir_pullback_simple_roots_exact_gcd')

        a, b1, c = stiffness[:3]
        require(b[1] == [Q(0), 1/(2*a)], 'newton_coefficient_one_formula')
        require(b[2] == scale(1/(6*a*b1), mul([Q(0), Q(1)], [3*a-3*b1, Q(1)])),
                'newton_coefficient_two_corrected_formula')
        require(b[3] == scale(1/(24*a*b1*c), mul([Q(0), Q(1)],
                    [12*(a*b1-2*a*c+b1*c), 3*a+5*b1-8*c, Q(1)])),
                'newton_coefficient_three_formula')
        second_root = 3*(b1-a)
        require(value(b[3], second_root) == second_root*(2*b1-a-c)/(2*a*c),
                'newton_nested_product_necessary_second_difference')

        for n in range(degree_bound):
            size = n+2
            operator = zero_matrix(size)
            energy, shifted, rank, excess, endpoint = (zero_matrix(size) for _ in range(5))
            for d in range(n+1):
                backward = d*stiffness[max(d-1, 0)]
                forward = (d+2)*stiffness[d]
                operator[d][max(d-1, 0)] += (d+1)*backward
                operator[d][d] -= (d+1)*(backward+forward)
                operator[d][d+1] += (d+1)*forward
                delta = [Q(0)]*size
                delta[d], delta[d+1] = Q(-1), Q(1)
                add_rank_one(energy, (d+1)*forward, delta)
                gauge = [Q(0)]*size
                gauge[d], gauge[d+1] = Q(-(d+1)), Q(d+2)
                add_rank_one(shifted, stiffness[d], gauge)
                rank[d][d] = Q(d+1)
                excess[d][d] = stiffness[0]-1 if d == 0 else \
                    (d+1)*(stiffness[d]-stiffness[d-1]-1)
            endpoint[n+1][n+1] = (n+2)*stiffness[n]
            require(energy == matrix_sum((1, rank), (1, excess), (1, shifted), (-1, endpoint)),
                    'deformed_hardy_identity_arbitrary_complex_vectors')
            flux = zero_matrix(size)
            conductance = (n+1)*(n+2)*stiffness[n]
            flux[n+1][n+1], flux[n+1][n] = conductance, -conductance
            require(operator == matrix_sum((-1, energy), (1, flux)),
                    'deformed_green_energy_identity_arbitrary_complex_vectors')
            green = zero_matrix(size)
            green[n][n+1], green[n+1][n] = conductance, -conductance
            require(matrix_sum((1, operator), (-1, transpose(operator))) == green,
                    'deformed_polarized_green_boundary_identity')
            require([sum((operator[i][j] for i in range(size)), Q(0)) for j in range(size)] ==
                    [Q(0)]*n+[-conductance, conductance],
                    'deformed_weighted_operator_telescoping')
            hardy_dirichlet = [row[:n+1] for row in matrix_sum((1, energy), (-1, rank))[:n+1]]
            require(positive_ldl_diagonal(hardy_dirichlet) is not None,
                    'strict_finite_hardy_positive_definite_exact_ldl')

            backward = n*stiffness[max(n-1, 0)]
            forward = (n+2)*stiffness[n]
            acted = polynomial_sum([(backward, v[max(n-1, 0)]),
                                     (-backward-forward, v[n]), (forward, v[n+1])])
            require(acted == mul([Q(0), Q(1)], v[n]), 'canonical_deformed_response_recurrence')
            moment = polynomial_sum((d+1, v[d]) for d in range(n+1))
            require(mul([Q(0), Q(1)], moment) ==
                    scale(conductance, add(v[n+1], scale(-1, v[n]))),
                    'deformed_response_moment_flux_identity')
            pair = bivariate_sum(*[(Q(d+1), outer(v[d], v[d])) for d in range(n+1)])
            mu_pair = {(i+1, j): q for (i, j), q in pair.items()}
            nu_pair = {(i, j+1): q for (i, j), q in pair.items()}
            require(bivariate_sum((1, nu_pair), (-1, mu_pair)) ==
                    bivariate_sum((conductance, outer(v[n], v[n+1])),
                                   (-conductance, outer(v[n+1], v[n]))),
                    'deformed_christoffel_darboux_polynomial_identity')

            # Leading coefficients determine the stiffness. Every remaining
            # coefficient must then satisfy the full flux identity as well.
            reconstructed = b[n][-1]/((n+2)*b[n+1][-1])
            require(reconstructed == stiffness[n], 'stiffness_reconstruction_from_leading_coefficients')
            target_step = polynomial_sum((comb(n, k), b[k+1]) for k in range(n+1))
            target_moment = polynomial_sum(((k+1)*comb(n+2, k+2), b[k]) for k in range(n+1))
            require(mul([Q(0), Q(1)], target_moment) ==
                    scale((n+1)*(n+2)*reconstructed, target_step),
                    'target_newton_full_coefficient_reconstruction_constraint')

        profile_reports.append({'profile': name, 'stiffness_prefix': list(map(str, stiffness)),
                                'finite_endpoint_root_counts': roots})

    native_stiffness, native_v, native_b = saved['native']
    native_direct = [[Q(1)], [Q(1), Q(1, 6)]]
    for d in range(1, degree_bound):
        native_direct.append(scale(Q(1, (d+2)*(d+3)),
            add(mul([Q((2*d+3)*(d+2)), Q(1)], native_direct[d]),
                scale(-d*(d+2), native_direct[d-1]))))
    for d in range(degree_bound+1):
        require(native_v[d] == native_direct[d], 'native_response_reduction')

    require(value(native_b[2], Q(1)) == Q(-1, 36) and
            Q(1)*(1-2*(native_stiffness[0]-1))/(6*native_stiffness[0]*native_stiffness[1]) == Q(-1, 24),
            'attachment_second_newton_coefficient_counterexample')
    _, _, front_b = saved['front_step']
    require(front_b[3] == scale(Q(1, 3024), [Q(0), Q(216), Q(-17), Q(1)]) and
            Q(17)**2-4*216 == -575, 'growing_profile_nonreal_newton_roots_counterexample')

    # Keep all leading coefficients but perturb one lower coefficient. The
    # reconstructed stiffness is unchanged, yet the required flux fails.
    bad_b = [p[:] for p in native_b[:3]]
    bad_b[2] = add(bad_b[2], [Q(0), Q(1, 72)])
    recovered_stiffness = bad_b[1][-1]/(3*bad_b[2][-1])
    bad_step = add(bad_b[1], bad_b[2])
    bad_moment = add(scale(3, bad_b[0]), scale(2, bad_b[1]))
    bad_residual = add(mul([Q(0), Q(1)], bad_moment),
                       scale(-6*recovered_stiffness, bad_step))
    require(recovered_stiffness == 4 and bad_residual == [Q(0), Q(-1, 3)],
            'leading_coefficients_alone_do_not_supply_full_recurrence')

    result = {
        'status': 'passed', 'exact_checks': sum(checks.values()), 'checks': dict(checks),
        'degree_bound': degree_bound, 'casimir_pullback_degree_bound': 2*degree_bound,
        'profiles': profile_reports,
        'newton_formulas': {
            'b1': 'mu/(2*s0)',
            'b2': 'mu*(mu+3*s0-3*s1)/(6*s0*s1)',
            'b3': 'mu*(mu^2+(3*s0+5*s1-8*s2)*mu+12*(s0*s1-2*s0*s2+s1*s2))/(24*s0*s1*s2)',
            'leading_coefficient_bk': '1/((k+1)!*product_{j=0}^{k-1} s_j)',
            'affine_profile_product': 'For s_j=a+h*j: b_k=product_{j=0}^{k-1}(mu-h*j*(j+2))/((k+1)!*product_{j=0}^{k-1}s_j)',
        },
        'reconstruction_constraints': {
            'leading_coefficient': 's_d=ell_d/((d+2)*ell_(d+1)), where ell_k is the leading coefficient of b_k',
            'full_polynomial_flux': 'mu*sum_{k=0}^d (k+1)*binom(d+2,k+2)*b_k(mu)=(d+1)(d+2)*s_d*sum_{k=0}^d binom(d,k)*b_(k+1)(mu)',
            'profile_requirements': 'Reconstructed s_d must be real, s0>1 and s_(d+1)-s_d>=1 for this sufficient Hardy class.',
        },
        'counterexamples': {
            'attachment_b2_at_native_mu1': {'correct': '-1/36', 'attachment': '-1/24'},
            'nonreal_newton_roots_with_positive_stiffness': {
                'profile': 's0=3; s_d=d+5 for d>=1',
                'b3': 'mu*(mu^2-17*mu+216)/3024', 'quadratic_discriminant': '-575',
                'meaning': 'Newton coefficients need not have a nested real linear-factor product. Endpoint roots still obey the finite Hardy bound.'
            },
            'leading_coefficient_only_reconstruction': {
                'perturbation': 'native b2 + mu/72', 'recovered_s1': '4',
                'required_flux_residual': '-mu/3'
            },
        },
        'scope': 'Exact rational diagnostics for six stiffness profiles, endpoint degrees 1..8 and Casimir pullback degrees up to16. Matrix identities certify arbitrary complex vectors at each finite cutoff. Exact LDL certificates verify strict Hardy positivity and Sturm counts place all finite endpoint roots below-1. This does not identify an infinite spectral limit, arithmetic zeros, a deformation derived from the DRK, or a general Newton-product formula beyond the specified affine profiles. All-degree Lean results are audited separately.'
    }
    destination = ROOT/'verification/deformed-projector-hardy-diagnostics.json'
    destination.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': result['status'], 'exact_checks': result['exact_checks'],
                      'checks': result['checks'], 'output': str(destination)}, indent=2))


if __name__ == '__main__':
    run()
