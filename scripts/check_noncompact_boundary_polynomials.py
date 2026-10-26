#!/usr/bin/env python3
"""Exact finite diagnostics for the native noncompact boundary polynomials.

Uses rational polynomial arithmetic only. All-degree statements are proved in
Lean or derived separately in the note; finite samples do not identify zeta.
"""
from collections import Counter
from fractions import Fraction as Q
from math import comb, factorial
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]


def clean(p):
    p = list(map(Q, p))
    while len(p) > 1 and not p[-1]:
        p.pop()
    return p or [Q(0)]


def add(p, q):
    return clean([(p[i] if i < len(p) else 0) +
                  (q[i] if i < len(q) else 0) for i in range(max(len(p), len(q)))])


def scale(c, p):
    return clean([c*a for a in p])


def mul(p, q):
    r = [Q(0)]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i+j] += a*b
    return clean(r)


def derivative(p):
    return clean([i*p[i] for i in range(1, len(p))])


def compose(p, q):
    result = [Q(0)]
    for a in reversed(p):
        result = add(mul(result, q), [a])
    return result


def outer(p, q):
    """Coefficients in the independent parameters mu and nu."""
    return {(i, j): a*b for i, a in enumerate(p) for j, b in enumerate(q) if a*b}


def bivariate_sum(*terms):
    result = {}
    for c, p in terms:
        for ij, a in p.items():
            result[ij] = result.get(ij, Q(0)) + c*a
    return {ij: a for ij, a in result.items() if a}


def bivariate_mul(p, q):
    """Exact multiplication in Q[x,y], used for conjugate-parameter checks."""
    result = {}
    for (i, j), a in p.items():
        for (k, ell), b in q.items():
            ij = (i+k, j+ell)
            result[ij] = result.get(ij, Q(0)) + a*b
    return {ij: a for ij, a in result.items() if a}


def at_complex_parameter(p):
    """Return real/imaginary Q[x,y] coefficients of p(x+i*y), without floats."""
    real, imaginary = {}, {}
    for n, a in enumerate(p):
        for k in range(n+1):
            target = real if k % 2 == 0 else imaginary
            key = (n-k, k)
            target[key] = target.get(key, Q(0)) + a*comb(n, k)*(-1)**(k//2)
    return ({ij: a for ij, a in real.items() if a},
            {ij: a for ij, a in imaginary.items() if a})


def remainder(p, q):
    p = clean(p)
    while p != [0] and len(p) >= len(q):
        c, k = p[-1]/q[-1], len(p)-len(q)
        p = add(p, [Q(0)]*k + scale(-c, q))
    return p


def value(p, x):
    r = Q(0)
    for a in reversed(p):
        r = r*x+a
    return r


def variations(signs):
    signs = [x for x in signs if x]
    return sum(x != y for x, y in zip(signs, signs[1:]))


def sign(x):
    return (x > 0)-(x < 0)


def sturm(p):
    chain = [p, derivative(p)]
    while chain[-1] != [0]:
        r = scale(-1, remainder(chain[-2], chain[-1]))
        if r == [0]:
            break
        # Positive rescaling preserves Sturm signs and limits coefficient growth.
        chain.append(scale(1/abs(r[-1]), r))
    return chain


def run():
    checks = Counter()

    def require(condition, name):
        assert condition, name
        checks[name] += 1

    bound = 12
    compact = [[Q(1)]]
    response = [[Q(1)], [Q(1), Q(1, 6)]]
    monic = [[Q(1)], [Q(6), Q(1)]]
    for n in range(bound):
        compact.append(scale(Q(1, (n+1)*(n+2)),
                             mul([Q(n*(n+2)), Q(-1)], compact[-1])))
    for n in range(1, bound):
        r = add(mul([Q((2*n+3)*(n+2)), Q(1)], response[n]),
                scale(-n*(n+2), response[n-1]))
        response.append(scale(Q(1, (n+2)*(n+3)), r))
        monic.append(add(mul([Q((2*n+3)*(n+2)), Q(1)], monic[n]),
                         scale(-n*(n+1)*(n+2)**2, monic[n-1])))

    products = [[Q(1)]]
    for k in range(bound):
        products.append(mul(products[-1], [Q(1), Q(-1, (k+1)*(k+3))]))
    moments = []
    for k in range(bound+1):
        m = [Q(0)]
        for j in range(k+1):
            m = add(m, scale(Q(1, j+2), compact[j]))
        moments.append(m)

    root_regions = []
    symbol = []
    for d in range(bound+1):
        transformed = [Q(0)]
        for n in range(d+1):
            transformed = add(transformed, scale((-1)**n*comb(d+2, n+2), compact[n]))
        require(scale(Q(1, comb(d+2, 2)), transformed) == response[d],
                'finite_cayley_coefficient_identity')
        normalized = [Q(0)]
        for j in range(min(3, d)+1):
            normalized = add(normalized, scale((-1)**j*comb(3, j)*comb(d-j+2, 2),
                                                response[d-j]))
        symbol.append(normalized)
        cayley = [Q(1)] if d == 0 else [Q(0)]
        for k in range(1, d+1):
            cayley = add(cayley, scale((-1)**k*comb(d-1, k-1), compact[k]))
        require(normalized == cayley, 'normalized_symbol_taylor_bridge')
        if d:
            recovered = [Q(0)]
            for k in range(d):
                recovered = add(recovered, scale((-1)**(d-1-k)*comb(d-1, k), symbol[k+1]))
            require(recovered == scale((-1)**d, compact[d]),
                    'normalized_symbol_taylor_inverse')
        require(scale(Q(factorial(d+1)*factorial(d+2), 2), response[d]) == monic[d],
                'monic_jacobi_continuant')
        require(value(response[d], Q(0)) == 1, 'zero_casimir_constant_response')
        require(len(response[d]) == d+1, 'boundary_polynomial_degree')
        casimir_pullback = compose(response[d], [0, -4, 4])
        require(derivative(casimir_pullback) ==
                mul([-4, 8], compose(derivative(response[d]), [0, -4, 4])),
                'casimir_pullback_chain_rule')
        inverse = [Q(0)]
        for k in range(d+1):
            inverse = add(inverse, scale((-1)**(d-k)*comb(d, k), response[k]))
        require(inverse == scale(Q((-1)**d, comb(d+2, 2)), compact[d]),
                'inverse_binomial_transform')
        h = sum((Q(1, j+1) for j in range(d+1)), Q(0))
        require(value(response[d], Q(-1)) == 2*h/(d+1)-Q(2, d+2),
                'threshold_harmonic_response')
        require(scale(factorial(d)*factorial(d+1), compact[d]) ==
                scale((-1)**d*Q(factorial(d+1)*factorial(d+2), 2), inverse),
                'scaled_coefficient_factorial_normalization')
        if d:
            product_sum, moment_sum = [Q(1)], [Q(1)]
            for k in range(d):
                weight = Q((-1)**k*comb(d, k+1), (k+1)*(k+2)*(k+3))
                product_sum = add(product_sum, scale(weight, mul([0, 1], products[k])))
                moment_sum = add(moment_sum, scale(2*weight, mul([0, 1], moments[k])))
            require(product_sum == response[d], 'binomial_product_expansion')
            require(moment_sum == response[d], 'binomial_moment_expansion')
        if d:
            chain = sturm(monic[d])
            require(len(chain[-1]) == 1, 'simple_roots_exact_gcd')
            pullback_chain = sturm(casimir_pullback)
            require(len(pullback_chain[-1]) == 1, 'simple_casimir_pullback_roots_exact_gcd')
            below = variations([sign(p[-1])*(-1)**(len(p)-1) for p in chain]) - \
                    variations([sign(value(p, Q(-1))) for p in chain])
            require(below == d, 'all_roots_strictly_below_minus_one_sturm')
            root_regions.append({'degree': d, 'roots_below_minus_one': below})
        if d < bound:
            derivative_recurrence = add(
                add(scale(d*(d+2), derivative(response[max(d-1, 0)])),
                    scale(-(2*d+3)*(d+2), derivative(response[d]))),
                scale((d+2)*(d+3), derivative(response[d+1])))
            require(derivative_recurrence ==
                    add(mul([0, 1], derivative(response[d])), response[d]),
                    'inhomogeneous_response_derivative_recurrence')
            moment = [Q(0)]
            for n in range(d+1):
                moment = add(moment, scale(n+1, response[n]))
            require(mul([0, 1], moment) == scale((d+1)*(d+2)*(d+3),
                    add(response[d+1], scale(-1, response[d]))), 'linear_moment_boundary_identity')
            pair = bivariate_sum(*[(Q(k+1), outer(response[k], response[k]))
                                    for k in range(d+1)])
            nu_pair = {(i, j+1): a for (i, j), a in pair.items()}
            mu_pair = {(i+1, j): a for (i, j), a in pair.items()}
            boundary = (d+1)*(d+2)*(d+3)
            require(bivariate_sum((1, nu_pair), (-1, mu_pair)) ==
                    bivariate_sum((boundary, outer(response[d], response[d+1])),
                                   (-boundary, outer(response[d+1], response[d]))),
                    'christoffel_darboux_bivariate_identity')
            # The sign here is mu-conj(mu), not conj(mu)-mu. Keeping two
            # independent variables certifies the stronger polarized identity.
            require(bivariate_sum((1, mu_pair), (-1, nu_pair)) ==
                    bivariate_sum((1, outer(mul([0, 1], moment), response[d+1])),
                                   (-1, outer(response[d+1], mul([0, 1], moment)))),
                    'corrected_conjugate_endpoint_moment_identity')
            # Independently substitute mu=x+i*y to certify the imaginary-part
            # sign. Every coefficient in this comparison is a rational number.
            norm_xy = {}
            for k in range(d+1):
                real, imaginary = at_complex_parameter(response[k])
                norm_xy = bivariate_sum((1, norm_xy),
                    (k+1, bivariate_mul(real, real)),
                    (k+1, bivariate_mul(imaginary, imaginary)))
            end_real, end_imaginary = at_complex_parameter(response[d+1])
            moment_real, moment_imaginary = at_complex_parameter(mul([0, 1], moment))
            numerator_imaginary = bivariate_sum(
                (1, bivariate_mul(end_real, moment_imaginary)),
                (-1, bivariate_mul(end_imaginary, moment_real)))
            require(numerator_imaginary == {(i, j+1): a for (i, j), a in norm_xy.items()},
                    'herglotz_numerator_independent_real_imaginary_parameters')
            # Clear the common denominator mu*v_(d+1)(mu) in the forced
            # Green pairing. This retains its nonzero endpoint term for nu.
            forced_numerator_pair = bivariate_sum(*[
                (k+1, outer(add(response[d+1], scale(-1, response[k])), response[k]))
                for k in range(d+1)])
            mu_forced_pair = {(i+1, j): a for (i, j), a in forced_numerator_pair.items()}
            nu_forced_pair = {(i, j+1): a for (i, j), a in forced_numerator_pair.items()}
            forced_green_lhs = bivariate_sum((1, mu_forced_pair), (-1, nu_forced_pair),
                (-1, outer(mul([0, 1], response[d+1]), moment)))
            forced_green_rhs = bivariate_sum((-boundary,
                outer(add(response[d+1], scale(-1, response[d])), response[d+1])))
            require(forced_green_lhs == forced_green_rhs,
                    'forced_response_green_pairing_cleared_denominators')
            norm = [Q(0)]
            for k in range(d+1):
                norm = add(norm, scale(k+1, mul(response[k], response[k])))
            wronskian = scale(boundary,
                add(mul(response[d], derivative(response[d+1])),
                    scale(-1, mul(derivative(response[d]), response[d+1]))))
            require(wronskian == norm, 'confluent_christoffel_darboux_identity')
            interior = add(scale(-1, mul([0, 1], mul(moment, derivative(response[d+1])))),
                           scale(-1, norm))
            retained_boundary = scale(boundary, mul(response[d+1],
                add(derivative(response[d]), scale(-1, derivative(response[d+1])))))
            require(interior == retained_boundary, 'moment_slope_energy_with_boundary_residual')
            require(remainder(interior, response[d+1]) == [0],
                    'moment_slope_energy_at_endpoint_roots')
            require(value(moment, Q(0))/value(response[d+1], Q(0)) == comb(d+2, 2),
                    'moment_quotient_zero_parameter')
            lead_numerator = moment[-1]
            lead_denominator = response[d+1][-1]
            require(lead_numerator/lead_denominator == boundary,
                    'moment_quotient_total_residue_coefficient')
            sublead_numerator = moment[-2] if d else Q(0)
            sublead_denominator = response[d+1][-2]
            second = sublead_numerator/lead_denominator - \
                     lead_numerator*sublead_denominator/lead_denominator**2
            require(second == -boundary*(d+2)*(d+3),
                    'moment_quotient_next_resolvent_coefficient')

    # Removing the explicit division by mu is a polynomial calculation.
    # t_m=M_m/p_m and S_(N,d)=sum_{m=d}^N t_m have only fixed integer
    # denominators. The regular forced response is S_(N,d)/v_(N+1).
    response_moments, response_steps = [], []
    running_moment = [Q(0)]
    for m in range(bound):
        running_moment = add(running_moment, scale(m+1, response[m]))
        response_moments.append(running_moment)
        step = scale(Q(1, (m+1)*(m+2)*(m+3)), running_moment)
        response_steps.append(step)
        require(add(response[m+1], scale(-1, response[m])) == mul([0, 1], step),
                'mu_free_step_difference_polynomial_identity')
        require(value(step, Q(0)) == Q(1, 2*(m+3)),
                'mu_free_step_zero_parameter_harmonic_value')
    require(scale(6, response_steps[0]) == [Q(1)], 'mu_free_step_base_equation')
    for d in range(bound-1):
        require(add(scale((d+3)*(d+4), response_steps[d+1]),
                    scale(-(d+1)*(d+3), response_steps[d])) == response[d+1],
                'mu_free_step_corrected_successor_equation')
    # The attachment's first coefficient (d+2)(d+3) is wrong: at d=mu=0
    # it gives 1/4 instead of v_1(0)=1. Record the exact regression witness.
    wrong_step_lhs = 6*value(response_steps[1], Q(0))-3*value(response_steps[0], Q(0))
    require(wrong_step_lhs == Q(1, 4) and value(response[1], Q(0)) == 1,
            'attachment_step_recurrence_exact_counterexample')

    for n in range(bound):
        endpoint = response[n+1]
        tails = [[Q(0)] for _ in range(n+2)]
        for d in range(n, -1, -1):
            tails[d] = add(response_steps[d], tails[d+1])
        require(tails[n+1] == [Q(0)], 'regular_forced_response_endpoint')
        for d in range(n+2):
            # Clearing mu*v_(N+1) checks equality with the original forced
            # response on 0..N+1 wherever both denominators are nonzero.
            # The polynomial identity itself also holds at mu=0.
            require(mul([0, 1], tails[d]) == add(endpoint, scale(-1, response[d])),
                    'regular_forced_response_telescoping_and_agreement')
            harmonic_tail = sum((Q(1, 2*(m+3)) for m in range(d, n+1)), Q(0))
            require(value(tails[d], Q(0))/value(endpoint, Q(0)) == harmonic_tail,
                    'regular_forced_response_zero_parameter_harmonic_formula')
        weighted_tail = [Q(0)]
        for d in range(n+1):
            # Clear only v_(N+1), never mu, so this certifies the forced
            # recurrence at every complex parameter off the endpoint poles.
            coefficient = add(add(scale(d*(d+2), tails[max(d-1, 0)]),
                                  scale(-(2*d+3)*(d+2), tails[d])),
                              scale((d+2)*(d+3), tails[d+1]))
            require(add(mul([0, 1], tails[d]), scale(-1, coefficient)) == endpoint,
                    'regular_forced_response_all_parameter_recurrence')
            weighted_tail = add(weighted_tail, scale(d+1, tails[d]))
        require(response_moments[n] ==
                add(scale(comb(n+2, 2), endpoint), scale(-1, mul([0, 1], weighted_tail))),
                'regular_forced_response_all_parameter_moment_pairing')

    for m in range(bound+1):
        mu = Q(m*(m+2))
        for d in range(bound+1):
            terminated = sum((Q(comb(d, k)*(-1)**k, comb(k+2, 2))*value(compact[k], mu)
                              for k in range(min(d, m)+1)), Q(0))
            require(value(response[d], mu) == terminated, 'compact_mode_termination')
        top = Q((-1)**m, comb(m+2, 2))*value(compact[m], mu)
        require(top == Q(2*factorial(2*m+1), factorial(m+1)**2*(m+1)*(m+2)) and top > 0,
                'compact_top_binomial_coefficient')
    result = {
        'status': 'passed', 'exact_checks': sum(checks.values()), 'checks': dict(checks),
        'first_monic_polynomials_coefficients_ascending':
            [[str(c) for c in p] for p in monic[:5]],
        'finite_root_counts': root_regions,
        'cayley_transform': 'v_d(mu)=sum_{n=0}^d (-1)^n binom(d+2,n+2) a_n(mu) / binom(d+2,2)',
        'regularized_forced_response': {
            'step_quotient': 't_m(mu)=sum_{k=0}^m (k+1)v_k(mu)/((m+1)(m+2)(m+3))',
            'corrected_successor_equation': '(d+3)(d+4)t_(d+1)-(d+1)(d+3)t_d=v_(d+1)',
            'attachment_successor_counterexample_d0_mu0': {'lhs': str(wrong_step_lhs), 'rhs': '1'},
            'response': 'u_(N,d)(mu)=sum_{m=d}^N t_m(mu)/v_(N+1)(mu), 0<=d<=N+1',
            'scope': 'The mu=0 singularity is removed. Forced recurrence and pairing still require v_(N+1)(mu)!=0; agreement with the original response additionally requires mu!=0. Polynomial diagnostics clear only the stated denominators.'
        },
        'scope': 'Exact rational-polynomial diagnostics through response degree 12 (Casimir pullback degree 24): coefficient and moment/product expansions, normalized-symbol Taylor transform and inverse, compact termination/top coefficient, bivariate and confluent Christoffel-Darboux identities, corrected conjugate Green identity, Herglotz numerator identity in independent real and imaginary parameters, forced Green pairing with denominators cleared, derivative recurrence, Casimir chain rule and square-freeness, moment-slope boundary identity, moment-quotient normalization and first two infinity coefficients, Sturm root counts, threshold harmonic formula, mu-free step quotients and corrected recurrence, regular forced-response endpoint/telescoping/away-zero agreement, zero-parameter harmonic values, all-parameter forced recurrence and moment pairing. No identification with an arithmetic readout. All-degree Lean identities are audited separately.'
    }
    (ROOT/'verification/noncompact-boundary-polynomials-diagnostics.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    run()
