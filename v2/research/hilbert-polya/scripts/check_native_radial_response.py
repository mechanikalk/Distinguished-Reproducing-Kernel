#!/usr/bin/env python3
"""Exact metric, isotropy, and response checks on native scalar symbols.

The radial Casimir and the scalar geometric boost are compared on scalar
functions. The weighted holomorphic-section boost is a different operator.
The formal response coordinate is not identified with a complex-power weight.
"""
from collections import Counter
from fractions import Fraction as Q
from math import comb, prod
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
N = 4
ZERO_EXP = (0,) * N


def clean(p):
    return {m: Q(c) for m, c in p.items() if c}


def constant(c):
    return clean({ZERO_EXP: Q(c)})


def var(j):
    return {tuple(int(i == j) for i in range(N)): Q(1)}


def add(*ps):
    out = {}
    for p in ps:
        for m, c in p.items():
            out[m] = out.get(m, Q(0)) + c
    return clean(out)


def scale(c, p):
    return clean({m: c * a for m, a in p.items()})


def mul(p, q):
    out = {}
    for m, c in p.items():
        for n, d in q.items():
            k = tuple(a + b for a, b in zip(m, n))
            out[k] = out.get(k, Q(0)) + c * d
    return clean(out)


def power(p, n):
    out = constant(1)
    for _ in range(n):
        out = mul(out, p)
    return out


def derivative(p, j):
    out = {}
    for m, c in p.items():
        if m[j]:
            k = list(m)
            k[j] -= 1
            out[tuple(k)] = c * m[j]
    return clean(out)


def field_apply(field, p):
    return add(*(mul(field[j], derivative(p, j)) for j in range(N)))


def scalar_field(eps, v):
    """X_v z = -v - eps*z*<v,z>, for four real unit directions."""
    coordinate = v // 2
    if v % 2 == 0:
        a, b = var(2 * coordinate), var(2 * coordinate + 1)
    else:
        a, b = var(2 * coordinate + 1), scale(-1, var(2 * coordinate))
    out = []
    for j in range(2):
        r, t = var(2*j), var(2*j+1)
        out.append(add(constant(-int(v == 2*j)),
                       scale(-eps, add(mul(r, a), scale(-1, mul(t, b))))))
        out.append(add(constant(-int(v == 2*j+1)),
                       scale(-eps, add(mul(r, b), mul(t, a)))))
    return out


def radial(coefficients, x):
    return add(*(scale(c, power(x, k)) for k, c in enumerate(coefficients)))


def uderivative(a):
    return [Q(k) * a[k] for k in range(1, len(a))]


def band_casimir(a):
    """Coefficients of -[y(1-y)f''+(2-3y)f']."""
    return [Q(n * (n+2)) * a[n] - Q((n+1)*(n+2)) *
            (a[n+1] if n+1 < len(a) else 0) for n in range(len(a))]


def quarter(p):
    """Actual scalar pullback f(z1,z2) -> f(-z2,z1)."""
    return clean({(m[2], m[3], m[0], m[1]): c * (-1)**(m[0]+m[1])
                  for m, c in p.items()})


def rpower(p, n):
    for _ in range(n % 4):
        p = quarter(p)
    return p


def evaluate(p, point):
    return sum(c * prod((v**k for v, k in zip(point, m)), start=Q(1))
        for m, c in p.items())


def run():
    checks = Counter()

    def require(condition, label):
        assert condition, label
        checks[label] += 1

    one = constant(1)
    x = add(*(power(var(j), 2) for j in range(4)))
    angular = add(power(var(0), 2), scale(-1, power(var(1), 2)),
                  power(var(2), 2), scale(-1, power(var(3), 2)))

    for eps in [1, -1]:
        s = add(one, scale(eps, x))
        fields = [scalar_field(eps, v) for v in range(4)]
        for v, field in enumerate(fields):
            require(field_apply(field, x) == scale(-2, mul(var(v), s)),
                    'native_scalar_field_radius')
        diffusions = [power(field_apply(field, x), 2) for field in fields]
        drifts = [field_apply(field, field_apply(field, x)) for field in fields]
        require(scale(Q(1, 4), add(*diffusions)) == mul(x, power(s, 2)),
                'arbitrary_radial_jet_full_u2_second_coefficient')
        require(scale(Q(1, 4), add(*drifts)) == mul(s, add(constant(2), scale(eps, x))),
                'arbitrary_radial_jet_full_u2_first_coefficient')
        require(add(scale(Q(1, 2), add(diffusions[0], diffusions[2])),
                    scale(Q(-1, 4), add(*diffusions))) == mul(angular, power(s, 2)),
                'arbitrary_radial_jet_four_event_second_defect')
        require(add(scale(Q(1, 2), add(drifts[0], drifts[2])),
                    scale(Q(-1, 4), add(*drifts))) == scale(2*eps, mul(angular, s)),
                'arbitrary_radial_jet_four_event_first_defect')
        # Clear the common denominators in y=eps*x/(1+eps*x).
        # These are coefficient identities for arbitrary f' and f'', not samples.
        require(x == scale(eps, mul(scale(eps, x), add(s, scale(-eps, x)))),
                'radial_change_second_derivative')
        require(add(scale(-2, x), scale(eps, add(constant(2), scale(eps, x)))) ==
                scale(eps, add(scale(2, s), scale(-3*eps, x))),
                'radial_change_first_derivative')

        for degree in range(8):
            coefficients = [Q(0)] * degree + [Q(1)]
            f = radial(coefficients, x)
            df = radial(uderivative(coefficients), x)
            ddf = radial(uderivative(uderivative(coefficients)), x)
            delta = mul(s, add(mul(mul(x, s), ddf),
                               mul(add(constant(2), scale(eps, x)), df)))
            squared = [field_apply(field, field_apply(field, f)) for field in fields]
            require(scale(Q(1, 4), add(*squared)) == delta,
                    'full_u2_sum_of_four_real_directions')

            # Four actual events revisit two real axes with opposite signs.
            event_average = scale(Q(1, 2), add(squared[0], squared[2]))
            defect = mul(angular, add(mul(power(s, 2), ddf), scale(2*eps, mul(s, df))))
            require(add(event_average, scale(-1, delta)) == defect,
                    'actual_four_events_vs_full_u2_orbit')

            # Transport every slot's SAME differential expression by actual R.
            residual = add(scale(4, squared[0]), scale(-1, f), scale(eps, delta))
            for j in range(4):
                fj = rpower(f, j)
                xj = lambda p: rpower(field_apply(fields[0], rpower(p, -j)), j)
                lhs = add(scale(4, xj(xj(fj))), scale(-1, fj),
                          scale(eps, rpower(delta, j)))
                require(lhs == rpower(residual, j), 'full_history_square_residual_covariance')
            require(rpower(f, 4) == f, 'actual_scalar_four_return')

    eigenpolys = []
    for degree in range(4):
        lam = Q(degree * (degree+2))
        a = [Q(1)]
        for n in range(degree):
            a.append((Q(n*(n+2)) - lam) * a[-1] / Q((n+1)*(n+2)))
        require(band_casimir(a) == [lam*c for c in a], 'compact_radial_casimir_eigenpolynomial')
        eigenpolys.append(a)
    vacuum_coefficients = [Q(1, 10), Q(2, 5), Q(27, 70), Q(4, 35)]
    require([sum(vacuum_coefficients[j] * (eigenpolys[j][k] if k < len(eigenpolys[j]) else 0)
                 for j in range(4)) for k in range(4)] == [Q(1), Q(-3), Q(3), Q(-1)],
            'actual_compact_vacuum_symbol_band_decomposition')

    # Actual degree-projector symbols, independent of eigenbasis coordinates.
    symbols = [[Q(0)]*j + [Q(comb(3, j)*comb(3-j, k)*(-1)**k)
                              for k in range(4-j)] for j in range(4)]
    matrix = [[6, -6, 0, 0], [-3, 9, -6, 0], [0, -4, 8, -4], [0, 0, -3, 3]]
    for j in range(4):
        require(band_casimir(symbols[j]) ==
                [sum(Q(matrix[i][j])*symbols[i][k] for i in range(4)) for k in range(4)],
                'actual_degree_projection_casimir_matrix')
    require(matrix[1][0] == -3 and matrix[0][0] == 6,
            'casimir_not_diagonal_central_energy_polynomial')

    # Actual radial degree projectors have HS norm squared d+1. The compact
    # Casimir and central-energy polynomial are related by this basis change,
    # while their actions on a fixed degree projector are different.
    eigenvectors = [[Q(1), Q(1), Q(1), Q(1)],
                    [Q(1), Q(1, 2), Q(0), Q(-1, 2)],
                    [Q(1), Q(-1, 3), Q(-5, 9), Q(1, 3)],
                    [Q(1), Q(-3, 2), Q(1), Q(-1, 4)]]
    norms = [Q(10), Q(5, 2), Q(70, 27), Q(35, 4)]
    for n, v in enumerate(eigenvectors):
        require([sum(Q(matrix[i][j])*v[j] for j in range(4)) for i in range(4)] ==
                [Q(n*(n+2))*a for a in v], 'actual_compact_casimir_eigenvector')
        for k, w in enumerate(eigenvectors):
            require(sum(Q(j+1)*v[j]*w[j] for j in range(4)) == (norms[n] if n == k else 0),
                    'actual_compact_casimir_weighted_orthogonality')
    positive_root = [[sum(Q(n+1, 2)*eigenvectors[n][i]*eigenvectors[n][j]*Q(j+1)/norms[n]
                         for n in range(4)) for j in range(4)] for i in range(4)]
    for i in range(4):
        for j in range(4):
            require(4*sum(positive_root[i][k]*positive_root[k][j] for k in range(4)) -
                    int(i == j) == matrix[i][j], 'compact_spectral_root_square_identity')
            require(sum(positive_root[i][k]*eigenvectors[j][k] for k in range(4)) ==
                    Q(j+1, 2)*eigenvectors[j][i], 'compact_response_root_central_shift_intertwining')

    # A native noncompact coherent projector gives a same-carrier square test.
    eps = -1
    f = power(add(one, scale(-1, x)), 3)
    field = scalar_field(eps, 0)
    squared = field_apply(field, field_apply(field, f))
    cf = mul(add(scale(9, x), constant(-6)), f)
    require(squared == mul(add(scale(48, power(var(0), 2)),
                               scale(-6, add(power(var(0), 2), power(var(1), 2))),
                               constant(-6)), f), 'actual_vacuum_projector_scalar_boost_square')
    residual = add(scale(4, squared), scale(-1, f), scale(-1, cf))
    require(evaluate(residual, [Q(0)]*4) == -19,
            'actual_symbol_response_root_not_single_geometric_boost')
    require(evaluate(squared, [Q(1, 2), Q(0), Q(0), Q(0)]) == Q(243, 128),
            'actual_symbol_real_axis_square')
    require(evaluate(squared, [Q(0), Q(1, 2), Q(0), Q(0)]) == Q(-405, 128),
            'actual_symbol_imaginary_axis_square')

    # The noncompact degree-projector symbols use the SAME scalar Casimir.
    # Here x and d are independent formal polynomial variables. Clearing x
    # from the logarithmic-derivative identity verifies all d algebraically.
    ux, ud = var(0), var(1)
    us = add(one, scale(-1, ux))
    normalized_lhs = add(
        mul(mul(ud, add(ud, constant(-1))), power(us, 2)),
        scale(-6, mul(mul(ud, ux), us)), scale(6, power(ux, 2)),
        mul(mul(ud, add(constant(2), scale(-1, ux))), us),
        scale(-3, mul(ux, add(constant(2), scale(-1, ux)))))
    normalized_rhs = add(
        mul(ud, add(ud, one)),
        scale(-1, mul(mul(add(scale(2, ud), constant(3)), add(ud, constant(2))), ux)),
        mul(power(add(ud, constant(3)), 2), power(ux, 2)))
    require(normalized_lhs == normalized_rhs,
            'noncompact_normalized_casimir_general_degree_identity')

    def noncompact_symbol(d):
        return scale(comb(d+2, 2), mul(power(ux, d), power(us, 3))) if d >= 0 else {}

    for d in range(9):
        f = noncompact_symbol(d)
        cf = mul(us, add(mul(mul(ux, us), derivative(derivative(f, 0), 0)),
                         mul(add(constant(2), scale(-1, ux)), derivative(f, 0))))
        recurrence = add(scale((d+1)*(d+2), noncompact_symbol(d-1)),
                         scale(-(2*d+3)*(d+2), f),
                         scale((d+1)*(d+3), noncompact_symbol(d+1)))
        require(cf == recurrence, 'noncompact_degree_projection_recurrence_samples')

    result = {
        'status': 'passed', 'exact_checks': sum(checks.values()), 'checks': dict(checks),
        'compact_radial_polynomials': [[str(c) for c in p] for p in eigenpolys],
        'compact_vacuum_band_coefficients': [str(c) for c in vacuum_coefficients],
        'actual_degree_projection_casimir_matrix': matrix,
        'compact_casimir_eigenvectors_in_degree_projection_basis': [[str(c) for c in v] for v in eigenvectors],
        'compact_casimir_eigenvector_norms_squared': [str(c) for c in norms],
        'compact_positive_response_root': [[str(c) for c in row] for row in positive_root],
        'compact_intertwining_scope': 'The normalized Casimir eigenvectors give a finite unitary identification of sqrt(C+I)/2 with M-I/2. This concerns central degree eigenvalues, not the exponent of M^(-s), and does not identify the spectral root with the geometric boost.',
        'metric_convention': 'Delta denotes g0^(i,jbar) partial_i partial_jbar with gK=3*g0. C=-eps*Delta_g0=-3*eps*Delta_gK. The real Laplacian convention adds factor 4.',
        'same_carrier_identity': 'On radial scalar functions C=-eps/4 times the sum of squares of the four real U(2)-related geometric fields.',
        'noncompact_degree_projection_recurrence': 'C b_d=(d+1)(d+2)b_(d-1)-(2d+3)(d+2)b_d+(d+1)(d+3)b_(d+1), with b_d=binom(d+2,2)x^d(1-x)^3 and b_(-1)=0.',
        'validation_types': 'Arbitrary radial jet identities are checked by their exact first/second derivative coefficient polynomials. Degree-0..7 tests separately check the implemented fields and full-history covariance. The finite 4x4 basis/Gram/root identities are checked in every entry. The noncompact logarithmic-derivative identity is a general polynomial identity in d and x; degree-0..8 recurrence checks are separately identified as finite samples.',
        'scope': 'Exact polynomial identities from the native chart fields, radial kernel metric, actual scalar coherent-projector symbols, and all four transported histories. No identification of a compact complex-power exponent with a boost rate is introduced.'
    }
    (ROOT/'verification/native-radial-response-diagnostics.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    run()
