#!/usr/bin/env python3
"""Native shifted-number readouts, full four-history matching, and pencils.

The finite spaces are invariant subspaces of the actual noncompact Bergman
RKHS, with its normalized monomial basis and calculated quarter return.
This does not assert that monomials are finite State.content presentations.
Exact finite checks, analytic infinite identities, and numerical product
checks are reported separately. No boost or integral transform is used.
"""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import json
import math

from exact_gaussian_helpers import (
    ZERO, ONE, add, neg, mul, div, scale, power, total,
    determinant, identity, matmul, dagger,
)

ROOT = Path(__file__).resolve().parents[1]
I = (F(0), F(1))


def real(q):
    return (F(q), F(0))


def mscale(c, a):
    return [[mul(c, x) for x in row] for row in a]


def madd(*matrices):
    return [[total(a[i][j] for a in matrices) for j in range(len(matrices[0][0]))]
            for i in range(len(matrices[0]))]


def mpow(a, n):
    out = identity(len(a))
    for _ in range(n):
        out = matmul(out, a)
    return out


def trace(a):
    return total(a[j][j] for j in range(len(a)))


def diagonal(values):
    return [[values[i] if i == j else ZERO for j in range(len(values))]
            for i in range(len(values))]


def block_diagonal(a, count):
    n = len(a)
    return [[a[i % n][j % n] if i // n == j // n else ZERO
             for j in range(n * count)] for i in range(n * count)]


def return_matrix(basis):
    index = {p: i for i, p in enumerate(basis)}
    a = [[ZERO for _ in basis] for _ in basis]
    for j, (m, n) in enumerate(basis):
        a[index[n, m]][j] = real((-1)**m)
    return a


def rank(a):
    a = [row[:] for row in a]
    r = 0
    for col in range(len(a[0])):
        pivot = next((j for j in range(r, len(a)) if a[j][col] != ZERO), None)
        if pivot is None:
            continue
        a[pivot], a[r] = a[r], a[pivot]
        for j in range(r+1, len(a)):
            factor = div(a[j][col], a[r][col])
            a[j] = [add(x, neg(mul(factor, y))) for x, y in zip(a[j], a[r])]
        r += 1
        if r == len(a):
            break
    return r


def finite_product_coefficients(n):
    """Coefficients in t=lambda^2 of product(1-t/(r+1/2)^2)."""
    a = [F(1)]
    for r in range(n):
        weight = -1 / F(2*r+1, 2)**2
        b = [F(0)] * (len(a)+1)
        for j, v in enumerate(a):
            b[j] += v
            b[j+1] += weight*v
        a = b
    return a


def log_coefficients(a, count):
    """Formal quotient p'/p, followed by coefficientwise integration."""
    q = []
    for n in range(count):
        derivative = (n+1)*a[n+1] if n+1 < len(a) else F(0)
        q.append(derivative-sum(a[j]*q[n-j] for j in range(1, min(n, len(a)-1)+1)))
    return [q[n]/(n+1) for n in range(count)]


def run():
    checks = Counter()

    def require(condition, label):
        assert condition, label
        checks[label] += 1

    degree_rows = []
    for d in range(10):
        basis = [(m, d-m) for m in range(d+1)]
        r = return_matrix(basis)
        rpowers = [mpow(r, j) for j in range(4)]
        traces = [trace(a) for a in rpowers]
        expected_odd = (-1)**(d//2) if d % 2 == 0 else 0
        expected = [d+1, expected_odd, (-1)**d*(d+1), expected_odd]
        require(traces == [real(x) for x in expected], 'all_four_whole_degree_trace_coefficients')
        require(matmul(dagger(r), r) == identity(d+1), 'actual_degree_return_unitary')
        require(mpow(r, 4) == identity(d+1), 'actual_degree_four_return')
        require(mpow(r, 2) == mscale(real((-1)**d), identity(d+1)), 'actual_degree_half_return')

        # dim+1 distinct exact values determine equality of degree<=dim polynomials.
        for sample in range(d+2):
            z = real(F(sample, d+2))
            lhs = determinant(madd(identity(d+1), mscale(neg(z), r)))
            if d % 2:
                rhs = power(add(ONE, power(z, 2)), (d+1)//2)
            else:
                epsilon = (-1)**(d//2)
                rhs = mul(power(add(ONE, neg(z)), (d+1+epsilon)//2),
                          power(add(ONE, z), (d+1-epsilon)//2))
            require(lhs == rhs, 'whole_degree_return_characteristic_interpolation')

        sector_ranks = []
        for k in range(4):
            p = mscale(real(F(1, 4)), madd(*[mscale(power(I, k*j), rpowers[j]) for j in range(4)]))
            require(matmul(p, p) == p and dagger(p) == p, 'actual_return_sector_projection')
            sector_ranks.append(rank(p))
        degree_rows.append({'degree': d, 'dimension': d+1, 'shifted_energy': str(F(d+1, 2)),
                            'return_trace_coefficients': expected, 'sector_ranks': sector_ranks})

    # All vectors below belong to the actual Bergman kernel RKHS.
    basis = [(0, 0)] + [(m, 3-m) for m in range(4)]
    n = len(basis)
    r = return_matrix(basis)
    l = diagonal([real(F(m+h+1, 2)) for m, h in basis])
    require(matmul(r, l) == matmul(l, r), 'actual_shifted_number_return_commutes')
    # At s*=1+i*pi/(2log2), these are exactly (1/2)^(-s*) and 2^(-s*).
    weight = diagonal([scale(2, I)] + [scale(F(-1, 2), I)]*4)
    require(trace(weight) == ZERO, 'actual_five_mode_power_trace_cancellation')
    require(determinant(weight) == scale(F(1, 8), I), 'cancelled_trace_has_nonsingular_power_operator')
    require(rank(weight) == n, 'cancelled_trace_preserves_power_operator_rank')

    rpowers = [mpow(r, j) for j in range(4)]
    v = [[scale(F(1, 2), rpowers[i//n][i % n][j]) for j in range(n)] for i in range(4*n)]
    c = [[r[i % n][j % n] if i//n == (j//n+1) % 4 else ZERO
          for j in range(4*n)] for i in range(4*n)]
    p = mscale(real(F(1, 4)), madd(*[mpow(c, j) for j in range(4)]))
    require(matmul(dagger(v), v) == identity(n), 'full_history_actual_positive_gram')
    require(matmul(v, dagger(v)) == p, 'full_four_matching_projector_identification')
    require(matmul(c, v) == v, 'all_four_content_matching_links')
    require(rank(p) == n and rank(madd(identity(4*n), mscale(real(-1), c))) == 3*n,
            'matching_rank_unchanged_at_trace_zero')
    for name, a in [('return', r), ('shifted_number', l), ('power_readout', weight)]:
        ah = block_diagonal(a, 4)
        require(matmul(ah, v) == matmul(v, a), 'full_history_same_operator_intertwining')
        require(matmul(matmul(dagger(v), ah), v) == a, 'full_history_compressed_operator')
        require(trace(matmul(p, ah)) == trace(a), 'full_history_projected_trace_identity')
    require(trace(matmul(p, block_diagonal(weight, 4))) == ZERO,
            'full_joint_matching_and_positive_gram_with_zero_readout')
    require([trace(matmul(rp, weight)) for rp in rpowers] ==
            [ZERO, scale(2, I), scale(4, I), scale(2, I)], 'all_four_internal_readouts_at_cancellation')

    # Check both relevant native pencils as polynomials by exact interpolation.
    for sample in range(n+1):
        lam = real(F(sample, n+2))
        characteristic = determinant(madd(l, mscale(neg(lam), identity(n))))
        rhs = mul(add(real(F(1, 2)), neg(lam)), power(add(real(2), neg(lam)), 4))
        require(characteristic == rhs, 'actual_shifted_number_spectral_pencil_interpolation')
        z = lam
        require(determinant(madd(identity(n), mscale(neg(z), r))) ==
                mul(add(ONE, neg(z)), power(add(ONE, power(z, 2)), 2)),
                'actual_five_mode_return_characteristic_interpolation')
    for sample in range(4*n+1):
        z = real(F(sample, 4*n+2))
        require(determinant(madd(identity(4*n), mscale(neg(z), c))) ==
                power(add(ONE, neg(power(z, 4))), n),
                'full_four_history_characteristic_interpolation')

    # D=span{e_(r,r)} has shifted energies r+1/2. Finite spectral determinants
    # show exactly how its positive even trace readouts enter the log coefficients.
    for count in range(1, 10):
        polynomial = finite_product_coefficients(count)
        log = log_coefficients(polynomial, 6)
        for k in range(1, 7):
            zeta_finite = sum(F(2*r+1, 2)**(-2*k) for r in range(count))
            require(log[k-1] == -zeta_finite/k, 'native_trace_log_characteristic_coefficients')
        for lam in [F(0), F(1, 4), F(1, 2), F(3, 2)]:
            direct = math.prod(1-lam**2/F(2*r+1, 2)**2 for r in range(count))
            require(sum(a*lam**(2*k) for k, a in enumerate(polynomial)) == direct,
                    'native_finite_paired_spectral_determinant')

    numeric = []
    for count in [64, 256]:
        for rational_lambda in [F(1, 10), F(1, 4), F(1, 3), F(2, 5)]:
            lam = float(rational_lambda)
            log_finite = math.fsum(math.log1p(-lam*lam/(r+0.5)**2) for r in range(count))
            difference = log_finite-math.log(math.cos(math.pi*lam))
            exact_bound = rational_lambda**2 / ((1-rational_lambda**2/F(2*count+1, 2)**2)*F(2*count-1, 2))
            bound = float(exact_bound)
            assert -1e-14 <= difference <= bound+1e-14
            relative_error = math.expm1(difference)
            relative_bound = math.expm1(bound)
            assert -1e-14 <= relative_error <= relative_bound+1e-14
            numeric.append({'terms': count, 'lambda': str(rational_lambda), 'log_product_tail': difference,
                            'exact_log_tail_bound': str(exact_bound),
                            'derived_log_tail_upper_bound': bound,
                            'relative_product_error': relative_error,
                            'derived_relative_tail_upper_bound': relative_bound})

    result = {
        'status': 'passed', 'exact_checks': sum(checks.values()), 'checks': dict(checks),
        'degree_rows': degree_rows,
        'five_mode_example': {
            'actual_monomial_labels': basis,
            'trace_zero_exponent': 's*=1+i*pi/(2log2)',
            'power_trace': '2^s+4*2^(-s)',
            'power_operator_determinant_at_s_star': 'i/8',
            'return_characteristic': '(1-z)*(1+z^2)^2',
            'spectral_pencil': '(1/2-lambda)*(2-lambda)^4',
            'full_history_characteristic': '(1-z^4)^5',
            'full_history_matching_dimension': n,
            'scope': 'Exact actual RKHS finite-mode example of trace cancellation with unchanged full matching, Gram, and spectral pencils. It is not a statement about an individual Riemann-zeta zero.'
        },
        'infinite_identities_from_native_degree_sums': {
            'diagonal_trace_Re_s_gt_1': 'Z_D(s)=Tr_D(L^(-s))=(2^s-1)*zeta(s)',
            'diagonal_signed_trace_Re_s_gt_1': 'Tr_D(R L^(-s))=2^s*beta(s)',
            'whole_carrier_four_traces_Re_s_gt_2': '2^s*[zeta(s-1),beta(s),eta(s-1),beta(s)]',
            'diagonal_relative_determinant': 'Delta_D(lambda)=det(I-lambda^2 L_D^(-2))=product_(r>=0)(1-lambda^2/(r+1/2)^2)=cos(pi*lambda)',
            'log_determinant_inside_half_unit_disc': 'log Delta_D(lambda)=-sum_(k>=1)lambda^(2k)*Z_D(2k)/k, |lambda|<1/2',
            'scope': 'These infinite identities follow analytically from the displayed native spectra and absolute convergence; finite diagnostics do not constitute their Lean proof. The determinant variable lambda and the trace exponent s remain distinct.'
        },
        'numeric_product_checks': numeric,
        'tail_bound': 'For real |lambda|<1/2 and N>=1: 0<=log Delta_N-log cos(pi lambda)<=B=lambda^2/[(1-lambda^2/(N+1/2)^2)*(N-1/2)], hence 0<=Delta_N/cos(pi lambda)-1<=exp(B)-1.',
        'validation_scope': 'Degree-sector polynomial identities are exactly checked at more distinct rational points than their degree, for displayed degrees 0..9. The actual five-mode full-history identities are exact Gaussian-rational matrix calculations. Infinite formulas and the product tail bound are separately stated analytic derivations. Eight product comparisons use ordinary floating arithmetic, with their derived log-tail bounds calculated exactly as rational numbers; they are numerical diagnostics, not interval-certified proofs of the cosine identity.'
    }
    (ROOT/'verification/shifted-number-matching-diagnostics.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': result['status'], 'exact_checks': result['exact_checks'],
                      'checks': result['checks'], 'numerical_product_checks': len(numeric)}, indent=2))


if __name__ == '__main__':
    run()
