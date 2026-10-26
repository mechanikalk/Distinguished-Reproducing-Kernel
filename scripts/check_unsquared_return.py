#!/usr/bin/env python3
"""Native open-return diagnostics, with exact and numerical checks separated.

No zeta, prime, quotient or prescribed spectral zero enters this calculation.
Analytic derivations are in notes/unsquared-full-return.txt; quadratures are
diagnostics, not proofs of the global Hilbert-space transforms.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations
from pathlib import Path
import cmath
import json
import math


ROOT = Path(__file__).resolve().parents[1]


def mm(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def eye(n):
    return [[F(int(i == j)) for j in range(n)] for i in range(n)]


def det(a):
    return sum((-1)**sum(p[i] > p[j] for i in range(len(a)) for j in range(i+1, len(a)))
               * math.prod(a[i][p[i]] for i in range(len(a)))
               for p in permutations(range(len(a))))


def polynomials(p, g, n):
    out = [1.0]
    for m in range(n):
        lower = math.sqrt(m*(m+p-1))*out[m-1] if m else 0
        out.append((g*out[m]-lower)/math.sqrt((m+1)*(m+p)))
    return out


def coherent_axis(p, w, g):
    z = w.conjugate()
    return cmath.exp((-p/2+1j*g/2)*cmath.log(1+z)
                     + (-p/2-1j*g/2)*cmath.log(1-z))


def run():
    counts, errors = Counter(), {}

    def check(ok, tag):
        if not ok:
            raise AssertionError(tag)
        counts[tag] += 1

    def close(actual, expected, tag, tol=2e-10):
        err = abs(actual-expected)/max(1, abs(expected))
        errors[tag] = max(errors.get(tag, 0), err)
        check(err < tol, tag)

    # General algebra with rational c and c^-1, independent of special functions.
    for c in (F(2), F(-3), F(3, 5)):
        r = [[0, 0, 1, 0], [0, 0, 0, 1], [0, c, 0, 0], [1/c, 0, 0, 0]]
        powers = [eye(4)]
        for _ in range(4):
            powers.append(mm(r, powers[-1]))
        check(powers[4] == eye(4), 'exact_quarter_fourth')
        for z in (F(3, 2), F(-2), F(5, 3)):
            zm = [[z*int(i == j)-r[i][j] for j in range(4)] for i in range(4)]
            num = [[sum(z**(3-k)*powers[k][i][j] for k in range(4))
                    for j in range(4)] for i in range(4)]
            target = [[(z**4-1)*int(i == j) for j in range(4)] for i in range(4)]
            check(mm(zm, num) == target, 'exact_left_resolvent_polynomial')
            check(mm(num, zm) == target, 'exact_right_resolvent_polynomial')
            check(num[2][1] == z*z*c, 'exact_unsquared_open_entry')
            check(num[2][0] == 1, 'exact_unreflected_open_entry')
            check(det(zm) == z**4-1, 'exact_quarter_characteristic')

    # Exact raw polynomial return and its kernel-induced norm, beyond axial states.
    def return_coeffs(coeffs):
        return {(ell, m): (-1)**m*a for (m, ell), a in coeffs.items()}

    for degree in range(1, 9):
        coeffs = {(m, ell): F(2*m-3*ell+1, m+ell+2)
                  for m in range(degree+1) for ell in range(degree+1-m)}
        def norm2(cs):
            return sum(a*a/F(math.factorial(m+ell+2),
                             2*math.factorial(m)*math.factorial(ell))
                       for (m, ell), a in cs.items())
        state = coeffs
        for _ in range(4):
            state = return_coeffs(state)
            check(norm2(state) == norm2(coeffs), 'exact_full_return_norm')
        check(state == coeffs, 'exact_full_return_fourth')
        twice = return_coeffs(return_coeffs(coeffs))
        check(twice == {key:(-1)**sum(key)*a for key,a in coeffs.items()},
              'exact_full_return_square_parity')
    # Full coherent-section formula against its convergent monomial expansion.
    for p in (3, 4, 7):
        for w in (0.2+0.1j, -0.35+0.12j, 0.3-0.25j):
            for g in (-2.3, 0.0, 1.4):
                ps = polynomials(p, g, 60)
                coefficient, series = 1+0j, 1+0j
                for m in range(1,61):
                    coefficient *= 1j*w.conjugate()*math.sqrt((p+m-1)/m)
                    series += coefficient*ps[m]
                close(series, coherent_axis(p,w,g), 'numeric_full_coherent_readout')

    w1, w2 = 0.22+0.13j, -0.28+0.08j
    for k in range(4):
        for g in (-1.7, 0.2, 2.4):
            output, ps = 0j, polynomials(k+3,g,35)
            for ell in range(36):
                c = math.sqrt(math.factorial(k+ell+2)/(2*math.factorial(k)*math.factorial(ell)))
                entry = c*(1j*w1.conjugate())**k*w2.conjugate()**ell
                output += (1j)**(k+ell)*ps[ell]*entry
            expected = math.sqrt((k+1)*(k+2)/2)*(-w1.conjugate())**k*coherent_axis(k+3,w2,g)
            close(output, expected, 'numeric_full_returned_coherent_readout')

    # Cross-channel resolvent evaluated directly on actual kernel sections.
    for s,t,z in ((0.2,0.7,1.4+0.3j), (-0.4,0.6,2-0.1j), (0.9,-0.3,-1.5+0.4j)):
        ms, mt = math.cosh(s)**-3, math.cosh(t)**-3
        target = (math.cosh(t-s)**-3-ms*mt
                  +z*z*(math.cosh(t+s)**-3-ms*mt))/(z**4-1)
        # Actual labels Q^j(tanh(t),0); subtract the single shared vacuum.
        labels = [(math.tanh(t),0),(0,-math.tanh(t)),
                  (-math.tanh(t),0),(0,math.tanh(t))]
        original = sum(z**(3-j)*(ms*mt/(1-math.tanh(s)*w2)**3-ms*mt)
                       for j,(_w1,w2) in enumerate(labels))/(z**4-1)
        close(original, target, 'numeric_open_readout_original_kernel')

    # Exact compact spectral polynomials and every finite coherent readout.
    for ell in range(4):
        d = 3-ell
        def kraw(m,r):
            return sum((-1)**j*math.comb(r,j)*math.comb(d-r,m-j)
                       for j in range(m+1) if j <= r and 0 <= m-j <= d-r)
        for m in range(d+1):
            for n in range(d+1):
                value = sum(F(math.comb(d,r),2**d)*kraw(m,r)*kraw(n,r)
                            for r in range(d+1))
                check(value == (math.comb(d,m) if m == n else 0),
                      'exact_compact_channel_orthogonality')
        for r in range(d+1):
            w = F(2,7)
            series = sum((-w)**m*kraw(m,r) for m in range(d+1))
            check(series == (1+w)**r*(1-w)**(d-r), 'exact_compact_coherent_readout')

    result = {'date':'2026-10-24','status':'passed','counts':dict(counts),
              'total_checks':sum(counts.values()),
              'exact_checks':sum(v for k,v in counts.items() if k.startswith('exact_')),
              'floating_checks':sum(v for k,v in counts.items() if k.startswith('numeric_')),
              'maximum_relative_errors':errors,
              'scope':'Direct kernel return, finite open resolvent, native recurrence/coherent generating formulas, and exact compact counterpart. No chosen Gamma amplitude or arithmetic phase is inserted.'}
    (ROOT/'verification/unsquared-return-diagnostics.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:result[k] for k in ('status','total_checks','exact_checks','floating_checks','maximum_relative_errors')},indent=2))


if __name__ == '__main__':
    run()
