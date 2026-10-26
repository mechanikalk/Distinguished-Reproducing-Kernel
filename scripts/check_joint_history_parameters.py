#!/usr/bin/env python3
"""Exact full-history trace and four-return-sector algebra diagnostics.

No arithmetic spectral parameters enter.
Finite matrix tests verify history transport algebra, not a truncation of
the infinite boost's spectral or self-adjoint domain.
"""
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
import json

from check_matched_history_readout import eye, mm, transpose, trace
ROOT = Path(__file__).resolve().parents[1]


def run():
    counts = Counter()

    def check(condition, tag):
        assert condition, tag
        counts[tag] += 1

    for cutoff in range(4):
        labels = [(m, d-m) for d in range(cutoff+1) for m in range(d+1)]
        index = {x: j for j, x in enumerate(labels)}
        n = len(labels)
        r = [[Q(0) for _ in labels] for _ in labels]
        for j, (m, ell) in enumerate(labels):
            r[index[ell, m]][j] = Q((-1)**m)
        rp = [eye(n)]
        for _ in range(4):
            rp.append(mm(rp[-1], r))
        v = [[x/2 for x in row] for a in rp[:4] for row in a]
        vt = transpose(v)
        p = mm(v, vt)
        c = [[r[i % n][j % n] if i//n == (j//n+1) % 4 else Q(0)
              for j in range(4*n)] for i in range(4*n)]

        def lift(a):
            blocks = [mm(mm(rp[j], a), rp[(-j) % 4]) for j in range(4)]
            return [[blocks[i//n][i % n][j % n] if i//n == j//n else Q(0)
                     for j in range(4*n)] for i in range(4*n)]

        # Noncommuting probes are essential: no [R,A]=0 premise is used.
        a = [[Q((i+1)*(j+2), i+j+1) for j in range(n)] for i in range(n)]
        b = [[Q((-1)**(i+j)*(2*i+j+1), i+j+2) for j in range(n)]
             for i in range(n)]
        check(mm(c, lift(a)) == mm(lift(a), c), 'history_advance_commutation')
        check(mm(lift(a), lift(b)) == lift(mm(a, b)), 'history_product_transport')
        check(mm(lift(a), v) == mm(v, a), 'history_intertwining')
        for q in (Q(1, 4), Q(1, 2), Q(3, 4)):
            heat = [[q**(sum(labels[i])+2) if i == j else Q(0)
                     for j in range(n)] for i in range(n)]
            for j in range(4):
                native = mm(mm(rp[j], heat), a)
                product = mm(mm(lift(rp[j]), lift(heat)), lift(a))
                check(product == lift(native), 'all_four_joint_products')
                check(trace(mm(p, product)) == trace(native), 'matched_joint_trace')

    # Critical-cubic reparametrization, exactly at cosh(u)=3.
    for x in (Q(1, 10), Q(1, 3), Q(1), Q(3, 2)):
        k = 1+x
        delta = x**3/(2+3*x)
        q = 1-delta
        check(k**3-3*k*k+3*q*k-q == 0, 'critical_cubic_root')
        check(q == (2-x)*(1+x)**2/(2+3*x), 'critical_q_factorization')
        delta_prime = 6*x*x*(1+x)/(2+3*x)**2
        trace_value = q/(k*(3*k*k-6*k+3*q))
        check(trace_value*delta_prime/q == 1/((1+x)*(2+3*x)),
              'critical_trace_change_of_variable')

    result = {
        'date': '2026-10-25', 'status': 'passed',
        'arithmetic': 'exact rational and Gaussian-rational',
        'counts': dict(counts), 'exact_checks': sum(counts.values()),
        'zero_locations_used': False,
        'scope': 'Full projected history products and native heat traces for all four return powers, plus the critical cubic change of variable. No arithmetic continuation or zero-to-frequency formula.'
    }
    (ROOT/'verification/joint-history-parameter-diagnostics.json').write_text(
        json.dumps(result, indent=2)+'\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    run()
