#!/usr/bin/env python3
"""Exact native finite-mode history and arithmetic trace diagnostics.

No zero locations or spectral matching condition are supplied. The triangular
monomial cutoffs are invariant under the actual return R. All matrices are
rational and all checks are exact; no finite cutoff is substituted for H1.
"""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]


def eye(n):
    return [[F(j == k) for k in range(n)] for j in range(n)]


def transpose(a):
    return list(map(list, zip(*a)))


def mm(a, b):
    result = [[F(0) for _ in b[0]] for _ in a]
    for i, row in enumerate(a):
        for k, x in enumerate(row):
            if x:
                for j, y in enumerate(b[k]):
                    if y:
                        result[i][j] += x*y
    return result


def blockdiag(a):
    n = len(a)
    return [[a[i % n][j % n] if i//n == j//n else F(0)
             for j in range(4*n)] for i in range(4*n)]


def trace(a):
    return sum(a[i][i] for i in range(len(a)))


def run():
    counts = Counter()

    def check(condition, name):
        assert condition, name
        counts[name] += 1

    for cutoff in range(6):
        labels = [(m, d-m) for d in range(cutoff+1) for m in range(d+1)]
        index = {label: i for i, label in enumerate(labels)}
        n = len(labels)
        r = [[F(0) for _ in labels] for _ in labels]
        for j, (m, ell) in enumerate(labels):
            r[index[ell, m]][j] = F((-1)**m)
        rp = [eye(n)]
        for _ in range(4):
            rp.append(mm(rp[-1], r))
        check(rp[4] == eye(n), 'native_return_fourth')
        v = [[x/2 for x in row] for a in rp[:4] for row in a]
        vt = transpose(v)
        p = mm(v, vt)
        c = [[r[i % n][j % n] if i//n == (j//n+1) % 4 else F(0)
              for j in range(4*n)] for i in range(4*n)]
        cp = [eye(4*n)]
        for _ in range(3):
            cp.append(mm(cp[-1], c))
        average = [[sum(a[i][j] for a in cp)/4 for j in range(4*n)]
                   for i in range(4*n)]
        check(mm(vt, v) == eye(n), 'history_isometry')
        check(mm(c, v) == v, 'actual_histories_fixed')
        check(p == average, 'group_average_is_history_projection')
        check(mm(p, p) == p, 'projection_idempotent')
        check(transpose(p) == p, 'projection_self_adjoint')
        check(trace(p) == n, 'matching_preserves_content_dimension')
        # Direct return/heat traces with the full matching projection inserted.
        for q in (F(1, 4), F(1, 2), F(3, 4)):
            rq = [[r[i][j]*q**(sum(labels[j])+2) for j in range(n)]
                  for i in range(n)]
            matched_trace = trace(mm(p, blockdiag(rq)))
            expected = sum((-1)**m*q**(2*m+2) for m in range(cutoff//2+1))
            check(matched_trace == trace(rq) == expected, 'matched_fermi_trace')
            terms = cutoff//2+1
            check(expected == q*q*(1-(-q*q)**terms)/(1+q*q),
                  'native_fermi_geometric_series')
        # A real symmetric test operator need not commute with R. Its lift
        # must still commute with the history shift. This tests only the
        # general algebraic theorem, not the actual unbounded boost domain.
        a = [[F((i+1)*(j+1)) for j in range(n)] for i in range(n)]
        blocks = [mm(mm(rp[j], a), rp[(-j) % 4]) for j in range(4)]
        da = [[blocks[i//n][i % n][j % n] if i//n == j//n else F(0)
               for j in range(4*n)] for i in range(4*n)]
        check(mm(c, da) == mm(da, c), 'transported_operator_commutes_history')
        check(mm(da, v) == mm(v, a), 'transported_operator_intertwines')
        check(trace(mm(p, da)) == trace(a), 'matched_operator_trace_preserved')
        check(mm(mm(v, a), vt) == mm(mm(p, da), p), 'compressed_lift_identity')

    result = {'date': '2026-10-25', 'status': 'passed',
              'arithmetic': 'exact fractions.Fraction',
              'counts': dict(counts), 'exact_checks': sum(counts.values()),
              'scope': 'Actual return on invariant monomial truncations, exact history projection and heat readout trace preservation. General bounded-operator lift diagnostics. No arithmetic zeros or boost eigenvalues assigned.'}
    (ROOT/'verification/matched-history-readout-diagnostics.json').write_text(
        json.dumps(result, indent=2)+'\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    run()
