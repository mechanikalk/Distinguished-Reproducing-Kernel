#!/usr/bin/env python3
"""Native paired-mode readout vectors and actual boost-domain diagnostics.

Exact rational checks include the infinite geometric tail.
No arithmetic zero or additional transform is an input.
"""
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
import json
ROOT = Path(__file__).resolve().parents[1]


def run():
    counts = Counter()

    def exact(condition, tag):
        assert condition, tag
        counts[tag] += 1

    for q in (Q(1, 4), Q(1, 2), Q(3, 4)):
        y = q*q
        s0, s1, s2 = 1/(1-y), y/(1-y)**2, y*(1+y)/(1-y)**3
        f = q/(1+q)
        closed_boost = q*(3+24*q*q+5*q**4)/((1-q)**2*(1+q)**3)
        exact((1-q)*q*s0 == f, 'positive_pairing_norm')
        exact((1-q)*q*(16*s2+14*s1+3*s0) == closed_boost,
              'actual_boost_norm_rational_formula')
        for n in (0, 1, 2, 5, 12):
            norm = (1-q)*sum(q**(2*r+1) for r in range(n))
            raw = sum((-1)**m*q**(m+1) for m in range(2*n))
            exact(norm == raw, 'native_trace_pairing_before_limit')
            exact(norm+(1-q)*q*y**n*s0 == f, 'positive_norm_exact_tail')
            hn = (1-q)*sum(q**(2*r+1)*(16*r*r+14*r+3) for r in range(n))
            tail = (1-q)*q*y**n*(16*s2+(32*n+14)*s1+(16*n*n+14*n+3)*s0)
            exact(hn+tail == closed_boost, 'boost_norm_exact_tail')
        for r in range(16):
            m = ell = 2*r
            exact((-1)**m == 1, 'native_mode_one_event_fixed')
            exact((m+1)*(m+ell+3)+m*(m+ell+2) == 16*r*r+14*r+3,
                  'native_boost_squared_coefficients')
            exact((m+1) % 2 == 1 and (m == 0 or (m-1) % 2 == 1),
                  'boost_output_orthogonal_to_even_support')

    result = {'date': '2026-10-25', 'status': 'passed',
              'exact_counts': dict(counts), 'exact_checks': sum(counts.values()),
              'scope': 'Native paired mode norms, exact boost coefficients, geometric tails and the actual return support. No parameter-weighted readout construction.'}
    (ROOT/'verification/zero-channel-diagnostics.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    run()
