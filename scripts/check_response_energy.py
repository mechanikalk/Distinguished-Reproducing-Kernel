#!/usr/bin/env python3
"""Independent formal-response checks retained from check_common_realization.py.

The coordinate s is the formal Casimir coordinate in ResponseEnergyRealization.
These checks compare a single band factor with the doubled squared-operator
factor and retain the elementary lower bounds for a continuous multiplier.
"""
from fractions import Fraction as F
from pathlib import Path
import json

from exact_gaussian_helpers import ONE, add, neg, mul, div, power

ROOT = Path(__file__).resolve().parents[1]


def run():
    checks = 0
    for tau in [F(1, 5), F(1, 2), F(1), F(3)]:
        for s in [(F(1, 2), F(3, 10)), (F(6, 5), F(2, 5)), (F(2), F(0))]:
            shifted_square = power(add(s, (F(-1, 2), F(0))), 2)
            denominator = (1 + tau**2, F(0))
            factor = div(add(shifted_square, (tau**2, F(0))), denominator)
            doubled = power(add(ONE, div(add(shifted_square, neg(ONE)), denominator)), 2)
            assert doubled == mul(factor, factor)
            checks += 1
    result = {
        'status': 'passed',
        'exact_checks': checks,
        'continuous_multiplier_trace_lower_bounds': [
            {'orthonormal_count': n, 'trace_lower_bound': str(F(n, 5))}
            for n in [10, 100, 1000, 10000]
        ],
        'scope': 'Retained independent response-band multiplicity calculation. The formal coordinate is not identified with an arithmetic spectral parameter. The lower bounds use orthonormal vectors supported in [1,2] for the multiplier (1+tau^2)^-1.'
    }
    (ROOT / 'verification' / 'response-energy-diagnostics.json').write_text(
        json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    run()
