#!/usr/bin/env python3
"""Exact rational certificate for the Gaussian-theta degree-two Jensen inequality.

No floating-point arithmetic or external package is used. The only external
constant inequality is Archimedes' classical 223/71 < pi < 22/7. All exp and
square-root bounds below use rational Taylor bounds or integer square roots.
See notes/degree-two-investigation.md for the integral and theta-tail proof.
"""
from fractions import Fraction as Q
from math import factorial, isqrt
from pathlib import Path
import json

SCALE = 10**24
MESH_DENOMINATOR = 1000
INTERVAL_COUNT = 4000
PI_LOWER = Q(223, 71)
PI_UPPER = Q(22, 7)


def ceildiv(a, b):
    assert a >= 0 and b > 0
    return (a + b - 1) // b


def expminus_bounds(x):
    """Return integers L,U with L/SCALE <= exp(-x) <= U/SCALE.

    For v=x/128 in [0,1/2], alternating Taylor sums of degrees 15 and
    16 bound exp(-v) below and above. Outward rounding and seven squarings
    give the result. Every operation is exact integer/rational arithmetic.
    """
    assert 0 <= x <= 64
    v = x / 128

    def taylor(n):
        value = Q((-1)**n, factorial(n))
        for k in range(n - 1, -1, -1):
            value = value * v + Q((-1)**k, factorial(k))
        return value

    a, b = taylor(15), taylor(16)
    assert 0 < a <= b
    lower = a.numerator * SCALE // a.denominator
    upper = ceildiv(b.numerator * SCALE, b.denominator)
    for _ in range(7):
        lower = lower * lower // SCALE
        upper = ceildiv(upper * upper, SCALE)
    return lower, upper


def ratio_json(value):
    return {"numerator": str(value.numerator), "denominator": str(value.denominator)}


def main():
    D, S = MESH_DENOMINATOR, SCALE
    # State at t=1. Constant-step multiplication gives intervals at each grid point.
    lower = {n: expminus_bounds(PI_UPPER * n)[0] for n in (1, 2)}
    lower_step = {n: expminus_bounds(PI_UPPER * n / D)[0] for n in (1, 2)}
    upper = {n: expminus_bounds(PI_LOWER * n)[1] for n in (1, 2, 4)}
    upper_step = {n: expminus_bounds(PI_LOWER * n / D)[1] for n in (1, 2, 4)}
    a0_sum = 0
    a1_sum = 0
    for j in range(1, INTERVAL_COUNT + 1):
        # Right endpoint t_j=(D+j)/D. Integer roots enclose SCALE*sqrt(t_j).
        scaled_square = (D + j) * S * S
        root_lower = isqrt(scaled_square // D)
        root_upper = root_lower + (root_lower * root_lower * D < scaled_square)
        assert root_lower > 0
        inverse_root_lower = S * S // root_upper
        # h(t)=(t-1)^2/t^(3/2) is increasing for t>=1.
        h_upper = ceildiv(S * S * j * j, D * (D + j) * root_lower)
        # Upper exponential state is at the LEFT endpoint of this interval.
        a1_sum += ceildiv(h_upper * (4 * upper[1] + 4 * upper[2] + 5 * upper[4]), S)
        for n in upper:
            upper[n] = ceildiv(upper[n] * upper_step[n], S)
        # Lower exponential state moves to the RIGHT endpoint.
        for n in lower:
            lower[n] = lower[n] * lower_step[n] // S
        a0_sum += (4 * lower[1] + 4 * lower[2]) * inverse_root_lower // S

    a0_lower = Q(a0_sum, D * S)
    endpoint = Q(D + INTERVAL_COUNT, D)
    assert endpoint == 5
    # Theta(t)-1 < 5 exp(-pi*t), and h(t)<=t. Integrate the majorant exactly.
    tail_upper = 5 * Q(upper[1], S) * (endpoint / PI_LOWER + 1 / PI_LOWER**2)
    a1_upper = Q(a1_sum, D * S) + tail_upper
    assert a0_lower > Q(31, 625)
    assert a1_upper < Q(3, 625)

    m1_lower = Q(31, 625) - Q(3, 625) / 8
    m2_upper = 6 * Q(3, 625)
    gap_lower = 3 * m1_lower**2 - Q(1, 4) * m2_upper
    assert m1_lower == Q(49, 1000)
    assert m2_upper == Q(18, 625)
    assert gap_lower == Q(3, 10**6) > 0
    result = {
        "status": "proved by exact integer/rational enclosure",
        "claim": "3*M1^2 - M0*M2 > 3/1000000; J2 has distinct negative real roots",
        "scope": "Degree two only; no all-degree or critical-line conclusion.",
        "parameters": {
            "pi_lower": ratio_json(PI_LOWER),
            "pi_upper": ratio_json(PI_UPPER),
            "constant_input": "Archimedes: 223/71 < pi < 22/7",
            "t_interval": [1, 5],
            "mesh_denominator": D,
            "interval_count": INTERVAL_COUNT,
            "integer_scale": str(S),
            "exp_range_reduction_divisor": 128,
            "exp_taylor_lower_degree": 15,
            "exp_taylor_upper_degree": 16,
            "exp_squarings": 7,
        },
        "certificates": {
            "A0_lower": ratio_json(a0_lower),
            "A1_upper": ratio_json(a1_upper),
            "A1_tail_upper": ratio_json(tail_upper),
            "A0_lower_exceeds_31_over_625": True,
            "A1_upper_below_3_over_625": True,
            "M0_strict_upper": ratio_json(Q(1, 4)),
            "M1_strict_lower": ratio_json(m1_lower),
            "M2_strict_upper": ratio_json(m2_upper),
            "3M1_squared_minus_M0M2_strict_lower": ratio_json(gap_lower),
        },
    }
    output = Path(__file__).resolve().parents[1] / "results" / "degree-two-certificate.json"
    output.parent.mkdir(exist_ok=True)
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
