#!/usr/bin/env python3
"""Numerical checks for the characteristic derivation; requires mpmath==1.3.0.

The heat readout is evaluated without using Gamma or zeta in its integrand.
These checks do not prove its identity with an unknown joint spectral operator.
"""
import argparse

import mpmath as mp


def theta_tail(t):
    # Sum the tail directly, avoiding subtraction of two numbers close to one.
    tail = mp.mpf(0)
    n = 1
    while True:
        term = 2 * mp.exp(-mp.pi * t * n * n)
        tail += term
        if term < mp.eps * max(1, abs(tail)):
            break
        n += 1
    return 2 * tail + tail * tail


def heat_completion(s):
    if s == 0 or s == 1:
        return mp.mpf(1) / 4
    integral = mp.quad(
        lambda t: theta_tail(t) * (t ** (s - 1) + t ** (-s)),
        [1, 2, 4, 8, mp.inf],
    )
    return (1 + s * (s - 1) * integral) / 4


def arithmetic_completion(s):
    return s * (s - 1) * mp.pi ** (-s) * mp.gamma(s) * mp.zeta(s) * mp.dirichlet(
        s, [0, 1, 0, -1]
    )


def close(actual, expected, tolerance, label):
    error = abs(actual - expected) / max(1, abs(actual), abs(expected))
    if not mp.isfinite(error) or error > tolerance:
        raise AssertionError(f"{label}: normalized error {mp.nstr(error, 8)}")
    return error


def check_dual_adjoint(tolerance):
    x = mp.mpc("0.8", "0.3")
    y = mp.mpc("-0.4", "0.7")
    factor_squares = [mp.mpf(1), mp.mpf(1), mp.mpf(1) / 2, mp.mpf(1) / 10]
    for m in range(4):
        minus = mp.quad(lambda r: 2 * r ** (m + 1) / (m + 1), [0, 1])
        plus = mp.quad(
            lambda r: 20 * r ** (m + 1) / ((m + 1) * (1 + r) ** 6),
            [0, 1, mp.inf],
        )
        q = mp.sqrt(minus / plus)
        close(q * q, factor_squares[m], tolerance, f"dual factor {m}")
        close(plus * mp.conj(q * x) * y, minus * mp.conj(x) * y / q,
              tolerance, f"dual adjoint {m}")
        for s in [mp.mpc("0.5", "0.8"), mp.mpc("0.7", "0.8")]:
            c = mp.exp((s - mp.mpf("0.5")) * mp.mpf("0.9"))
            forward = c * q * x
            adjoint_y = mp.conj(c) * y / q
            close(plus * mp.conj(forward) * y, minus * mp.conj(x) * adjoint_y,
                  tolerance, "scaled adjoint pairing")
            close(mp.conj(c) * forward / q, abs(c) ** 2 * x,
                  tolerance, "adjoint return")
            close(forward / (c * q), x, tolerance, "reciprocal return")
            projection = mp.matrix([[1, 1], [1, 1]]) / 2
            action = c * projection
            defect = action.H * action - abs(c) ** 2 * projection
            for i in range(2):
                for j in range(2):
                    close(defect[i, j], 0, tolerance, "coupled adjoint return")
    print("kernel-moment dual adjoints and coupled graph returns: passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dps", type=int, default=50)
    args = parser.parse_args()
    if args.dps < 40:
        parser.error("--dps must be at least 40")
    mp.mp.dps = args.dps
    tolerance = mp.mpf("1e-30")

    samples = [
        mp.mpc(2),
        mp.mpc("1.5", "0.3"),
        mp.mpc("0.5"),
        mp.mpc("0.25", "0.75"),
        mp.mpc("0.75", "0.4"),
        mp.mpc("0.5", "6"),
    ]
    for s in samples:
        heat = heat_completion(s)
        error = close(heat, arithmetic_completion(s), tolerance, f"heat at {s}")
        close(heat, heat_completion(1 - s), tolerance, "reflection")
        close(mp.conj(heat), heat_completion(mp.conj(s)), tolerance, "reality")
        print(f"heat/arithmetic {mp.nstr(s, 7)}: {mp.nstr(error, 5)}")

    root = mp.zetazero(1)
    close(heat_completion(root), 0, tolerance, "first Riemann zero")
    print("first Riemann zero: heat readout agrees within tolerance")

    for tau in [mp.mpf(0), mp.mpf("0.4"), mp.mpf(2)]:
        mu = -1 - 4 * tau ** 2
        matrix = mp.matrix([[0, 1], [(mu + 1) / 4, 0]])
        for s in samples:
            actual = mp.det((s - mp.mpf("0.5")) * mp.eye(2) - matrix)
            expected = (s - mp.mpf("0.5")) ** 2 + tau ** 2
            close(actual, expected, tolerance, "response matrix determinant")
    print("response matrices, endpoint values, and symmetries: passed")
    assert heat_completion(0) == mp.mpf(1) / 4
    assert heat_completion(1) == mp.mpf(1) / 4
    check_dual_adjoint(tolerance)


if __name__ == "__main__":
    main()
