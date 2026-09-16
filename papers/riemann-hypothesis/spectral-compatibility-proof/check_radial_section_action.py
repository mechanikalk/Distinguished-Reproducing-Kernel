#!/usr/bin/env python3
"""Numerical regression checks, not a substitute for the convergence proof.

Requires mpmath==1.3.0. The quadratures use the original radial arguments,
not the Gamma expressions.
"""
import argparse
import mpmath as mp


def phi(s, y):
    return mp.hyp2f1(2 - 2 * s, 2 * s, 2, y)


def expected_minus(s):
    return mp.gamma(1 + 2 * s) * mp.gamma(3 - 2 * s) / 2


def expected_plus(s):
    return 720 / (mp.gamma(4 + 2 * s) * mp.gamma(6 - 2 * s))


def close(actual, expected, tolerance, label):
    error = abs(actual - expected) / max(mp.mpf("1e-100"), abs(expected))
    if not mp.isfinite(error) or error > tolerance:
        raise AssertionError(f"{label}: error={mp.nstr(error, 8)}")
    return error


def check_projected_density(tolerance):
    def output(r):
        return (20 + 30 * r + 12 * r ** 2 + r ** 3) / (56 * (1 + r) ** 3)

    for r in [mp.mpf(0), mp.mpf("0.3"), mp.mpf(2)]:
        def integrand(x):
            angular = 1 + mp.mpf("4.5") * r * x + 3 * (r * x) ** 2 + (r * x) ** 3 / 4
            return 20 * x * angular / ((1 + r) ** 3 * (1 + x) ** 9)

        actual = mp.quad(integrand, [0, 1, mp.inf])
        close(actual, output(r), tolerance, "density with section fiber metric")

    mass = mp.quad(lambda r: 20 * r * output(r) / (1 + r) ** 3, [0, 1, mp.inf])
    close(mass, 1, tolerance, "projected-section density mass")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dps", type=int, default=45)
    args = parser.parse_args()
    if args.dps < 35:
        parser.error("--dps must be at least 35")
    mp.mp.dps = args.dps
    tolerance = mp.mpf("1e-25")
    samples = [
        mp.mpc("0.5"),
        mp.mpc("0.25", "0.75"),
        mp.mpc("0.5", "1"),
        mp.mpc("0.5", "6"),
        mp.mpc("0.75", "0.4"),
    ]
    for s in samples:
        lam = 4 * s * (s - 1)
        coefficient = mp.mpc(1)
        series = mp.mpc(0)
        y0 = mp.mpf("0.1")
        for n in range(65):
            series += coefficient * y0 ** n
            coefficient *= (n * (n + 2) - lam) / ((n + 1) * (n + 2))
        close(series, phi(s, y0), tolerance, f"recurrence at {s}")

        def compact_integrand(y):
            if y == 0 or y == 1:
                return mp.mpc(0)
            return 20 * y * (1 - y) ** 3 * phi(s, y)

        def noncompact_integrand(x):
            if x == 0 or x == 1:
                return mp.mpc(0)
            return 2 * x * phi(s, -x / (1 - x))

        intervals = [0, mp.mpf("0.25"), mp.mpf("0.75"), 1]
        minus = mp.quad(noncompact_integrand, intervals)
        plus = mp.quad(compact_integrand, intervals)
        em = close(minus, expected_minus(s), tolerance, f"CH2 at {s}")
        ep = close(plus, expected_plus(s), tolerance, f"CP2 at {s}")
        close(minus * plus, 360 / ((3 - lam) * (8 - lam) * (15 - lam)),
              tolerance, f"Casimir product at {s}")
        close(expected_minus(s), expected_minus(1 - s), tolerance, "minus reflection")
        close(expected_plus(s), expected_plus(1 - s), tolerance, "plus reflection")

        scale = mp.mpf(4)
        d = 1 / mp.conj(mp.exp((s - mp.mpf("0.5")) * mp.log(scale)))
        residual = scale ** (1 - 2 * s.real)
        scaled_minus = mp.quad(lambda x: d * noncompact_integrand(x), intervals)
        close(scaled_minus, d * expected_minus(s), tolerance, "scaled section integral")
        ratio = abs(scaled_minus) ** 2 / abs(minus) ** 2
        close(ratio, residual, tolerance, "positive return ratio")
        second_pass = mp.quad(lambda x: 2 * x * scaled_minus, [0, 1])
        close(second_pass, scaled_minus, tolerance, "idempotent second pass")

        def squared_minus_integrand(x):
            if x == 0 or x == 1:
                return mp.mpf(0)
            return 2 * x * abs(phi(s, -x / (1 - x))) ** 2

        def compact_moment_integrand(y, degree):
            if y == 0 or y == 1:
                return mp.mpf(0)
            return y ** (degree + 1) * (1 - y) ** (3 - degree) * abs(phi(s, y)) ** 2

        raw_minus = mp.quad(squared_minus_integrand, intervals)
        moments = [
            mp.quad(lambda y: compact_moment_integrand(y, m), intervals)
            for m in range(4)
        ]
        raw_plus = 20 * moments[0]
        if not (raw_minus > abs(minus) ** 2 > 0 and raw_plus > abs(plus) ** 2 > 0):
            raise AssertionError(f"strict projection norm inequality at {s}")

        coefficients = [mp.mpf(1), mp.mpf("4.5"), mp.mpf(3), mp.mpf("0.25")]
        returned_mass = 400 * mp.fsum(
            coefficients[m] * moments[m] * mp.beta(m + 2, 4 - m) for m in range(4)
        )

        def compact_scalar_mass_integrand(y):
            if y == 0 or y == 1:
                return mp.mpf(0)
            return 20 * y * abs(phi(s, y)) ** 2

        input_mass = mp.quad(compact_scalar_mass_integrand, intervals)
        close(returned_mass, input_mass, tolerance, "density mass from four moments")
        close(abs(d) ** 2 * returned_mass, residual * input_mass, tolerance,
              "scaled density preserves scaled mass")

        if s == mp.mpf("0.5"):
            close(raw_minus, 4 * (mp.zeta(3) - 1 - mp.mpf(1) / 8),
                  tolerance, "raw noncompact half norm")
            close(raw_plus, 40 * (mp.zeta(3) - 1 - mp.mpf(1) / 8 - mp.mpf(1) / 27),
                  tolerance, "raw compact half norm")
        print(
            f"s={mp.nstr(s, 8)}  C-={mp.nstr(minus, 12)}  "
            f"C+={mp.nstr(plus, 12)}  errors=({mp.nstr(em, 3)}, {mp.nstr(ep, 3)})  "
            f"pairing_ratio(b=4)={mp.nstr(ratio, 8)}",
            flush=True,
        )

    # With z rotated to (r,0), each fixed angular radius leaves one phase.
    phases = [mp.exp(2j * mp.pi * k / 256) for k in range(256)]
    for q in [mp.mpf("0.2"), mp.mpf("0.7")]:
        for eps in [-1, 1]:
            average = mp.fsum((1 + eps * q * p) ** (3 * eps) for p in phases) / 256
            close(average, 1, tolerance, f"angular average eps={eps}, q={q}")

    # Four phases integrate all frequency differences in the squared cubic.
    phases4 = [1, 1j, -1, -1j]
    for rx in [mp.mpf("0.21"), mp.mpf(2)]:
        angular_density = mp.quad(
            lambda u: mp.fsum(abs(1 + mp.sqrt(rx * u) * p) ** 6 for p in phases4) / 4,
            [0, 1],
        )
        polynomial = 1 + mp.mpf("4.5") * rx + 3 * rx ** 2 + mp.mpf("0.25") * rx ** 3
        close(angular_density, polynomial, tolerance, "compact squared-kernel angular integral")

    half = mp.mpf("0.5")
    close(expected_minus(half), mp.mpf("0.5"), tolerance, "half minus")
    close(expected_plus(half), mp.mpf("1.25"), tolerance, "half plus")
    for s in [0, 1]:
        close(expected_minus(s), 1, tolerance, "constant minus")
        close(expected_plus(s), 1, tolerance, "constant plus")
    check_projected_density(tolerance)
    print("PASS: recurrence, section and density quadratures, angular averages, "
          "reflection, Casimir product, positive pairing ratio, and scaled recursion.")


if __name__ == "__main__":
    main()
