"""Legacy weighted-integral checks; requires mpmath.

These do not use the current manuscript's exact reproducing measures.
See exact-kernel-reproduction.md for the corrected reproduction calculation.
They check a scalar insertion, not admission of a full DRK packet.
No chosen parameter is asserted to be an arithmetic zero.
"""

import mpmath as mp

mp.mp.dps = 45


def mass(eps):
    return (1 - eps) ** 2 / (2 * eps**2)


def radial(s, x):
    return mp.hyp2f1(2 - 2 * s, 2 * s, 2, -x / (1 - x))


def radial_derivative(s, x):
    a, b = 2 - 2 * s, 2 * s
    return -a * b / (2 * (1 - x) ** 2) * mp.hyp2f1(
        a + 1, b + 1, 3, -x / (1 - x)
    )


def integrate_cutoff(f, eps):
    # x = 1 - exp(-y) resolves the boundary layer without changing the weight.
    end = -mp.log(eps)
    return mp.quad(
        lambda y: (mp.exp(2 * y) - mp.exp(y)) * f(1 - mp.exp(-y)),
        [0, end / 3, 2 * end / 3, end],
    )


def close(actual, expected):
    error = abs(actual - expected) / max(1, abs(expected))
    assert error < mp.mpf("1e-32"), (actual, expected, error)
    return error


max_error = mp.mpf(0)
for eps in map(mp.mpf, ("0.1", "0.01", "0.001")):
    max_error = max(max_error, close(integrate_cutoff(lambda x: 1, eps), mass(eps)))
    for s in (mp.mpc("0.5", 1), mp.mpc("0.75", 1)):
        numerical = integrate_cutoff(lambda x: radial(s, x), eps) / mass(eps)
        boundary = 2 * eps / (4 * s * (s - 1)) * radial_derivative(s, 1 - eps)
        max_error = max(max_error, close(numerical, boundary))
        print("radial", mp.nstr(s, 6), "eps", eps, "return", mp.nstr(numerical, 12))

for s in (mp.mpc("0.5", 1), mp.mpc("0.75", 1)):
    eps = mp.mpf("1e-12")
    leading = (
        mp.gamma(4 * s - 2) / mp.gamma(2 * s) ** 2 * eps ** (2 - 2 * s)
        + mp.gamma(2 - 4 * s) / mp.gamma(2 - 2 * s) ** 2 * eps ** (2 * s)
    )
    ratio = radial(s, 1 - eps) / leading
    assert abs(ratio - 1) < mp.mpf("1e-9"), ratio
    print("boundary expansion", mp.nstr(s, 6), "relative error", mp.nstr(abs(ratio - 1), 5))

u = mp.mpf("0.25")
limit_ratio = (1 + u / 2) / (1 - u)
for eps in map(mp.mpf, ("0.01", "0.001", "0.0001")):
    returned = integrate_cutoff(lambda x: (1 + x * u / 2) / (1 - x * u) ** 4, eps)
    ratio = returned / mass(eps) * (1 - u) ** 3
    print("kernel ratio", "eps", eps, "value", mp.nstr(ratio, 12), "limit", limit_ratio)
assert abs(ratio - limit_ratio) < mp.mpf("0.001")
print("PASS; maximum relative quadrature/Green error:", mp.nstr(max_error, 5))
