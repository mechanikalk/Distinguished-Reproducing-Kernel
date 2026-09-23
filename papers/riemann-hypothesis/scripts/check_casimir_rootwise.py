"""Rootwise Casimir checks. Parameters are diagnostics, not claimed zeta zeros.

Run with Python and mpmath installed. These floating-point checks supplement
the exact derivations; they are not interval certificates or an RH proof.
"""

import json
from pathlib import Path

import mpmath as mp


mp.mp.dps = 45
results = []


def check(name, error, scale=1, tolerance=mp.mpf("1e-30")):
    relative = abs(error) / max(mp.mpf(1), abs(scale))
    assert relative < tolerance, (name, mp.nstr(relative, 20))
    results.append({"name": name, "scaled_error": mp.nstr(relative, 12)})


def lam(s):
    return 4 * s * (s - 1)


def amplitude(s):
    return 1 / (mp.gamma(2 - 2*s) * mp.gamma(2*s))


def boundary_constant(s):
    return 2*mp.digamma(1) - mp.digamma(2 - 2*s) - mp.digamma(2*s)


def wave(s, y):
    return mp.hyp2f1(2 - 2*s, 2*s, 2, y)


def derivative(s, y):
    return -lam(s)/2 * mp.hyp2f1(3 - 2*s, 2*s + 1, 3, y)


def pair(s, t):
    return mp.quad(lambda y: y * mp.conj(wave(s, y))*wave(t, y),
                   [0, mp.mpf("0.5"), mp.mpf("0.9"), mp.mpf("0.99"), 1])


def coefficient(s, ell):
    n = ell + 1
    z = 2*s - 1
    return (-1)**ell * mp.sqrt(2*n)*amplitude(s)/(n*n - z*z)


def polynomial(ell, y):
    return sum(mp.rf(-ell, k)*mp.rf(ell+2, k)
               / (mp.rf(2, k)*mp.factorial(k))*y**k
               for k in range(ell+1))


def normalized_gram_series(s, t):
    """Sum without amplitude factors; convergence is O(n^-3)."""
    zs, zt = mp.conj(2*s-1), 2*t-1
    return 2*mp.nsum(lambda n: n/((n*n-zs*zs)*(n*n-zt*zt)), [1, mp.inf])


def main():
    parameters = [mp.mpc("0.4", "0.7"), mp.mpc("0.5", "0.7"),
                  mp.mpc("0.6", "1.2"), mp.mpc("0.75", "0")]
    summaries = []
    for s in parameters:
        b, gamma = s.real-mp.mpf("0.5"), s.imag
        value = lam(s)
        check(f"Casimir decomposition {s}",
              value-(-1+4*b*b-4*gamma*gamma+8j*b*gamma))
        norm = pair(s, s).real
        assert norm > 0
        A, B = amplitude(s), boundary_constant(s)
        check(f"diagonal Green identity {s}",
              value.imag*norm-abs(A)**2*B.imag, value.imag*norm)
        spectral_norm = abs(A)**2*normalized_gram_series(s, s)
        check(f"Jacobi Parseval norm {s}", norm-spectral_norm, norm,
              mp.mpf("1e-24"))
        for ell in range(3):
            integral = mp.quad(
                lambda y: y*mp.sqrt(2*(ell+1)**3)*polynomial(ell, y)*wave(s, y),
                [0, mp.mpf("0.5"), mp.mpf("0.9"), 1])
            check(f"Jacobi coefficient {s}, ell={ell}",
                  integral-coefficient(s, ell), coefficient(s, ell))
        y = 1-mp.exp(-60)
        f, fp = wave(s, y), derivative(s, y)
        green = y*y*(1-y)*(mp.conj(fp)*f-mp.conj(f)*fp)
        expected = 2j*abs(A)**2*B.imag
        check(f"direct boundary flux {s}", green-expected, expected,
              mp.mpf("1e-20"))
        check(f"energy-tail coefficient {s}",
              (1-y)*(y*y*(1-y)*abs(fp)**2)-abs(A)**2,
              abs(A)**2, mp.mpf("1e-20"))
        for y0 in [mp.mpf("0.2"), mp.mpf("0.6")]:
            a, c = 2-2*s, 2*s
            fpp = a*(a+1)*c*(c+1)/6*mp.hyp2f1(a+2, c+2, 4, y0)
            C = -(y0*(1-y0)*fpp+(2-3*y0)*derivative(s, y0))
            check(f"local Casimir equation {s}, y={y0}",
                  C-value*wave(s, y0), value*wave(s, y0))
        summaries.append({"s": str(s), "lambda": str(value),
                          "norm_squared": mp.nstr(norm, 20),
                          "imaginary_pairing": mp.nstr(value.imag*norm, 20),
                          "boundary_imaginary_pairing": mp.nstr(abs(A)**2*B.imag, 20)})
        print(f"Checked s={s}: Im(lambda)={mp.nstr(value.imag, 8)}, "
              f"norm={mp.nstr(norm, 12)}", flush=True)

    for s, t in [(parameters[0], parameters[1]), (parameters[0], parameters[2]),
                 (parameters[1], mp.mpc("0.5", "1.2"))]:
        gram = pair(s, t)
        boundary = mp.conj(amplitude(s))*amplitude(t)*(boundary_constant(t)
                                                    -mp.conj(boundary_constant(s)))
        check(f"mixed Green identity {s}, {t}",
              (lam(t)-mp.conj(lam(s)))*gram-boundary, boundary)
        series = mp.conj(amplitude(s))*amplitude(t)*normalized_gram_series(s, t)
        check(f"mixed Jacobi Gram {s}, {t}", gram-series, gram,
              mp.mpf("1e-24"))

    for x in [mp.mpf("0.1"), mp.mpf("0.5"), mp.mpf("0.9")]:
        eta = mp.altzeta(x)
        beta = (mp.zeta(x, mp.mpf("0.25"))-mp.zeta(x, mp.mpf("0.75")))/4**x
        assert eta > 0 and beta > 0 and mp.zeta(x) < 0
        check(f"eta-zeta identity {x}", eta-(1-2**(1-x))*mp.zeta(x))

    for s in parameters:
        b, gamma = s.real-mp.mpf("0.5"), s.imag
        H = gamma-1j*b
        check(f"same arithmetic polynomial {s}", -1-4*H*H-lam(s))
        check(f"arithmetic Casimir adjoint defect {s}",
              lam(s)-mp.conj(lam(s))-16j*b*gamma)

    report = {"precision_decimal_digits": mp.mp.dps,
              "scope": "High-precision diagnostics, not interval certificates; no zeta zeros are fitted.",
              "checks_passed": len(results), "cases": summaries, "checks": results}
    Path("casimir-rootwise-check-results.json").write_text(json.dumps(report, indent=2)+"\n")
    print(f"All {len(results)} numerical checks passed.", flush=True)


if __name__ == "__main__":
    main()
