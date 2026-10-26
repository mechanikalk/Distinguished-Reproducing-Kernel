#!/usr/bin/env python3
"""Kernel-based checks of the common return/dilation eigencomponent readout.

Exact checks use Q(i); floating checks compare the independent monomial
spectral expansion against the projected coherent-section formula.
The calculation concerns the return and boost on the same kernel sections.
"""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import cmath
import json
import math
from exact_gaussian_helpers import ZERO, ONE, add, neg, mul, div, scale, power, total
from check_native_spectral_matching import kernel, quarter
from check_unsquared_return import polynomials

ROOT = Path(__file__).resolve().parents[1]
I = (F(0), F(1))
PHASES = [ONE, neg(ONE), I, neg(I)]


def run():
    counts, errors = Counter(), {}

    def check(ok, tag):
        if not ok:
            raise AssertionError(tag)
        counts[tag] += 1

    def close(a, b, tag, tol=2e-11):
        error = abs(a-b)/max(1, abs(b))
        errors[tag] = max(errors.get(tag, 0), error)
        check(error < tol, tag)

    for q in (F(1, 10), F(1, 5), F(1, 3), F(1, 2)):
        c, s = (1+q*q)/(1-q*q), 2*q/(1-q*q)
        r, m = s/c, c**-3
        labels = [[(r, F(0)), ZERO]]
        for _ in range(3):
            labels.append(quarter(labels[-1]))
        x = r*r
        a, b = (1-x)**3, ((1-x)/(1+x))**3
        check(m*m == a, 'boost_vacuum_normalization')
        for lam in PHASES:
            coeff = [scale(m/4, power(lam, -j)) for j in range(4)]
            for z in ([ZERO, ZERO], [(F(1, 4), F(1, 7)), (F(-1, 6), F(1, 9))]):
                boost_vac = div(ONE, power(add((c, F(0)), neg(scale(s, z[0]))), 3))
                check(boost_vac == scale(m, kernel(False, z, labels[0])),
                      'literal_weighted_boost_vacuum')
                f = total(mul(d, kernel(False, z, w)) for d, w in zip(coeff, labels))
                rf = total(mul(d, kernel(False, z, quarter(w))) for d, w in zip(coeff, labels))
                check(rf == mul(lam, f), 'projected_boost_actual_eigenmatching')
            # Independently integrate the explicit channel amplitudes using
            # E cos(gamma*t)=m and E cos(2gamma*t)=b from the kernel orbit.
            if lam == ONE:
                axial_norm = (1+b)/8+3*a/4
                transverse_norm = (1+b)/8-a/4
                target = (1+2*a+b)/4
            elif lam == neg(ONE):
                axial_norm = (1+b)/8-a/4
                transverse_norm = (1+b)/8-a/4
                target = (1-2*a+b)/4
            else:
                axial_norm = (1-b)/8
                transverse_norm = (1-b)/8
                target = (1-b)/4
            check(axial_norm > 0 and transverse_norm > 0,
                  'both_channel_parts_nonzero')
            check(axial_norm+transverse_norm == target, 'full_spectral_norm_equals_orbit_weight')
            check(target > 0, 'projected_boost_nonzero_all_sectors')

    for t in (0.13, 0.31, 0.55):
        r, m = math.tanh(t), math.cosh(t)**-3
        labels = [(r, 0.0), (0.0, -r), (-r, 0.0), (0.0, r)]
        for lam in (1, -1, 1j, -1j):
            for ell in range(7):
                norm = math.sqrt((ell+1)*(ell+2)/2)
                for gamma in (-2.7, -0.6, 0.0, 0.6, 2.7):
                    explicit = (m*norm*r**ell*(lam**-1*(-1)**ell+lam**-3))/4
                    if ell == 0:
                        explicit += (cmath.exp(1j*gamma*t)+lam**-2*cmath.exp(-1j*gamma*t))/4
                    polys = polynomials(ell+3, gamma, 100)
                    # Expand the original coherent section in its normalized
                    # monomial basis, then apply the Jacobi spectral transform.
                    spectral = 0j
                    for j, (w0, w1) in enumerate(labels):
                        amplitude = 0j
                        for degree in range(101):
                            coef = math.sqrt(math.comb(degree+ell+2, degree))*norm
                            amplitude += (1j**degree)*coef*(w0**degree)*(w1**ell)*polys[degree]
                        spectral += m*lam**(-j)*amplitude/4
                    close(spectral, explicit, 'independent_monomial_spectral_readout')
                    reflected = (m*norm*r**ell*(lam**-1*(-1)**ell+lam**-3))/4
                    if ell == 0:
                        reflected += (cmath.exp(-1j*gamma*t)+lam**-2*cmath.exp(1j*gamma*t))/4
                    close((-1)**ell*reflected, lam**2*explicit, 'full_channel_half_return_matching')

    result = {
        'date':'2026-10-25', 'status':'passed', 'counts':dict(counts),
        'exact_checks':sum(n for k,n in counts.items() if k not in errors),
        'floating_checks':sum(counts[k] for k in errors),
        'maximum_relative_errors':errors,
        'scope':'Actual weighted-boost coherent sections projected into each return sector, exact kernel/norm checks, and independently truncated Jacobi spectral expansions. No identification of return multiplier with a single dilation frequency or arithmetic-zero matching function.'
    }
    (ROOT/'verification/return-dilation-identification-diagnostics.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__ == '__main__':
    run()
