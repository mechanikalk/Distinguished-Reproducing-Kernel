#!/usr/bin/env python3
"""Native boost vacuum resolvent checked in time and frequency coordinates.

The time coefficient is the calculated kernel overlap sech(t)^3. The
frequency density is its Fourier transform. No arithmetic Weyl function,
selected scattering multiplier or added spectral parameter is supplied.
"""
from pathlib import Path
from collections import Counter
import cmath
import json
import math

ROOT = Path(__file__).resolve().parents[1]


def simpson(f, lo, hi, n):
    h = (hi-lo)/n
    return h/3*sum((1 if j in (0,n) else 4 if j % 2 else 2)*f(lo+j*h)
                   for j in range(n+1))


def density(x):
    return (1+x*x)/(4*math.cosh(math.pi*x/2))


def m3(z):
    return 1j*simpson(lambda t: cmath.exp(1j*z*t)/math.cosh(t)**3,
                      0, 32, 24000)


def integral_spectral(f):
    return simpson(lambda x: density(x)*f(x), -32, 32, 24000)


def run():
    counts, errors = Counter(), {}

    def close(a,b,name,tol=5e-10):
        err = abs(a-b)/max(1,abs(a),abs(b))
        errors[name] = max(errors.get(name,0),err)
        assert math.isfinite(err) and err < tol,(name,a,b,err)
        counts[name] += 1

    points = [1j,0.4+0.3j,-1.2+0.7j,2+1.1j,3.5+0.25j,0.2+3j]
    for z in points:
        value = m3(z)
        refined = 1j*simpson(lambda t: cmath.exp(1j*z*t)/math.cosh(t)**3,
                            0, 40, 36000)
        close(value,refined,'time_resolvent_refinement')
        close(value,integral_spectral(lambda x: 1/(x-z)),'spectral_resolvent')
        norm = integral_spectral(lambda x: 1/abs(x-z)**2).real
        close(value.imag,z.imag*norm,'resolvent_positivity')
        assert norm > 0 and value.imag > 0
    for z,w in zip(points,points[1:]):
        close((m3(z)-m3(w).conjugate())/(z-w.conjugate()),
              integral_spectral(lambda x: 1/((x-z)*(x-w.conjugate()))),
              'resolvent_kernel')
    for x in (0,0.5,2,5,10):
        close(m3(x).imag,math.pi*density(x),'physical_boundary_density')
    close(m3(1j),0.5j,'exact_special_value')
    close(m3(0),math.pi*1j/4,'exact_special_value')
    result = {'status':'passed',
              'kind':'Independent time/frequency floating quadrature diagnostics.',
              'total_checks':sum(counts.values()),'checks':dict(counts),
              'max_relative_errors':errors,
              'scope':'Native kernel vacuum resolvent, positive metric identity and coherent spectral density. No arithmetic matching function is inserted.'}
    (ROOT/'verification/transport-resolvent-diagnostics.json').write_text(
        json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__ == '__main__':
    run()
