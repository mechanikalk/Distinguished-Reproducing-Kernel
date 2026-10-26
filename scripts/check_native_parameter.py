#!/usr/bin/env python3
"""Native boost eigenfunctions and full-return trace Ward diagnostics.

No zero locations or new admission conditions enter these calculations.
Exact checks cover rational algebra; floating checks test analytic formulas.
"""
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
import cmath
import json
import math

from exact_gaussian_helpers import ONE, add, neg, mul, div, scale
from check_four_cycle_trace import diagonal

ROOT = Path(__file__).resolve().parents[1]


def mode(ell, alpha, z, w):
    p = ell+3
    return w**ell*cmath.exp(-p/2*cmath.log(1-z*z)
                            -alpha/2*(cmath.log(1+z)-cmath.log(1-z)))


def joint_trace(q, c):
    # The attracting root lies between 1 and c for 0<q<1, c>=1.
    lo, hi = 1., c
    for _ in range(100):
        k = (lo+hi)/2
        if k**3-c*k*k+c*q*k-q > 0:
            hi = k
        else:
            lo = k
    k = (lo+hi)/2
    return q/(k*(3*k*k-2*c*k+c*q))


def run():
    exact, floating, errors = Counter(), Counter(), {}

    def eq(a, b, tag):
        assert a == b, (tag, a, b)
        exact[tag] += 1

    def close(a, b, tag, tol=2e-9):
        err = abs(a-b)/max(1, abs(b))
        assert err < tol, (tag, a, b, err)
        floating[tag] += 1
        errors[tag] = max(errors.get(tag, 0), err)

    for p in (3, 4, 6):
        for z in ((Q(0),Q(0)), (Q(1,3),Q(1,4)), (Q(-2,5),Q(1,7))):
            for alpha in ((Q(0),Q(2)), (Q(1,4),Q(-1)), (Q(-1,3),Q(2,5))):
                den = add(ONE, neg(mul(z,z)))
                slope = div(add(scale(Q(p),z),neg(alpha)), den)
                result = add(mul(neg(den),slope),scale(Q(p),z))
                eq(result, alpha, 'boost_logarithmic_derivative')

    # Exact sum of the full diagonal coefficient, including its infinite tail.
    for q in (Q(1,4),Q(1,2),Q(3,4)):
        x = -q
        s0, s1, s2 = 1/(1-x), x/(1-x)**2, x*(1+x)/(1-x)**3
        total = q*(4*s2+7*s1+3*s0)
        expected = q*(3-5*q)/(1+q)**3
        eq(total, expected, 'full_boost_second_trace')
        for n in (0,1,4,10):
            finite = q*sum(x**k*(4*k*k+7*k+3) for k in range(n))
            tail = q*x**n*(4*s2+(8*n+7)*s1+(4*n*n+7*n+3)*s0)
            eq(finite+tail,expected,'full_second_trace_exact_tail')

    for ell in (0,1,3):
        for alpha in (-.3+1.2j, 2.1j, .4-.7j):
            for z,w in ((.1+.2j,.12-.05j),(-.3+.1j,.1+.2j)):
                f = mode(ell,alpha,z,w)
                for u in (-.7,.3):
                    c,h = math.cosh(u),math.sinh(u)
                    d = c-h*z
                    actual = d**(-3)*mode(ell,alpha,(c*z-h)/d,w/d)
                    close(actual,cmath.exp(alpha*u)*f,'exact_group_eigenfunction')
                close(mode(ell,alpha,-z,-w),(-1)**ell*mode(ell,-alpha,z,w),
                      'half_return_parameter_reversal')
                delta = 1e-5
                dz = (mode(ell,alpha,z+delta,w)-mode(ell,alpha,z-delta,w))/(2*delta)
                dw = (mode(ell,alpha,z,w+delta)-mode(ell,alpha,z,w-delta))/(2*delta)
                action = (z*z-1)*dz+z*w*dw+3*z*f
                close(action,alpha*f,'differential_eigenfunction',tol=3e-8)

    for q in (Q(1,4),Q(1,2),Q(3,4)):
        for c in (Q(1),Q(5,4),Q(17,15)):
            n=54
            actual = sum((-1)**k*q**(k+1)*diagonal(k,k,c) for k in range(n+1))
            expected = joint_trace(float(q),float(c))
            tail = float(q**(n+2)/(1-q))
            close(float(actual),expected,'full_coupled_trace_modes',tol=tail+3e-12)
        dq = float(q)
        du = 1e-4
        second = 2*(joint_trace(dq,math.cosh(du))-joint_trace(dq,1))/du**2
        close(second,dq*(5*dq-3)/(1+dq)**3,'implicit_root_second_ward',tol=2e-7)

    result={'date':'2026-10-25','status':'passed','exact_counts':dict(exact),
            'exact_checks':sum(exact.values()),'floating_counts':dict(floating),
            'floating_checks':sum(floating.values()),'max_relative_errors':errors,
            'zero_locations_used':False,
            'scope':'Actual boost local eigenfunctions, half return, and full native return/boost probe with exact second derivative. No zero-to-spectrum or boundary-admission identity is asserted.'}
    (ROOT/'verification/native-parameter-diagnostics.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__ == '__main__':
    run()
