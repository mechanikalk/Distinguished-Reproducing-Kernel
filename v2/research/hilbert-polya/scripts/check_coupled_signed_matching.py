#!/usr/bin/env python3
"""Coupled signed trace: independent modes, matrix powers, and products."""
from fractions import Fraction as F
from pathlib import Path
import json
import math
from check_four_cycle_trace import diagonal
ROOT = Path(__file__).resolve().parents[1]


def mm(a, b):
    return [[sum(a[i][k]*b[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


def mp(a, k):
    out = [[F(i == j) for j in range(3)] for i in range(3)]
    for _ in range(k):
        out = mm(out, a)
    return out


def coeffs(a):
    tr = sum(a[i][i] for i in range(3))
    e2 = sum(a[i][i]*a[j][j]-a[i][j]*a[j][i] for i in range(3) for j in range(i+1, 3))
    det = sum(a[0][j]*(a[1][(j+1)%3]*a[2][(j+2)%3]-a[1][(j+2)%3]*a[2][(j+1)%3]) for j in range(3))
    return tr, e2, det


def roots(q, c):
    lo, hi = 1.0, 2*c+2
    for _ in range(100):
        x = (lo+hi)/2
        if x**3-c*x*x-c*q*q*x+q*q > 0:
            hi = x
        else:
            lo = x
    mu = (lo+hi)/2
    delta = math.sqrt((c-mu)**2+4*q*q/mu)
    lp, lm = ((c-mu)+delta)/2, ((c-mu)-delta)/2
    return mu, lp/mu, lm/mu, q*q/mu**3


def run():
    records, polynomial_checks, mode_checks, power_checks, product_checks = [], 0, 0, 0, 0
    max_mode, max_power, max_product = 0., 0., 0.
    cutoff = 54
    for q in (F(1,4), F(1,2), F(3,4)):
        for c, s in ((F(1), F(0)), (F(5,4), F(3,4)), (F(17,15), F(8,15))):
            B = [[F(0),c*q,-s], [q,F(0),F(0)], [F(0),-s*q,c]]
            assert c*c-s*s == 1
            assert coeffs(B) == (c,-c*q*q,-q*q)
            polynomial_checks += 1
            qf, cf = float(q), float(c)
            mu, a, b, nu = roots(qf, cf)
            first = nu/((1-a)*(1-b))
            direct = sum(q**(2*r+2)*diagonal(r,r,c) for r in range(cutoff+1))
            tail = float(q**(2*(cutoff+1)+2)/(1-q*q))
            error = abs(float(direct)-first)
            assert error <= tail+3e-13
            max_mode = max(max_mode, error)
            mode_checks += 1
            for k in range(1,7):
                tr, e2, _ = coeffs(mp(B,k))
                muk = mu**k
                from_matrix = qf**(2*k)/(muk*(3*muk*muk-2*float(tr)*muk+float(e2)))
                from_ratios = nu**k/((1-a**k)*(1-b**k))
                error = abs(from_matrix-from_ratios)
                assert error < 3e-12
                max_power = max(max_power,error)
                power_checks += 1
            for w in (0.2,-0.3):
                # Absolute convergence supplies a geometric bound for both tails.
                size = 110
                log_product = sum(math.log1p(-w*nu*a**m*b**n) for m in range(size) for n in range(size))
                repetitions = -sum(w**k*nu**k/(k*(1-a**k)*(1-b**k)) for k in range(1,size))
                error = abs(log_product-repetitions)
                av, bv, rho = abs(a), abs(b), abs(w*nu)
                product_tail = rho*(av**size+bv**size-(av*bv)**size)/((1-rho)*(1-av)*(1-bv))
                repetition_tail = rho**size/(size*(1-rho)*(1-av)*(1-bv))
                assert error < product_tail+repetition_tail+2e-12
                max_product = max(max_product,error)
                product_checks += 1
            records.append({'q':str(q),'cosh_u':str(c),'mu':mu,'positive_ratio':a,'negative_ratio':b,'trace':first,'mode_tail_bound':tail})
    paired_checks = 0
    for qa in (F(1,4), F(1,2), F(3,4)):
        size = 60
        direct = sum((r+1)*(qa**(2*r+3)-qa**(2*r+4)) for r in range(size))
        tail = (1-qa)*qa**(2*size+3)*((size+1)-size*qa*qa)/(1-qa*qa)**2
        assert direct+tail == qa**3/((1-qa)*(1+qa)**2)
        paired_checks += 1
    result = {'status':'passed','exact_characteristic_checks':polynomial_checks,'rational_mode_checks':mode_checks,
              'matrix_power_checks':power_checks,'product_repetition_checks':product_checks,
              'diagonal_mode_cutoff':cutoff,'max_mode_error':max_mode,'max_power_error':max_power,'max_product_error':max_product,
              'exact_paired_heat_checks':paired_checks,'checks':records,
              'scope':'Native full-carrier coupled heat trace, literal matrix powers and convergent product/repetition checks. No added arithmetic transform or scattering normalization.'}
    (ROOT/'verification/coupled-signed-matching.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k != 'checks'},indent=2))


if __name__ == '__main__':
    run()
