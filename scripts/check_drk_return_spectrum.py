#!/usr/bin/env python3
"""DRK-only return/boost diagnostics; no lattice, prime or zeta input.

Fraction checks verify actual kernel evaluations, Gram determinants and the
finite cyclic resolvent. Quadrature checks are floating diagnostics only.
No global Hamiltonian determinant is postulated.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations
from pathlib import Path
import cmath
import json
import math

ROOT = Path(__file__).resolve().parents[1]


def det(matrix):
    n = len(matrix)
    out = 0
    for p in permutations(range(n)):
        term = (-1) ** sum(p[i] > p[j] for i in range(n) for j in range(i + 1, n))
        for i in range(n):
            term *= matrix[i][p[i]]
        out += term
    return out


def mulpoly(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def simpson(f, cutoff, n):
    step = 2 * cutoff / n
    return step / 3 * sum((1 if j in (0, n) else 4 if j % 2 else 2) * f(-cutoff+j*step)
                          for j in range(n+1))


def run():
    counts = Counter()
    errors = {}

    def check(condition, tag):
        if not condition:
            raise AssertionError(tag)
        counts[tag] += 1

    def close(actual, expected, tag, tol=2e-10):
        error = abs(actual-expected) / max(1, abs(expected))
        errors[tag] = max(errors.get(tag, 0), error)
        check(error < tol, tag)

    records = []
    for compact in (False, True):
        for r in (F(1, 8), F(1, 3), F(1, 2), F(2, 3), F(7, 8)):
            x = r*r
            labels = [(r, 0), (0, -r), (-r, 0), (0, r)]

            def kernel(z, w):
                overlap = z[0]*w[0]+z[1]*w[1]
                return (1+overlap)**3 if compact else 1/(1-overlap)**3

            # Equal diagonal norms: this is normalization of section vectors,
            # not a replacement of the maintained kernel.
            diag = kernel(labels[0], labels[0])
            gram = [[kernel(z, w)/diag for w in labels] for z in labels]
            a = 1/(1+x)**3 if compact else (1-x)**3
            b = ((1-x)/(1+x))**3
            row = (F(1), a, b, a)
            for j in range(4):
                for k in range(4):
                    check(gram[j][k] == row[(k-j) % 4], 'exact_kernel_orbit_gram')
            eigen = (1+2*a+b, 1-b, 1-2*a+b, 1-b)
            for value in eigen:
                check(value > 0, 'exact_orbit_gram_positivity')
            check(sum(eigen) == 4, 'exact_orbit_weight_normalization')
            check(det(gram) == (1-b)**2*((1+b)**2-4*a*a), 'exact_orbit_gram_determinant')
            lam2 = 6*x*x/(1+x)**3 if compact else 2*x*x*(x**4-3*x*x+6)/(1+x)**3
            check(eigen[2] == lam2, 'exact_smallest_sector_formula')
            probs = [v/4 for v in eigen]
            for z in (F(3, 2), F(2), F(3), F(-2)):
                # Pair the conjugate i,-i roots before evaluating in rationals.
                spectral = probs[0]/(z-1)+probs[2]/(z+1)+2*probs[1]*z/(z*z+1)
                rational = (z**3+a*z*z+b*z+a)/(z**4-1)
                check(spectral == rational, 'exact_cyclic_resolvent')
                shift = [[F(int(j == (k+1) % 4)) for k in range(4)] for j in range(4)]
                zm = [[z*int(j == k)-shift[j][k] for k in range(4)] for j in range(4)]
                check(det(zm) == z**4-1, 'exact_cyclic_characteristic')
            for j in range(4):
                for k in range(4):
                    # Q transports both retained labels, including normalization.
                    check(gram[(j+1)%4][(k+1)%4] == gram[j][k], 'exact_full_return_covariance')
            records.append({'compact':compact,'radius':str(r),'a':str(a),'b':str(b),
                            'sector_weights':[str(p) for p in probs]})

    exponents = [(a, b) for a in range(4) for b in range(4-a)]
    weights = [a-b for a,b in exponents]
    check(Counter(weights) == Counter({-3:1,-2:1,-1:2,0:2,1:2,2:1,3:1}), 'exact_compact_hamiltonian_weights')
    poly = [1]
    for weight in weights:
        poly = mulpoly(poly, [-weight, 1])
    target = [0, 0, 1]
    for square in (1, 1, 4, 9):
        target = mulpoly(target, [-square, 0, 1])
    check(poly == target, 'exact_compact_hamiltonian_characteristic')
    check(Counter(w % 4 for w in weights) == Counter({0:2,1:3,2:2,3:3}), 'exact_compact_event_weights')
    differences = Counter(a-b for a in weights for b in weights)
    expected_differences = {0:16,1:14,2:12,3:8,4:5,5:2,6:1}
    for k in range(-6,7):
        check(differences[k] == expected_differences[abs(k)], 'exact_section_pair_weights')
    check(Counter((a-b) % 4 for a in weights for b in weights) == Counter({0:26,1:24,2:26,3:24}),
          'exact_section_pair_event_weights')
    for a,b in exponents:
        degree = a+b
        cplus = F(math.factorial(3),math.factorial(a)*math.factorial(b)*math.factorial(3-degree))
        cminus = F(math.factorial(degree+2),2*math.factorial(a)*math.factorial(b))
        check(cminus/cplus == (1,1,2,10)[degree], 'exact_common_finite_metric_ratio')

    def ladder(poly, axis, p):
        result = Counter()
        for (a,b), value in poly.items():
            if axis == 0:
                result[a+1,b] += value*(a+b+p)
                if a:
                    result[a-1,b] -= value*a
            else:
                result[a,b+1] += value*(a+b+p)
                if b:
                    result[a,b-1] -= value*b
        return {key:value for key,value in result.items() if value}

    def difference(left,right):
        return {key:left.get(key,0)-right.get(key,0) for key in left.keys() | right.keys()
                if left.get(key,0) != right.get(key,0)}

    for p in (3,-3):
        for a in range(6):
            for b in range(6):
                mono = {(a,b):1}
                bracket = difference(ladder(ladder(mono,1,p),0,p),ladder(ladder(mono,0,p),1,p))
                target = {}
                if a: target[a-1,b+1] = -a
                if b: target[a+1,b-1] = b
                check(bracket == target, 'exact_polynomial_return_commutator')
    for a,b in exponents:
        for axis in (0,1):
            check(all(i+j <= 3 for i,j in ladder({(a,b):1},axis,-3)), 'exact_compact_generator_closure')
    for z in (1.2+0.4j, 2-0.3j, -1.4+0.6j):
        actual = 1 + 0j
        for weight in weights:
            actual *= z - (1, -1j, -1, 1j)[weight % 4]
        close(actual, (z-1)**2*(z+1)**2*(z*z+1)**3, 'numeric_compact_event_characteristic')

    def density(g):
        return (1+g*g)/(4*math.cosh(math.pi*g/2))

    for t in (0, 0.2, 0.7, 1.1, 2.0):
        value = simpson(lambda g: math.cos(t*g)*density(g), 24, 24000)
        refined = simpson(lambda g: math.cos(t*g)*density(g), 28, 28000)
        close(value, math.cosh(t)**-3, 'numeric_native_boost_fourier')
        close(value, refined, 'numeric_native_boost_fourier_refinement')
    for t in (0.1, 0.4, 0.9):
        for s in (-0.6, 0.2, 0.7):
            for d in range(4):
                angle = (1, 0, -1, 0)[d]
                r, q = math.tanh(t), math.tanh(s)
                from_kernel = ((1-r*r)*(1-q*q))**1.5/(1-angle*r*q)**3
                from_group = (math.cosh(t)*math.cosh(s)-angle*math.sinh(t)*math.sinh(s))**-3
                close(from_kernel, from_group, 'numeric_mixed_boost_return_kernel')

    # Noncommutativity: conjugating a boost by the actual quarter return
    # rotates its label axis. Thus no scalar boost recurrence is inserted.
    for t in (0.2, 0.7, 1.2):
        a, b = math.cosh(t)**-6, math.cosh(2*t)**-3
        close(1-2*a+b, 2*math.tanh(t)**4*(math.tanh(t)**8-3*math.tanh(t)**4+6)/(1+math.tanh(t)**2)**3,
              'numeric_boost_orbit_sector')
    result = {'date':'2026-10-24','status':'passed','counts':dict(counts),
              'exact_checks':sum(v for k,v in counts.items() if k.startswith('exact_')),
              'floating_checks':sum(v for k,v in counts.items() if k.startswith('numeric_')),
              'total_checks':sum(counts.values()),'maximum_relative_errors':errors,
              'coherent_orbits':records,
              'compact_hamiltonian_polynomial_coefficients':poly,
              'scope':'Calculated from the maintained degree-three kernels and actual quarter return; boost tests use its explicit weighted section action. No arithmetic quotient, Eisenstein representation, zeta zeros, or trace-class condition supplied.'}
    path=ROOT/'verification/drk-return-spectrum-diagnostics.json'
    path.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:result[k] for k in ('status','total_checks','exact_checks','floating_checks','maximum_relative_errors')},indent=2))


if __name__ == '__main__':
    run()
