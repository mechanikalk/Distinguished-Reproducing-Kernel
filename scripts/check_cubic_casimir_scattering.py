#!/usr/bin/env python3
"""Exact native compact cubic section-pair Casimir diagnostics.

Matrix entries, commutators, coherent symbols and spectral projectors are
calculated over rational arithmetic. No radial Gamma scattering formula or
arithmetic spectral parameter is supplied.
"""

import argparse
from collections import Counter
from fractions import Fraction as Q
import hashlib
import json
import math
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[1]


def zero(n):
    return [{} for _ in range(n)]


def identity(n):
    return [{i: Q(1)} for i in range(n)]


def add(a, b):
    out = []
    for ar, br in zip(a, b, strict=True):
        row = ar.copy()
        for j, value in br.items():
            row[j] = row.get(j, Q(0)) + value
            if not row[j]:
                del row[j]
        out.append(row)
    return out


def scale(c, a):
    return [{j: c * v for j, v in row.items() if c * v} for row in a]


def multiply(a, b):
    out = []
    for ar in a:
        row = {}
        for k, v in ar.items():
            for j, w in b[k].items():
                row[j] = row.get(j, Q(0)) + v * w
        out.append({j: v for j, v in row.items() if v})
    return out


def bracket(a, b):
    return add(multiply(a, b), scale(-1, multiply(b, a)))


def trace(a):
    return sum((row.get(i, Q(0)) for i, row in enumerate(a)), Q(0))


def put(matrix, i, j, v):
    matrix[i][j] = matrix[i].get(j, Q(0)) + v
    if not matrix[i][j]:
        del matrix[i][j]


def weighted_adjoint_equal(a, b, metric):
    return all(metric[i] * a[i].get(j, 0) == metric[j] * b[j].get(i, 0)
               for i in range(len(a)) for j in range(len(a)))


def checked_basis():
    source = ROOT / 'Drk/Papers/NoFreeParameters/CompactCubicSections.lean'
    text = source.read_text()
    arrays = {}
    for name in ('firstDegree', 'secondDegree', 'weights'):
        match = re.search(r'def ' + name + r'[^\n]*:= !\[([^\]]+)\]', text)
        if match is None:
            raise AssertionError(f'Cannot read the actual Lean basis: {name}')
        arrays[name] = [int(v.strip()) for v in match.group(1).split(',')]
    exponents = [(3-a-b, a, b) for a, b in
                 zip(arrays['firstDegree'], arrays['secondDegree'], strict=True)]
    expected = {(a, b, 3-a-b) for a in range(4) for b in range(4-a)}
    assert len(exponents) == 10 and set(exponents) == expected
    weights = [math.factorial(3) // math.prod(math.factorial(x) for x in e)
               for e in exponents]
    assert weights == arrays['weights']
    return exponents, weights


def cubic_generators(exponents):
    index = {e: i for i, e in enumerate(exponents)}
    generators = {}
    for a in range(3):
        for b in range(3):
            matrix = zero(10)
            for col, e in enumerate(exponents):
                if e[b]:
                    target = list(e)
                    target[a] += 1
                    target[b] -= 1
                    put(matrix, index[tuple(target)], col, Q(e[b]))
            generators[a, b] = matrix
    return generators


def adjoint_action(e):
    matrix = zero(100)
    # Matrix units E_(i,j) use row-major index 10*i+j.
    for i in range(10):
        for j in range(10):
            col = 10*i+j
            for r in range(10):
                put(matrix, 10*r+j, col, e[r].get(i, Q(0)))
            for k, value in e[j].items():
                put(matrix, 10*i+k, col, -value)
    return matrix


def symbol_derivative(exponents, a, b):
    """Z_a d_b - conjugate(Z_b) conjugate(d_a), independently on polynomials."""
    index = {e: i for i, e in enumerate(exponents)}
    matrix = zero(100)
    for i, e in enumerate(exponents):
        for j, f in enumerate(exponents):
            col = 10*i+j
            if e[b]:
                target = list(e)
                target[a] += 1
                target[b] -= 1
                put(matrix, 10*index[tuple(target)]+j, col, Q(e[b]))
            if f[a]:
                target = list(f)
                target[b] += 1
                target[a] -= 1
                put(matrix, 10*i+index[tuple(target)], col, -Q(f[a]))
    return matrix


def run_exact():
    checks = Counter()

    def require(condition, category):
        if not condition:
            raise AssertionError(category)
        checks[category] += 1

    exponents, weights = checked_basis()
    e = cubic_generators(exponents)
    metric = [Q(1, w) for w in weights]
    for a in range(3):
        for b in range(3):
            require(weighted_adjoint_equal(e[a, b], e[b, a], metric),
                    'exact_kernel_metric_adjoint')
            for c in range(3):
                for d in range(3):
                    rhs = add(scale(int(b == c), e[a, d]), scale(-int(a == d), e[c, b]))
                    require(bracket(e[a, b], e[c, d]) == rhs, 'exact_gl3_bracket')
    degree = zero(10)
    section_casimir = zero(10)
    for a in range(3):
        degree = add(degree, e[a, a])
        for b in range(3):
            section_casimir = add(section_casimir, scale(Q(1, 2), multiply(e[a, b], e[b, a])))
    section_casimir = add(section_casimir, scale(-Q(1, 6), multiply(degree, degree)))
    require(degree == scale(3, identity(10)), 'exact_homogeneous_degree')
    require(section_casimir == scale(6, identity(10)), 'exact_section_casimir')

    ad = {key: adjoint_action(value) for key, value in e.items()}
    deriv = {key: symbol_derivative(exponents, *key) for key in e}
    # N_A(Z)=sum_(i,j) w_j A_ij Z^e_i conjugate(Z)^e_j.
    symbol = [{10*i+j: Q(weights[j])} for i in range(10) for j in range(10)]
    inverse_symbol = [{10*i+j: Q(1, weights[j])} for i in range(10) for j in range(10)]
    require(multiply(symbol, inverse_symbol) == identity(100), 'exact_symbol_coefficient_isomorphism')
    casimir = zero(100)
    differential_casimir = zero(100)
    for a in range(3):
        for b in range(3):
            require(multiply(symbol, ad[a, b]) == multiply(deriv[a, b], symbol),
                    'exact_symbol_generator_intertwining')
            casimir = add(casimir, scale(Q(1, 2), multiply(ad[a, b], ad[b, a])))
            differential_casimir = add(differential_casimir,
                                      scale(Q(1, 2), multiply(deriv[a, b], deriv[b, a])))
    require(multiply(symbol, casimir) == multiply(differential_casimir, symbol),
            'exact_symbol_casimir_intertwining')
    end_metric = [Q(weights[j], weights[i]) for i in range(10) for j in range(10)]
    require(weighted_adjoint_equal(casimir, casimir, end_metric), 'exact_casimir_self_adjoint')

    eigenvalues = [0, 3, 8, 15]
    multiplicities = [1, 8, 27, 64]
    projectors = []
    for eigenvalue, multiplicity in zip(eigenvalues, multiplicities, strict=True):
        projector = identity(100)
        for other in eigenvalues:
            if other != eigenvalue:
                factor = add(casimir, scale(-other, identity(100)))
                projector = scale(Q(1, eigenvalue-other), multiply(projector, factor))
        require(multiply(projector, projector) == projector, 'exact_spectral_projector_idempotence')
        require(multiply(casimir, projector) == scale(eigenvalue, projector),
                'exact_spectral_projector_eigenvalue')
        require(trace(projector) == multiplicity, 'exact_projector_rank_from_trace')
        require(weighted_adjoint_equal(projector, projector, end_metric),
                'exact_spectral_projector_self_adjoint')
        projectors.append(projector)
    total = zero(100)
    for i, p in enumerate(projectors):
        total = add(total, p)
        for j in range(i):
            require(multiply(p, projectors[j]) == zero(100), 'exact_distinct_projector_orthogonality')
    require(total == identity(100), 'exact_projector_exhaustion')
    require(trace(casimir) == 1200, 'exact_casimir_trace')
    return {
        'checks': dict(checks),
        'basis_homogeneous_exponents': exponents,
        'kernel_multinomial_weights': weights,
        'coefficient_metric_diagonal': [str(v) for v in metric],
        'section_casimir': 6,
        'operator_space_dimension': 100,
        'operator_casimir_definition': 'C(A)=(1/2) sum_(a,b) [E_ab,[E_ba,A]]; E_ab=Z_a partial_b.',
        'symbol_numerator': 'N_A(Z)=sum_(i,j) w_j A_ij Z^e_i conjugate(Z)^e_j',
        'normalized_symbol': 'sigma_A([Z])=N_A(Z)/(sum_a |Z_a|^2)^3',
        'symbol_derivative': 'D_ab=Z_a partial_b-conjugate(Z_b) conjugate(partial_a); D_ab preserves denominator.',
        'bands': [{'ell': ell, 'eigenvalue': value, 'multiplicity': mult}
                  for ell, (value, mult) in enumerate(zip(eigenvalues, multiplicities, strict=True))],
        'characteristic_polynomial': 'X*(X-3)^8*(X-8)^27*(X-15)^64',
        'projector_formula': 'P_lambda=product_(mu!=lambda)(C-mu I)/(lambda-mu)',
        'method': 'Exact rational matrices and explicit orthogonal spectral projectors, not numerical diagonalization.',
        'scope': 'Finite cubic-pair scalar bands. Does not assert all scalar L2 modes or an arithmetic spectrum.',
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--json', type=Path,
                        default=ROOT/'verification/cubic-casimir-scattering-diagnostics.json')
    args = parser.parse_args()
    exact = run_exact()
    sources = [Path(__file__).resolve(),
               ROOT/'Drk/Papers/NoFreeParameters/CompactCubicSections.lean']
    result = {'status': 'passed', 'date': '2026-10-24', 'exact': exact,
              'sources': {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}}
    args.json.parent.mkdir(parents=True, exist_ok=True)
    args.json.write_text(json.dumps(result, indent=2)+'\n')
    print('PASS:', sum(exact['checks'].values()), 'exact rational checks.')
    print('Section Casimir=6; section-pair Casimir bands 0,3,8,15 with multiplicities 1,8,27,64.')
    print('Report:', args.json.resolve())


if __name__ == '__main__':
    main()
