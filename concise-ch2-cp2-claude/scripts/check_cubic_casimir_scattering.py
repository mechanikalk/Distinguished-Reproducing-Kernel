#!/usr/bin/env python3
"""Exact cubic section-pair Casimir calculation and floating phase diagnostics.

All matrix entries, commutators, symbol intertwinings and spectral projectors
are checked over Fraction, without guessed eigenvectors or float eigensolvers.
Gamma comparisons use the existing Lanczos implementation and are numerical
diagnostics, not interval certificates. Neither part identifies arithmetic
zeros with spectral states or constructs an infinite-dimensional completion.
"""

import argparse
import cmath
from collections import Counter
from fractions import Fraction as Q
import hashlib
import json
import math
from pathlib import Path
import re

from check_zeta_gamma_transport import log_gamma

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


def gamma_ratio(a, t):
    return cmath.exp(log_gamma(a-1j*t)-log_gamma(a+1j*t))


def geometric_phase(tau):
    # Recurrence avoids evaluating Gamma at its pole as tau approaches zero.
    # This is B/A, with continuous limiting value -1 at zero.
    return -gamma_ratio(1, 2*tau)/gamma_ratio(1, tau)**2


def gaussian_phase(gamma):
    return cmath.exp(2j*gamma*math.log(math.pi))*gamma_ratio(0.5, gamma)


def run_floating():
    tolerance = 2e-11
    rows = []
    # Match arithmetic s=1/2+i*gamma to nu=-1+2i*gamma: tau=2*gamma.
    linear_slope = 2*(0.5772156649015329+math.log(4*math.pi))
    for gamma in (0.01, 0.05, 0.1, 0.5, 1, 2, 5):
        tau = 2*gamma
        actual = geometric_phase(tau)
        direct = cmath.exp(log_gamma(-2j*tau)+2*log_gamma(1+1j*tau)
                           -log_gamma(2j*tau)-2*log_gamma(1-1j*tau))
        arithmetic = gaussian_phase(gamma)
        normalized_geo = -actual
        normalized_arithmetic = arithmetic*cmath.exp(-1j*linear_slope*gamma)
        assert abs(actual-direct) < tolerance
        assert abs(abs(actual)-1) < tolerance
        assert abs(actual*geometric_phase(-tau)-1) < tolerance
        assert abs(abs(arithmetic)-1) < tolerance
        radial_amplitude_sq = math.exp(2*(log_gamma(2j*tau)-2*log_gamma(1+1j*tau)).real)
        radial_amplitude_formula = math.tanh(math.pi*tau)/(4*math.pi*tau**3)
        arithmetic_amplitude_sq = math.exp(-math.log(math.pi)+2*log_gamma(0.5+1j*gamma).real)
        arithmetic_amplitude_formula = 1/math.cosh(math.pi*gamma)
        assert abs(radial_amplitude_sq/radial_amplitude_formula-1) < tolerance
        assert abs(arithmetic_amplitude_sq/arithmetic_amplitude_formula-1) < tolerance
        rows.append({'arithmetic_gamma': gamma, 'radial_tau': tau,
                     'geometric_phase': [actual.real, actual.imag],
                     'gaussian_phase': [arithmetic.real, arithmetic.imag],
                     'geometric_coefficient_absolute_square': radial_amplitude_sq,
                     'arithmetic_completion_absolute_square': arithmetic_amplitude_sq,
                     'phase_defect_after_sign_and_linear_matching': abs(normalized_geo-normalized_arithmetic),
                     'recurrence_formula_error': abs(actual-direct)})
    assert rows[2]['phase_defect_after_sign_and_linear_matching'] > 0.02
    return {
        'scope': 'Floating Lanczos diagnostics; not rigorous interval certificates.',
        'tolerance': tolerance,
        'parameter_identification': 'nu=2s-2, s=1/2+i*gamma, tau=2*gamma',
        'geometric_phase': 'S_geo(tau)=Gamma(-2i*tau)Gamma(1+i*tau)^2/[Gamma(2i*tau)Gamma(1-i*tau)^2]',
        'gaussian_archimedean_phase': 'G(gamma)=pi^(2i*gamma)Gamma(1/2-i*gamma)/Gamma(1/2+i*gamma)',
        'geometric_spectral_weight': '|A(-1+i*tau)|^(-2)=4*pi*tau^3*coth(pi*tau), up to transform normalization.',
        'arithmetic_completion_weight': '|pi^(-s)Gamma(s)|^2=sech(pi*gamma), s=1/2+i*gamma.',
        'threshold_convention': 'S_geo is evaluated by its meromorphic continuation with limit -1 at tau=0. Individual A/B coefficients diverge there; this is not Lean totalized Gamma(0).',
        'small_frequency_comparison': {
            'geometric_log_after_sign': 'log(-S_geo(2gamma))=-32i*zeta(3)*gamma^3+384i*zeta(5)*gamma^5+O(gamma^7)',
            'gaussian_log': 'log G=2i*(EulerGamma+log(4pi))*gamma-(14/3)i*zeta(3)*gamma^3+(62/5)i*zeta(5)*gamma^5+O(gamma^7)',
            'residual_cubic': '-(82/3)i*zeta(3)*gamma^3',
            'meaning': 'At fixed frequency identification, a constant sign and linear phase cannot make these analytic phases equal.',
            'status': 'Analytic consequence of the convergent log-Gamma series near zero; recorded separately from the Lean theorem audit.',
        },
        'probes': rows,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--json', type=Path,
                        default=ROOT/'checks/cubic-casimir-scattering-diagnostics.json')
    args = parser.parse_args()
    exact, floating = run_exact(), run_floating()
    sources = [Path(__file__).resolve(), ROOT/'scripts/check_zeta_gamma_transport.py',
               ROOT/'Drk/Papers/NoFreeParameters/CompactCubicSections.lean']
    result = {'status': 'passed', 'date': '2026-10-24', 'exact': exact,
              'floating': floating,
              'references': {
                  'compact_symbols': 'https://arxiv.org/pdf/hep-th/0103023',
                  'hypergeometric_connection': 'https://dlmf.nist.gov/15.8.E2',
                  'log_gamma_series': 'https://dlmf.nist.gov/5.7.E3',
                  'gamma_recurrence_duplication': 'https://dlmf.nist.gov/5.5',
              },
              'sources': {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}}
    args.json.parent.mkdir(parents=True, exist_ok=True)
    args.json.write_text(json.dumps(result, indent=2)+'\n')
    print('PASS:', sum(exact['checks'].values()), 'exact rational checks;', len(floating['probes']), 'floating phase probes.')
    print('Section Casimir=6; section-pair Casimir bands 0,3,8,15 with multiplicities 1,8,27,64.')
    print('Report:', args.json.resolve())


if __name__ == '__main__':
    main()
