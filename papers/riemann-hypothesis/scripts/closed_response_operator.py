#!/usr/bin/env python3
"""Full mixed-Gram and transport-leakage diagnostics, not a global RH operator.

The numerical quadrature uses the exact arithmetic form on a compactly
supported smooth packet. It is not an interval certificate or a derivation
of compact-kernel transport. All cross terms are retained.
"""

import argparse
import json
from pathlib import Path

import numpy as np
from numpy.polynomial.legendre import legval

from audit_joint_gram import digamma


def joint_closure(g, m, b):
    """Gram matrix in the ordered columns (F-E, E), with b = F*E."""
    return np.block([[g-b-b.conj().T+m, b-m], [b.conj().T-m, m]])


def kernel_remainder(f, e):
    """Orthogonal residual, without replacing the given mixed block."""
    m = e.conj().T @ e
    b = f.conj().T @ e
    projection_f = e @ np.linalg.solve(m, b.conj().T)
    return f-projection_f, b-m


def response_compression(q, h, k):
    """q=<g,g>, h=<g,Pg>, k=<Pg,Pg> in the exact response form."""
    for name, matrix in [('q', q), ('h', h), ('k', k)]:
        if not np.allclose(matrix, matrix.conj().T, rtol=1e-11, atol=1e-10):
            raise ValueError(f'{name} is not Hermitian')
    values, vectors = np.linalg.eigh(q)
    if values[0] <= 0:
        raise ValueError('No positive packet Gram matrix; no clipping permitted')
    inverse_root = (vectors / np.sqrt(values)) @ vectors.conj().T
    response = inverse_root @ h @ inverse_root
    leakage = k-h.conj().T @ np.linalg.solve(q, h)
    normalized_leakage = inverse_root @ leakage @ inverse_root
    return response, normalized_leakage


def arithmetic_packet(dimension=4, radius=.9, half_period=32., samples=32768):
    """Fourier quadrature; common support width 2*radius must be below log(13)."""
    if dimension < 1 or not (0 < 2*radius < np.log(13)):
        raise ValueError('Invalid dimension or support width')
    if half_period <= 2*radius or samples < 1024:
        raise ValueError('Insufficient quadrature domain or samples')
    dt = 2*half_period/samples
    t = -half_period + dt*np.arange(samples)
    x = t/radius
    mask = np.abs(x) < 1
    bump = np.zeros_like(t)
    bump[mask] = np.exp(-1/(1-x[mask]**2))
    functions = np.empty((samples, dimension))
    for j in range(dimension):
        coefficients = np.zeros(j+1)
        coefficients[j] = 1
        functions[:, j] = 0
        functions[mask, j] = bump[mask]*legval(x[mask], coefficients)
        functions[:, j] /= np.sqrt(dt*np.dot(functions[:, j], functions[:, j]))
    frequency = 2*np.pi*np.fft.fftfreq(samples, d=dt)
    fourier = dt*np.fft.fft(functions, axis=0)
    # The shared Fourier phase from the grid origin cancels in every pairing.
    multiplier = 2*(digamma(.5+1j*frequency).real-np.log(np.pi))
    norms = []
    for norm, base, multiplicity in [(2,2,1), (4,2,1), (5,5,2), (8,2,1), (9,9,1)]:
        if np.log(norm) < 2*radius:
            norms.append(norm)
            multiplier -= 2*multiplicity*np.log(base)/np.sqrt(norm)*np.cos(frequency*np.log(norm))
    plus = dt*np.exp(t[mask]/2) @ functions[mask]
    minus = dt*np.exp(-t[mask]/2) @ functions[mask]
    pplus, pminus = .5j*plus, -.5j*minus

    def endpoint(ap, am, bp, bm):
        return np.outer(ap.conj(), bm)+np.outer(am.conj(), bp)

    weight = multiplier/(2*half_period)
    derivative = frequency[:, None]*fourier
    q = fourier.conj().T @ (weight[:, None]*fourier) + endpoint(plus, minus, plus, minus)
    h = fourier.conj().T @ (weight[:, None]*derivative) + endpoint(plus, minus, pplus, pminus)
    k = derivative.conj().T @ (weight[:, None]*derivative) + endpoint(pplus, pminus, pplus, pminus)
    return q, h, k, norms


def diagnose(dimension=4, radius=.9, half_period=32., samples=32768):
    q, h, k, norms = arithmetic_packet(dimension, radius, half_period, samples)
    response, leakage = response_compression(q, h, k)
    return {
        'packet_dimension': dimension, 'support_radius': radius,
        'half_period': half_period, 'samples': samples,
        'visible_prime_power_norms': norms,
        'minimum_packet_gram_eigenvalue': float(np.linalg.eigvalsh(q)[0]),
        'response_real': response.real.tolist(), 'response_imag': response.imag.tolist(),
        'compression_eigenvalues': np.linalg.eigvalsh(response).tolist(),
        'normalized_leakage_eigenvalues': np.linalg.eigvalsh(leakage).tolist(),
        'hermitian_residual': float(np.linalg.norm(response-response.conj().T)),
        'transport_off_diagonal_norm': float(np.sqrt(np.linalg.eigvalsh(leakage)[-1])),
        'quadrature_only': True, 'interval_certified': False,
        'compact_kernel_identified': False, 'global_response_derived': False,
        'spectrum_imposed': False, 'off_diagonals_removed': False,
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--dimension', type=int, default=4)
    parser.add_argument('--radius', type=float, default=.9)
    parser.add_argument('--half-period', type=float, default=32.)
    parser.add_argument('--samples', type=int, default=32768)
    parser.add_argument('--json', type=Path)
    args = parser.parse_args()
    result = diagnose(args.dimension, args.radius, args.half_period, args.samples)
    encoded = json.dumps(result, indent=2)+'\n'
    print(encoded, end='')
    if args.json:
        args.json.write_text(encoded)
