#!/usr/bin/env python3
"""Audit the local compact-kernel orbit construction and its boundary ambiguity.

The section formulas are exact. Floating-point finite sections only test
the algebra of the embeddings. The scalar separation certificate uses Arb
and an existing all-mode deficiency-norm certificate. No arithmetic roots
are inputs; no global transport identity is asserted.
"""

import argparse
import hashlib
import json
import math
from pathlib import Path

import numpy as np
from flint import arb, ctx

from audit_joint_gram import blocks


def coherent_section(point, grade):
    """Normalized degree-3n coherent vector in the monomial section basis."""
    if not isinstance(grade, int) or grade < 1:
        raise ValueError('Positive integer grade required; grade zero is excluded')
    z = np.asarray(point, dtype=complex)
    if z.shape != (3,) or not np.all(np.isfinite(z)):
        raise ValueError('A finite homogeneous vector in C^3 is required')
    if not np.isclose(np.vdot(z, z), 1., rtol=0, atol=1e-12):
        raise ValueError('Use a unit homogeneous representative')
    degree = 3*grade
    values = []
    for a in range(degree+1):
        for b in range(degree-a+1):
            c = degree-a-b
            factor = math.sqrt(math.comb(degree, a)*math.comb(degree-a, b))
            values.append(factor*z[0]**a*z[1]**b*z[2]**c)
    return np.array(values)


def positive_root(matrix):
    """Positive square root for a finite algebra test, never eigenvalue clipping."""
    matrix = np.asarray(matrix)
    if not np.allclose(matrix, matrix.conj().T, atol=1e-12, rtol=0):
        raise ValueError('Hermitian matrix required')
    eigenvalues, vectors = np.linalg.eigh(matrix)
    if not np.all(eigenvalues > 0):
        raise ValueError('No square root without strict positivity')
    return (vectors*np.sqrt(eigenvalues))@vectors.conj().T


def finite_embedding_audit(dimension=32):
    if dimension < 1:
        raise ValueError('Positive dimension required')
    gamma, arithmetic, q, tail, _ = blocks(1., dimension, terms=64)
    droot, eroot = positive_root(q), positive_root(arithmetic)
    zero = np.zeros_like(q)
    # Orthogonal chains at [1:0:0] and [0:1:0], in every positive grade.
    d = np.vstack((droot, zero))
    e = np.vstack((zero, eroot))
    f = d+e
    norm = lambda value: float(np.linalg.norm(value, ord=2))
    return {
        'finite_modes': dimension,
        'D_star_D_minus_Q_norm': norm(d.conj().T@d-q),
        'E_star_D_norm': norm(e.conj().T@d),
        'F_star_E_minus_M_norm': norm(f.conj().T@e-arithmetic),
        'F_star_F_minus_G_norm': norm(f.conj().T@f-gamma),
        'Q_off_diagonal_norm': norm(q-np.diag(np.diag(q))),
        'finite_Q_minimum_eigenvalue': float(np.linalg.eigvalsh(q)[0]),
        'gamma_tail_entry_bound': float(tail),
        'floating_point_algebra_test_only': True,
        'all_mode_positivity_certificate': False,
    }


def faithful_moment_one_bounds(factors=32, bits=160):
    """Outward enclosure for M(1), including all omitted product factors."""
    if factors < 1 or bits < 64:
        raise ValueError('Positive factor count and at least 64 bits required')
    ctx.prec = bits
    radius = arb(1)/4
    product = arb(1)
    for j in range(1, factors+1):
        h = radius/arb(2)**(j+1)
        product *= h*h.cosh()/h.sinh()
    next_h = radius/arb(2)**(factors+2)
    exponent = radius**2/6/arb(4)**factors*(2*next_h).exp()
    # Each real M(1) factor is >= 1; the full relative tail is <= exp(exponent).
    return product.lower(), (product*exponent.exp()).upper()


def certify_separation(certificate_path, factors=32, bits=160):
    """Certify the exact Laplace difference using the inherited norm bounds."""
    path = Path(certificate_path)
    encoded = path.read_bytes()
    previous = json.loads(encoded)
    if previous.get('width') != '1' or not previous.get('all_residual_modes_bounded'):
        raise ValueError('The width-one all-mode deficiency certificate is required')
    if previous.get('target') != 'q_X^(-1) exp(-t)':
        raise ValueError('Wrong deficiency vector in the input certificate')
    ctx.prec = bits
    lower = arb(previous['exact_Q_norm_lower']).lower()
    upper = arb(previous['exact_Q_norm_upper']).upper()
    if not (lower > 0 and upper >= lower):
        raise ValueError('Invalid positive deficiency-norm enclosure')
    mlo, mhi = faithful_moment_one_bounds(factors, bits)
    gaplo = (mlo*mlo/(upper*upper)).lower()
    gaphi = (mhi*mhi/(lower*lower)).upper()
    if not gaplo > 0:
        raise ArithmeticError('Strict separation was not certified')
    return {
        'quantity': 'integral_0^infinity exp(-t) (C_X,0(t)-C_X,pi(t)) dt',
        'exact_formula': 'M(1)^2 / ||q_X^(-1) exp(-t)||_Q^2',
        'width': '1', 'packet_radius': '1/4',
        'M_one_lower': str(mlo), 'M_one_upper': str(mhi),
        'laplace_difference_lower': str(gaplo),
        'laplace_difference_upper': str(gaphi),
        'positive_separation_certified': True,
        'all_product_factors_bounded': True,
        'inherited_all_mode_norm_certificate': path.name,
        'inherited_certificate_sha256': hashlib.sha256(encoded).hexdigest(),
        'inherited_certificate_recomputed_here': False,
        'precision_bits': bits, 'computed_product_factors': factors,
        'same_local_covariance_for_abs_t_less_than': '1/2',
        'same_derivatives_at_zero': 'all orders',
        'arithmetic_zeros_used': False,
        'spectrum_fitted': False,
        'negative_eigenvalues_clipped': False,
        'all_width_transport_constructed': False,
        'compact_geometry_selects_boundary_phase': False,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--certificate', type=Path,
                        default=Path(__file__).with_name('response_deficiency_certificate_refined.json'))
    parser.add_argument('--json', type=Path)
    parser.add_argument('--dimension', type=int, default=32)
    parser.add_argument('--factors', type=int, default=32)
    parser.add_argument('--bits', type=int, default=160)
    args = parser.parse_args()
    result = {
        'boundary_separation_certificate': certify_separation(args.certificate, args.factors, args.bits),
        'finite_section_check': finite_embedding_audit(args.dimension),
    }
    text = json.dumps(result, indent=2)+'\n'
    print(text, end='')
    if args.json:
        args.json.write_text(text)


if __name__ == '__main__':
    main()
