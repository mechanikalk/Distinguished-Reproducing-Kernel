#!/usr/bin/env python3
"""Verified finite joint-Gram admission into actual compact kernel grades.

The full Gamma series and every visible Gaussian prime-ideal power are
included. No zeros, spectral square root of Q, or clipping are used.
Positive Schur pivots certify only the finite test space that was computed.
"""

import argparse
import json
import math
import time
from pathlib import Path

from flint import acb, arb, arb_mat, ctx

from certify_width_transport import Window
from faithful_packet_cancellation import prime_ideal_powers


class ArithmeticWindow(Window):
    """Reuse exact sine coefficients, without the old fixed-prime cutoff.

Only mode(), block(), and the overridden weight() are used. This class
does not supply an infinite-tail coercivity certificate.
"""

    def __init__(self, width, terms=64):
        self.x = arb(width)
        if not self.x > 0 or terms < 1:
            raise ValueError('Positive width and Gamma term count required')
        self.pi = arb.pi()
        self.terms = terms
        self.a = [arb(2*j+1)/2 for j in range(terms)]
        self.exp_a = [(-a*self.x).exp() for a in self.a]
        self.first = arb(2*terms+1)/2
        self.tail_factor = (-self.first*self.x).exp()/(1-(-self.x).exp())
        self.constant = arb(0)
        self.data = {}
        self.weights = {}
        maximum = max(2, math.ceil(math.exp(float(self.x.mid()))) + 2)
        # Verify completeness with Arb rather than trust floating-point exp.
        if not self.x < arb(maximum+1).log():
            raise ArithmeticError('Prime packet completeness bound unresolved')
        self.events = []
        self.edges = []
        self.anchor = arb(0)
        for norm, base, multiplicity in prime_ideal_powers(maximum):
            shift = arb(norm).log()
            if shift > self.x:
                continue
            if not shift < self.x:
                raise ArithmeticError('Width overlaps a prime-power threshold')
            ell = multiplicity*arb(base).log()
            self.events.append((norm, base, multiplicity))
            self.edges.append((norm, shift, ell/arb(norm).sqrt()))
            self.anchor += ell*(1+arb(1)/norm)
        self.alpha = 2*arb.const_euler()+4*arb.const_log2()+2*self.pi.log()

    def weight(self, n):
        if n not in self.weights:
            k = self.mode(n)[0]
            self.weights[n] = 2*(acb(arb(1)/2, k).digamma().real-self.pi.log())
        return self.weights[n]

    def symmetric_translation(self, m, n, edge):
        k, pm, _, _, _, _, _, trigm = self.mode(m)
        h, pn, _, _, _, _, _, trign = self.mode(n)
        if pm != pn:
            return arb(0)
        shift = self.edges[edge][1]
        sink, cosk = trigm[edge]
        sinh, _ = trign[edge]
        if m == n:
            return 2*((1-shift/self.x)*cosk+sink/(self.x*k))
        return 4/self.x*(h*sink-k*sinh)/(h*h-k*k)

    def blocks(self, dimension):
        if dimension < 1:
            raise ValueError('Positive dimension required')
        modes = list(range(1, dimension+1))
        q = self.block(modes, modes)
        m = arb_mat(dimension, dimension)
        for i, row in enumerate(modes):
            _, _, _, ap, am, _, _, _ = self.mode(row)
            for j, col in enumerate(modes):
                if row % 2 != col % 2:
                    # Reflection parity makes the complete M entry exactly zero.
                    continue
                _, _, _, bp, bm, _, _, _ = self.mode(col)
                value = ap*bp+am*bm
                if i == j:
                    value += self.alpha+self.anchor
                for edge, (_, _, weight) in enumerate(self.edges):
                    value += weight*self.symmetric_translation(row, col, edge)
                m[i, j] = value
        # This is the exact analytic identity G=M+Q, not a spectral repair.
        return q+m, m, q


def joint_matrix(g, m):
    """Interleave F_1,E_1,F_2,E_2,... before Schur admission."""
    n = g.nrows()
    result = arb_mat(2*n, 2*n)
    for i in range(n):
        for j in range(n):
            result[2*i, 2*j] = g[i, j]
            result[2*i, 2*j+1] = m[i, j]
            result[2*i+1, 2*j] = m[i, j]
            result[2*i+1, 2*j+1] = m[i, j]
    return result


def admit(matrix):
    """Interval LDL followed by explicit kernel-grade coefficients.

For the real sine packet, columns of C satisfy C^T C=matrix exactly
in exact arithmetic. Row j is the coefficient of Z_0^(3(j+1)).
Zero/uncertain pivots stop the test; they are not certified negatives.
"""
    n = matrix.nrows()
    if matrix.ncols() != n:
        raise ValueError('Square symmetric matrix required')
    for i in range(n):
        for j in range(i):
            if not (matrix[i, j]-matrix[j, i]).contains(0):
                raise ValueError('Incompatible symmetric entries')
    lower = arb_mat(n, n)
    pivots = []
    for i in range(n):
        pivot = matrix[i, i]-sum(
            (lower[i, j]**2*pivots[j] for j in range(i)), arb(0))
        if not pivot > 0:
            raise ArithmeticError(f'Pivot {i+1} not certified positive: {pivot}')
        pivots.append(pivot)
        lower[i, i] = 1
        for k in range(i+1, n):
            lower[k, i] = (matrix[k, i]-sum(
                (lower[k, j]*pivots[j]*lower[i, j] for j in range(i)),
                arb(0)))/pivot
    coefficients = arb_mat(n, n)
    for j, pivot in enumerate(pivots):
        root = pivot.sqrt()
        for i in range(j, n):
            coefficients[j, i] = root*lower[i, j]
    return coefficients, pivots


def check_zero(matrix):
    upper = arb(0)
    for i in range(matrix.nrows()):
        for j in range(matrix.ncols()):
            entry = matrix[i, j]
            if not entry.contains(0):
                raise ArithmeticError(f'Pairing check excludes zero: ({i},{j}): {entry}')
            upper = max(upper, abs(entry).upper())
    return str(upper)


def identify(width='2', dimension=24, terms=128, bits=1024, save_coefficients=False):
    if bits < 64:
        raise ValueError('At least 64 precision bits required')
    ctx.prec = bits
    started = time.monotonic()
    model = ArithmeticWindow(width, terms)
    g, m, q = model.blocks(dimension)
    joint = joint_matrix(g, m)
    c, pivots = admit(joint)
    f = arb_mat(2*dimension, dimension)
    e = arb_mat(2*dimension, dimension)
    for i in range(2*dimension):
        for j in range(dimension):
            f[i, j], e[i, j] = c[i, 2*j], c[i, 2*j+1]
    d = f-e
    errors = {
        'F_star_F_minus_G': check_zero(f.transpose()*f-g),
        'E_star_E_minus_M': check_zero(e.transpose()*e-m),
        'F_star_E_minus_M': check_zero(f.transpose()*e-m),
        'E_star_D': check_zero(e.transpose()*d),
        'D_star_D_minus_Q': check_zero(d.transpose()*d-q),
    }
    result = {
        'width': width, 'sine_modes': dimension, 'joint_columns': 2*dimension,
        'compact_grades': [1, 2*dimension], 'precision_bits': bits,
        'gamma_terms': terms, 'prime_power_events': model.events,
        'minimum_joint_pivot_lower': str(min(p.lower() for p in pivots)),
        'minimum_joint_pivot_approx': float(min(p.lower() for p in pivots)),
        'joint_pivot_enclosures': [str(p) for p in pivots],
        'pairing_error_upper_bounds': errors,
        'finite_joint_admission_certified': True,
        'all_sine_modes_at_this_width_proved': False,
        'unbounded_widths_proved': False,
        'geometric_transport_intertwiner_identified': False,
        'arithmetic_zeros_used': False, 'Q_spectral_square_root_used': False,
        'positivity_enforced': False,
        'seconds': time.monotonic()-started,
    }
    if save_coefficients:
        result['kernel_grade_coefficient_enclosures'] = [
            [str(c[i, j]) for j in range(2*dimension)]
            for i in range(2*dimension)]
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--widths', nargs='+', default=['1', '2', '4', '6', '8'])
    parser.add_argument('--dimension', type=int, default=24)
    parser.add_argument('--terms', type=int, default=128)
    parser.add_argument('--bits', type=int, default=1024)
    parser.add_argument('--coefficients', action='store_true')
    parser.add_argument('--json', type=Path)
    args = parser.parse_args()
    rows = []
    for width in args.widths:
        row = identify(width, args.dimension, args.terms, args.bits, args.coefficients)
        rows.append(row)
        print(f"X={width}, modes={args.dimension}, "
              f"min pivot approximately {row['minimum_joint_pivot_approx']:.6e}, "
              f"{row['seconds']:.2f}s", flush=True)
    if args.json:
        args.json.write_text(json.dumps({'results': rows}, indent=2)+'\n')
    print('Finite joint admission only; no all-width or transport claim.')
