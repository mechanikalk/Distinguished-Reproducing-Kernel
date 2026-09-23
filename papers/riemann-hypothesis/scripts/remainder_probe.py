"""Low/high mode exploration of the arithmetic orthogonal remainder.

This probe is NOT an interval certificate and does not construct a compact
transport intertwiner. It tests a sufficient finite-window Schur bound.
"""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
import sys

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from audit_joint_gram import blocks, edges, endpoints, digamma


def gamma_boundary_bound(x):
    return (1 + math.exp(-x / 2)) * (math.pi + 2 * x / 3)


def tail_coercivity(x, low_modes):
    first = (low_modes + 1) * math.pi / x
    w = 2 * (float(digamma(np.array([.5 + 1j * first])).real[0]) - math.log(math.pi))
    adjacency = 0.
    for norm, ell, multiplicity in edges(x):
        # The maximum chain length controls the compressed translation's
        # numerical radius. A whole-line norm of 2 also gives a valid bound.
        length = math.ceil(x / math.log(norm))
        adjacency += 2 * ell * multiplicity / math.sqrt(norm) * math.cos(math.pi / (length + 1))
    return w - gamma_boundary_bound(x) - adjacency - (2 * math.sinh(x / 2) - x)


def rectangular_q(x, rows, columns, terms=48):
    m, n = np.asarray(rows), np.asarray(columns)
    if np.intersect1d(m,n).size:
        raise ValueError('This cross-block probe requires disjoint row and column indices.')
    k, h = m * math.pi / x, n * math.pi / x
    pm, pn = (-1.)**m, (-1.)**n
    same = pm[:, None] == pn[None, :]
    sk = math.pi * np.tanh(math.pi * k) / (2 * k)
    sh = math.pi * np.tanh(math.pi * h) / (2 * h)
    quotient = (sk[:, None] - sh[None, :]) / (h[None, :]**2 - k[:, None]**2)
    q = -4 / x * k[:, None] * h[None, :] * quotient * same
    a = np.arange(terms) + .5
    left = k[:, None] / (a[None, :]**2 + k[:, None]**2)
    right = h[:, None] / (a[None, :]**2 + h[:, None]**2)
    q += 4 / x * (left @ (np.exp(-a*x)[:, None] * right.T)) * pm[:, None] * same

    def a_coeff(indices, frequencies, sign):
        return math.sqrt(2/x) * math.exp(-sign*x/4) * frequencies * (
            1 - (-1.)**indices * math.exp(sign*x/2)) / (frequencies**2 + .25)
    ap, am = a_coeff(m, k, 1), a_coeff(m, k, -1)
    bp, bm = a_coeff(n, h, 1), a_coeff(n, h, -1)
    q += np.outer(ap, bm) + np.outer(am, bp)
    for norm, ell, mult in edges(x):
        shift = math.log(norm)
        if shift >= x:
            continue
        width, midpoint = x-shift, (x+shift)/2
        def translation(kk, hh):
            minus, plus = kk[:, None]-hh[None, :], kk[:, None]+hh[None, :]
            first = width * np.cos(minus*midpoint + hh[None, :]*shift) * np.sinc(minus*width/(2*math.pi))
            second = width * np.cos(plus*midpoint - hh[None, :]*shift) * np.sinc(plus*width/(2*math.pi))
            return (first-second)/x
        q -= ell*mult/math.sqrt(norm)*(translation(k,h)+translation(h,k).T)
    return q


def unresolved_cross_bound(x, low_modes, last_column):
    if last_column < 2 * low_modes:
        raise ValueError('Require last_column >= 2*low_modes.')
    rows = np.arange(1, low_modes + 1)
    ap, am = endpoints(x, low_modes)
    prime_sum = sum(ell*mult/math.sqrt(norm) for norm,ell,mult in edges(x))
    bound_gamma = (1+math.exp(-x/2))*(2+4*x/(math.pi**2*rows))
    bound_edges = 32/(3*math.pi)*prime_sum
    bound_endpoints = 2*math.sqrt(2*x)/math.pi*math.cosh(x/4)*(np.abs(ap)+np.abs(am))
    row_bound = bound_gamma+bound_edges+bound_endpoints
    # sum_{n>K} 1/n^2 <= 1/K. A Frobenius bound suffices here.
    return float(row_bound @ row_bound) / last_column


def probe(x, low_modes, last_column, batch=1024):
    b = tail_coercivity(x, low_modes)
    if b <= 0:
        return {'cutoff':x,'low_modes':low_modes,'tail_lower_bound':b,'passes_sufficient_bound':False}
    _, _, q, analytic_tail, _ = blocks(x, low_modes, terms=96)
    gram = np.zeros_like(q)
    rows=np.arange(1,low_modes+1)
    for start in range(low_modes+1,last_column+1,batch):
        columns=np.arange(start,min(last_column+1,start+batch))
        cross=rectangular_q(x,rows,columns,terms=96)
        gram += cross @ cross.T
    eps=unresolved_cross_bound(x,low_modes,last_column)
    schur=q-gram/b-eps/b*np.eye(low_modes)
    eig=np.linalg.eigvalsh(schur)
    return {'cutoff':x,'low_modes':low_modes,'last_column':last_column,
            'tail_lower_bound':b,'uncomputed_cross_squared_norm_bound':eps,
            'schur_lower_eigenvalue_diagnostic':float(eig[0]),
            'q_min_diagnostic':float(np.linalg.eigvalsh(q)[0]),
            'analytic_gamma_tail_bound':analytic_tail,
            'passes_sufficient_bound':bool(eig[0]>0),
            'roundoff_certified':False,'compact_transport_constructed':False}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cutoff',type=float,default=1.)
    parser.add_argument('--low-modes',type=int,default=64)
    parser.add_argument('--last-column',type=int,default=32768)
    parser.add_argument('--json',type=Path)
    args=parser.parse_args()
    report=probe(args.cutoff,args.low_modes,args.last_column)
    print(json.dumps(report,indent=2))
    if args.json:
        args.json.write_text(json.dumps(report,indent=2)+'\n')
