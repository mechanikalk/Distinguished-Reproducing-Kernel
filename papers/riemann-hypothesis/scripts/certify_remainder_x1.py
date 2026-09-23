#!/usr/bin/env python3
"""Arb certificate for the full support-width-one Weil form.

Uses only the exact Gamma, endpoint, and norm-2 prime-edge coefficients.
The certificate proves a sufficient Schur bound, including all omitted
sine modes. It is not an RH proof or a compact-transport identification.
Requires python-flint 0.8.0 or a compatible release.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import time

from flint import arb, acb, arb_mat, ctx


def ldl_positive(matrix):
    """Certify pivots for a matrix independently known to be symmetric."""
    size = matrix.nrows()
    lower = [[arb(0) for _ in range(size)] for _ in range(size)]
    pivots = []
    for i in range(size):
        pivot = matrix[i, i] - sum((lower[i][j]**2 * pivots[j] for j in range(i)), arb(0))
        if not pivot > 0:
            raise ArithmeticError(f'Unverified positive pivot {i}: {pivot}')
        pivots.append(pivot)
        lower[i][i] = arb(1)
        for k in range(i + 1, size):
            lower[k][i] = (matrix[k, i] - sum(
                (lower[k][j] * pivots[j] * lower[i][j] for j in range(i)), arb(0))) / pivot
    return pivots


class WidthOne:
    def __init__(self, terms):
        self.pi = arb.pi()
        self.log2 = arb.const_log2()
        self.r = (arb(-1) / 2).exp()
        self.edge = self.log2 / arb(2).sqrt()
        self.terms = terms
        self.a = [arb(2*j + 1)/2 for j in range(terms)]
        self.exp_a = [(-a).exp() for a in self.a]
        first = arb(2*terms + 1)/2
        self.tail_factor = (-first).exp() / (1 - arb(-1).exp())
        self.first = first
        self.data = {}

    def mode(self, n):
        if n not in self.data:
            k = n * self.pi
            parity = -1 if n % 2 else 1
            sk = self.pi * (self.pi*k).tanh() / (2*k)
            ap = arb(2).sqrt() * (arb(-1)/4).exp() * k * (
                1-parity*(arb(1)/2).exp()) / (k*k+arb(1)/4)
            am = arb(2).sqrt() * (arb(1)/4).exp() * k * (
                1-parity*(arb(-1)/2).exp()) / (k*k+arb(1)/4)
            self.data[n] = (k,parity,sk,ap,am,(k*self.log2).sin(),(k*self.log2).cos())
        return self.data[n]

    def translation(self, m, n):
        """Exact compressed tau_log2 + tau_-log2 coefficient."""
        k,pm,_,_,_,sink,cosk = self.mode(m)
        h,pn,_,_,_,sinh,_ = self.mode(n)
        if pm != pn:
            return arb(0)
        if m == n:
            return 2*((1-self.log2)*cosk+sink/k)
        return 4*(h*sink-k*sinh)/(h*h-k*k)

    def block(self, rows, columns):
        """Enclose exact Q entries, including the Gamma-series remainder."""
        nr, nc = len(rows), len(columns)
        answer = arb_mat(nr,nc)
        left = arb_mat(nr,self.terms)
        right = arb_mat(self.terms,nc)
        for i,m in enumerate(rows):
            k,_,_,_,_,_,_ = self.mode(m)
            for j,a in enumerate(self.a):
                left[i,j] = k/(a*a+k*k)
        for i,n in enumerate(columns):
            h,_,_,_,_,_,_ = self.mode(n)
            for j,a in enumerate(self.a):
                right[j,i] = self.exp_a[j]*h/(a*a+h*h)
        exp_correction = left*right
        for i,m in enumerate(rows):
            k,pm,sk,ap,am,_,_ = self.mode(m)
            for j,n in enumerate(columns):
                h,pn,sh,bp,bm,_,_ = self.mode(n)
                if pm != pn:
                    answer[i,j] = 0
                    continue
                if m == n:
                    hh = self.pi*(self.pi*k).tanh()/(4*k**3)
                    hh -= self.pi**2/((self.pi*k).cosh()**2*4*k*k)
                    diagonal = 2*(acb(arb(1)/2,k).digamma().real-self.pi.log())
                else:
                    hh = (sk-sh)/(h*h-k*k)
                    diagonal = arb(0)
                value = diagonal-4*k*h*hh+4*pm*exp_correction[i,j]
                value += ap*bm+am*bp-self.edge*self.translation(m,n)
                # Exact positive denominator bounds, not an empirical
                # rounding tolerance. This encloses the infinite series.
                tail = 4*k*h*self.tail_factor/self.first**4
                if m != n:
                    sharper = 4*k/h*self.tail_factor/self.first**2
                    tail = min(tail.upper(),sharper.upper())
                answer[i,j] = value + arb(0,tail.upper())
        return answer

    def tail_coercivity(self, low):
        k = (low+1)*self.pi
        w = 2*(acb(arb(1)/2,k).digamma().real-self.pi.log())
        boundary = (1+self.r)*(self.pi+arb(2)/3)
        endpoint = 2*(arb(1)/2).sinh()-1
        # log(2) < 1 < 2log(2): every translation chain has length <= 2.
        assert self.log2 < 1 and 2*self.log2 > 1
        return w-boundary-self.edge-endpoint

    def cross_row_bound(self, m):
        """Return C_m with |Q_mn| <= C_m/n for n >= 2m, n != m."""
        ep_factor = 2*arb(2).sqrt()/self.pi*(arb(1)/4).cosh()
        _,_,_,ap,am,_,_ = self.mode(m)
        c = (1+self.r)*(2+4/(self.pi**2*m))
        c += 32/(3*self.pi)*self.edge
        return c+ep_factor*(abs(ap)+abs(am))

    def uncomputed_cross_bound(self, low, last):
        if last < 2*low:
            raise ValueError('last must be at least twice low')
        total = sum((self.cross_row_bound(m)**2 for m in range(1,low+1)), arb(0))
        return (total/last).upper()


def certify(low=64,last=8192,terms=24,bits=128,margin='1/100',batch=512):
    if low < 1 or last < 2*low or terms < 1 or bits < 64 or batch < 1:
        raise ValueError('Invalid certificate parameters')
    ctx.prec = bits
    started = time.monotonic()
    model = WidthOne(terms)
    b = arb(5)/3
    lower = model.tail_coercivity(low)
    if not lower > b+arb(3)/100:
        raise ArithmeticError(f'Tail bound does not exceed 5/3 + 3/100: {lower}')
    eps = model.uncomputed_cross_bound(low,last)
    positive_margin = arb(margin)
    if not positive_margin > 0:
        raise ValueError('Certificate margin must be positive')
    all_pivots=[]
    # Reflection makes these independent exact blocks.
    for parity in (1,0):
        rows=[m for m in range(1,low+1) if m%2==parity]
        q=model.block(rows,rows)
        cross_gram=arb_mat(len(rows),len(rows))
        columns=[n for n in range(low+1,last+1) if n%2==parity]
        for offset in range(0,len(columns),batch):
            block=model.block(rows,columns[offset:offset+batch])
            cross_gram += block*block.transpose()
        schur=q-cross_gram/b
        for i in range(len(rows)):
            schur[i,i] -= eps/b+positive_margin
        pivots=ldl_positive(schur)
        all_pivots.extend(pivots)
        print(f'parity {parity}: {len(pivots)} certified positive pivots',flush=True)
    return {
        'support_width':'1', 'nonzero_prime_edge_norms':[2],
        'low_modes':low, 'last_explicit_cross_mode':last,
        'gamma_terms':terms, 'precision_bits':bits,
        'tail_coercivity_enclosure':str(lower), 'chosen_tail_bound':'5/3',
        'verified_tail_excess':'3/100',
        'uncomputed_cross_squared_norm_upper':str(eps),
        'verified_finite_schur_margin':margin,
        'minimum_ldl_pivot_lower':str(min(p.lower() for p in all_pivots)),
        'positive_ldl_pivots':[str(p) for p in all_pivots],
        'interval_arithmetic':True, 'all_sine_modes_accounted_for':True,
        'arithmetic_zeros_used':False, 'positivity_enforced':False,
        'compact_transport_constructed':False,
        'seconds':time.monotonic()-started,
    }


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--low-modes',type=int,default=64)
    parser.add_argument('--last-column',type=int,default=8192)
    parser.add_argument('--terms',type=int,default=24)
    parser.add_argument('--bits',type=int,default=128)
    parser.add_argument('--margin',default='1/100')
    parser.add_argument('--json',type=Path)
    args=parser.parse_args()
    result=certify(args.low_modes,args.last_column,args.terms,args.bits,args.margin)
    print(json.dumps(result,indent=2))
    if args.json:
        args.json.write_text(json.dumps(result,indent=2)+'\n')
