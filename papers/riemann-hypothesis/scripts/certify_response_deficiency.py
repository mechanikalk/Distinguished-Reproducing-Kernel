#!/usr/bin/env python3
"""Arb approximation of the exact width-one response deficiency vector.

f_+ = q_1^(-1) exp(-t), in the arithmetic Q Hilbert space. The error
estimate uses the previously certified split-64 Schur inverse bound,
with tail floor 5/3 and Schur margin 1/100.
It does not certify positivity at unbounded support widths.
"""

import argparse
import json
import time
from pathlib import Path

from flint import arb, arb_mat, ctx

from certify_width_transport import Window


def exponential_mode(model, n, sign=-1):
    k, parity = model.mode(n)[:2]
    a = arb(sign)
    prefactor = (2/model.x).sqrt()*(-a*model.x/2).exp()*(1-parity*(a*model.x).exp())
    return prefactor*k/(k*k+a*a)


def certify(low=128, last=8192, terms=40, bits=160, batch=512):
    if low < 1 or last < 2*max(low,64) or terms < 1 or bits < 64 or batch < 1:
        raise ValueError('Invalid certificate parameters')
    started = time.monotonic()
    ctx.prec = bits
    model = Window('1', terms)
    rows = list(range(1, low+1))
    q = model.block(rows, rows)
    b = arb_mat([[exponential_mode(model, n)] for n in rows])
    enclosure = q.solve(b)
    coefficients = [enclosure[i,0].mid() for i in range(low)]
    c = arb_mat([[v] for v in coefficients])
    full_rows = list(range(1,max(low,64)+1))
    residual_low = [arb(0) for _ in range(64)]
    projected_residual = [arb(0) for _ in range(64)]
    residual_high_square = arb(0)
    for offset in range(1, last+1, batch):
        current = list(range(offset, min(last+1, offset+batch)))
        matrix = model.block(full_rows, current)
        for j,n in enumerate(current):
            residual = exponential_mode(model,n)-sum(
                (coefficients[i]*matrix[i,j] for i in range(low)),arb(0))
            if n <= 64:
                residual_low[n-1] = residual
            else:
                residual_high_square += abs(residual)**2
                for i in range(64):
                    projected_residual[i] += matrix[i,j]*residual
    leading = [model.leading_row(n) for n in full_rows]
    tail_square = arb(0)
    tail_coefficients = []
    for parity in (-1,1):
        prefactor = (2/model.x).sqrt()*(model.x/2).exp()*(1-parity*(-model.x).exp())
        indices = [i for i,n in enumerate(rows) if (-1 if n%2 else 1)==parity]
        v = prefactor*model.x/model.pi-sum(
            (coefficients[i]*leading[i][0] for i in indices),arb(0))
        d = sum((abs(coefficients[i])*leading[i][1] for i in indices),arb(0))
        d += abs(prefactor)*(model.x/model.pi)**3/last
        tail_square += 2*abs(v)**2/last+2*d*d/(3*last**3)
        tail_coefficients.append({'parity':parity,'leading':str(v),'remainder':str(d)})
        for i in range(64):
            if (-1 if (i+1)%2 else 1) != parity:
                continue
            vi,di=leading[i]
            radius=abs(vi*v)/last+(abs(vi)*d+di*abs(v))/(2*last**2)+di*d/(3*last**3)
            projected_residual[i] += arb(0,radius.upper())
    residual_upper = (sum((abs(r)**2 for r in residual_low),arb(0))
                      +residual_high_square+tail_square).upper()
    coercivity = arb(1)/100
    tail_floor=arb(5)/3
    reduced=sum((abs(r-p/tail_floor)**2 for r,p in
                 zip(residual_low,projected_residual)),arb(0))
    error = ((residual_high_square+tail_square)/tail_floor+reduced/coercivity).sqrt().upper()
    approximate_norm = (c.transpose()*q*c)[0,0].sqrt()
    source_pair=(b.transpose()*c)[0,0]
    exact_norm_lower = (abs(source_pair)/approximate_norm).lower()
    exact_norm_upper = (approximate_norm.upper()+error).upper()
    if not exact_norm_lower>0:
        raise ArithmeticError('No positive variational norm lower bound')
    return {
        'width':'1','target':'q_X^(-1) exp(-t)',
        'low_modes':low,'last_residual_mode':last,'gamma_terms':terms,'precision_bits':bits,
        'previously_certified_coercivity':'1/100',
        'inverse_bound_split':64,'inverse_bound_tail_floor':'5/3',
        'inverse_bound_schur_margin':'1/100',
        'residual_l2_squared_upper':str(residual_upper),
        'deficiency_vector_Q_error_upper':str(error),
        'exact_Q_norm_lower':str(exact_norm_lower),'exact_Q_norm_upper':str(exact_norm_upper),
        'coefficient_dyadics':[[str(v.man_exp()[0]),int(v.man_exp()[1])] for v in coefficients],
        'tail_coefficients':tail_coefficients,
        'all_residual_modes_bounded':True,'unbounded_widths_proved':False,
        'compact_kernel_transport_identified':False,'boundary_phase_selected':False,
        'seconds':time.monotonic()-started,
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--low-modes', type=int, default=128)
    parser.add_argument('--last-mode', type=int, default=8192)
    parser.add_argument('--terms', type=int, default=40)
    parser.add_argument('--bits', type=int, default=160)
    parser.add_argument('--json', type=Path)
    args = parser.parse_args()
    result = certify(args.low_modes,args.last_mode,args.terms,args.bits)
    encoded = json.dumps(result,indent=2)+'\n'
    print(encoded,end='')
    if args.json:
        args.json.write_text(encoded)
