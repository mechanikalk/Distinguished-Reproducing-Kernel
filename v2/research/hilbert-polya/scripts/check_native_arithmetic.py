#!/usr/bin/env python3
"""Native DRK degree multiplicities and finite/regulated heat readouts.

Rational identities and direct degree sums are checked independently.
The scope is the constructed degree spectrum and its heat readouts.
"""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import json
import math

ROOT = Path(__file__).resolve().parents[1]


def run():
    counts, errors = Counter(), {}
    def check(ok, category):
        if not ok: raise AssertionError(category)
        counts[category] += 1
    def close(actual, expected, category, tol=2e-9):
        err = abs(actual-expected)/max(1,abs(actual),abs(expected))
        errors[category]=max(errors.get(category,0),err)
        check(math.isfinite(err) and err < tol,category)

    # Literal finite monomial degree enumeration, rather than supplied L-series.
    for k in range(1,41):
        e = [(m,l) for m in range(k) for l in range(k) if m+l+2==k]
        a = [(m,l) for m in range(k) for l in range(k) if 2*m+l+3==k]
        check(len(e)==max(k-1,0),'exact_total_degree_multiplicity')
        check(len(a)==(k-1)//2,'exact_axial_cartan_multiplicity')
        check(sum((-1)**(m+l) for m,l in a)==(1 if k%4==3 else -1 if k%4==0 else 0),
              'exact_half_return_residue_classes')
        diag = [(m,l) for m,l in e if m==l]
        check(len(e)-2*len(a)==len(diag),'exact_diagonal_extraction')
        check(all((m,l) in e for m,l in diag),'exact_diagonal_carrier')
    for q in (F(1,10),F(1,3),F(2,3),F(9,10)):
        he=q*q/(1-q)**2
        ha=q**3/((1-q*q)*(1-q))
        ta=q**3/((1+q*q)*(1+q))
        bose=lambda x:x/(1-x)
        check(he-2*ha==bose(q*q),'exact_heat_diagonal_identity')
        check(bose(q)-bose(q*q)-2*bose(q**4)-2*ta==q/(1+q*q),'exact_heat_beta_identity')
    for t in (0.5,0.9,1.7):
        q=math.exp(-t)
        e=sum(math.exp(-t*(m+l+2)) for m in range(100) for l in range(100))
        a=sum(math.exp(-t*(2*m+l+3)) for m in range(100) for l in range(100))
        ta=sum((-1)**(m+l)*math.exp(-t*(2*m+l+3)) for m in range(100) for l in range(100))
        close(e,q*q/(1-q)**2,'numeric_full_heat_trace')
        close(a,q**3/((1-q*q)*(1-q)),'numeric_axial_heat_trace')
        close(ta,q**3/((1+q*q)*(1+q)),'numeric_twisted_heat_trace')

    result={'date':'2026-10-25','status':'passed','counts':dict(counts),
            'total_checks':sum(counts.values()),
            'exact_checks':sum(v for k,v in counts.items() if k.startswith('exact_')),
            'floating_checks':sum(v for k,v in counts.items() if k.startswith('numeric_')),
            'maximum_relative_errors':errors,
            'scope':'Native degree multiplicities, central and axial heat profiles, and exact finite diagonal extraction. No transform parameter or prescribed arithmetic scattering function.'}
    (ROOT/'verification/native-arithmetic-diagnostics.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__=='__main__': run()
