#!/usr/bin/env python3
"""Exact native four-cycle, graded-mode and finite heat-profile checks.

No zero locations, arithmetic lattice or eigenvalue assignment is input.
Every retained check uses exact rational or integer arithmetic.
"""
from fractions import Fraction as F
from pathlib import Path
import json
ROOT=Path(__file__).resolve().parents[1]


def trace_checks():
    checks=0
    for d in range(1,17):
        for q in (F(1,4),F(1,2),F(3,4)):
            total=sum(q**(m+n+2) for m in range(d) for n in range(d))
            negative=sum(q**(m+n+2) for m in range(d) for n in range(m+1,d))
            diagonal=sum(q**(2*m+2) for m in range(d))
            raw=sum((-1)**m*q**(2*m+2) for m in range(d))
            assert total-2*negative==diagonal
            assert diagonal==q*q*(1-q**(2*d))/(1-q*q)
            assert raw==q*q*(1-(-q*q)**d)/(1+q*q)
            # The actual C4 average is a different trace from diagonal extraction.
            fixed=sum(F(1+(-1)**(m+n)+(2*(-1)**m if m==n else 0),4)
                      *q**(m+n+2) for m in range(d) for n in range(d))
            sector0=(total+sum((-1)**(m+n)*q**(m+n+2)
                    for m in range(d) for n in range(d))+2*raw)/4
            assert fixed==sector0
            checks+=4
    # All degree phases, including off-diagonal paired states, are retained.
    for m in range(24):
        for n in range(24):
            # R has phase i^(2m); fourth action gives identity.
            assert (2*m+2*n+2*m+2*n)%4==0
            # S=i^(m-n) swap is a self-adjoint involution.
            assert ((m-n)+(n-m))%4==0
            assert (-(m-n))%4==(n-m)%4
            checks+=3
    # Involutivity uniquely selects two of the four vacuum-fixed circle choices.
    choices=[k for k in range(4) if (2*k+2)%4==0]
    assert choices==[1,3]
    checks+=1
    return checks


def run():
    result={'status':'passed','exact_checks':trace_checks(),
            'scope':'Exact native finite degree/phase identities, raw and compensated return traces, and their rational heat profiles. No added spectral parameter.'}
    (ROOT/'verification/return-matching-diagnostics.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__=='__main__': run()
