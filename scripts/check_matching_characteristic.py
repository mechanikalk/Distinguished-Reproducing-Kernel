#!/usr/bin/env python3
"""Full-cycle finite determinants, graded cancellation, and heat reconstruction.

Exact polynomial checks use rational coefficients. Ordinary heat-product
and loop-series comparisons are numerical diagnostics.
"""
from fractions import Fraction as F
from pathlib import Path
import cmath
import json
import math
ROOT=Path(__file__).resolve().parents[1]


def mul(a,b):
    out=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): out[i+j]+=x*y
    return out


def finite(degree,q):
    raw=signed=positive=negative=diagonal=cycle=[F(1)]
    trace=F(0)
    for m in range(degree+1):
        for n in range(degree+1-m):
            weight=q**(m+n+2)
            cycle=mul(cycle,[1,0,0,0,-weight**4])
            if m==n:
                diagonal=mul(diagonal,[1,-weight])
                positive=mul(positive,[1,-weight])
                raw=mul(raw,[1,-(-1)**m*weight])
                signed=mul(signed,[1,-weight])
                trace+=(-1)**m*weight
            elif m>n:
                raw=mul(raw,[1,0,-(-1)**(m+n)*weight**2])
                signed=mul(signed,[1,0,-weight**2])
                positive=mul(positive,[1,-weight])
                negative=mul(negative,[1,-weight])
    assert positive==mul(diagonal,negative)
    assert signed==mul(positive,[(-1)**i*x for i,x in enumerate(negative)])
    assert raw[1]==-trace
    even=mul(raw,[(-1)**i*x for i,x in enumerate(raw)])
    assert all(x==0 for i,x in enumerate(even) if i%2)
    imaginary_even=[(-1)**(i//2)*x if i%2==0 else F(0) for i,x in enumerate(even)]
    assert mul(even,imaginary_even)==cycle
    return 5


def run():
    exact=sum(finite(d,q) for d in range(6) for q in (F(1,2),F(2,3)))
    numerical=[]
    for t in (0.3,0.7,1.3):
        for w in (0.2,0.7+0.2j):
            product_log=sum(cmath.log(1-w*math.exp(-t*n)) for n in range(1,241))
            loop_log=-sum(w**k/(k*math.expm1(t*k)) for k in range(1,121))
            error=abs(product_log-loop_log)
            assert error<2e-13,(t,w,error)
            numerical.append({'kind':'heat-product-vs-return-loop-series','t':t,'w':str(w),'error':error})
    result={'status':'passed','exact_checks':exact,'numerical_checks':len(numerical),
            'max_numerical_error':max(x['error'] for x in numerical),'checks':numerical,
            'scope':'Actual finite full-C4 determinant, graded relative cancellation, logarithmic coefficient and independent heat/product reconstruction. No arithmetic-zero spectrum assignment.'}
    (ROOT/'verification/matching-characteristic-diagnostics.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k!='checks'},indent=2))


if __name__=='__main__': run()
