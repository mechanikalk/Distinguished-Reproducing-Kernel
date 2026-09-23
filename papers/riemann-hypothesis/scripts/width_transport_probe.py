"""Exploratory weighted Schur bounds; not an interval certificate."""

import argparse
import json
import math

import numpy as np

from audit_joint_gram import blocks, digamma, edges, endpoints
from remainder_probe import gamma_boundary_bound, rectangular_q, tail_coercivity


def leading_cross(x, n, terms=96):
    m=np.arange(1,n+1)
    k=m*math.pi/x
    p=(-1.)**m
    a=np.arange(terms)+.5
    s=math.pi*np.tanh(math.pi*k)/(2*k)
    e=np.sum(np.exp(-a*x)[None,:]/(a[None,:]**2+k[:,None]**2),axis=1)
    ap,am=endpoints(x,n)
    ep=math.sqrt(2/x)*math.exp(-x/4)*(1-p*math.exp(x/2))
    em=math.sqrt(2/x)*math.exp(x/4)*(1-p*math.exp(-x/2))
    f=ap*em+am*ep
    beta=4*k/math.pi*(-s+p*e)+x/math.pi*f
    edge_sum=0.
    for norm,ell,mult in edges(x):
        if math.log(norm)>=x:
            continue
        weight=ell*mult/math.sqrt(norm)
        beta-=4/math.pi*weight*np.sin(k*math.log(norm))
        edge_sum+=weight
    e0=math.exp(-x/2)/(-math.expm1(-x))
    remainder=4*m+x/math.pi**2*e0+8*m/math.pi*edge_sum
    remainder+=x*x*np.abs(f)/(8*math.pi**2*k)
    return beta,remainder


def probe(x, n, last, eta=1., reserve=.01):
    w=lambda modes: 2*(digamma(.5+1j*np.asarray(modes)*math.pi/x).real-math.log(math.pi))
    constant=float(w(n+1))-tail_coercivity(x,n)+reserve
    first=float(w(n+1))-constant
    if first<=0:
        return {'width':x,'low_modes':n,'tail_first':first,'passes':False}
    q=blocks(x,n,96)[2]
    crossgram=np.zeros_like(q)
    for start in range(n+1,last+1,1024):
        cols=np.arange(start,min(start+1024,last+1))
        block=rectangular_q(x,np.arange(1,n+1),cols,96)
        crossgram+=(block/(w(cols)-constant))@block.T
    beta,remainder=leading_cross(x,n)
    llast=float(w(last+1))-constant
    tails=np.zeros_like(q)
    for parity in (0,1):
        ids=np.flatnonzero(np.arange(1,n+1)%2==parity)
        tails[np.ix_(ids,ids)]=(1+eta)*np.outer(beta[ids],beta[ids])/(last*llast)
    eps=(1+1/eta)*float(remainder@remainder)/(3*last**3*llast)
    result=np.linalg.eigvalsh(q-crossgram-tails-eps*np.eye(n))[0]
    return {'width':x,'low_modes':n,'last_column':last,'tail_first':first,
            'tail_residual_bound':eps,'schur_min_diagnostic':float(result),
            'passes':bool(result>0),'interval_certified':False}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--width',type=float,default=1.5)
    parser.add_argument('--low-modes',type=int,default=128)
    parser.add_argument('--last-column',type=int,default=8192)
    args=parser.parse_args()
    print(json.dumps(probe(args.width,args.low_modes,args.last_column),indent=2))
