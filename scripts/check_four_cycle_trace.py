#!/usr/bin/env python3
"""Full C4 heat/boost traces versus exact rational section-mode sums.

Mode coefficients and the truncation bound use Fraction. Root evaluation is
floating point; these checks support the analytic derivation, not RH.
"""
from fractions import Fraction as F
from pathlib import Path
import json
import math

ROOT=Path(__file__).resolve().parents[1]


def diagonal(m, ell, cosh):
    p=ell+3
    tanh_sq=1-1/cosh**2
    term=total=F(1)
    for k in range(m):
        term*=F(-(m-k)*(m+p+k),(k+1)**2)*tanh_sq
        total+=term
    return cosh**(-p)*total


def traces(q, c):
    mu0=(c*(1+q)+math.sqrt(c*c*(1+q)**2-4*q))/2
    mu2=(c*(1-q)+math.sqrt(c*c*(1-q)**2+4*q))/2
    # The attracting positive eigenvalue is the largest root, at least 1.
    def chi(x): return x**3-c*x*x+c*q*q*x-q*q
    lo,hi=1.0,2*c+2
    for _ in range(100):
        mid=(lo+hi)/2
        if chi(mid)>0: hi=mid
        else: lo=mid
    mu1=(lo+hi)/2
    t0=q*q/((mu0-q)*(mu0*mu0-q))
    t2=q*q/((mu2+q)*(mu2*mu2+q))
    t1=q*q/(mu1*(3*mu1*mu1-2*c*mu1+c*q*q))
    return [t0,t1,t2,t1]


def run():
    degree=40
    checks=[]
    for c in (F(1),F(5,4),F(17,15)):
        modes={(m,n-m):diagonal(m,n-m,c) for n in range(degree+1) for m in range(n+1)}
        assert all(abs(x)<=1 for x in modes.values())
        for q in (F(1,4),F(1,2)):
            direct=[F(0)]*4
            for (m,ell),value in modes.items():
                term=q**(m+ell+2)*value
                direct[0]+=term
                direct[2]+=(-1)**(m+ell)*term
                if m==ell:
                    direct[1]+=(-1)**m*term
                    direct[3]+=(-1)**m*term
            expected=traces(float(q),float(c))
            tail=q**(degree+3)*((degree+2)-(degree+1)*q)/(1-q)**2
            for j in range(4):
                error=abs(float(direct[j])-expected[j])
                assert error<float(tail)+2e-13,(q,c,j,error,float(tail))
                checks.append({'q':str(q),'cosh_u':str(c),'event':j,'error':error,
                               'absolute_tail_bound':float(tail)})
    # Finite-regulator masses of all four return characters are positive.
    masses=[]
    for q in (0.1,0.3,0.5,0.8,0.95):
        t=traces(q,1.0)
        vals=[(t[0]+(-1)**m*t[2]+2*math.cos(m*math.pi/2)*t[1])/4 for m in range(4)]
        assert min(vals)>0
        assert abs(sum(vals)-t[0])<1e-11
        masses.append({'q':q,'sector_masses':vals})
    # Exact common-family extraction: q=exp(-v/2) for the Bose identity.
    common=[]
    for q in (F(1,4), F(1,2), F(3,4)):
        central=q**2/(1-q)**2
        boost_limit=q**3/((1-q)*(1-q**2))
        bose=q**2/(1-q**2)
        assert central-2*boost_limit==bose
        # For the beta identity independently use q=exp(-v).
        odd_trace=q**2/(1+q**2)
        beta=q/(1+q**2)
        assert odd_trace/q==beta
        common.append({'q':str(q),'bose':str(bose),'beta':str(beta)})
    result={'status':'passed' ,'mode_cutoff_total_degree':degree,'mode_comparisons':len(checks),
            'positive_mass_checks':len(masses)*4,'common_readout_exact_checks':2*len(common),'max_absolute_error':max(x['error'] for x in checks),
            'checks':checks,'sector_masses':masses,'common_readout_checks':common,
            'scope':'Exact rational finite sums with analytic trace-tail bound; floating attracting-root formula. No zero data or claimed arithmetic identification.'}
    (ROOT/'verification/four-cycle-trace-diagnostics.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k not in ('checks','sector_masses','common_readout_checks')},indent=2))


if __name__=='__main__': run()
