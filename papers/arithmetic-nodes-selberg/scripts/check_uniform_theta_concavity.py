#!/usr/bin/env python3
"""Exact interval certificate for a compact part of Gaussian theta concavity.

Standard-library integer interval arithmetic only. The separate mathematical
note proves the infinite theta-tail bounds and the u>=1 analytic estimate.
"""
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import json

S=10**40
D=10000
N=20


def updiv(a,b): return -((-a)//b)


class I:
    __slots__=('lo','hi')
    def __init__(self,lo,hi=None): self.lo=lo; self.hi=lo if hi is None else hi
    @classmethod
    def rat(cls,a,b=1): return cls(a*S//b,updiv(a*S,b))
    def __add__(self,x):
        if not isinstance(x,I): x=I.rat(x)
        return I(self.lo+x.lo,self.hi+x.hi)
    __radd__=__add__
    def __neg__(self): return I(-self.hi,-self.lo)
    def __sub__(self,x): return self+-x
    def __rsub__(self,x): return -self+x
    def __mul__(self,x):
        if not isinstance(x,I): x=I.rat(x)
        v=(self.lo*x.lo,self.lo*x.hi,self.hi*x.lo,self.hi*x.hi)
        return I(min(v)//S,updiv(max(v),S))
    __rmul__=__mul__
    def __truediv__(self,x):
        if not isinstance(x,I): x=I.rat(x)
        assert not (x.lo<=0<=x.hi)
        inv=I(S*S//x.hi,updiv(S*S,x.lo))
        return self*inv
    def __pow__(self,n):
        assert isinstance(n,int) and n>=0
        out=I.rat(1)
        for _ in range(n): out=out*self
        return out


def polynomial(cs,x):
    out=cs[-1]
    if not isinstance(out,I):out=I.rat(out)
    for c in cs[-2::-1]:out=out*x+c
    return out


T19=[I.rat((-1)**k,factorial(k)) for k in range(20)]
T20=T19+[I.rat(1,factorial(20))]


def expminus(x):
    assert x.lo>=0 and x.hi<=256*S
    v=x/512
    lower=polynomial(T19,v).lo
    upper=polynomial(T20,v).hi
    assert lower>0
    out=I(lower,upper)
    for _ in range(9):out=out*out
    return out


def pi_interval():
    def atan(r):
        # Odd/even alternating truncations bound arctan(r).
        return (sum(((-1)**k*r**(2*k+1)/Q(2*k+1) for k in range(32)),Q(0)),
                sum(((-1)**k*r**(2*k+1)/Q(2*k+1) for k in range(33)),Q(0)))
    l5,u5=atan(Q(1,5)); l239,u239=atan(Q(1,239))
    lo=16*l5-4*u239; hi=16*u5-4*l239
    return I(lo.numerator*S//lo.denominator,updiv(hi.numerator*S,hi.denominator))


PI=pi_interval()
POLYS=[]
p=[0,-2,1]
for k in range(5):
    POLYS.append(p)
    p=[(j*p[j] if j<len(p) else 0)-(p[j-1] if j else 0) for j in range(len(p)+1)]
C=[sum(map(abs,p)) for p in POLYS]
# r2(n)<=4n and x^m exp(-x) decreases at x>=m.
# For n>=21, replace y>=pi by 3 and exp(-3) by 1/20.
# Successive tail terms have ratio at most (22/21)^7/20 < 1/10.
TAIL=[Q(40,9)*C[k]*3**(k+2)*21**(k+3)/20**21 for k in range(5)]
assert sum((Q(3**k,factorial(k)) for k in range(9)),Q(0)) > 20
assert sum((Q(1,factorial(k)) for k in range(5)),Q(0)) > Q(8,3)
assert Q(8,3)**8 > 2000
assert Q(22,21)**7/20 < Q(1,10)
TAIL_I=[I(-updiv(t.numerator*S,t.denominator),updiv(t.numerator*S,t.denominator)) for t in TAIL]
R2={n:sum(1 for a in range(-5,6) for b in range(-5,6) if a*a+b*b==n) for n in range(1,N+1)}
R2={n:r for n,r in R2.items() if r}


def derivatives(u,order):
    y=PI/expminus(u)
    out=[I.rat(0) for _ in range(order+1)]
    for n,r in R2.items():
        x=n*y
        e=expminus(x)
        for k in range(order+1):out[k]=out[k]+r*polynomial(POLYS[k],x)*e
    return [out[k]+TAIL_I[k] for k in range(order+1)]


def log_fourth(u):
    d=derivatives(u,4)
    assert d[0].lo>0
    r=[d[k]/d[0] for k in range(1,5)]
    return r[3]-4*r[2]*r[0]-3*r[1]**2+12*r[1]*r[0]**2-6*r[0]**4


def concavity_q(u):
    d=derivatives(u,2)
    assert d[0].lo>0
    r1=d[1]/d[0]; r2=d[2]/d[0]
    return I.rat(1,2)+r1-u*(r2-r1**2)


def main():
    near_max=None
    for j in range(1000):
        u=I(j*S//D,updiv((j+1)*S,D))
        b=log_fourth(u)
        if b.hi>=0: raise AssertionError(('log fourth not certified',j,b.lo,b.hi))
        near_max=b.hi if near_max is None else max(near_max,b.hi)
    far_min=None
    for j in range(1000,D):
        u=I(j*S//D,updiv((j+1)*S,D))
        b=concavity_q(u)
        if b.lo<=0: raise AssertionError(('Q not certified',j,b.lo,b.hi))
        far_min=b.lo if far_min is None else min(far_min,b.lo)
    assert near_max < -14*S
    assert far_min > 7*S//2500
    qtail=Q(1,2000)
    rp=12*16*qtail/(1-Q(81,16)*qtail)
    rpp=95*32*qtail/(1-Q(243,32)*qtail)
    assert rp<Q(1,10) and rpp<2
    result={
        'status':'certified by exact integer/rational interval arithmetic',
        'scope':'L fourth derivative <0 on [0,1/10]; L prime - u*L double-prime >0 on [1/10,1]',
        'analytic_tail':{'R_prime_upper':str(rp),'R_double_prime_upper':str(rpp),'Q_lower_for_u_ge_1':'(39/100)*u'},
        'arithmetic_scale':str(S),'mesh_denominator':D,'theta_n_max':N,
        'pi_interval_scaled':{'lower':str(PI.lo),'upper':str(PI.hi)},
        'log_fourth_upper_scaled':str(near_max),'Q_lower_scaled':str(far_min),
        'infinite_theta_tail_bounds':[{'numerator':str(t.numerator),'denominator':str(t.denominator)} for t in TAIL],
        'exp_taylor_lower_degree':19,'exp_taylor_upper_degree':20,'exp_argument_divisor':512,'exp_squarings':9,
    }
    output=Path(__file__).resolve().parents[1]/'results'/'uniform-theta-concavity.json'
    output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__=='__main__':main()
