#!/usr/bin/env python3
"""Finite diagnostics for one zero-free compact test packet of the Weil form.

The arithmetic form is unchanged. No arithmetic zeros or fitted spectrum
are inputs. These floating-point diagnostics are not positivity certificates
and do not prove a bound at unbounded displacement.
"""

import argparse
import json
import math
import time
from pathlib import Path

import numpy as np

from audit_joint_gram import digamma


def sinhc(z):
    z=np.asarray(z,dtype=complex)
    small=np.abs(z)<1e-5
    result=np.ones_like(z)
    np.divide(np.sinh(z),z,out=result,where=~small)
    square=z[small]**2
    result[small]=1+square/6+square**2/120+square**3/5040
    return result


def moment(z,radius=.25,factors=32):
    if radius<=0 or factors<1:
        raise ValueError('Positive radius and factor count required')
    z=np.asarray(z,dtype=complex)
    result=np.ones_like(z)
    for j in range(1,factors+1):
        h=radius*2.**(-j-1)
        result*=sinhc(h*(1+z))*sinhc(h*(1-z))/sinhc(h)**2
    return result


def fourier(xi,radius=.25,factors=32):
    xi=np.asarray(xi,dtype=float)
    result=np.ones_like(xi)
    for j in range(1,factors+1):
        h=radius*2.**(-j-1)
        result*=(np.sinh(h)**2+np.sin(h*xi)**2)/((1+xi**2)*np.sinh(h)**2)
    return result


def product_tail_relative_bound(z,radius=.25,factors=32):
    """Analytic bound on |M/M_J - 1|; floating-point evaluation of the bound."""
    size=np.abs(z)
    next_h=radius*2.**(-factors-2)
    exponent=radius**2/6*4.**(-factors)*size**2*np.exp(2*next_h*size)
    return np.expm1(exponent)


def fourier_lower_bound(xi,radius=.25):
    """Explicit non-smearing bound; may underflow at very large frequencies."""
    size=np.abs(np.asarray(xi,dtype=float))
    j=np.ceil(np.log2(np.maximum(1.,radius*size)))
    return (5/6)*np.exp(-j*np.log1p(size**2))


def prime_ideal_powers(max_norm):
    """Exact integer prime-power packet through max_norm, using trial division.

    Gaussian splitting: 2 ramifies; p=1 mod 4 splits twice; p=3 mod 4
    has one prime ideal of norm p^2. Every permitted power is retained.
    """
    if max_norm<2 or max_norm>1_000_000:
        raise ValueError('Finite diagnostic requires 2 <= max_norm <= 1000000')
    primes=[]
    events=[]
    for candidate in range(2,max_norm+1):
        prime=True
        for p in primes:
            if p*p>candidate:
                break
            if candidate%p==0:
                prime=False
                break
        if not prime:
            continue
        primes.append(candidate)
        base=candidate if candidate==2 or candidate%4==1 else candidate**2
        multiplicity=2 if candidate%4==1 else 1
        norm=base
        while norm<=max_norm:
            events.append((norm,base,multiplicity))
            norm*=base
    return sorted(events)


class PacketArithmetic:
    def __init__(self,max_t=10.,radius=.25,samples=65536,factors=32,gamma_terms=160):
        if not 0<radius<=.25 or max_t<=0 or samples<4096 or samples%2:
            raise ValueError('Invalid finite diagnostic parameters')
        if gamma_terms<1:
            raise ValueError('Positive Gamma term count required')
        self.max_t=max_t
        self.radius=radius
        self.factors=factors
        self.gamma_terms=gamma_terms
        self.events=prime_ideal_powers(math.ceil(math.exp(max_t+2*radius)))
        self.shifts=np.log([v[0] for v in self.events])
        self.weights=np.array([m*math.log(b)/math.sqrt(n) for n,b,m in self.events])
        self.half_moment=float(moment(.5,radius,factors).real)

        # The autocorrelation has support [-2r,2r], strictly inside this period.
        overlap_period=4.
        dt=overlap_period/samples
        xi=2*np.pi*np.fft.fftfreq(samples,dt)
        values=np.fft.ifft(fourier(xi,radius,factors)**2).real/dt
        self.overlap_grid=np.arange(samples//2+1)*dt
        self.overlap_values=values[:samples//2+1]

        # Independent Fourier quadrature supplies the Gamma pairing near t=0.
        half_period=64.
        xi=2*np.pi*np.fft.fftfreq(samples,2*half_period/samples)
        self.xi=xi
        w=2*(digamma(.5+1j*xi).real-np.log(np.pi))
        self.gamma_weights=w*fourier(xi,radius,factors)**2/(2*half_period)
        self.gamma_rates=np.arange(1,gamma_terms+1)+.5
        self.gamma_moments=moment(self.gamma_rates,radius,factors).real**2

    def overlap(self,u):
        u=np.abs(np.asarray(u,dtype=float))
        result=np.zeros_like(u)
        inside=u<2*self.radius
        result[inside]=np.interp(u[inside],self.overlap_grid,self.overlap_values)
        return result

    def prime_sum(self,t):
        left=np.searchsorted(self.shifts,t-2*self.radius,side='left')
        right=np.searchsorted(self.shifts,t+2*self.radius,side='right')
        return float(np.dot(self.weights[left:right],self.overlap(t-self.shifts[left:right])))

    def gamma_series_tail_bound(self,t):
        gap=t-2*self.radius
        if gap<=0:
            return math.inf
        return math.exp(-(self.gamma_terms+1.5)*gap)/(-math.expm1(-gap))

    def covariance(self,t):
        t=abs(float(t))
        if t>self.max_t+1e-12:
            raise ValueError('Displacement exceeds the complete arithmetic packet')
        if t<=2*self.radius+.2:
            gamma=float(np.dot(self.gamma_weights,np.cos(self.xi*t)))
            smooth=gamma+2*self.half_moment**2*math.cosh(t/2)
        else:
            gamma_tail=float(np.dot(self.gamma_moments,np.exp(-self.gamma_rates*t)))
            smooth=self.half_moment**2*math.exp(t/2)-gamma_tail
        return smooth-self.prime_sum(t)


def diagnose(max_t=10.,samples=65536,step=.02,factors=32):
    if step<=0:
        raise ValueError('Positive diagnostic step required')
    started=time.monotonic()
    model=PacketArithmetic(max_t=max_t,samples=samples,factors=factors)
    t=np.linspace(0,max_t,math.ceil(max_t/step)+1)
    covariance=np.array([model.covariance(x) for x in t])
    translated=np.linspace(0,max_t,41)
    lags=np.array([model.covariance(x) for x in translated])
    gram=lags[np.abs(np.arange(41)[:,None]-np.arange(41)[None,:])]
    sample_points=[0.,.5,1.,2.,4.,6.,8.,max_t]
    return {
        'radius':model.radius,'max_displacement':max_t,'samples':samples,
        'product_factors':factors,'gamma_terms':model.gamma_terms,
        'complete_max_norm':math.ceil(math.exp(max_t+2*model.radius)),
        'prime_ideal_power_events':len(model.events),
        'sampled_displacements':len(t),'covariance_at_zero':float(covariance[0]),
        'largest_sampled_absolute_covariance_away_from_zero':float(np.max(np.abs(covariance[1:]))),
        'sampled_covariance_min':float(covariance.min()),
        'largest_sampled_separated_absolute_covariance':
            float(np.max(np.abs(covariance[t>2*model.radius]))) if max_t>2*model.radius else None,
        'translated_gram_dimension':41,
        'translated_gram_min_eigenvalue':float(np.linalg.eigvalsh(gram)[0]),
        'sample_values':{str(x):model.covariance(x) for x in sample_points if x<=max_t},
        'quadrature_only':True,'interval_certified':False,
        'arithmetic_zeros_used':False,'positivity_enforced':False,
        'unbounded_cancellation_proved':False,'compact_orbit_identified':False,
        'seconds':time.monotonic()-started,
    }


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max-t',type=float,default=10.)
    parser.add_argument('--samples',type=int,default=65536)
    parser.add_argument('--factors',type=int,default=32)
    parser.add_argument('--step',type=float,default=.02)
    parser.add_argument('--json',type=Path)
    args=parser.parse_args()
    result=diagnose(args.max_t,args.samples,args.step,args.factors)
    encoded=json.dumps(result,indent=2)+'\n'
    print(encoded,end='')
    if args.json:
        args.json.write_text(encoded)
