#!/usr/bin/env python3
"""Weighted Schur certificate with structured infinite cross-column bounds.

The fixed Gaussian prime packet is complete only for 0 < X < log(13).
The mathematical exhaustion theorem is not asserted by this computation.
Requires python-flint 0.8.0. No arithmetic zeros or positivity clipping.
"""

import argparse
import json
import time
from pathlib import Path

from flint import arb, acb, arb_mat, ctx

from certify_remainder_x1 import ldl_positive


PACKET=((2,2,1),(4,2,1),(5,5,2),(8,2,1),(9,9,1))


class Window:
    def __init__(self,width,terms=32,reserve='1/100'):
        self.x=arb(width)
        self.pi=arb.pi()
        self.reserve=arb(reserve)
        if not (self.x>0 and self.x<arb(13).log() and self.reserve>0):
            raise ValueError('Require positive reserve and 0 < X < log(13).')
        self.terms=terms
        self.a=[arb(2*j+1)/2 for j in range(terms)]
        self.exp_a=[(-a*self.x).exp() for a in self.a]
        self.first=arb(2*terms+1)/2
        self.tail_factor=(-self.first*self.x).exp()/(1-(-self.x).exp())
        self.edges=[]
        adjacency=arb(0)
        for norm,base,multiplicity in PACKET:
            shift=arb(norm).log()
            if shift>self.x:
                continue
            if not shift<self.x:
                raise ValueError('Width overlaps a prime-edge boundary; use a rational width.')
            weight=multiplicity*arb(base).log()/arb(norm).sqrt()
            self.edges.append((norm,shift,weight))
            length=1
            while self.x>length*shift:
                length+=1
            if not self.x<length*shift:
                raise ValueError('Translation-chain length is not interval-resolved.')
            adjacency+=2*weight*(self.pi/(length+1)).cos()
        gamma=(1+(-self.x/2).exp())*(self.pi+2*self.x/3)
        endpoint=2*(self.x/2).sinh()-self.x
        self.constant=gamma+adjacency+endpoint+self.reserve
        self.data={}
        self.weights={}

    def mode(self,n):
        if n not in self.data:
            k=n*self.pi/self.x
            p=-1 if n%2 else 1
            s=self.pi*(self.pi*k).tanh()/(2*k)
            ep=(2/self.x).sqrt()*(-self.x/4).exp()*(1-p*(self.x/2).exp())
            em=(2/self.x).sqrt()*(self.x/4).exp()*(1-p*(-self.x/2).exp())
            ap=ep*k/(k*k+arb(1)/4)
            am=em*k/(k*k+arb(1)/4)
            trig=[((k*shift).sin(),(k*shift).cos()) for _,shift,_ in self.edges]
            self.data[n]=(k,p,s,ap,am,ep,em,trig)
        return self.data[n]

    def weight(self,n):
        if n not in self.weights:
            k=self.mode(n)[0]
            self.weights[n]=2*(acb(arb(1)/2,k).digamma().real-self.pi.log())-self.constant
        return self.weights[n]

    def block(self,rows,columns):
        left=arb_mat(len(rows),self.terms)
        right=arb_mat(self.terms,len(columns))
        for i,m in enumerate(rows):
            k=self.mode(m)[0]
            for j,a in enumerate(self.a):
                left[i,j]=k/(a*a+k*k)
        for j,n in enumerate(columns):
            h=self.mode(n)[0]
            for i,a in enumerate(self.a):
                right[i,j]=self.exp_a[i]*h/(a*a+h*h)
        exp_part=left*right
        answer=arb_mat(len(rows),len(columns))
        for i,m in enumerate(rows):
            k,pm,sk,ap,am,_,_,trigk=self.mode(m)
            for j,n in enumerate(columns):
                h,pn,sh,bp,bm,_,_,trigh=self.mode(n)
                if pm!=pn:
                    continue
                if m==n:
                    jmn=self.pi*(self.pi*k).tanh()/(4*k**3)
                    jmn-=self.pi**2/(4*k*k*(self.pi*k).cosh()**2)
                    diagonal=self.weight(n)+self.constant
                else:
                    jmn=(sk-sh)/(h*h-k*k)
                    diagonal=arb(0)
                value=diagonal-4/self.x*k*h*jmn+4/self.x*pm*exp_part[i,j]
                value+=ap*bm+am*bp
                for edge,(_,shift,weight) in enumerate(self.edges):
                    sink,cosk=trigk[edge]
                    sinh,_=trigh[edge]
                    if m==n:
                        t=2*((1-shift/self.x)*cosk+sink/(self.x*k))
                    else:
                        t=4/self.x*(h*sink-k*sinh)/(h*h-k*k)
                    value-=weight*t
                tail=4/self.x*k*h*self.tail_factor/self.first**4
                if m!=n:
                    sharp=4/self.x*k/h*self.tail_factor/self.first**2
                    tail=min(tail.upper(),sharp.upper())
                answer[i,j]=value+arb(0,tail.upper())
        return answer

    def leading_row(self,m):
        """Q_mn = beta_m/n + r_mn within parity; |r_mn| <= d_m/n^2."""
        k,p,s,ap,am,ep,em,trig=self.mode(m)
        e=sum((ex/(a*a+k*k) for a,ex in zip(self.a,self.exp_a)),arb(0))
        e+=arb(0,(self.tail_factor/self.first**2).upper())
        f=ap*em+am*ep
        beta=4*k/self.pi*(-s+p*e)+self.x/self.pi*f
        edge_sum=arb(0)
        for edge,(_,_,weight) in enumerate(self.edges):
            beta-=4/self.pi*weight*trig[edge][0]
            edge_sum+=weight
        e0=(-self.x/2).exp()/(1-(-self.x).exp())
        d=4*m+self.x/self.pi**2*e0+8*m/self.pi*edge_sum
        d+=self.x**2*abs(f)/(8*self.pi**2*k)
        return beta,d


def certify(width='2',low=256,last=32768,terms=32,bits=160,margin='1/1000000',batch=512):
    if low<1 or last<2*low or terms<1 or bits<64 or batch<1:
        raise ValueError('Invalid certificate parameters')
    ctx.prec=bits
    started=time.monotonic()
    model=Window(width,terms)
    delta=arb(margin)
    if not (delta>0 and model.weight(low+1)>0):
        raise ArithmeticError('No verified positive margin or high-mode weight.')
    leading=[model.leading_row(m) for m in range(1,low+1)]
    tail_weight=model.weight(last+1)
    epsilon=(2*sum((d*d for _,d in leading),arb(0))/(3*last**3*tail_weight)).upper()
    pivots=[]
    for parity in (1,0):
        rows=[m for m in range(1,low+1) if m%2==parity]
        columns=[n for n in range(low+1,last+1) if n%2==parity]
        schur=model.block(rows,rows)
        for offset in range(0,len(columns),batch):
            current=columns[offset:offset+batch]
            block=model.block(rows,current)
            scaled=arb_mat(len(rows),len(current))
            for j,n in enumerate(current):
                inverse=1/model.weight(n)
                for i in range(len(rows)):
                    scaled[i,j]=block[i,j]*inverse
            schur-=scaled*block.transpose()
        for i,m in enumerate(rows):
            for j,n in enumerate(rows):
                schur[i,j]-=2*leading[m-1][0]*leading[n-1][0]/(last*tail_weight)
            schur[i,i]-=epsilon+delta
        part=ldl_positive(schur)
        pivots.extend(part)
        print(f'X={width}: parity {parity}, {len(part)} positive pivots',flush=True)
    return {
        'support_width':width,'visible_prime_power_norms':[n for n,_,_ in model.edges],
        'low_modes':low,'last_cross_column':last,'gamma_terms':terms,'precision_bits':bits,
        'tail_reserve':'1/100','first_high_mode_weight':str(model.weight(low+1)),
        'weighted_residual_tail_upper':str(epsilon),'finite_schur_margin':margin,
        'minimum_pivot_lower':str(min(p.lower() for p in pivots)),
        'positive_pivot_intervals':[str(p) for p in pivots],
        'all_modes_at_this_width_accounted_for':True,'unbounded_widths_proved':False,
        'kernel_transport_identified':False,'zeros_used':False,'positivity_enforced':False,
        'seconds':time.monotonic()-started,
    }


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--width',default='2')
    p.add_argument('--low-modes',type=int,default=256)
    p.add_argument('--last-column',type=int,default=32768)
    p.add_argument('--terms',type=int,default=32)
    p.add_argument('--bits',type=int,default=160)
    p.add_argument('--margin',default='1/1000000')
    p.add_argument('--json',type=Path)
    args=p.parse_args()
    result=certify(args.width,args.low_modes,args.last_column,args.terms,args.bits,args.margin)
    print(json.dumps(result,indent=2))
    if args.json:
        args.json.write_text(json.dumps(result,indent=2)+'\n')
