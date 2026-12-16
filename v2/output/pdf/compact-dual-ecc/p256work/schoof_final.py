from p256lib import *
def trim(a):
 while len(a)>1 and a[-1]%P==0:a.pop()
 return a
def pdiv(a,b):
 a=a[:];q=[0]*max(1,len(a)-len(b)+1)
 while len(a)>=len(b) and not(len(a)==1 and a[0]==0):
  d=a[-1]*inv(b[-1])%P;k=len(a)-len(b);q[k]=d
  for i in range(len(b)):a[i+k]=(a[i+k]-d*b[i])%P
  trim(a)
 return trim(q),trim(a)
def pmul(a,b):
 c=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):c[i+j]=(c[i+j]+x*y)%P
 return trim(c)
def padd(a,b):
 n=max(len(a),len(b));c=[0]*n
 for i in range(n):c[i]=((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0))%P
 return trim(c)
def psub(a,b):
 n=max(len(a),len(b));c=[0]*n
 for i in range(n):c[i]=((a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0))%P
 return trim(c)
def egcd(a,b):
 if len(b)==1 and b[0]==0:return a,[1],[0]
 old_r,r=a,b;old_s,s=[1],[0];old_t,t=[0],[1]
 while not(len(r)==1 and r[0]==0):
  q,rem=pdiv(old_r,r);old_r,r=r,rem
  old_s,s=s,psub(old_s,pmul(q,s));old_t,t=t,psub(old_t,pmul(q,t))
 lc=old_r[-1]
 return [x*inv(lc)%P for x in old_r],[x*inv(lc)%P for x in old_s],[x*inv(lc)%P for x in old_t]
def ppowmod(a,e,mod):
 r=[1]
 while e:
  if e&1:r=pdiv(pmul(r,a),mod)[1]
  a=pdiv(pmul(a,a),mod)[1];e//=2
 return r
def pgcd(a,b):
 while not(len(b)==1 and b[0]==0):a,b=b,pdiv(a,b)[1]
 lc=a[-1];return [x*inv(lc)%P for x in a]
def monic(a):
 lc=a[-1];return [x*inv(lc)%P for x in a]
def mulpair(u,v,a,b):
 A,B=u;C,D=v
 return (padd(pmul(A,C),pmul(pmul(B,D),[b,a,0,1])),padd(pmul(A,D),pmul(B,C)))
def powpair(u,k,a,b):
 r=([1],[0])
 for _ in range(k):r=mulpair(r,u,a,b)
 return r
def psi_pair(l,a,b):
 if l==1:return ([1],[0])
 if l==2:return ([0],[2])
 if l==3:return ([(-a*a)%P,(12*b)%P,(6*a)%P,0,3],[0])
 if l==4:
  inner=[(-8*b*b-a**3)%P,(-4*a*b)%P,(-5*a*a)%P,(20*b)%P,(5*a)%P,0,1]
  return ([0],[4*x%P for x in inner])
 if l%2==1:
  m=(l-1)//2
  pm=psi_pair(m,a,b);pm1=psi_pair(m+1,a,b);pm2=psi_pair(m+2,a,b);pmm1=psi_pair(m-1,a,b)
  t1=mulpair(pm2,powpair(pm,3,a,b),a,b);t2=mulpair(pmm1,powpair(pm1,3,a,b),a,b)
  return (psub(t1[0],t2[0]),psub(t1[1],t2[1]))
 m=l//2
 pm=psi_pair(m,a,b);pm1=psi_pair(m+1,a,b);pm2=psi_pair(m+2,a,b);pmm1=psi_pair(m-1,a,b);pmm2=psi_pair(m-2,a,b)
 t1=mulpair(pm2,powpair(pmm1,2,a,b),a,b);t2=mulpair(pmm2,powpair(pm1,2,a,b),a,b)
 inner=(psub(t1[0],t2[0]),psub(t1[1],t2[1]))
 return ([x*inv(2)%P for x in inner[1]],[0])
def distinct_degree(f):
 f=monic(f);n=len(f)-1;x=[0,1];res=[];remaining=f;d=1
 while len(remaining)>1 and d<=n:
  h=ppowmod(x,pow(P,d),remaining)
  g=pgcd(remaining,psub(h,x))
  if len(g)>1:
   res.append((d,g));remaining=pdiv(remaining,g)[0]
  d+=1
 if len(remaining)>1:res.append((d,remaining))
 return res
# Finite field Fq = Fp[x]/mod
def ff_add(a,b,mod):return padd(a,b)
def ff_sub(a,b,mod):return psub(a,b)
def ff_mul(a,b,mod):return pdiv(pmul(a,b),mod)[1]
def ff_pow(a,e,mod):
 r=[1]
 while e:
  if e&1:r=ff_mul(r,a,mod)
  a=ff_mul(a,a,mod);e//=2
 return r
def ff_inv(a,mod):
 d,s,t=egcd(a,mod)
 if len(d)!=1 or d[0]==0:return None
 return pdiv(s,mod)[1]
def ff_sqrt(a,mod):
 q=P**(len(mod)-1)
 if a==[0]:return [0]
 # Euler criterion: return None for nonsquares. Without this, the
 # Tonelli-Shanks loop below does not terminate when q=3 mod 4 and
 # a is a nonsquare (t=-1, m=1).
 if ff_pow(a,(q-1)//2,mod)!=[1]:return None
 import random
 while True:
  z=[random.randrange(P) for _ in range(len(mod))]
  if ff_pow(z,(q-1)//2,mod)==[(-1)%P]:break
 s=0;qm1=q-1
 while qm1%2==0:s+=1;qm1//=2
 c=ff_pow(z,qm1,mod);x=ff_pow(a,(qm1+1)//2,mod);t=ff_pow(a,qm1,mod);m=s
 while t!=[1]:
  i=1;t2=ff_mul(t,t,mod)
  while t2!=[1]:t2=ff_mul(t2,t2,mod);i+=1
  b=c
  for _ in range(m-i-1):b=ff_mul(b,b,mod)
  x=ff_mul(x,b,mod);t=ff_mul(t,ff_mul(b,b,mod),mod);c=ff_mul(b,b,mod);m=i
 return x
def ec_add(P1,Q1,a,b,mod):
 if P1 is None:return Q1
 if Q1 is None:return P1
 x1,y1=P1;x2,y2=Q1
 x1=pdiv(x1,mod)[1];x2=pdiv(x2,mod)[1]
 y1=pdiv(y1,mod)[1];y2=pdiv(y2,mod)[1]
 if x1==x2 and y1==y2:
  if y1==[0]:return None
  lam=ff_mul(ff_add([a],ff_mul([3],ff_mul(x1,x1,mod),mod),mod),ff_inv(ff_mul([2],y1,mod),mod),mod)
 elif x1==x2:return None
 else:
  lam=ff_mul(ff_sub(y2,y1,mod),ff_inv(ff_sub(x2,x1,mod),mod),mod)
 xr=ff_sub(ff_sub(ff_mul(lam,lam,mod),x1,mod),x2,mod)
 yr=ff_sub(ff_mul(lam,ff_sub(x1,xr,mod),mod),y1,mod)
 return xr,yr
def ec_mul(k,Pt,a,b,mod):
 R=None;Q=Pt
 while k:
  if k&1:R=ec_add(R,Q,a,b,mod)
  Q=ec_add(Q,Q,a,b,mod);k//=2
 return R
# Fq2 = Fq[z]/(z^2-rhs), elements (u,v)
def fq2_add(u,v,mod):
 return (pdiv(ff_add(u[0],v[0],mod),mod)[1],pdiv(ff_add(u[1],v[1],mod),mod)[1])
def fq2_mul(u,v,rhs,mod):
 return (pdiv(ff_add(ff_mul(u[0],v[0],mod),ff_mul(ff_mul(u[1],v[1],mod),rhs,mod),mod),mod)[1],
         pdiv(ff_add(ff_mul(u[0],v[1],mod),ff_mul(u[1],v[0],mod),mod),mod)[1])
def fq2_inv(u,rhs,mod):
 den=pdiv(ff_sub(ff_mul(u[0],u[0],mod),ff_mul(ff_mul(u[1],u[1],mod),rhs,mod),mod),mod)[1]
 iv=ff_inv(den,mod)
 if iv is None:return None
 return ff_mul(u[0],iv,mod),[(-x)%P for x in ff_mul(u[1],iv,mod)]
def ec_add2(P1,Q1,a,b,rhs,mod):
 if P1 is None:return Q1
 if Q1 is None:return P1
 x1,y1=P1;x2,y2=Q1
 # canonicalize components so equal field elements compare equal
 x1=(pdiv(x1[0],mod)[1],pdiv(x1[1],mod)[1])
 x2=(pdiv(x2[0],mod)[1],pdiv(x2[1],mod)[1])
 y1=(pdiv(y1[0],mod)[1],pdiv(y1[1],mod)[1])
 y2=(pdiv(y2[0],mod)[1],pdiv(y2[1],mod)[1])
 if x1==x2 and y1==y2:
  if y1==([0],[0]):return None
  three=([3],[0]);xx=fq2_mul(x1,x1,rhs,mod)
  lam=fq2_mul(fq2_add(([a],[0]),fq2_mul(three,xx,rhs,mod),mod),fq2_inv(fq2_mul(([2],[0]),y1,rhs,mod),rhs,mod),rhs,mod)
 elif x1==x2:return None
 else:
  lam=fq2_mul(fq2_add(y2,([(-x)%P for x in y1[0]],[(-x)%P for x in y1[1]]),mod),fq2_inv(fq2_add(x2,([(-x)%P for x in x1[0]],[(-x)%P for x in x1[1]]),mod),rhs,mod),rhs,mod)
 xr=fq2_add(fq2_add(fq2_mul(lam,lam,rhs,mod),([(-x)%P for x in x1[0]],[(-x)%P for x in x1[1]]),mod),([(-x)%P for x in x2[0]],[(-x)%P for x in x2[1]]),mod)
 yr=fq2_add(fq2_mul(lam,fq2_add(x1,([(-x)%P for x in xr[0]],[(-x)%P for x in xr[1]]),mod),rhs,mod),([(-x)%P for x in y1[0]],[(-x)%P for x in y1[1]]),mod)
 return xr,yr
def ec_mul2(k,Pt,a,b,rhs,mod):
 R=None;Q=Pt
 while k:
  if k&1:R=ec_add2(R,Q,a,b,rhs,mod)
  Q=ec_add2(Q,Q,a,b,rhs,mod);k//=2
 return R
def frob2(Pt,rhs,mod):
 # Frobenius on Fq2 = Fq[z]/(z^2-rhs), Fq=Fp[x]/mod.
 x,y=Pt
 xp=ff_pow(x[0],P,mod)
 rp=ff_pow(rhs,(P-1)//2,mod)
 yp=fq2_add((ff_pow(y[0],P,mod),[0]),fq2_mul(([0],ff_pow(y[1],P,mod)),(rp,[0]),rhs,mod),mod)
 return ((xp,[0]),yp)
def factor_edf(f,d):
 # f is a squarefree product of irreducible degree-d factors.
 if len(f)-1==d:return [f]
 import random
 while True:
  g=[random.randrange(P) for _ in range(len(f))]
  h=psub(ppowmod(g,(pow(P,d)-1)//2,f),[1])
  g1=pgcd(f,h)
  if len(g1)>1 and len(g1)<len(f):
   return factor_edf(g1,d)+factor_edf(pdiv(f,g1)[0],d)
def t_mod_l(l,a,b):
 # Schoof relation: pi^2 - t*pi + p = 0 on E[l], i.e.
 # Frob(Frob(P)) + [p]P = [t]Frob(P).
 poly=psi_pair(l,a,b)[0]
 facs=distinct_degree(poly)
 for d,fac in facs:
  if d==1 and len(fac)-1==1:
   # linear factor: work over Fp, with Fq2 for the y-coordinate
   r=(-fac[0])%P
   rhs=(pow(r,3,P)+a*r+b)%P
   mod=[0,1]
   Pt=(([r],[0]),([0],[1]))
   F=frob2(Pt,[rhs],mod);FF=frob2(F,[rhs],mod)
   pP=ec_mul2(P%l,Pt,a,b,[rhs],mod)
   lhs=ec_add2(FF,pP,a,b,[rhs],mod)
   for t in range(l):
    qt=ec_mul2(t,F,a,b,[rhs],mod)
    if qt is None and lhs is None:return t
    if qt is not None and lhs is not None:
     if (pdiv(qt[0][0],mod)[1],pdiv(qt[0][1],mod)[1])==(pdiv(lhs[0][0],mod)[1],pdiv(lhs[0][1],mod)[1]) and (pdiv(qt[1][0],mod)[1],pdiv(qt[1][1],mod)[1])==(pdiv(lhs[1][0],mod)[1],pdiv(lhs[1][1],mod)[1]):return t
  elif d==1 and len(fac)-1==2:
   # quadratic factor with two Fp-rational roots
   a2,a1,a0=fac[2],fac[1],fac[0]
   disc=(a1*a1-4*a2*a0)%P
   sd=pow(disc,(P+1)//4,P)
   roots=[(-a1+sd)*inv(2*a2)%P,(-a1-sd)*inv(2*a2)%P]
   for r in roots:
    rhs=(pow(r,3,P)+a*r+b)%P
    mod=[0,1]
    Pt=(([r],[0]),([0],[1]))
    F=frob2(Pt,[rhs],mod);FF=frob2(F,[rhs],mod)
    pP=ec_mul2(P%l,Pt,a,b,[rhs],mod)
    lhs=ec_add2(FF,pP,a,b,[rhs],mod)
    for t in range(l):
     qt=ec_mul2(t,F,a,b,[rhs],mod)
     if qt is None and lhs is None:return t
     if qt is not None and lhs is not None:
      if (pdiv(qt[0][0],mod)[1],pdiv(qt[0][1],mod)[1])==(pdiv(lhs[0][0],mod)[1],pdiv(lhs[0][1],mod)[1]) and (pdiv(qt[1][0],mod)[1],pdiv(qt[1][1],mod)[1])==(pdiv(lhs[1][0],mod)[1],pdiv(lhs[1][1],mod)[1]):return t
  else:
   # product of irreducible degree-d factors: factor and use one
   for mod in factor_edf(fac,d):
    alpha=[0,1]
    rhs=ff_add(ff_add(ff_pow(alpha,3,mod),ff_mul([a],alpha,mod),mod),[b],mod)
    beta=ff_sqrt(rhs,mod)
    if beta is not None:
     Pt=(alpha,beta)
     F=(ff_pow(alpha,P,mod),ff_pow(beta,P,mod))
     FF=(ff_pow(F[0],P,mod),ff_pow(F[1],P,mod))
     pP=ec_mul(P%l,Pt,a,b,mod)
     lhs=ec_add(FF,pP,a,b,mod)
     for t in range(l):
      qt=ec_mul(t,F,a,b,mod)
      if qt is None and lhs is None:return t
      if qt is not None and lhs is not None:
       if pdiv(qt[0],mod)[1]==pdiv(lhs[0],mod)[1] and pdiv(qt[1],mod)[1]==pdiv(lhs[1],mod)[1]:return t
    else:
     Pt=((alpha,[0]),([0],[1]))
     F=frob2(Pt,rhs,mod);FF=frob2(F,rhs,mod)
     pP=ec_mul2(P%l,Pt,a,b,rhs,mod)
     lhs=ec_add2(FF,pP,a,b,rhs,mod)
     for t in range(l):
      qt=ec_mul2(t,F,a,b,rhs,mod)
      if qt is None and lhs is None:return t
      if qt is not None and lhs is not None:
       if (pdiv(qt[0][0],mod)[1],pdiv(qt[0][1],mod)[1])==(pdiv(lhs[0][0],mod)[1],pdiv(lhs[0][1],mod)[1]) and (pdiv(qt[1][0],mod)[1],pdiv(qt[1][1],mod)[1])==(pdiv(lhs[1][0],mod)[1],pdiv(lhs[1][1],mod)[1]):return t
 return None
if __name__=='__main__':
 for l in [3,5,7,11,13]:
  print(l,t_mod_l(l,A,B),TAU%l)
