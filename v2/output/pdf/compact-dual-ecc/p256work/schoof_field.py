from p256lib import *
# Schoof t mod l using actual finite fields and factored psi_l.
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
def pderiv(a):return trim([(i*a[i])%P for i in range(1,len(a))])
def monic(a):
 lc=a[-1];return [x*inv(lc)%P for x in a]
def squarefree_factor(f):
 # returns list of (factor,mult) for monic squarefree f
 f=monic(f);res=[];d=1
 while len(f)>1:
  g=pgcd(f,pderiv(f))
  if len(g)==1:
   res.append((f,d));break
  w=pdiv(f,g)[0]
  i=1
  while len(w)>1:
   y=pgcd(w,g)
   fac=pdiv(w,y)[0]
   if len(fac)>1:res.append((monic(fac),d*i))
   w=y;g=pdiv(g,y)[0];i+=1
  if len(g)>1:
   # p-th power: take p-th root coefficients
   root=[g[i] for i in range(0,len(g),P)]
   for fac,m in squarefree_factor(root):res.append((fac,m*P))
 return res
def berlekamp_split(f,d):
 # split squarefree f of degree n into irreducible factors of degree d
 f=monic(f);n=len(f)-1
 if n==d:return [f]
 # Q matrix: x^(P*i) mod f
 Q=[]
 for i in range(n):
  xi=[0]*i+[1]
  Q.append(ppowmod(xi,P,f))
 # Find nullspace of Q^T-I over Fp
 M=[]
 for j in range(n):
  row=[]
  for i in range(n):
   q=Q[i][j] if j<len(Q[i]) else 0
   row.append((q-(1 if i==j else 0))%P)
  M.append(row)
 # Gaussian elimination to get nullspace basis
 A=[row[:] for row in M];pivs=[];r=0
 for c in range(n):
  piv=next((rr for rr in range(r,n) if A[rr][c]%P),None)
  if piv is None:continue
  A[r],A[piv]=A[piv],A[r]
  iv=inv(A[r][c]);A[r]=[x*iv%P for x in A[r]]
  for rr in range(n):
   if rr!=r and A[rr][c]%P:
    f0=A[rr][c];A[rr]=[(A[rr][k]-f0*A[r][k])%P for k in range(n)]
  pivs.append(c);r+=1
 free=[c for c in range(n) if c not in pivs]
 basis=[]
 for fc in free:
  vec=[0]*n;vec[fc]=1
  for rr in range(len(pivs)-1,-1,-1):
   c=pivs[rr];vec[c]=(-sum(A[rr][k]*vec[k] for k in range(c+1,n)))%P
  basis.append(vec)
 # basis includes constants; use random combinations to split
 import random
 factors=[f]
 while len(factors)<n//d:
  # random combination of basis vectors
  coeff=[random.randrange(P) for _ in basis]
  h=[0]*n
  for c,v in zip(coeff,basis):
   for i in range(n):h[i]=(h[i]+c*v[i])%P
  h=trim(h)
  if len(h)<=1:continue
  # split using h^((p^d-1)/2)-1? For equal-degree d, use trace
  # Tr(h)=h+h^p+...+h^(p^(d-1)) and gcd with f.
  tr=[0]
  term=h
  for _ in range(d):
   tr=padd(tr,term);term=ppowmod(term,P,f)
  g=pgcd(f,psub(tr,[1]))
  if len(g)>1 and len(g)<len(f):
   factors=pdiv(f,g)[0:1]+[g]
   # recursively split
   out=[]
   for fac in factors:
    if len(fac)-1==d:out.append(monic(fac))
    else:out.extend(berlekamp_split(fac,d))
   return out
 return factors
def factor_poly(f):
 f=monic(f)
 # distinct-degree factorization
 x=[0,1];h=x;res=[];remaining=f;d=1
 while len(remaining)>1:
  h=ppowmod(h,P,remaining)
  g=pgcd(remaining,psub(h,x))
  if len(g)>1:
   # g is product of irreducible factors of degree dividing d
   # split g into degree-d factors via berlekamp_split
   for fac in berlekamp_split(g,d):res.append(fac)
   remaining=pdiv(remaining,g)[0]
   h=pdiv(h,remaining)[1] if len(remaining)>1 else [0]
  d+=1
  if d>len(remaining):break
 if len(remaining)>1:res.append(monic(remaining))
 return res
# Finite field Fp[alpha]/mod, elements are coefficient lists.
def ff_add(a,b,mod):return padd(a,b)
def ff_mul(a,b,mod):return pdiv(pmul(a,b),mod)[1]
def ff_pow(a,e,mod):
 r=[1]
 while e:
  if e&1:r=ff_mul(r,a,mod)
  a=ff_mul(a,a,mod);e//=2
 return r
def ff_inv(a,mod):
 d,s,t=egcd(a,mod)
 if len(d)!=1:return None
 return pdiv(s,mod)[1]
def ff_sqrt(a,mod):
 # Tonelli-Shanks in Fq, q=p^d
 q=P**deg(mod)
 if a==[0]:return [0]
 # find non-square z
 import random
 while True:
  z=[random.randrange(P) for _ in range(deg(mod))]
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
def deg(a):return len(a)-1
def ff_eq(a,b):return trim(a[:])==trim(b[:])
# Elliptic curve over Fq
def ec_add(P1,Q1,a,b,mod):
 if P1 is None:return Q1
 if Q1 is None:return P1
 x1,y1=P1;x2,y2=Q1
 if ff_eq(x1,x2) and ff_eq(y1,y2):
  if y1==[0]:return None
  lam=ff_mul(ff_add([3],ff_mul([0,0,3],ff_mul(x1,x1,mod),mod),mod),ff_inv(ff_mul([2],y1,mod),mod),mod)
  # 3x^2+a
  lam=ff_mul(ff_add([a],ff_mul([3],ff_mul(x1,x1,mod),mod),mod),ff_inv(ff_mul([2],y1,mod),mod),mod)
 elif ff_eq(x1,x2):
  return None
 else:
  lam=ff_mul(ff_add(y2,[(-v)%P for v in y1]),ff_inv(ff_add(x2,[(-v)%P for v in x1]),mod),mod)
 xr=ff_add(ff_add(ff_mul(lam,lam,mod),[(-v)%P for v in x1]),[(-v)%P for v in x2])
 yr=ff_add(ff_mul(lam,ff_add(x1,[(-v)%P for v in xr]),mod),[(-v)%P for v in y1])
 return xr,yr
def ec_mul(k,Pt,a,b,mod):
 R=None;Q=Pt
 while k:
  if k&1:R=ec_add(R,Q,a,b,mod)
  Q=ec_add(Q,Q,a,b,mod);k//=2
 return R
def t_mod_l(l,a,b):
 # get psi_l polynomial (x-only for odd l) from schoof2
 from schoof2 import psi_pair
 pr=psi_pair(l,a,b)
 if pr[1]!=[0]:return None
 poly=pr[0]
 factors=factor_poly(poly)
 for fac in factors:
  d=deg(fac)
  if d==0:continue
  # Fp[alpha]/fac, alpha=[0,1]
  alpha=[0,1]
  rhs=ff_add(ff_add(ff_pow(alpha,3,fac),[a*alpha[i]%P for i in range(len(alpha))]),[b],fac)
  beta=ff_sqrt(rhs,fac)
  if beta is None:
   # y in Fp2 extension; skip for now
   continue
  Pt=(alpha,beta)
  F=(ff_pow(alpha,P,fac),ff_pow(beta,P,fac))
  pP=ec_mul(P%l,Pt,a,b,fac)
  lhs=ec_add(F,pP,a,b,fac)
  for t in range(l):
   if ec_mul(t,Pt,a,b,fac)==lhs:return t
 return None
if __name__=='__main__':
 for l in [3,5,7,11,13]:
  print(l,t_mod_l(l,A,B),TAU%l)
