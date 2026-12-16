from p256lib import P,A,B,inv
from factor7 import allfac

MOD=allfac[0][1]
def trim(a):
 while len(a)>1 and a[-1]%P==0:a.pop()
 return a
def pdiv(a,b):
 a=a[:];q=[0]*max(1,len(a)-len(b)+1)
 while len(a)>=len(b) and not(len(a)==1 and a[0]==0):
  d=a[-1]*inv(b[-1])%P;k=len(a)-len(b);q[k]=d
  for i in range(len(b)):a[i+k]=(a[i+k]-d*b[i])%P
  trim(a)
 return trim(q),a
def pmul(a,b):
 r=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):r[i+j]=(r[i+j]+x*y)%P
 return trim(r)
def padd(a,b):
 r=[0]*max(len(a),len(b))
 for i in range(len(r)):r[i]=((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0))%P
 return trim(r)
def psub(a,b):return padd(a,[(-x)%P for x in b])
def pscale(a,s):return trim([x*s%P for x in a])
def reduce_poly(a):
 a=a[:]
 for k in range(len(a)-1,len(MOD)-2,-1):
  c=a[k]*inv(MOD[-1])%P
  for j in range(len(MOD)):a[k-len(MOD)+1+j]=(a[k-len(MOD)+1+j]-c*MOD[j])%P
 return trim(a)
def f8mul(a,b):return reduce_poly(pmul(a,b))
def f8pow(a,e):
 r=[1]
 while e:
  if e&1:r=f8mul(r,a)
  a=f8mul(a,a);e//=2
 return r
def f8inv(a):
 def divmod_poly(x,y):
  x=x[:];q=[0]*max(1,len(x)-len(y)+1)
  while len(x)>=len(y) and not(len(x)==1 and x[0]==0):
   d=x[-1]*inv(y[-1])%P;k=len(x)-len(y);q[k]=d
   for i in range(len(y)):x[i+k]=(x[i+k]-d*y[i])%P
   trim(x)
  return trim(q),x
 r0,r1=MOD[:],a[:];s0,s1=[0],[1]
 while not(len(r1)==1 and r1[0]==0):
  q,r=divmod_poly(r0,r1);r0,r1=r1,r;s0,s1=s1,psub(s0,pmul(q,s1))
 z=inv(r0[-1]);return [x*z%P for x in s0]
def f8div(a,b):return f8mul(a,f8inv(b))
r=[0,1]
f_r=padd(pmul(r,pmul(r,r)),pscale(r,-3));f_r=padd(f_r,[B])
# Find a square root of f_r in Fp8 using Tonelli-Shanks, or construct Fp16.
# Since we only need x([m]T), use the x-only doubling/addition formulas with
# y2=f_r and a formal y. We can compute x(2T) and x(3T), then use the
# differential addition chain for multiples of T:
# x(2T) = (r^4-2a r^2-8b r+a^2)/(4 f_r)
x2=f8div(padd(psub(pmul(r,pmul(r,pmul(r,r))),pscale(pmul(r,r),2*A)),pscale(r,-8*B)),pscale(f_r,4))
# x(3T) = r - psi2*psi4/psi3^2, with psi2=2y, psi4=4y*inner4, so
# psi2*psi4/psi3^2 = 8 f_r inner4/psi3^2.
# Compute psi3 and inner4 evaluated at r.
def evalpoly(poly):
 out=[0]
 for c in reversed(poly):out=padd(f8mul(out,r),[c])
 return out
inner4=[(-8*B*B-A**3)%P,(-4*A*B)%P,(-5*A*A)%P,20*B,5*A,0,1]
psi3poly=[(-A*A)%P,12*B,6*A,0,3]
inner=evalpoly(inner4);psi3v=evalpoly(psi3poly)
x3=psub(r,f8div(pscale(f8mul(f_r,inner),8),f8mul(psi3v,psi3v)))
print('x2',x2)
print('x3',x3)
# For m=4,5,6, use the group law in Fp16 with y = sqrt(f_r). Since Fp8^* has
# order P^8-1, and P^8 mod 4? P ≡ 3 mod 4, P^8 ≡ 1 mod 4, so sqrt requires
# Tonelli-Shanks. Implement generic Tonelli-Shanks for Fp8.
def f8sqrt(a):
 q=P**8
 if f8pow(a,(q-1)//2)!= [1]: return None
 t=q-1;s=0
 while t%2==0:s+=1;t//=2
 # find non-square z
 z=[1,1]
 while f8pow(z,(q-1)//2)==[1]:
  z=[z[0],z[1]+1]
 c=f8pow(z,t)
 x=f8pow(a,(t+1)//2)
 b=f8pow(a,t)
 for m in range(1,s+1):
  if b==[1]: return x
  b2=b;i=0
  while b2!=[1] and i<m:
   b2=f8mul(b2,b2);i+=1
  if i==m: return None
  t2=f8pow(c,1<<(s-i-1))
  x=f8mul(x,t2)
  c=f8mul(t2,t2)
  b=f8mul(b,c)
 return x
y=f8sqrt(f_r)
print('y found',y is not None,'check',f8mul(y,y)==f_r if y else None)
def add8(P1,Q):
 if P1 is None:return Q
 if Q is None:return P1
 x,y=P1;u,v=Q
 if x==u:
  if padd(y,v)==[0]:return None
  m=f8div(psub(pscale(pmul(x,x),3),[3]),pscale(y,2))
 else:m=f8div(psub(v,y),psub(u,x))
 xr=psub(psub(pmul(m,m),x),u)
 yr=psub(pmul(m,psub(x,xr)),y)
 return xr,yr
def mul8(k,Pt):
 R=None
 while k:
  if k&1:R=add8(R,Pt)
  Pt=add8(Pt,Pt);k>>=1
 return R
T=(r,y)
for m in range(1,7):
 Pt=mul8(m,T)
 print('x',m,Pt[0] if Pt else None)
rp=f8pow(r,P)
print('rp',rp)
for m in range(1,7):
 Pt=mul8(m,T)
 if Pt and Pt[0]==rp:print('MATCH',m)
