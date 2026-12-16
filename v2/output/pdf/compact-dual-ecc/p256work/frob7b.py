from p256lib import P,A,B,inv
from factor7 import allfac
from psi7 import psi2,psi3,psi4,psi5,psi6,psi7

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
def mulE8(u,v):
 return (padd(pmul(u[0],v[0]),pmul(pmul(u[1],v[1]),f_r)),padd(pmul(u[0],v[1]),pmul(u[1],v[0])))
def invE8(u):
 den=psub(pmul(u[0],u[0]),pmul(pmul(u[1],u[1]),f_r))
 di=f8inv(den)
 return (pmul(u[0],di),pscale(pmul(u[1],di),-1))
def divE8(u,v):return mulE8(u,invE8(v))
def evalpoly(poly):
 out=[0]
 for c in reversed(poly):
  out=f8mul(out,r)
  out=padd(out,[c])
 return out
def psi_val(n):
 pair={0:([0],[0]),1:([1],[0]),2:psi2,3:psi3,4:psi4,5:psi5,6:psi6,7:psi7}[n]
 return (evalpoly(pair[0]),evalpoly(pair[1]))
def x_m(m):
 num=mulE8(psi_val(m-1),psi_val(m+1))
 den=mulE8(psi_val(m),psi_val(m))
 frac=divE8(num,den)
 return reduce_poly(psub(r,frac[0]))
rp=f8pow(r,P)
print('r^p',rp)
for m in range(1,7):
 xm=x_m(m)
 print('x',m,xm,'match',xm==rp)
