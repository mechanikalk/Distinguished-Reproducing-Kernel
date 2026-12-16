from p256lib import P,A,B,inv
from factor7 import allfac

def make_ops(MOD):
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
 return trim,padd,psub,pscale,f8mul,f8pow,f8inv,f8div

for idx,(deg,MOD) in enumerate(allfac):
 trim,padd,psub,pscale,f8mul,f8pow,f8inv,f8div=make_ops(MOD)
 r=[0,1]
 f_r=padd(f8mul(r,f8mul(r,r)),pscale(r,-3));f_r=padd(f_r,[B])
 # Fp16 = Fp8[y]/(y^2-f_r)
 def f16add(u,v):return (padd(u[0],v[0]),padd(u[1],v[1]))
 def f16sub(u,v):return (psub(u[0],v[0]),psub(u[1],v[1]))
 def f16mul(u,v):return (padd(f8mul(u[0],v[0]),f8mul(f8mul(u[1],v[1]),f_r)),padd(f8mul(u[0],v[1]),f8mul(u[1],v[0])))
 def f16inv(u):
  den=psub(f8mul(u[0],u[0]),f8mul(f8mul(u[1],u[1]),f_r));di=f8inv(den)
  return (f8mul(u[0],di),pscale(f8mul(u[1],di),-1))
 def f16div(u,v):return f16mul(u,f16inv(v))
 def add16(P1,Q):
  if P1 is None:return Q
  if Q is None:return P1
  x,y=P1;u,v=Q
  if x==u:
   if f16add(y,v)==([0],[0]):return None
   m=f16div(f16sub(f16mul(([3],[0]),f16mul(x,x)),([3],[0])),f16mul(([2],[0]),y))
  else:m=f16div(f16sub(v,y),f16sub(u,x))
  xr=f16sub(f16sub(f16mul(m,m),x),u)
  yr=f16sub(f16mul(m,f16sub(x,xr)),y)
  return xr,yr
 def mul16(k,Pt):
  R=None
  while k:
   if k&1:R=add16(R,Pt)
   Pt=add16(Pt,Pt);k>>=1
  return R
 T=((r,[0]),([0],[1]))
 print('factor',idx,'7T is O',mul16(7,T) is None)
 rp=f8pow(r,P)
 matches=[]
 for m in range(1,7):
  Pt=mul16(m,T)
  if Pt and Pt[0]==rp:matches.append(m)
 print(' Frobenius x matches x([m]T) for m=',matches)
 # Check y too: Frobenius y = y^p. Compute y^p in Fp16: (a+b y)^p =
 # a^p + b^p y^p; y^p = y * (y^2)^((p-1)/2) = y * f_r^((p-1)/2).
 # Since f_r is in Fp8, f_r^((p-1)/2) is an element of Fp8 with square 1,
 # i.e., ±1 if f_r is square in Fp8, or an element of norm? In Fp16,
 # y^p/y = f_r^((p-1)/2), whose square is f_r^(p-1). For y^p = ±y, I need
 # f_r^((p-1)/2)=±1, i.e., f_r is square in Fp8. If f_r is nonsquare, y^p
 # is not ±y, but Frob(T) could still be [m]T with y matching for some m.
 # Compute y^p directly using Frobenius on Fp8 coefficients: for a=sum a_i x^i,
 # a^p = sum a_i x^{ip} mod MOD. Then y^p = b^p * y * f_r^((p-1)/2)? Wait
 # (a+b y)^p = a^p + b^p y^p, and y^p = y * (y^2)^((p-1)/2) = y*f_r^((p-1)/2).
 # So Frob(T) = (r^p, y * f_r^((p-1)/2)). Compare to [m]T.
 fp=(f8pow(f_r,(P-1)//2))
 yp=([0],fp)  # y * fp
 frob=(rp,yp)
 for m in range(1,7):
  if mul16(m,T)==frob:print(' Frob(T)=[m]T for m=',m)
