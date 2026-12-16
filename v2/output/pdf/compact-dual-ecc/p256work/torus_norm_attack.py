from p256lib import *
# Explore a potential scalar readout via the norm-one torus and the
# linear norm form. The key quantities:
# z(kG) in Fp2, norm 1, order dividing p+1 = 2^96*7*274177*L2.
# S(z)=A z+B/z+2, linear.
# If z(k) satisfies a linear recurrence of order 2 with constant
# coefficients, then S(k) does too and we can compute k via
# baby-step giant-step in the recurrence. Earlier we found no linear
# recurrence for x(k) up to order 100, but z(k) is only defined for
# half the k. Over Fp2, z(k) is always defined. We need Fp2
# arithmetic and a consistent choice of z(k) (the two roots are
# inverses). Perhaps z(k) with a consistent sign choice satisfies a
# low-order recurrence, while x(k) does not because it identifies
# z and z^-1. Implement Fp2 and test linear recurrences for z(k),
# using a fixed nonsquare for Fp2 and a deterministic sqrt.
# Find a nonsquare in Fp.
ns=2
while chi(ns)!=P-1: ns+=1
# Fp2 = Fp[s]/(s^2-ns)
def f2add(a,b):return ((a[0]+b[0])%P,(a[1]+b[1])%P)
def f2mul(a,b):return ((a[0]*b[0]+ns*a[1]*b[1])%P,(a[0]*b[1]+a[1]*b[0])%P)
def f2pow(a,e):
 r=(1,0);x=a
 while e:
  if e&1:r=f2mul(r,x)
  x=f2mul(x,x);e//=2
 return r
def f2inv(a):
 # (a+bs)^-1=(a-bs)/(a^2-ns b^2)
 den=(a[0]*a[0]-ns*a[1]*a[1])%P
 return (a[0]*inv(den)%P,(-a[1])*inv(den)%P)
def f2sqrt(a):
 # p=3 mod4, but for Fp2 use exponent (p^2+1)/4 if p^2=1 mod4?
 # p^2=1 mod4, so (p^2+1)/4 is not integer. Use Tonelli-Shanks or
 # note p=3 mod4: sqrt(a+bs) formula. For now, z(k) can be computed
 # as roots of z^2-xz+1; use the quadratic formula with Fp2 sqrt via
 # Tonelli-Shanks.
 return f2sqrt_ts(a)
def f2sqrt_ts(a):
 q=P*P-1;s=0
 while q%2==0:s+=1;q//=2
 # find non-square z
 z=(2,0)
 while f2pow(z,(P*P-1)//2)==(1,0):
  z=(z[0]+1,z[1])
 c=f2pow(z,q);x=f2pow(a,(q+1)//2);t=f2pow(a,q);m=s
 while t!=(1,0):
  i=1;t2=f2mul(t,t)
  while t2!=(1,0):t2=f2mul(t2,t2);i+=1
  b=c
  for _ in range(m-i-1):b=f2mul(b,b)
  x=f2mul(x,b);t=f2mul(t,f2mul(b,b));c=f2mul(b,b);m=i
 return x
def z_of_point(Pt):
 x,y=Pt
 # z^2-xz+1=0, disc=x^2-4
 disc=(x*x-4)%P
 sd=f2sqrt((disc,0))
 return ((x+sd[0])*inv(2)%P,sd[1]*inv(2)%P)
# Verify z+z^-1=x and z*z^-1=1.
for k in range(1,10):
 z=z_of_point(mul(k))
 x=mul(k)[0]
 assert f2add(z,f2inv(z))[0]==x
# Build sequence z(k) for k=1..200 and test linear recurrence with
# constant coefficients over Fp2. Missing no points now.
Z=[None]+[z_of_point(mul(k)) for k in range(1,201)]
for order in range(1,11):
 # solve Z[k]=sum c_i Z[k-i] using first order equations
 M=[];Y=[]
 for k in range(order+1,order+order+1):
  M.append([Z[k-i] for i in range(1,order+1)]);Y.append(Z[k])
 # Gaussian over Fp2
 A=[[M[i][j] for j in range(order)]+[Y[i]] for i in range(order)]
 for col in range(order):
  piv=next((rr for rr in range(col,order) if A[rr][col]!=(0,0)),None)
  if piv is None:break
  A[col],A[piv]=A[piv],A[col]
  iv=f2inv(A[col][col]);A[col]=[f2mul(q,iv) for q in A[col]]
  for rr in range(order):
   if rr!=col:
    f=A[rr][col];A[rr]=[f2add(A[rr][c],(-f2mul(f,A[col][c])[0]%P,(-f2mul(f,A[col][c])[1])%P)) for c in range(order+1)]
 coeff=[A[i][-1] for i in range(order)]
 ok=True
 for k in range(order+1,201):
  sm=(0,0)
  for i in range(1,order+1):sm=f2add(sm,f2mul(coeff[i-1],Z[k-i]))
  if sm!=Z[k]:ok=False;break
 print('order',order,'holds',ok)
