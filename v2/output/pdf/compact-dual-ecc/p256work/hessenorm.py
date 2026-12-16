from p256lib import *
import random
# Fp3 arithmetic using the 3-division quotient cubic as modulus, from
# fp3util.py.
from fp3util import add,sub,mul,pow_,inv_,frob,MOD
# The Hesse quartic is f_t(mu)=mu^4-t mu^3+8mu+t, with t^3=j/27. The
# original curve's t is in Fp3 (since the Hesse model is over Fp3).
# Find t as a cube root of j/27 in Fp3. The cube root can be computed
# by exponentiation: in Fp3, the multiplicative group has order p^3-1,
# and p^3-1 is divisible by 3. The cube root is not unique. Use the
# *Pohlig-Hellman* root extraction or a simple exponentiation if
# gcd(3,(p^3-1)/3)?? p ≡1 mod 3, so p^3-1 is divisible by 3, and the
# cube map has kernel 3. Use Cantor-Zassenhaus over Fp3 for x^3-t3.
# Implement polynomial arithmetic over Fp3.
def trim(a):
 while len(a)>1 and a[-1]==[0,0,0]:a.pop()
 return a
def pdiv(a,b):
 a=a[:];q=[[0,0,0]]*max(1,len(a)-len(b)+1)
 while len(a)>=len(b) and not(len(a)==1 and a[0]==[0,0,0]):
  d=mul(a[-1],inv_(b[-1]));k=len(a)-len(b);q[k]=d
  for i in range(len(b)):a[i+k]=sub(a[i+k],mul(d,b[i]))
  trim(a)
 return trim(q),a
def pmul(a,b):
 r=[[0,0,0]]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):r[i+j]=add(r[i+j],mul(x,y))
 return trim(r)
def ppowmod(f,e,m):
 r=[[1,0,0]]
 while e:
  if e&1:r=pdiv(pmul(r,f),m)[1]
  f=pdiv(pmul(f,f),m)[1];e//=2
 return r
def pgcd(a,b):
 while not(len(b)==1 and b[0]==[0,0,0]):
  _,r=pdiv(a,b);a,b=b,r
 z=inv_(a[-1]);return [mul(x,z) for x in a]
def roots_poly(poly):
 # Find roots in Fp3 using Cantor-Zassenhaus.
 xp=ppowmod([[0,0,0],[1,0,0]],P**3,poly)
 h=xp[:]
 if len(h)<2:h += [[0,0,0]]*(2-len(h))
 h[1]=sub(h[1],[1,0,0]);h=trim(h)
 g=pgcd(poly,h)
 if len(g)==1:return []
 def split(g):
  if len(g)==2:return [mul([-x for x in g[0]],inv_(g[1]))]
  for _ in range(100):
   a=[[random.randrange(P),random.randrange(P),random.randrange(P)] for _ in range(len(g)-1)]
   h=ppowmod(a,(P**3-1)//2,g)
   for sign in [1,-1]:
    hh=h[:]
    hh[0]=add(hh[0],[sign,0,0]);hh=trim(hh)
    d=pgcd(g,hh)
    if 1<len(d)-1<len(g)-1:
     q,_=pdiv(g,d)
     return split(d)+split(q)
  return []
 return split(g)
j=6912*A**3*inv(4*A**3+27*B*B)%P
t3=j*inv(27)%P
# t^3=t3 in Fp3. Find cube roots of t3 (as an element of Fp3).
t3e=[t3,0,0]
roots=roots_poly([[-x for x in t3e],[0,0,0],[0,0,0],[1,0,0]])
print('t roots',roots)
# For each t, compute the roots of the Hesse quartic and the norms.
for t in roots:
 # f_t(mu)=mu^4-t mu^3+8mu+t
 quartic=[[0,0,0] for _ in range(5)]
 quartic[4]=[1,0,0]
 quartic[3]=[-t[0]%P,-t[1]%P,-t[2]%P]
 quartic[1]=[8,0,0]
 quartic[0]=t
 roots_mu=roots_poly(quartic)
 print('t',t,'roots',roots_mu)
 # Compute norms N(mu)=mu^(1+p+p^2) for roots in Fp3.
 norms=[]
 for mu in roots_mu:
  n=mul(mul(mu,pow_(mu,P)),pow_(mu,P**2))
  norms.append(n)
 print('norms',norms)
 # Sum norms in Fp3 (should be in Fp for the two orbits).
 print('sum',norms)
