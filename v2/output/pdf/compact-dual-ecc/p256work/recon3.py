from p256lib import *
import pickle,random
with open('pullback3_quotient.pkl','rb') as f:Q=pickle.load(f)
# Assume Q3 is a product of 4 trilinear polynomials. Use the *top-degree*
# structure to solve for the factors. Alternatively, use the fact that c4
# (coefficient of u^4) is the product of the A_i(v,w) (the coefficients of
# u in each trilinear factor). c4 has degree 4 in v,w and 25 terms. If the
# A_i are bilinear, then c4 is a product of 4 bilinear polynomials. We can
# find the A_i by factoring c4 as a bivariate polynomial. Since c4 has
# degree 4 in each variable, and each A_i is bilinear, we can use the
# following method: for generic w, c4(v,w) is a quartic in v. Its roots
# are v_i(w) = -B_i/A_i? If A_i=a_i v + b_i(w), with b_i linear in w,
# then the roots are rational functions of w of degree 1. We can find the
# A_i by factoring c4 over the rational function field Fp(w). Use
# polynomial factorization in v over Fp(w) via a simple algorithm: find
# roots in Fp(w) by solving the quartic? We can use the fact that the
# roots are rational functions of degree 1, so they can be interpolated
# from specializations.
# For each root r_i(w) of c4(v,w)=0, we have c4(r_i(w),w)=0. If r_i(w) is
# a Möbius function of w, then we can track it using the *implicit*
# equation and Hensel lifting. But maybe it is easier to use the
# *factorization* of c4 into bilinear polynomials via a linear algebra
# approach. A bilinear polynomial A_i=a_i v w + b_i v + c_i w + d_i has 4
# coefficients. The product of 4 such polynomials has 16 coefficients, but
# scaling gives 4 degrees of freedom, so 12 effective. c4 has 25
# coefficients, so the system is overdetermined. We can set up equations
# for the coefficients by expanding the product and solving. The equations
# are polynomial, but we can use the *top-degree* terms to solve
# recursively.
# Alternatively, use a general multivariate factorization algorithm. Since
# c4 is only degree 4 in two variables, we can use the *Kronecker
# substitution*: substitute v=z^D, w=z, factor the univariate polynomial
# in z, then lift the factors. Choose D>degree in w (e.g., D=5). The
# univariate polynomial has degree 4*D+4=24. Factor it over Fp into linear
# factors? If c4 factors into bilinear polynomials, the Kronecker
# substitution may not preserve the factorization unless D is large and
# the factors have distinct leading terms; but it often does. Then we can
# reconstruct the bivariate factors from the univariate factors by
# reversing the substitution, if the degrees align.
# Let's try D=5, factor the univariate polynomial of degree 24 over Fp,
# and see if it has linear factors corresponding to the bilinear factors.
# If c4 is a product of 4 bilinear polynomials, then c4(z^5,z) =
# prod(a_i z^6 + b_i z^5 + c_i z + d_i). Each factor is a degree-6
# polynomial in z with a special form. The product may factor into these
# degree-6 polynomials over Fp, not linear. We can factor the univariate
# polynomial and look for degree-6 factors.
def trim(a):
 while len(a)>1 and a[-1]==0:a.pop()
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
def ppowmod(f,e,m):
 r=[1]
 while e:
  if e&1:r=pdiv(pmul(r,f),m)[1]
  f=pdiv(pmul(f,f),m)[1];e//=2
 return r
def pgcd(a,b):
 while not(len(b)==1 and b[0]==0):
  _,r=pdiv(a,b);a,b=b,r
 z=inv(a[-1]);return [x*z%P for x in a]
c4=None
cs={}
for (i,j,k),c in Q.items():cs.setdefault(i,{})[(j,k)]=c
c4=cs[4]
Dk=5
poly=[0]*(4*Dk+5)
for (j,k),c in c4.items():poly[j*Dk+k]=c
poly=trim(poly)
print('degree',len(poly)-1)
# factor into irreducible factors via distinct-degree
f=poly[:]
xp=[0,1];d=1;facs=[]
while len(f)>1:
 xp=ppowmod([0,1],P,f) if d==1 else ppowmod(xp,P,f)
 h=xp[:]
 if len(h)<2:h += [0]*(2-len(h))
 h[1]=(h[1]-1)%P;h=trim(h)
 g=pgcd(f,h)
 if g!=[1]:
  facs.append((d,g));f,_=pdiv(f,g)
 d+=1
 if d>len(f):break
print('factors',[(d,len(g)-1) for d,g in facs])
