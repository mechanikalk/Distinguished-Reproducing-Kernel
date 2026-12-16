from p256lib import *
import pickle,random
with open('pullback5.pkl','rb') as f:pull=pickle.load(f)
def fadd(u,v):return ((u[0]+v[0])%P,(u[1]+v[1])%P)
def fmul(u,v):return ((u[0]*v[0]-u[1]*v[1])%P,(u[0]*v[1]+u[1]*v[0])%P)
def finv(u):
 d=(u[0]*u[0]+u[1]*u[1])%P;di=inv(d);return (u[0]*di%P,-u[1]*di%P)
def trim(a):
 while len(a)>1 and a[-1]==(0,0):a.pop()
 return a
def pdiv(a,b):
 a=a[:];q=[(0,0)]*(max(1,len(a)-len(b)+1))
 while len(a)>=len(b) and not(len(a)==1 and a[0]==(0,0)):
  d=fmul(a[-1],finv(b[-1]));k=len(a)-len(b);q[k]=d
  for i in range(len(b)):a[i+k]=fadd(a[i+k],(-fmul(d,b[i])[0]%P,-fmul(d,b[i])[1]%P))
  trim(a)
 return trim(q),a
def pmul(a,b):
 r=[(0,0)]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):r[i+j]=fadd(r[i+j],fmul(x,y))
 return trim(r)
def ppowmod(f,e,m):
 r=[(1,0)]
 while e:
  if e&1:r=pdiv(pmul(r,f),m)[1]
  f=pdiv(pmul(f,f),m)[1];e//=2
 return r
def pgcd(a,b):
 while not(len(b)==1 and b[0]==(0,0)):
  _,r=pdiv(a,b);a,b=b,r
 z=finv(a[-1]);return [fmul(x,z) for x in a]
def roots_specialized(v,w):
 coeff=[(0,0)]*11
 for (i,j,k),c in pull.items():
  coeff[i]=fadd(coeff[i],fmul(c,(pow(v,j,P)*pow(w,k,P)%P,0)))
 coeff=trim(coeff)
 # find roots via gcd with x^{p^2}-x, then split linear factors
 xp=ppowmod([(0,0),(1,0)],P*P,coeff)
 h=xp[:]
 if len(h)<2:h += [(0,0)]*(2-len(h))
 h[1]=fadd(h[1],(-1%P,0));h=trim(h)
 g=pgcd(coeff,h)
 # g should be product of 10 linear factors. Find roots by splitting.
 roots=[]
 # use random linear combinations to split? Since degree 10, we can find
 # roots by evaluating g at random x and using root finding. Simpler:
 # use the fact that g is squarefree and split via random polynomial.
 def split(g):
  if len(g)==2:return [g]
  for _ in range(100):
   a=[(random.randrange(P),random.randrange(P)) for _ in range(len(g)-1)]
   h=ppowmod(a,(P*P-1)//2,g)
   h[0]=fadd(h[0],(-1%P,0));h=trim(h)
   d=pgcd(g,h)
   if 1<len(d)-1<len(g)-1:
    q,_=pdiv(g,d)
    return split(d)+split(q)
  return [g]
 facs=split(g)
 for f in facs:
  if len(f)==2:
   # root = -c0/c1
   roots.append(fdiv_root(f))
 def fdiv_root(f):
  return fmul((-f[0][0]%P,-f[0][1]%P),finv(f[1]))
 return roots
# We need roots to fit a rational function r(v,w). But the roots are
# unordered, so we need to track them across specializations. We can use
# the fact that the roots are continuous algebraic functions; for random
# v,w, matching is hard. Instead, we can fit all roots simultaneously by
# using a polynomial relation. Alternatively, we can find a multilinear
# factor by evaluating the pullback at enough points and solving for its
# coefficients using the *factor theorem*: L divides pull. We can set up
# equations for the coefficients of L by requiring that the quotient is a
# polynomial. This is a linear algebra problem if we fix the leading
# coefficient.
# A multilinear L has 8 coefficients. Polynomial division of pull by L
# (degree 1 in u) yields a remainder that is a polynomial in v,w of degree
# up to 10. Setting the remainder to zero gives linear equations in the
# coefficients of L. We can solve for the nullspace. Let's do that.
# L = a0 + a1 u + a2 v + a3 w + a4 uv + a5 uw + a6 vw + a7 uvw.
# For each monomial v^j w^k, the remainder coefficient is linear in a.
# We can compute the remainder by evaluating pull at u=r(v,w), where
# r=-(a0+a2v+a3w+a6vw)/(a1+a4v+a5w+a7vw), but that's nonlinear in a.
# Instead, treat L as a polynomial in u with coefficients A(v,w),B(v,w)
# (multilinear in v,w): L=A(v,w)u+B(v,w). The remainder of pull (degree
# 10 in u) modulo L is pull(-B/A)*A^10. This is nonlinear in A,B. But if
# we fix A=1 (monic in u), then L=u+B(v,w), and the remainder is
# pull(-B(v,w),v,w), which is nonlinear in B. However, if L is multilinear
# and monic, B is multilinear in v,w, and the remainder equations are
# polynomial in B. We can solve by linearization? The remainder coefficients
# are polynomials in B of degree up to 10, so not linear.
# Alternative: use the fact that the pullback may be a product of
# *bilinear* relations of the form u*A(v,w)+B(v,w), with A,B multilinear.
# We can find A,B by evaluating the roots r(v,w) and fitting a Möbius
# function. The root-matching issue can be solved by using *algebraic
# tracking*: choose a base (v0,w0), get roots r_i. Move v,w slightly and
# match roots by proximity in Fp2? Fp is huge, so roots won't be close.
# But we can use the *factor coefficients* directly: for each
# specialization, the polynomial g(u;v,w) is the product of all linear
# factors. If we want one factor L=A u+B, then A and B are multilinear in
# v,w. We can use polynomial interpolation in v,w of the *elementary
# symmetric functions* of the roots, which are the coefficients of g. The
# coefficients of g are polynomials in v,w of degree up to 10. The
# individual factor L has coefficients A,B of degree 1 in v,w. The product
# of all 10 factors has coefficients that are elementary symmetric
# functions of the A_i,B_i. We can set up equations for A_i,B_i by
# requiring the product to equal g. This is a system of polynomial
# equations, but we can solve it by specializing w to several values and
# using univariate factorization in v.
# Maybe it is easier to use a general multivariate factorization
# algorithm. But for our cost model, we don't need the explicit factors;
# we can infer that the pullback splits into 10 multilinear factors from
# the specialization behavior. However, splitting into linear factors in
# u for generic v,w does not guarantee multilinear factors; the factors
# could be polynomials of higher degree in v,w. But if the pullback is
# symmetric and degree 10 in each variable, and the factors are linear in
# u, then each factor is linear in u with coefficients that are
# polynomials in v,w of degree up to 10. It could be higher degree.
# We can test the total degree of the factors by checking the degree in v
# of the coefficients. If the factors are multilinear, then the
# coefficients A,B are degree 1 in v,w. If they are higher, the relation
# evaluation cost is higher.
# A direct way to test: specialize u and w to random values, and factor
# the resulting polynomial in v. If the pullback is a product of
# multilinear factors, then for generic u,w, each factor is linear in v,
# so the specialized polynomial in v splits into linear factors. If the
# factors are higher degree in v, it may not. Let's test the factorization
# pattern in each variable.
for var in range(3):
 # specialize the other two variables, factor the univariate polynomial
 # in the remaining variable, and report the degree of the linear factor
 # product.
 for _ in range(3):
  vals=[random.randrange(P) for _ in range(3)]
  coeff=[(0,0)]*11
  for (i,j,k),c in pull.items():
   m=(i,j,k)
   # variable var, others specialized
   exp=m[var]
   other=1
   for d in range(3):
    if d!=var:other=other*pow(vals[d],m[d],P)%P
   coeff[exp]=fadd(coeff[exp],fmul(c,(other,0)))
  coeff=trim(coeff)
  xp=ppowmod([(0,0),(1,0)],P*P,coeff)
  h=xp[:]
  if len(h)<2:h += [(0,0)]*(2-len(h))
  h[1]=fadd(h[1],(-1%P,0));h=trim(h)
  g=pgcd(coeff,h)
  print('var',var,'linear factor degree',len(g)-1)
