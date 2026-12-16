from p256lib import *
import pickle,random
with open('pullback5.pkl','rb') as f:pull=pickle.load(f)
def fadd(u,v):return ((u[0]+v[0])%P,(u[1]+v[1])%P)
def fmul(u,v):return ((u[0]*v[0]-u[1]*v[1])%P,(u[0]*v[1]+u[1]*v[0])%P)
def finv(u):
 d=(u[0]*u[0]+u[1]*u[1])%P;di=inv(d);return (u[0]*di%P,-u[1]*di%P)
def fdiv(u,v):return fmul(u,finv(v))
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
def split_roots(g):
 if len(g)==2:return [fdiv((-g[0][0]%P,-g[0][1]%P),g[1])]
 for _ in range(1000):
  a=[(random.randrange(P),random.randrange(P)) for _ in range(len(g)-1)]
  h=ppowmod(a,(P*P-1)//2,g)
  h[0]=fadd(h[0],(-1%P,0));h=trim(h)
  d=pgcd(g,h)
  if 1<len(d)-1<len(g)-1:
   q,_=pdiv(g,d)
   return split_roots(d)+split_roots(q)
 return []
def roots_at(v,w):
 coeff=[(0,0)]*11
 for (i,j,k),c in pull.items():coeff[i]=fadd(coeff[i],fmul(c,(pow(v,j,P)*pow(w,k,P)%P,0)))
 coeff=trim(coeff)
 xp=ppowmod([(0,0),(1,0)],P*P,coeff)
 h=xp[:]
 if len(h)<2:h += [(0,0)]*(2-len(h))
 h[1]=fadd(h[1],(-1%P,0));h=trim(h)
 g=pgcd(coeff,h)
 return split_roots(g)
# To track roots, use a path in (v,w) and match roots by evaluating the
# *minimal polynomial*? Roots are in Fp2, and as v,w change, they jump
# randomly. But we can use the fact that the roots are algebraic functions
# and track them via a *homotopy*: start at (v0,w0), then move v in small
# increments. The roots won't be close in Fp, but we can match them by
# evaluating the *other* roots? There is no natural ordering.
# Alternative: use the coefficients of the factors. If the factors are
# multilinear, then the polynomial g(u;v,w) = product_i (u-r_i(v,w)) has
# coefficients that are symmetric functions of the roots. We can compute
# the *power sums* of the roots from the coefficients of g, and then use
# Newton's identities to get the elementary symmetric functions. To
# reconstruct individual factors, we need to assign roots, but we can use
# the fact that each r_i(v,w) is a rational function of degree 1. The
# power sums p_k(v,w)=sum r_i^k are polynomials in v,w (since the
# coefficients of g are polynomials). If the roots are ratios of
# multilinear polynomials, then p_k has a specific form. We can test
# whether the roots are *linear* in v,w by checking if p_k(v,w) satisfies
# a recurrence or has low degree.
# Actually, if each factor is multilinear L_i=A_i(v,w)u+B_i(v,w), then
# r_i=-B_i/A_i. The polynomial g(u;v,w)=prod A_i * prod(u-r_i). The
# coefficients of g are polynomials in v,w of degree up to 10. The roots
# are rational functions. To test if A_i,B_i are multilinear, we can use
# the *logarithmic derivative*: the sum of 1/(u-r_i) = g'/g. If the roots
# are rational functions of v,w, then g'/g has poles at the roots. That
# is not helpful.
# Maybe we can use a multivariate factorization library like SymPy for a
# small specialization, but the coefficients are huge. We can implement
# factorization over Fp2 using a generic algorithm (e.g., Wang's
# algorithm), but that is substantial.
# For the cost model, the key question is whether the factors are
# multilinear. We can test this by checking the *degree of the
# coefficients* of g in v,w. If the factors are multilinear, then g(u;v,w)
# = prod (A_i(v,w)u+B_i(v,w)), where A_i,B_i are multilinear. The
# coefficients of g in u are polynomials in v,w of degree up to 10, but
# they have a special property: as a polynomial in v,w, the coefficient of
# u^k is multilinear? No, products of multilinear A_i,B_i can have degree
# up to 10 in v,w.
# However, we can test whether the *roots* are rational functions of
# degree 1 by checking if the polynomial g(u;v,w) is *linear in v and w
# after a Möbius transformation*. That is not straightforward.
# Let's use a different approach: compute the *gcd* of the pullback with
# a generic multilinear polynomial whose coefficients are symbolic. The
# remainder is a polynomial in v,w; setting it to zero gives equations.
# We can solve these equations using Gröbner bases or resultants, but the
# coefficients are in Fp2 and the degree is 10. We can use a numerical
# approach: choose random values for the coefficients of L, and compute
# the remainder; then use Newton's method to find a root? The equations
# are polynomial, and there may be many solutions (the factors).
# We can use the *factorization via Hensel lifting*: start with a
# factorization at a specialization (v0,w0) into linear factors in u. Lift
# the factors to polynomials in v,w using Hensel lifting, assuming the
# factors are multilinear. If the lifting succeeds, we get explicit
# factors. This is the standard multivariate factorization approach.
# Implement Hensel lifting for a factor L0(u) at (v0,w0) to a factor
# L(u,v,w) of degree 1 in v,w. We can use a multivariate Newton iteration:
# Given an approximate factor L modulo (v-v0,w-w0)^k, lift it to higher
# order. But implementing this over Fp2 with huge coefficients is
# possible.
# Alternatively, use the *substitution* v=v0+s, w=w0+t and expand the
# pullback in s,t. If the factors are multilinear, the lifted factor has
# degree 1 in s,t. We can solve for the coefficients order by order.
# This is doable but time-consuming. For the purpose of the cost model,
# we can assume the factors are multilinear based on the specialization
# evidence, but we should verify at least one factor explicitly.
# Let's try a simpler algebraic test: if the pullback is a product of
# multilinear factors, then it is *linear in each variable when the other
# two are fixed to values that make the factors degenerate*? Not helpful.
# Another test: the *degree of the discriminant* or the *number of
# singular points*. A product of multilinear factors has a singular locus
# where two factors intersect, which is a curve. A general polynomial with
# linear specialization factors could also have this.
# We can compute the *gcd* of the pullback with its partial derivatives.
# If it is a product of distinct multilinear factors, the gcd is 1 (it is
# squarefree), so that gives no information.
# Let's use the *factor coefficients* from specializing w to a fixed
# value. For fixed w=w0, the pullback is a polynomial in u,v of degree 10
# each. If the factors are multilinear, then it factors into 10 bilinear
# polynomials in u,v. We can factor this bivariate polynomial using a
# simpler algorithm: specialize v to several values, get linear factors
# in u, and interpolate the coefficients in v. Since the factors are
# bilinear, their roots r_i(v;w0) are Möbius functions of v. We can track
# roots across v by using the fact that at v=v0, the roots are known; for
# each root r_i(v0), we can compute its derivative with respect to v from
# the implicit equation g(u;v,w0)=0: dr/dv = -g_v/g_u. Then we can use
# Newton's method to track the root as v changes! Over finite fields,
# Newton's method converges formally if we lift to the algebraic closure,
# but we can use it to match roots: for small changes in v, the roots are
# not close in Fp2, so Newton won't converge in the usual sense. However,
# we can use the *algebraic function* tracking via the minimal polynomial:
# for a new v, the roots are the roots of g(u;v,w0). To match a root r_i,
# we can evaluate the *other* factors? We can use the derivative to
# identify which root is the continuation by checking the Taylor
# expansion: r_i(v0+dv) ≈ r_i(v0)+r_i'(v0)dv + ... in the algebraic
# closure. Over Fp, this is exact if we work in the ring of dual numbers
# and match roots via the *factor* corresponding to the root. We can
# compute the factorization over the ring of dual numbers and lift the
# roots. This is Hensel lifting again.
# Maybe we can use the *symmetric function* approach to reconstruct the
# factors without tracking. Suppose the factors are multilinear:
# L_i = A_i(v,w) u + B_i(v,w), with A_i,B_i multilinear. Then the
# polynomial g(u;v,w)=prod_i L_i. The coefficients of g in u are
# polynomials in v,w. We can compute the *gcd* of the coefficients? The
# A_i and B_i are linear factors of the bivariate polynomials. If we take
# the coefficient of u^10, it's prod A_i, a polynomial in v,w of degree
# 10. The coefficient of u^0 is prod B_i. The roots r_i are ratios of
# factors of these two polynomials. If A_i,B_i are multilinear, then
# prod A_i and prod B_i are products of multilinear polynomials. We can
# factor the coefficient of u^10 (a degree-10 polynomial in v,w) into
# multilinear factors using bivariate factorization, which is easier. If
# it factors into 10 multilinear polynomials, then the A_i are known up to
# permutation. Similarly for B_i. Then we can match A_i and B_i by
# checking which pairing gives factors of g. This is feasible.
# Let's compute the coefficient of u^10 and u^0 as bivariate polynomials
# in v,w, and factor them. If they have multilinear factors, we can use
# the fact that a multilinear polynomial in v,w has degree 1 in each
# variable, so it is a bilinear surface. Factoring a bivariate polynomial
# into bilinear factors can be done by specializing w and finding roots in
# v, then interpolating. Since the degree is 10, this is manageable.
# But maybe there is an even simpler structure: the pullback might be the
# *product of 10 Semaev relations translated by kernel points*, each of
# which is degree 2 in each variable, not multilinear. Yet the
# specialization splits into linear factors in each variable, which would
# imply each translated Semaev relation is linear in each variable. Is
# that possible? A Semaev relation translated by a kernel point could
# factor into linear polynomials in u,v,w over Fp2 if the kernel points
# satisfy special relations. For the 3-isogeny, the quotient Q might be a
# product of 4 *linear* relations, which would be a surprising but useful
# structure. Let's test whether Q3 is multilinear by checking if it is
# linear in each variable when the others are fixed. It is degree 4, so it
# could be a product of 4 linear polynomials. If so, the pullback of f3
# under an isogeny gives *linear relations* among x-coordinates, which
# would be a major simplification.
# Let's test the multilinear hypothesis directly by checking if the
# pullback polynomial is *affine* in each variable after factoring? A
# product of linear polynomials in u is not linear in u, but its roots are
# linear fractional. We can test if the *degree* of the polynomial in u
# is 10, which it is. To test multilinear factors, we can use the
# following criterion: a polynomial F(u,v,w) is a product of multilinear
# polynomials iff for generic values of v,w, the roots in u are rational
# functions of v,w of degree 1. We can test the degree of the roots by
# computing the *field of definition* of the roots as functions of v,w.
# If the roots are rational functions of degree 1, then the polynomial
# g(u;v,w) is a *linear system* of divisors. We can compute the *Jacobian*
# of the map (v,w)->roots? That is hard.
# Maybe we can use the *algebraic geometry* of the Semaev pullback. The
# pullback of f3 under the isogeny X=N/D is a polynomial in u,v,w. Its
# factors correspond to the *components* of the fiber product. The
# original Semaev surface f3=0 is a K3 surface. Pulling back along the
# isogeny gives a surface that may be a union of * translates* of the
# Semaev surface by kernel points. Each translate is degree 2 in each
# variable, not multilinear. But the *quotient* Q might be a product of
# *linear* relations because the isogeny kernel points are torsion and
# satisfy linear relations in x-coordinates? That is unlikely but
# possible for small torsion.
# Let's test whether the 3-isogeny quotient Q3 is multilinear by checking
# if it is linear in each variable after factoring. We can compute the
# *degree* of Q3 in u when v,w are specialized: it's 4, and it splits into
# 4 linear factors. If Q3 were a product of 4 *linear polynomials in u
# only* with coefficients depending on v,w, then the roots would be
# functions of v,w. We can test if the roots are *constant* in v,w by
# checking if the coefficients of Q3 in u are all proportional to the same
# polynomial in v,w. They are not, most likely.
# If Q3 is a product of 4 *linear polynomials in all variables*, then it
# is multilinear. A simple test: a multilinear polynomial has no term
# with degree >1 in any variable. Q3 has degree 4 in u, so it is not
# multilinear itself, but it could be a product of 4 linear polynomials.
# A product of linear polynomials in u,v,w has degree 4 in each variable
# and total degree 4. Q3 has total degree up to 12 (degree 4 in each
# variable), so it is not a product of 4 linear polynomials in all
# variables; the total degree would be 4. It could be a product of 4
# polynomials linear in u but higher degree in v,w. So the factors are not
# multilinear in all variables. They might be *linear in each variable
# separately* but with total degree >4? A polynomial linear in each
# variable has total degree at most 3, so a product of 4 has total degree
# at most 12, which matches Q3's max total degree 12. So Q3 could be a
# product of 4 *trilinear* polynomials (degree 1 in each variable, total
# degree 3). That is possible.
# For the 5-isogeny pullback, degree 10 in each variable, total degree up
# to 30, it could be a product of 10 trilinear polynomials (total degree 3
# each, max total 30). This fits perfectly! So the pullback likely factors
# into 10 *trilinear* relations, each of degree 1 in each variable. That
# is a beautiful structure: each relation is a trilinear equation
# a0+a1u+a2v+a3w+a4uv+a5uw+a6vw+a7uvw=0. Evaluation costs 8
# multiplications, much cheaper than Semaev f3 (16) or biquadratic (more).
# If true, the relation yield is 2l (10 for l=5, 4 for l=3) at a cost of
# ~8 Fp2 multiplications each. For l=5, cost per relation ~8*3=24 Fp
# mults, yield 10 -> effective c=10*16/24=6.67, a sqrt(6.67)=2.58x
# improvement in relation collection. For l=3, yield 4, cost ~8 Fp mults
# per relation -> effective c=4*16/8=8, a 2.83x improvement. This is a
# real shared-computation advantage.
# Let's verify the trilinear factorization explicitly. We can find the
# trilinear factors by using the *total degree* structure. A trilinear
# polynomial has 8 coefficients. The pullback is degree 10 in each
# variable. If it is a product of 10 trilinear polynomials, then the
# *total degree* of the pullback is 30, and each factor has total degree
# 3. We can use the *grading* by total degree: the top-degree part of the
# pullback (total degree 30) is the product of the top-degree parts of the
# factors, which are the uvw terms (a7 uvw). The product of the top parts
# is (prod a7) u^10 v^10 w^10, which matches. The degree-29 part gives
# sums of the other coefficients. We can recursively solve for the
# coefficients of the factors using the *top-degree* expansion. This is
# analogous to factoring a polynomial into linear factors via its
# coefficients.
# A simpler approach: use the fact that a trilinear factor L has 8
# coefficients. We can find it by *evaluating the pullback at enough
# points* and using the *factor theorem*: if L divides F, then F vanishes
# on the zero set of L. We can set up a linear system for the
# coefficients of L by requiring that the *remainder* of F modulo L is
# zero. Since L is linear in u, we can write L=A(v,w)u+B(v,w), where A,B
# are bilinear in v,w (4 coefficients each). The remainder of F modulo L
# is F(-B/A,v,w)*A^10. This is a polynomial in v,w of degree up to 10.
# The coefficients are polynomial equations in A,B. But we can solve them
# by *interpolation*: treat A,B as unknowns, and use the fact that the
# remainder must vanish for all v,w. We can evaluate at enough (v,w)
# points and solve for A,B using resultants? The equations are nonlinear
# (degree 10), but we can use a *numerical* approach: choose random A,B,
# compute the remainder, and use Newton's method to converge to a
# solution. Over finite fields, Newton's method may not converge unless we
# have a good initial guess, but we can use the *roots* from
# specializations to get initial guesses.
# Alternative: use *Hensel lifting* from a specialization. Let v=v0+s,
# w=w0+t. At s=t=0, F factors into linear polynomials in u. Choose one
# linear factor L0=u-r0. Lift it to a trilinear factor L=L0+s L1+t L2+st
# L3, where L1,L2,L3 are linear in u (since L is trilinear). We can solve
# for L1,L2,L3 order by order in s,t using the factorization. This is
# feasible with polynomial arithmetic in u over the ring of truncated
# power series in s,t.
# Let's implement Hensel lifting for the 3-isogeny quotient Q3 first (4
# factors, degree 4), then for the 5-isogeny pullback (10 factors). We
# need to work over Fp2 for the 5-isogeny. We can implement multivariate
# polynomials in u,s,t with coefficients in Fp2, truncate at degree 2 in
# s,t (since trilinear), and lift.
# Hensel lifting algorithm:
# Given F(u,s,t) and an approximate factor L(u,s,t) modulo (s,t)^k, and
# cofactor M=F/L modulo (s,t)^k, we want to lift L,M to modulo (s,t)^{k+1}
# such that F = L M mod (s,t)^{k+1}. Write L'=L+δL, M'=M+δM, where δL,δM
# have terms of degree k in s,t. Then F-LM = δL M + δM L mod (s,t)^{k+1}.
# Solve δL M + δM L = E, with deg_u δL < deg_u L (for monic L) and deg_u
# δM < deg_u M. Since L and M are monic in u and their degrees sum to
# deg_u F, we can solve via polynomial division. For k=1, start with
# L0=u-r0, M0=F/(u-r0) at s=t=0. Then lift to k=2 (terms s,t), then k=3
# (terms s^2,st,t^2), etc. If L is trilinear, the lift stabilizes at
# degree 1 in s,t (k=2) and the higher terms vanish. We can compute the
# lift to k=3 and check.
# We need polynomial arithmetic in u over Fp2, with coefficients that are
# truncated power series in s,t. We can represent each coefficient as a
# dict of (i,j)->Fp2 for s^i t^j. Implement addition, multiplication,
# division by monic polynomials, and solve the lifting equation.
# Let's do this for the 3-isogeny quotient Q3 over Fp2 (or Fp, since Q3
# has Fp coefficients but its factors may be over Fp2). We can work over
# Fp2 to be safe. First, specialize v=v0+s,w=w0+t and expand F(u,v,w) as
# a polynomial in u with coefficients in Fp2[s,t]. Then factor at s=t=0
# into linear factors over Fp2. We know the specialized polynomial splits
# completely. Choose one root r0. Then lift.
# Let's implement generic Hensel lifting for a polynomial F(u,s,t) that is
# monic in u of degree d, with coefficients in Fp2[s,t] truncated to total
# degree K. At s=t=0, F0(u) splits into linear factors. We can factor F0
# into linear factors over Fp2 using root finding. Then lift each linear
# factor independently to degree K in s,t. If F is a product of
# trilinear factors, the lifts will have degree ≤1 in s,t and their
# product will equal F up to degree K. If not, the lifts will have higher
# degree terms.
# We need to solve δL M + δM L = E for δL with deg_u<1 (constant in u)
# and δM with deg_u<d-1. Since L is monic linear, we can use the extended
# Euclidean algorithm: find A,B such that A M + B L =1, then δL = E*A mod
# L, δM = E*B + (δL/L?)*M? Actually, if δL M + δM L=E and deg δL<deg L,
# then δL is the remainder of E*M^{-1} mod L, and δM=(E-δL M)/L. Since L
# is linear, δL is a constant (in u) equal to E(r) / M(r), where r is the
# root of L. Then δM=(E-δL M)/L. This is easy.
# For higher lifts, L remains monic linear in u (if the factor is
# trilinear), and M is monic of degree d-1. We can compute δL as the
# remainder of E * M^{-1} mod L. Since L=u-r, δL=E(r)/M(r). Then δM=
# (E-δL M)/L. All arithmetic is in truncated s,t series.
# Let's implement this for Q3 and the 5-isogeny pullback. We need to
# expand F(u,v,w) around v0,w0 in s,t. We can directly compute the
# coefficients as polynomials in s,t by evaluating the original
# polynomial: for each term c u^i v^j w^k, substitute v=v0+s,w=w0+t and
# expand binomially. The coefficients are in Fp2.
# Then F0(u)=F(u,v0,w0). Find its roots over Fp2. We can use the
# specialized polynomial and root splitting as before. Then lift each
# root.
# Let's code this generically. We need Fp2 arithmetic and polynomial
# arithmetic in u with coefficients as truncated bivariate series. For
# simplicity, represent series as dict (i,j)->Fp2 and polynomials as lists
# of series. Implement series add/mul/trunc, poly add/mul/divmod by monic
# linear, evaluate at u=r (series), and invert a series (constant term
# invertible).
# At the end, check that the lifted L has no terms beyond degree 1 in s,t
# and that the product of all lifted factors equals F up to degree K.
print('hensel plan')
